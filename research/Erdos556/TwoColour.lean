import research.Erdos556.ConnectedCuts

open Finset SimpleGraph
open Erdos556.ConnectedCuts

namespace Erdos556.TwoColour

/-- A two-coloured nearly complete induced set has a monochromatic component
missing at most 2d of its vertices if each vertex has at most d missing partners.
Reachability is measured in the ambient monochromatic graph. -/
theorem almost_spanning {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (U : Finset V) (hu : U.Nonempty) (d : ℕ)
    (holes : ∀ x ∈ U, (U.filter fun y => x ≠ y ∧ ¬G.Adj x y ∧ ¬H.Adj x y).card ≤ d) :
    ∃ r ∈ U, U.card ≤ (U ∩ component G r).card + 2*d ∨ U.card ≤ (U ∩ component H r).card + 2*d := by
  classical
  have bound (P Q : SimpleGraph V) [DecidableRel P.Adj] [DecidableRel Q.Adj] (r : V) (hr : r ∈ U)
      (defect : ∀ x ∈ U, (U.filter fun y => x ≠ y ∧ ¬P.Adj x y ∧ ¬Q.Adj x y).card ≤ d)
      (hmax : (U ∩ component Q r).card ≤ (U ∩ component P r).card) :
      U.card ≤ (U ∩ component P r).card + 2*d := by
    let C := U ∩ component P r
    let O := U \ C
    have cU : C ⊆ U := inter_subset_left
    have hrc : r ∈ C := mem_inter.mpr ⟨hr,(mem_component ..).mpr .rfl⟩
    have rows (x : V) (hx : x ∈ C) : (O.filter fun y => ¬ Q.Adj x y).card ≤ d := by
      apply (card_le_card ?_).trans (defect x (cU hx))
      intro y hy
      obtain ⟨hy,hn⟩ := mem_filter.mp hy
      obtain ⟨hyU,hyC⟩ := mem_sdiff.mp hy
      refine mem_filter.mpr ⟨hyU,fun h => hyC (h ▸ hx),fun he => hyC (mem_inter.mpr ⟨hyU,?_⟩),hn⟩
      exact (mem_component ..).mpr (((mem_component ..).mp (mem_inter.mp hx).2).trans he.reachable)
    have part := card_sdiff_add_card_eq_card cU
    change O.card + C.card = U.card at part
    by_contra! h
    have wide : 2*d < O.card := by change C.card + 2*d < U.card at h; omega
    have subC : C ⊆ U ∩ component Q r := by
      intro x hx
      obtain ⟨y,_,hry,hxy⟩ := common_neighbor Q O wide (rows r hrc) (rows x hx)
      exact mem_inter.mpr ⟨cU hx,(mem_component ..).mpr (hry.reachable.trans hxy.symm.reachable)⟩
    have degree := card_filter_add_card_filter_not (s := O) (Q.Adj r)
    have loss := rows r hrc
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (O.filter (Q.Adj r)).card by omega)
    obtain ⟨hyO,hry⟩ := mem_filter.mp hy
    have hy' : y ∈ U ∩ component Q r := mem_inter.mpr ⟨(mem_sdiff.mp hyO).1,(mem_component ..).mpr hry.reachable⟩
    have yout := (mem_sdiff.mp hyO).2
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subC,fun eq => yout (eq ▸ hy')⟩)
    exact (not_lt_of_ge hmax) strict
  obtain ⟨r,hr⟩ := hu
  refine ⟨r,hr,?_⟩
  rcases le_total (U ∩ component H r).card (U ∩ component G r).card with h | h
  · exact Or.inl (bound G H r hr holes h)
  · apply Or.inr (bound H G r hr ?_ h)
    intro x hx
    simpa only [and_comm, and_left_comm, and_assoc] using holes x hx

/-- Version with a global bound on missing ordered pairs. -/
theorem almost_spanning_of_few_missing {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (U : Finset V) (hu : U.Nonempty) (E : Finset (V × V)) {d s : ℕ}
    (hE : E.card < (s+1)*(d+1))
    (cover : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (x,y) ∉ E → G.Adj x y ∨ H.Adj x y) :
    ∃ r ∈ U, U.card ≤ (U ∩ component G r).card + 2*d+s ∨
              U.card ≤ (U ∩ component H r).card + 2*d+s := by
  classical
  obtain ⟨Z,hz,hrow⟩ := trim E hE
  let W := U ∩ Z
  have wz : W ⊆ Z := inter_subset_right
  have wu : W ⊆ U := inter_subset_left
  have small : (U \ W).card ≤ s := by
    have sub : U \ W ⊆ univ \ Z := by
      intro x hx
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hn (mem_inter.mpr ⟨hu,h⟩)⟩
    have h := card_le_card sub
    have eq : (univ \ Z).card + Z.card = Fintype.card V := by simpa using card_sdiff_add_card_eq_card (subset_univ Z)
    omega
  have total := card_sdiff_add_card_eq_card wu
  by_cases hw : W.Nonempty
  · have holes (x : V) (hx : x ∈ W) : (W.filter fun y => x ≠ y ∧ ¬G.Adj x y ∧ ¬H.Adj x y).card ≤ d := by
      apply (card_le_card_of_injOn (t := E.filter fun xy => xy.1 = x) (fun y => (x,y)) ?_ (Prod.mk_right_injective x).injOn).trans (hrow x (wz hx))
      intro y hy
      obtain ⟨hyW,hne,hg,hh⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨Classical.byContradiction (fun hn => (cover x (wu hx) y (wu hyW) hne hn).elim hg hh),rfl⟩
    obtain ⟨r,hr,alt⟩ := almost_spanning G H W hw d holes
    have lift (P : SimpleGraph V) (h : W.card ≤ (W ∩ component P r).card + 2*d) :
        U.card ≤ (U ∩ component P r).card + 2*d+s := by
      have le : (W ∩ component P r).card ≤ (U ∩ component P r).card :=
        card_le_card (inter_subset_inter wu (Subset.refl _))
      omega
    exact ⟨r,wu hr,alt.imp (lift G) (lift H)⟩
  · obtain ⟨r,hr⟩ := hu
    have e := not_nonempty_iff_eq_empty.mp hw
    have zero : W.card = 0 := by rw [e,card_empty]
    exact ⟨r,hr,Or.inl (by omega)⟩

end Erdos556.TwoColour
