import research.Erdos556.MatchingRamsey
import research.Erdos556.ConnectedCuts

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.MatchingBarrier

namespace Erdos556.IntermediateBlocks

/-- Retain exactly a edges of a matching. -/
theorem trim_matching {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph)
    (hm : M.IsMatching) {a : ℕ} (size : 2*a ≤ M.verts.ncard) :
    ∃ N : G.Subgraph, N ≤ M ∧ N.IsMatching ∧ N.verts.ncard = 2*a := by
  classical
  have hn := BergeMatching.ncard_verts_eq_two_mul hm
  obtain ⟨F,hF,hsize⟩ := exists_subset_card_eq (s := M.edgeSet.toFinset) (show a ≤ _ by
    rw [←Set.ncard_eq_toFinset_card']; omega)
  let N : G.Subgraph := {
    verts := {x | ∃ y, M.Adj x y ∧ s(x,y) ∈ F}
    Adj := fun x y => M.Adj x y ∧ s(x,y) ∈ F
    adj_sub := fun h => M.adj_sub h.1
    edge_vert := fun h => ⟨_,h⟩
    symm := ⟨fun x y h => ⟨h.1.symm,by rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; exact h.2⟩⟩ }
  have sub : N ≤ M := ⟨fun _ ⟨y,hy,_⟩ => M.edge_vert hy,fun _ _ h => h.1⟩
  have matchN : N.IsMatching := by
    rintro x ⟨y,hy⟩
    exact ⟨y,hy,fun z hz => hm.eq_of_adj_left hz.1 hy.1⟩
  have eq : N.edgeSet = (F : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      change (M.Adj x y ∧ s(x,y) ∈ F) ↔ s(x,y) ∈ F
      exact ⟨And.right,fun h => ⟨(show s(x,y) ∈ M.edgeSet from Set.mem_toFinset.mp (hF h)),h⟩⟩
  refine ⟨N,sub,matchN,?_⟩
  rw [BergeMatching.ncard_verts_eq_two_mul matchN,eq,Set.ncard_coe_finset,hsize]

/-- An internal matching in the largest block X can be extended through
whichever of the three exclusive cuts its colour specifies. We first trim
high-defect rows, so only a global count of missing ordered pairs is needed.
a i is the internal contribution and b i the contribution from its cut. -/
theorem matching_from_three_cuts {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (E : Finset (V × V)) (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    (X : Finset V) (Y : Fin 3 → Finset V) (ds : ∀ i, Disjoint X (Y i))
    (pure : ∀ i, exclusive R i X (Y i)) (a b : Fin 3 → ℕ) (k d h m : ℕ)
    (err : E.card < (d+1)*(d+1)) (posA : ∀ i, 0 < a i) (posB : ∀ i, 0 < b i)
    (target : ∀ i, a i + b i = k) (largest : ∀ i, a i ≤ m)
    (room : ∀ i, 2*a i + b i + d ≤ X.card)
    (outer : ∀ i, b i + d ≤ (Y i).card) (width : ∀ i, 2*d < (Y i).card)
    (size : a 0+a 1+a 2+m+2*d+1+3*h+3*(X.card/(h+1)) ≤ X.card) :
    ∃ (i : Fin 3) (N : (R i).Subgraph), N.IsMatching ∧ N.verts.ncard = 2*k ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v := by
  classical
  obtain ⟨Z,sz,rows⟩ := trim E err
  let A := X ∩ Z
  have ax : A ⊆ X := inter_subset_left
  have az : A ⊆ Z := inter_subset_right
  have small : X.card ≤ A.card+d := by
    have rem := card_sdiff_add_card_eq_card (subset_univ Z)
    rw [card_univ] at rem
    have diff := card_sdiff_add_card_eq_card ax
    have sub : X \ A ⊆ univ \ Z := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hn (mem_inter.mpr ⟨hx,h⟩)⟩
    have := card_le_card sub; omega
  let Q := fun (i : Fin 3) => (R i).induce (A : Set V)
  let bad := fun x : A => (univ : Finset A).filter (fun y => (x.val,y.val) ∈ E)
  have badSize (x : A) : (bad x).card ≤ d := by
    apply (card_le_card_of_injOn (t := E.filter fun xy => xy.1 = x.val) (fun y : A => (x.val,y.val))
      (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩)
      (((Prod.mk_right_injective x.val).comp Subtype.val_injective).injOn)).trans (rows _ (az x.property))
  let holes (x : A) := insert x (bad x)
  have holesSize (x : A) : (holes x).card ≤ d+1 := (card_insert_le ..).trans (by have := badSize x; omega)
  have good (x y : A) (hy : y ∉ holes x) : ∃ i, (Q i).Adj x y := by
    apply cover
    · intro eq; exact hy (mem_insert.mpr (Or.inl (Subtype.ext eq.symm)))
    · intro h; exact hy (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
  have bound : A.card/(h+1) ≤ X.card/(h+1) := Nat.div_le_div_right (card_le_card ax)
  have pull : (a 0-1)+(a 1-1)+(a 2-1)+m+(d+1)+3*h+3*(Fintype.card A/(h+1)) < Fintype.card A := by
    rw [Fintype.card_coe]
    have := posA 0; have := posA 1; have := posA 2; omega
  obtain ⟨i,M,hm,hn⟩ := asymmetric_matching Q holes (d+1) h m (fun i => a i-1) holesSize good
    (fun i => (Nat.sub_le ..).trans (largest i)) pull
  obtain ⟨J,_,hj,jn⟩ := trim_matching M hm (a := a i) (by have := posA i; omega)
  let emb : Q i ↪g R i := Embedding.induce (A : Set V)
  let J' := J.map emb.toHom
  have hj' : J'.IsMatching := hj.map _ emb.injective
  have jin : J'.verts ⊆ ↑A := by rintro _ ⟨v,_,rfl⟩; exact v.property
  have jn' : J'.verts.ncard = 2*a i := (Set.ncard_image_of_injective (f := emb.toHom) J.verts emb.injective).trans jn
  have crossRows (x) (hx : x ∈ A) : ((Y i).filter fun y => ¬(R i).Adj x y).card ≤ d := by
    apply (card_le_card_of_injOn (t := E.filter fun xy => xy.1 = x) (fun y => (x,y)) ?_
      (Prod.mk_right_injective x).injOn).trans (rows x (az hx))
    intro y hy
    obtain ⟨hy,no⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨?_,rfl⟩
    by_contra miss
    obtain ⟨j,edge⟩ := cover x y ((ds i).forall_ne_finset (ax hx) hy) miss
    exact no (pure i x (ax hx) y hy j edge ▸ edge)
  obtain ⟨N,_,hN,hnN,hc⟩ := extend_internal_matching (R i) A (Y i) ((ds i).mono_left ax)
    J' hj' jin jn' (posB i) (by have := room i; omega) (outer i) (width i) crossRows
  exact ⟨i,N,hN,(target i) ▸ hnN,hc⟩

end Erdos556.IntermediateBlocks
