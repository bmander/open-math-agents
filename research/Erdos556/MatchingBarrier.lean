import research.Erdos556.TutteBerge
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

open Finset SimpleGraph

namespace Erdos556.MatchingBarrier

/-- S is a Tutte–Berge barrier and K is the union of large surviving
components. Off S, every row has at most h edges outside the clique on K. -/
structure Certificate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h r : ℕ) (S K : Finset V) : Prop where
  cost : 2*S.card + K.card ≤ 2*r + Fintype.card V / (h+1)
  rows : ∀ x ∉ S, ((univ : Finset V).filter fun y =>
    y ∉ S ∧ G.Adj x y ∧ (x ∉ K ∨ y ∉ K)).card ≤ h

theorem certificate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ℕ) :
    ∃ (M : G.Subgraph) (S K : Finset V), M.IsMatching ∧ M.verts.ncard = 2*M.edgeSet.ncard ∧
      Certificate G h M.edgeSet.ncard S K := by
  classical
  obtain ⟨M,U,hm,eq⟩ := BergeMatching.exists_tutte_berge G
  let H := (⊤ : G.Subgraph).deleteVerts U
  let C := H.coe.ConnectedComponent
  let : Fintype H.verts := Fintype.ofFinite _
  let : Fintype C := Fintype.ofFinite _
  let part (c : C) : Finset V := c.supp.toFinset.image Subtype.val
  have sz (c : C) : (part c).card = c.supp.ncard := by
    rw [show (part c).card = c.supp.toFinset.card from card_image_of_injective _ Subtype.val_injective,
      Set.ncard_eq_toFinset_card']
  have fiber (c : C) : c.supp.toFinset = univ.filter (fun i : H.verts => H.coe.connectedComponentMk i = c) := by
    ext i; simp [ConnectedComponent.mem_supp_iff]
  have total : ∑ c : C, (part c).card = Nat.card H.verts := by
    simp_rw [sz,Set.ncard_eq_toFinset_card',fiber]
    simpa using (card_eq_sum_card_fiberwise (s:=univ) (t:=(univ : Finset C))
      (f:=H.coe.connectedComponentMk) (fun _ _ => mem_univ _)).symm
  have odd : (∑ c : C, if Odd (part c).card then 1 else 0) = BergeMatching.oddCount G U := by
    simp_rw [sz]
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    change (univ.filter fun c : C => Odd c.supp.ncard).card = H.coe.oddComponents.ncard
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext c; simp [SimpleGraph.oddComponents]
  let L := univ.filter fun c : C => h < (part c).card
  let K := L.biUnion part
  have lim : L.card*(h+1) ≤ Nat.card H.verts := by
    calc
      _ = ∑ _ ∈ L, (h+1) := by simp
      _ ≤ ∑ c ∈ L, (part c).card := sum_le_sum fun c hc => (mem_filter.mp hc).2
      _ ≤ _ := (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans total.le
  have del := BergeMatching.card_deleteVerts_add G U
  change Nat.card H.verts + U.ncard = Nat.card V at del
  rw [Nat.card_eq_fintype_card (α := V)] at del eq
  have lim' : L.card ≤ Fintype.card V / (h+1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have each (c : C) : (if c ∈ L then (part c).card else 0) + (if Odd (part c).card then 1 else 0) ≤
      (part c).card + (if c ∈ L then 1 else 0) := by
    split_ifs <;> first | omega | have := Odd.pos ‹Odd (part c).card›; omega
  have agg := sum_le_sum (s := univ) (fun c _ => each c)
  simp only [sum_add_distrib,odd,total,← sum_filter] at agg
  have mass : (∑ c ∈ L, (part c).card) + BergeMatching.oddCount G U ≤ Nat.card H.verts + L.card := by
    simpa [L] using agg
  have ku : K.card ≤ ∑ c ∈ L, (part c).card := card_biUnion_le
  refine ⟨M,U.toFinset,K,hm,BergeMatching.ncard_verts_eq_two_mul hm,?_,?_⟩
  · rw [←Set.ncard_eq_toFinset_card']
    omega
  · intro x hx
    have hv (a : V) (ha : a ∉ U.toFinset) : a ∈ H.verts := by simpa [H] using ha
    let x' : H.verts := ⟨x,hv x hx⟩
    let c := H.coe.connectedComponentMk x'
    have memPart (y : H.verts) (hy : H.coe.connectedComponentMk y = c) : y.val ∈ part c :=
      mem_image.mpr ⟨y,Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff c y).mpr hy),rfl⟩
    have self : x ∈ part c := memPart x' rfl
    have sub (y : V) (hy : y ∉ U.toFinset ∧ G.Adj x y ∧ (x ∉ K ∨ y ∉ K)) : y ∈ part c := by
      let y' : H.verts := ⟨y,hv y hy.1⟩
      have adj : H.coe.Adj y' x' := ⟨y'.property,x'.property,hy.2.1.symm⟩
      exact memPart y' (ConnectedComponent.connectedComponentMk_eq_of_adj adj)
    by_cases large : c ∈ L
    · have inside := subset_biUnion_of_mem part large
      have empty : (univ.filter fun y => y ∉ U.toFinset ∧ G.Adj x y ∧ (x ∉ K ∨ y ∉ K)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have prop := (mem_filter.mp hy).2
        exact prop.2.2.elim (fun n => n (inside self)) (fun n => n (inside (sub y prop)))
      rw [empty]; simp
    · exact (card_le_card (fun y hy => sub y (mem_filter.mp hy).2)).trans
        (Nat.le_of_not_gt (fun n => large (mem_filter.mpr ⟨mem_univ _,n⟩)))

end Erdos556.MatchingBarrier
