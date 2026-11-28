import research.Erdos556.ExtremalCuts

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer
namespace Erdos556.FourBlockSizes

/-- Colour slots of the six cuts when the four classes are sorted by size. -/
def cutSlot : Fin 4 → Fin 4 → Fin 3 :=
  ![![0,2,1,0],![2,0,0,1],![1,0,0,2],![0,1,2,0]]

theorem Pattern.cut {I : Type*} {R : Fin 3 → SimpleGraph I} {F : Fin 4 → Finset I}
    {σ : Equiv.Perm (Fin 3)} (h : Pattern R F σ) {a b : Fin 4} (hab : a < b) :
    exclusive R (σ (cutSlot a b)) (F a) (F b) := by
  have flip {i : Fin 3} {X Y : Finset I} (hxy : exclusive R i X Y) : exclusive R i Y X :=
    fun x hx y hy j hj => hxy y hy x hx j hj.symm
  have c01 := h.2 0 1 2 (by decide) (by decide) (by decide)
  have c02 := h.2 0 2 1 (by decide) (by decide) (by decide)
  have c12 := h.2 1 2 0 (by decide) (by decide) (by decide)
  have c03 := flip (h.1 0); have c13 := flip (h.1 1); have c23 := flip (h.1 2)
  fin_cases a <;> fin_cases b <;> first | assumption | contradiction | exact False.elim (by revert hab; decide)

/-- The host vertex partition with all six density inequalities at once.
All uncovered clusters go into class 3. The size bounds record the different
sizes of the clusters of an equipartition. -/
theorem six_cut_partition {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj] (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (P : Finpartition (univ : Finset V)) (idx : I ≃ P.parts) (equip : P.IsEquipartition)
    (η τ : ℝ) (hτ : 0 ≤ τ) (Q e d : ℕ) (qpos : 0 < Q) (epos : 0 < e) (de : d ≤ e)
    (F : Fin 4 → Finset I) (σ : Equiv.Perm (Fin 3)) (ord : Monotone fun i => (F i).card)
    (dis : Pairwise fun i j => Disjoint (F i) (F j))
    (cov : Fintype.card I ≤ (∑ i, (F i).card)+2*d) (low : e ≤ (F 0).card) (wide : Q ≤ 2*(F 1).card)
    (E : Finset (I × I)) (err : E.card < (d+1)*(d+1))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ j, (palette c (fun u => (idx u).val) η τ j).Adj x y)
    (pat : Pattern (palette c (fun u => (idx u).val) η τ) F σ) :
    ∃ f : V → Fin 4,
      let W := fun j => univ.filter (fun x => f x = j)
      let w := Fintype.card V / P.parts.card
      (∀ j, (F j).card*w ≤ (W j).card ∧ (W j).card ≤ ((F j).card + (if j=3 then 2*d else 0))*(w+1)) ∧
      ∀ a b, a < b → (1-4*(12*(e:ℝ)/Q+2*τ))*((W b).card:ℝ)*(W a).card ≤
        ∑ x ∈ W b, (((W a).filter ((c (σ (cutSlot a b))).Adj x)).card:ℝ) := by
  classical
  let g (x : I) : Fin 4 := if x ∈ F 0 then 0 else if x ∈ F 1 then 1 else if x ∈ F 2 then 2 else 3
  let S := fun j : Fin 4 => univ.filter (fun x => g x=j)
  have incl (j : Fin 4) : F j ⊆ S j := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have no (i) (ne : i ≠ j) : x ∉ F i := fun h => Finset.disjoint_left.mp (dis ne) h hx
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by fin_cases j <;> decide) with rfl | rfl | rfl | rfl
    · simp [g,hx]
    · simp [g,hx,no 0 (by decide)]
    · simp [g,hx,no 0 (by decide),no 1 (by decide)]
    · simp [g,no 0 (by decide),no 1 (by decide),no 2 (by decide)]
  have exactClass (j : Fin 4) (hj : j ≠ 3) : S j = F j := by
    apply Subset.antisymm _ (incl j)
    intro x hx
    have hx' := (mem_filter.mp hx).2
    dsimp [g] at hx'
    split_ifs at hx' <;> subst_vars <;> first | assumption | contradiction
  let allF := univ.biUnion F
  have lost : (univ \ allF).card ≤ 2*d := by
    have count := card_sdiff_add_card_eq_card (subset_univ allF)
    have total : allF.card = ∑ j, (F j).card := card_biUnion fun i _ j _ ne => dis ne
    rw [card_univ,total] at count
    omega
  have exc (j) : (S j \ F j).card ≤ (if j=3 then 2*d else 0) := by
    split_ifs with eq
    · apply le_trans _ lost
      apply card_le_card
      intro x hx
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      by_cases ij : i=j
      · exact (mem_sdiff.mp hx).2 (ij ▸ hi)
      · have e1 := (mem_filter.mp (incl i hi)).2
        have e2 := (mem_filter.mp (mem_sdiff.mp hx).1).2
        exact ij (e1.symm.trans e2)
    · simp [exactClass j eq]
  let emb : I ↪ Finset V := idx.toEmbedding.trans (Function.Embedding.subtype _)
  let f := fun v : V => g (idx.symm ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩)
  let W := fun j : Fin 4 => univ.filter (fun x => f x=j)
  have fiber (j : Fin 4) : W j = ((S j).map emb).sup id := by
    rw [sup_eq_biUnion]
    ext v
    simp only [W,mem_filter,mem_univ,true_and,mem_biUnion,id_eq]
    constructor
    · intro hv
      let a : P.parts := ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩
      exact ⟨P.part v,mem_map.mpr ⟨idx.symm a,mem_filter.mpr ⟨mem_univ _,hv⟩,
        congrArg Subtype.val (idx.apply_symm_apply a)⟩,P.mem_part (mem_univ _)⟩
    · rintro ⟨X,hX,hv⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hX
      have inv : (⟨P.part v,P.part_mem.mpr (mem_univ _)⟩ : P.parts) = idx a :=
        Subtype.ext (P.part_eq_of_mem (idx a).property hv)
      simpa only [f,inv,Equiv.symm_apply_apply] using (mem_filter.mp ha).2
  refine ⟨f,?_,?_⟩
  · intro j
    change _ ≤ (W j).card ∧ (W j).card ≤ _
    rw [fiber]
    let w := Fintype.card V/P.parts.card
    have sub : (S j).map emb ⊆ P.parts := by
      rintro _ h; obtain ⟨a,_,rfl⟩ := mem_map.mp h; exact (idx a).property
    have count := card_sdiff_add_card_eq_card (incl j)
    have add := exc j
    have maxS : (S j).card ≤ (F j).card + (if j=3 then 2*d else 0) := by omega
    rw [←(P.ofSubset sub rfl).sum_card_parts]
    have lo := sum_le_sum (s := (S j).map emb) (f := fun _ => w) (g := Finset.card)
      fun x hx => (show w ≤ x.card by simpa [w] using equip.average_le_card_part (sub hx))
    have hi := sum_le_sum (s := (S j).map emb) (f := Finset.card) (g := fun _ => w+1)
      fun x hx => (show x.card ≤ w+1 by simpa [w] using equip.card_part_le_average_add_one (sub hx))
    simp only [sum_const,nsmul_eq_mul,card_map] at lo hi
    exact ⟨(Nat.mul_le_mul_right w (card_le_card (incl j))).trans lo,hi.trans (Nat.mul_le_mul_right _ maxS)⟩
  · intro a b hab
    change _ * ((W b).card:ℝ) * (W a).card ≤ ∑ x ∈ W b, (((W a).filter _).card:ℝ)
    rw [fiber a,fiber b,exactClass a (by omega)]
    have width : Q ≤ 2*(S b).card := wide.trans (Nat.mul_le_mul_left 2 ((ord (by omega : (1:Fin 4) ≤ b)).trans (card_le_card (incl b))))
    exact host_density_of_exclusive_cut c hc P idx equip η τ hτ Q e d qpos epos de (F a) (F b) (S b) _
      (dis hab.ne) E err cover (pat.cut hab) (low.trans (ord (Fin.zero_le _))) width
      (by have := exc b; split_ifs at this <;> omega)

end Erdos556.FourBlockSizes
