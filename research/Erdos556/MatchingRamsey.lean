import research.Erdos556.MatchingBarrier
import Mathlib.Tactic.FinCases

open Finset SimpleGraph
namespace Erdos556.MatchingBarrier

/-- An approximate asymmetric three-colour matching Ramsey theorem for an
incomplete graph. Each vertex may have s uncovered partners (including
itself). The additive loss is at most 3h + 3⌊N/(h+1)⌋ beyond s. -/
theorem asymmetric_matching {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (bad : V → Finset V) (s h m : ℕ) (a : Fin 3 → ℕ)
    (degree : ∀ x, (bad x).card ≤ s) (cover : ∀ x y, y ∉ bad x → ∃ i, (R i).Adj x y)
    (biggest : ∀ i, a i ≤ m)
    (size : a 0+a 1+a 2+m+s+3*h+3*(Fintype.card V/(h+1)) < Fintype.card V) :
    ∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ 2*(a i+1) ≤ M.verts.ncard := by
  classical
  choose M S K matchM verts cert using fun i => certificate (R i) h
  by_contra! fail
  let b := Fintype.card V / (h+1)
  have cost (i) : 2*(S i).card + (K i).card ≤ 2*a i+b := by
    have le := (cert i).cost
    have small := fail i (M i) (matchM i)
    rw [verts i] at small
    omega
  let U := univ \ (S 0 ∪ S 1 ∪ S 2)
  have u0 : Fintype.card V ≤ U.card + (S 0).card + (S 1).card + (S 2).card := by
    have full := card_sdiff_add_card_eq_card (subset_univ (S 0 ∪ S 1 ∪ S 2))
    rw [card_univ] at full
    have ab := card_union_le (S 0) (S 1)
    have abc := card_union_le (S 0 ∪ S 1) (S 2)
    dsimp [U]; omega
  have outside (x) (hx : x ∈ U) (i : Fin 3) : x ∉ S i := by
    have n := (mem_sdiff.mp hx).2
    simp only [mem_union,not_or] at n
    fin_cases i <;> tauto
  have c0 := cost 0; have c1 := cost 1; have c2 := cost 2
  change a 0+a 1+a 2+m+s+3*h+3*b < Fintype.card V at size
  by_cases single : ∃ x ∈ U, ∃ i : Fin 3, ∀ j ≠ i, x ∉ K j
  · obtain ⟨x,hx,i,hi⟩ := single
    let D (j : Fin 3) := univ.filter fun y => y ∉ S j ∧ (R j).Adj x y ∧ (x ∉ K j ∨ y ∉ K j)
    have d (j) : (D j).card ≤ h := (cert j).rows x (outside x hx j)
    have sub : U ⊆ K i ∪ bad x ∪ D 0 ∪ D 1 ∪ D 2 := by
      intro y hy
      simp only [mem_union]
      by_cases inK : y ∈ K i
      · tauto
      by_cases missing : y ∈ bad x
      · tauto
      obtain ⟨j,hj⟩ := cover x y missing
      have mem : y ∈ D j := mem_filter.mpr ⟨mem_univ _,outside y hy j,hj,by
        by_cases eq : j = i
        · exact Or.inr (eq ▸ inK)
        · exact Or.inl (hi j eq)⟩
      fin_cases j <;> tauto
    have part := card_le_card sub
    have p0 := card_union_le (K i) (bad x)
    have p1 := card_union_le (K i ∪ bad x) (D 0)
    have p2 := card_union_le (K i ∪ bad x ∪ D 0) (D 1)
    have p3 := card_union_le (K i ∪ bad x ∪ D 0 ∪ D 1) (D 2)
    have total : U.card ≤ (K i).card+s+3*h := by
      have := d 0; have := d 1; have := d 2; have := degree x; omega
    have ai := biggest i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;> omega
  · have two (x) (hx : x ∈ U) : 2 ≤ (if x ∈ K 0 then 1 else 0) +
        (if x ∈ K 1 then 1 else 0) + (if x ∈ K 2 then 1 else 0) := by
      by_contra! low
      apply single
      refine ⟨x,hx,?_⟩
      by_cases h0 : x ∈ K 0
      · refine ⟨0,?_⟩; intro j hj; fin_cases j <;> split_ifs at low <;> simp_all
      by_cases h1 : x ∈ K 1
      · refine ⟨1,?_⟩; intro j hj; fin_cases j <;> split_ifs at low <;> simp_all
      exact ⟨2,by intro j hj; fin_cases j <;> simp_all⟩
    have dsum := sum_le_sum two
    have cnt (i : Fin 3) : (U.filter fun x => x ∈ K i).card ≤ (K i).card :=
      card_le_card fun x hx => (mem_filter.mp hx).2
    simp only [sum_const,nsmul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at dsum
    have := cnt 0; have := cnt 1; have := cnt 2
    omega

end Erdos556.MatchingBarrier
