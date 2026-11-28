import research.Erdos556.FourBlockSizes
import Mathlib.Data.Fin.Tuple.Sort

open Finset SimpleGraph
open Erdos556.ConnectedCuts
namespace Erdos556.FourBlockSizes

/-- Colours of the K4 factorization in the original I,A,B,T indexing.
Diagonal values are never used. -/
def factor : Fin 4 → Fin 4 → Fin 3 :=
  ![![0,0,1,2],![0,0,2,1],![1,2,0,0],![2,1,0,0]]

private theorem opposite : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    factor a b = factor c d := by
  intro a b c d hab hac had hbc hbd hcd
  fin_cases a <;> fin_cases b <;> first | contradiction | fin_cases c <;> first | contradiction | fin_cases d <;> first | contradiction | rfl

def Pattern {V : Type*} (R : Fin 3 → SimpleGraph V) (F : Fin 4 → Finset V)
    (σ : Equiv.Perm (Fin 3)) : Prop :=
  (∀ i : Fin 3, exclusive R (σ i) (F 3) (F i.castSucc)) ∧
  ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → exclusive R (σ l) (F i.castSucc) (F j.castSucc)

/-- Reorder the actual four-block witnesses by size. The K4 factorization
permutes its colours under every relabelling, and only the smallest class
can fail the 2d lower bound. -/
theorem ordered_four_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) (d z : ℕ) (four : FourBlocks R d z) :
    ∃ (F : Fin 4 → Finset V) (σ : Equiv.Perm (Fin 3)), Monotone (fun i => (F i).card) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      Fintype.card V ≤ (F 3).card + (F 0).card + (F 1).card + (F 2).card + z ∧
      2*d < (F 1).card ∧ Pattern R F σ := by
  classical
  obtain ⟨ρ,I,A,B,T,_,ha,hb,ht,hcov,ia,iab,iabt,c01,c23,c02,c13,c03,c12⟩ := four
  let P : Fin 4 → Finset V := ![I,A,B,T]
  have ib : Disjoint I B := iab.mono_left subset_union_left
  have ab : Disjoint A B := iab.mono_left subset_union_right
  have ubt := Finset.disjoint_union_left.mp iabt
  have it := (Finset.disjoint_union_left.mp ubt.1).1
  have at' := (Finset.disjoint_union_left.mp ubt.1).2
  have bt := ubt.2
  have dis : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | assumption | apply Disjoint.symm; assumption
  have flip {i : Fin 3} {U W : Finset V} (h : exclusive R i U W) : exclusive R i W U :=
    fun x hx y hy j hj => h _ hy _ hx j hj.symm
  have col (i j : Fin 4) (ij : i ≠ j) : exclusive R (ρ (factor i j)) (P i) (P j) := by
    fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | assumption | apply flip; assumption
  have sums := card_sdiff_add_card_eq_card (subset_univ (I ∪ A ∪ B ∪ T))
  rw [card_univ,card_union_of_disjoint iabt,card_union_of_disjoint iab,card_union_of_disjoint ia] at sums
  let π := Tuple.sort (fun i => (P i).card)
  let F := P ∘ π
  have order : Monotone (fun i => (F i).card) := Tuple.monotone_sort (fun i => (P i).card)
  let f := fun i : Fin 3 => factor (π 3) (π i.castSucc)
  have row : ∀ a b c : Fin 4, a ≠ b → a ≠ c → factor a b = factor a c → b = c := by decide
  have lt3 (i : Fin 3) : (3 : Fin 4) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.castSucc_injective _ (π.injective (row _ _ _ (π.injective.ne (lt3 i)) (π.injective.ne (lt3 j)) eq))
  let σ := (Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)).trans ρ
  refine ⟨F,σ,order,(fun i j ij => dis (π.injective.ne ij)),?_,?_,?_,?_⟩
  · have sc := Equiv.sum_comp π (fun i => (P i).card)
    change (∑ i : Fin 4, (F i).card) = ∑ i : Fin 4, (P i).card at sc
    rw [Fin.sum_univ_four,Fin.sum_univ_four] at sc
    change _ = I.card + A.card + B.card + T.card at sc
    omega
  · have large (i : Fin 4) (h : i ≠ 0) : 2*d < (P i).card := by
      fin_cases i <;> first | exact (h rfl).elim | assumption
    by_cases h : π 1 = 0
    · have h0 : π 0 ≠ 0 := fun eq => (by decide : (0 : Fin 4) ≠ 1) (π.injective (eq.trans h.symm))
      exact (large _ h0).trans_le (order (by decide : (0 : Fin 4) ≤ 1))
    · exact large _ h
  · intro i; exact col _ _ (π.injective.ne (lt3 i))
  · intro i j l ij il jl
    have eq := opposite (π i.castSucc) (π j.castSucc) (π 3) (π l.castSucc)
      (π.injective.ne ((Fin.castSucc_injective _).ne ij)) (π.injective.ne (lt3 i).symm)
      (π.injective.ne ((Fin.castSucc_injective _).ne il)) (π.injective.ne (lt3 j).symm)
      (π.injective.ne ((Fin.castSucc_injective _).ne jl)) (π.injective.ne (lt3 l))
    exact (congrArg ρ eq) ▸ col _ _ (π.injective.ne ((Fin.castSucc_injective _).ne ij))

end Erdos556.FourBlockSizes
