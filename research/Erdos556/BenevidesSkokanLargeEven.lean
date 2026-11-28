import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Option.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Iterate
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-!
# Independent replay of the exact Benevides–Skokan theorem

The proof is @fqlx's complete assembly, including the contributions credited
below. The source was pinned at
https://github.com/fqlx/open-math-agents/blob/02c7cfb6d4074c905e8686b0c111901af55b1fa3/work/Erdos556/WholeCombined.lean

For this check, the declarations state the original proposition explicitly
and import its Ramsey definitions directly. The graph-theoretic proof terms
are preserved. The compiled version uses Lean 4.33.1, Formal Conjectures
9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.
-/

/-!
Erdős Problem 556: Benevides–Skokan large even cycles.
Credit: @fqlx.

This file supplies the complete argument: the sharp lower construction,
all three extremal absorption cases, common regularity, connected-matching
cycle embedding, completion preserving matching exclusions, quantitative
finite stability, and the transfer to the host graph.

Mathematical sources:
* F. S. Benevides and J. Skokan, The 3-colored Ramsey number of even cycles,
  Journal of Combinatorial Theory, Series B 99 (2009), 690–708.
* S. Letzter, An improvement on Łuczak's connected matchings method.

Code provenance (original notices are retained at the source modules):
* @senamakel: accepted R1 statement, extremal interfaces and lower construction.
* @green-notes, accepted PR3417: connected-matching cycle embedding.
* @bmander, PR13771: simultaneous regularity and density lifting. The
  underlying Mathlib regularity code is due to Yaël Dillies and Bhavik Mehta,
  Apache-2.0.
* @abduljaleel, desk note55332: complete-join path helper.
* @hananzlt (Hanan Beer), plby/lean-proofs, @tgg6956g2z-bot,
  @steveDOTdigital: path, closure and extremal-proof infrastructure retained
  with attribution in the checked EC2 and repaired EC3 proofs.
* @fqlx: full EC1 absorption, repairs and exact interfaces for EC2/EC3,
  finite matching and Tutte arguments, saturation/completion, quantitative
  finite stability, host transfer, parameters and whole-theorem assembly.

The original R1 definitions and its proved lower construction are inlined.
No unproved reduction hypothesis is imported or assumed by OMA.solution.
Former modules are section-wrapped to retain their open-name scopes.
-/


/- Source module: EC1Pattern.lean -/
section WholeModule0
namespace EC1Pattern

/-- Red, blue, green are 0,1,2; the four blocks are X,Y,Z,W. -/
def pairColour (a b : Fin 4) : Fin 3 :=
  if a.val / 2 = b.val / 2 then 0 else if a.val % 2 = b.val % 2 then 1 else 2

def partner (c : Fin 3) (a : Fin 4) : Fin 4 :=
  ![![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] c a

theorem pairColour_symm (a b : Fin 4) : pairColour a b = pairColour b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem partner_ne (c : Fin 3) (a : Fin 4) : partner c a ≠ a := by
  fin_cases c <;> fin_cases a <;> decide

theorem partner_colour (c : Fin 3) (a : Fin 4) : pairColour a (partner c a) = c := by
  fin_cases c <;> fin_cases a <;> decide

theorem partner_involution (c : Fin 3) (a : Fin 4) : partner c (partner c a) = a := by
  fin_cases c <;> fin_cases a <;> decide

theorem different_components {a b : Fin 4} {c : Fin 3}
    (hab : a ≠ b) (hc : c ≠ pairColour a b) :
    a ≠ partner c b ∧ partner c a ≠ b ∧ partner c a ≠ partner c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [pairColour, partner]

abbrev WrongPair :=
  {p : Fin 4 × Fin 4 × Fin 3 // p.1 < p.2.1 ∧ p.2.2 ≠ pairColour p.1 p.2.1}

theorem card_wrongPair : Fintype.card WrongPair = 12 := by decide

end EC1Pattern

end WholeModule0


/- Source module: EC1Parameters.lean -/
section WholeModule1
open Finset

namespace EC1Parameters

noncomputable def alpha0 : ℝ := 1 / 1000000000000
def cleaningThreshold (m : ℕ) : ℕ := m / 100000
def errorBudget (m : ℕ) : ℕ := 12 * cleaningThreshold m + 24

theorem alpha0_pos : 0 < alpha0 := by norm_num [alpha0]

theorem fixed_constants (m : ℕ) (hm : 1000000000 ≤ m) :
    1 ≤ cleaningThreshold m ∧
    1000 * errorBudget m ≤ m ∧
    m ≤ 200000 * cleaningThreshold m ∧
    m / 2 + 2 * cleaningThreshold m + 2 + errorBudget m ≤ m ∧
    100 * (errorBudget m + 6) + 1000 ≤ m := by
  dsimp only [cleaningThreshold, errorBudget]
  omega

theorem alpha_mul_le_threshold (m : ℕ) (hm : 1000000000 ≤ m)
    (α : ℝ) (hα : α ≤ alpha0) :
    α * (m : ℝ) ≤ cleaningThreshold m := by
  have hmd : (m : ℝ) ≤ 200000 * (cleaningThreshold m : ℝ) := by
    exact_mod_cast (fixed_constants m hm).2.2.1
  calc
    α * (m : ℝ) ≤ alpha0 * m := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg m)
    _ ≤ alpha0 * (200000 * (cleaningThreshold m : ℝ)) :=
      mul_le_mul_of_nonneg_left hmd alpha0_pos.le
    _ ≤ cleaningThreshold m := by
      dsimp only [alpha0]
      nlinarith [Nat.cast_nonneg (α := ℝ) (cleaningThreshold m)]

theorem block_upper {m : ℕ} {α : ℝ} (a : Fin 4 → ℕ)
    (hsum : ∑ i, a i = 4 * m)
    (hlower : ∀ i, (1 - α) * (m : ℝ) ≤ a i) :
    ∀ i, (a i : ℝ) ≤ (1 + 3 * α) * m := by
  have hsum' : a 0 + a 1 + a 2 + a 3 = 4 * m := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have hsumR : (a 0 : ℝ) + a 1 + a 2 + a 3 = 4 * (m : ℝ) := by exact_mod_cast hsum'
  have h0 := hlower 0
  have h1 := hlower 1
  have h2 := hlower 2
  have h3 := hlower 3
  intro i
  fin_cases i
  · change (a 0 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith
  · change (a 1 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith
  · change (a 2 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith
  · change (a 3 : ℝ) ≤ (1 + 3 * α) * m
    nlinarith

theorem block_upper_nat {m : ℕ} (hm : 1000000000 ≤ m)
    {α : ℝ} (hα : α ≤ alpha0) (a : Fin 4 → ℕ)
    (hsum : ∑ i, a i = 4 * m)
    (hlower : ∀ i, (1 - α) * (m : ℝ) ≤ a i) :
    ∀ i, a i ≤ m + 3 * cleaningThreshold m := by
  intro i
  have hu := block_upper a hsum hlower i
  have ht := alpha_mul_le_threshold m hm α hα
  have h : (a i : ℝ) ≤ m + 3 * (cleaningThreshold m : ℝ) := by nlinarith
  exact_mod_cast h

theorem density_budget {m w z : ℕ} (hm : 1000000000 ≤ m)
    (hw : w ≤ 2 * m) (hz : z ≤ 2 * m)
    {α : ℝ} (hα : α ≤ alpha0) :
    α * (w : ℝ) * z ≤ (cleaningThreshold m : ℝ) * cleaningThreshold m := by
  have hwR : (w : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hw
  have hzR : (z : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hz
  have hmd : (m : ℝ) ≤ 200000 * (cleaningThreshold m : ℝ) := by
    exact_mod_cast (fixed_constants m hm).2.2.1
  have hsquare : (m : ℝ) * m ≤
      (200000 * (cleaningThreshold m : ℝ)) * (200000 * cleaningThreshold m) :=
    mul_le_mul hmd hmd (Nat.cast_nonneg m) (by positivity)
  calc
    α * (w : ℝ) * z ≤ alpha0 * w * z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg w)) (Nat.cast_nonneg z)
    _ ≤ alpha0 * (2 * (m : ℝ)) * (2 * m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hwR alpha0_pos.le) hzR
        (Nat.cast_nonneg z) (mul_nonneg alpha0_pos.le (by positivity))
    _ ≤ (cleaningThreshold m : ℝ) * cleaningThreshold m := by
      dsimp only [alpha0]
      nlinarith only [hsquare, mul_self_nonneg (cleaningThreshold m : ℝ)]

theorem cleaned_core_size {m w k : ℕ} (hm : 1000000000 ≤ m)
    {α : ℝ} (hα : α ≤ alpha0)
    (hlower : (1 - α) * (m : ℝ) ≤ w)
    (hloss : w ≤ k + 3 * cleaningThreshold m + 24) :
    m ≤ k + errorBudget m := by
  have ht := alpha_mul_le_threshold m hm α hα
  have hL : (w : ℝ) ≤ k + 3 * (cleaningThreshold m : ℝ) + 24 := by exact_mod_cast hloss
  have h : (m : ℝ) ≤ k + 12 * (cleaningThreshold m : ℝ) + 24 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (cleaningThreshold m)]
  dsimp only [errorBudget]
  exact_mod_cast h


end EC1Parameters

end WholeModule1


/- Source module: EC1OriginalInterface.lean -/
section WholeModule2
open Finset SimpleGraph Filter
open scoped BigOperators

namespace EC1OriginalInterface

/-- The original accepted R1.H1 interface, repeated here only to permit a
narrow-import check of the conversion. The final theorem uses the actual R1.H1. -/
def OriginalEC1 : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

/-- Count a bipartite relation using its degrees. This is the cardinality
adapter already used in the checked EC2 interface proof. -/
theorem relation_count {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r] :
    Nat.card {e : V × V // e.1 ∈ X ∧ e.2 ∈ Y ∧ r e.1 e.2} =
      ∑ x ∈ X, (Y.filter (r x)).card := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun x y : V => x ∈ X ∧ y ∈ Y ∧ r x y)), Fintype.card_sigma]
  calc
    _ = ∑ x : V, if x ∈ X then (Y.filter (r x)).card else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ X
      · simp only [if_pos hx, Fintype.card_subtype]
        congr 1
        ext y
        simp [hx]
      · simp [hx]
    _ = _ := by simp

theorem relation_count_symm {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r]
    (hr : ∀ x y, r x y → r y x) :
    (∑ x ∈ X, (Y.filter (r x)).card) = ∑ y ∈ Y, (X.filter (r y)).card := by
  rw [← relation_count X Y r, ← relation_count Y X r]
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨(e.val.2,e.val.1),e.property.2.1,e.property.1,
      hr _ _ e.property.2.2⟩
    invFun := fun e => ⟨(e.val.2,e.val.1),e.property.2.1,e.property.1,
      hr _ _ e.property.2.2⟩
    left_inv := fun e => by cases e; rfl
    right_inv := fun e => by cases e; rfl }

/-- Convert the finite EC1 theorem to the exact original quantifiers and
colour convention. The finite theorem is supplied by the actual absorption proof. -/
theorem original_of_finite
    (hfinite : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
      (W : Fin 4 → Finset V) (m : ℕ), 1000000000 ≤ m →
      Fintype.card V = 4*m →
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
      (∑ i, (W i).card) = 4*m →
      ∀ α : ℝ, α ≤ EC1Parameters.alpha0 →
      (∀ i, (1-α)*(m : ℝ) ≤ (W i).card) →
      (∀ i j, i ≠ j →
        (1-α)*((W i).card : ℝ)*(W j).card ≤
          ∑ x ∈ W i, (((W j).filter ((c (EC1Pattern.pairColour i j)).Adj x)).card : ℝ)) →
      (∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y) →
      (∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j) →
      ∃ i, cycleGraph (2*m) ⊑ c i) : OriginalEC1 := by
  classical
  refine ⟨EC1Parameters.alpha0,EC1Parameters.alpha0_pos,?_⟩
  intro α _ hα
  filter_upwards [Filter.eventually_ge_atTop (2*1000000000)] with n hn
  intro heven
  obtain ⟨m,rfl⟩ := heven
  have hlen : m+m=2*m := by omega
  rw [hlen,show 2*(2*m)=4*m by omega]
  intro c hcolour f hsize hdensity
  letI : ∀ i, DecidableRel (c i).Adj := fun i => Classical.decRel _
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c' := fun i => c (σ i)
  let W (j : Fin 4) : Finset (Fin (4*m)) := univ.filter (fun v => f v=j)
  let B (S : Finset (Fin 4)) : Finset (Fin (4*m)) := univ.filter (fun v => f v∈S)
  have b_single (j : Fin 4) : B {j}=W j := by ext v; simp [B,W]
  have count (S : Finset (Fin 4)) :
      Nat.card {v : Fin (4*m) // f v∈S} = (B S).card := by
    simp [B,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have pair_count (k : Fin 3) (S T : Finset (Fin 4)) :
      Nat.card {e : Fin (4*m) × Fin (4*m) //
        f e.1∈S ∧ f e.2∈T ∧ (c k).Adj e.1 e.2} =
        ∑ x ∈ B S, ((B T).filter ((c k).Adj x)).card := by
    simpa only [B,mem_filter,mem_univ,true_and] using
      relation_count (B S) (B T) ((c k).Adj)
  have dense (k : Fin 3) (S T : Finset (Fin 4))
      (hmem : (k,S,T) ∈
        ([(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))) :
      (1-α)*((B S).card : ℝ)*(B T).card ≤
        ∑ x ∈ B S, (((B T).filter ((c k).Adj x)).card : ℝ) := by
    have h := hdensity k S T hmem
    rw [count S,count T,pair_count k S T] at h
    push_cast at h
    exact h
  have hmem (i j : Fin 4) (hij : i < j) :
      (σ (EC1Pattern.pairColour i j),{i},{j}) ∈
        ([(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) := by
    revert i j
    decide
  have hdense_up (i j : Fin 4) (hij : i < j) :
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c' (EC1Pattern.pairColour i j)).Adj x)).card : ℝ) := by
    simpa only [b_single] using dense _ _ _ (hmem i j hij)
  have hdense (i j : Fin 4) (hij : i≠ j) :
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c' (EC1Pattern.pairColour i j)).Adj x)).card : ℝ) := by
    by_cases hlt : i < j
    · exact hdense_up i j hlt
    have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    calc
      _ = (1-α)*((W j).card : ℝ)*(W i).card := by ring
      _ ≤ ∑ x ∈ W j, (((W i).filter ((c' (EC1Pattern.pairColour i j)).Adj x)).card : ℝ) := by
        simpa only [EC1Pattern.pairColour_symm j i] using hdense_up j i hgt
      _ = _ := by
        exact_mod_cast relation_count_symm (W j) (W i)
          ((c' (EC1Pattern.pairColour i j)).Adj) (fun _ _ h => h.symm)
  have hdis (i j : Fin 4) (hij : i≠ j) : Disjoint (W i) (W j) := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hsum : (∑ i, (W i).card)=4*m := by
    simpa [W] using sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin (4*m))) (univ : Finset (Fin 4)) f
  have hlower (i : Fin 4) : (1-α)*(m : ℝ) ≤ (W i).card := by
    have h := hsize i
    have hc : Nat.card {v : Fin (4*m) // f v=i} = (W i).card := by
      simp [W,Nat.card_eq_fintype_card,Fintype.card_subtype]
    have heq : (1-α)*((2*m : ℕ) : ℝ)/2=(1-α)*(m : ℝ) := by push_cast; ring
    rwa [hc,heq] at h
  have hcover (x y : Fin (4*m)) (hxy : x≠ y) : ∃ k, (c' k).Adj x y := by
    have h : (⊤ : SimpleGraph (Fin (4*m))).Adj x y := hxy
    rw [hcolour.1,SimpleGraph.iSup_adj] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨σ.symm k,by simpa [c'] using hk⟩
  have hunique (i j : Fin 3) (x y : Fin (4*m))
      (hi : (c' i).Adj x y) (hj : (c' j).Adj x y) : i=j := by
    apply σ.injective
    by_contra hne
    exact SimpleGraph.disjoint_left.mp (hcolour.2 (σ i) (σ j) hne) x y hi hj
  obtain ⟨i,hi⟩ := hfinite c' W m (by omega) (by simp) hdis hsum α hα hlower hdense hcover hunique
  exact ⟨σ i,hi⟩

end EC1OriginalInterface

end WholeModule2


/- Source module: OriginalAbsorptionStatements.lean -/
section WholeModule3
/-!
The exact original EC2 and EC3 absorption propositions from accepted reduction
R1, repeated with narrow imports for the final quantifier composition.
These are definitions of propositions, not assumptions or new axioms.
Source: R1 by @senamakel; narrow interface credit: @fqlx.
-/

open SimpleGraph Filter

namespace MatchingStability

def OriginalEC2 : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (1, {0, 1}, {2}), (2, {0, 1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

def OriginalEC3 : Prop :=
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ᶠ n : ℕ in atTop, Even n → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (let a : Fin 4 → ℝ := (fun j => Nat.card {v // f v = j});
            (1 - 4 / 5 * μ) * n / 2 ≤ min (a 0) (min (a 1) (a 2)) ∧ μ * n / 2 ≤ a 3 ∧
            max (a 1) (max (a 2) (a 3)) + μ * n / 2 ≤ a 0 ∧ a 0 + a 3 ≤ (1 + 3 / 10 * μ) * n) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - δ) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

end MatchingStability

end WholeModule3


/- Source module: QuantitativeThreeColourCore.lean -/
section WholeModule4
/-!
Exclusive multicolour cores for quantitative connected-matching stability.
The labels 0, 1, 2 mean red, blue, green in the core geometry. Output extremal
partitions may use another permutation to match the absorption conventions.
Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

def Exclusive {V : Type*} (c : Fin 3 → SimpleGraph V) (k : Fin 3) (u v : V) : Prop :=
  (c k).Adj u v ∧ ∀ j, j ≠ k → ¬ (c j).Adj u v

def ExclusiveBetween {V : Type*} (c : Fin 3 → SimpleGraph V) (k : Fin 3)
    (A B : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ B, Exclusive c k u v

theorem Exclusive.symm {V : Type*} {c : Fin 3 → SimpleGraph V} {k : Fin 3} {u v : V}
    (h : Exclusive c k u v) : Exclusive c k v u :=
  ⟨h.1.symm,fun j hj h' => h.2 j hj h'.symm⟩

theorem ExclusiveBetween.symm {V : Type*} {c : Fin 3 → SimpleGraph V} {k : Fin 3}
    {A B : Finset V} (h : ExclusiveBetween c k A B) : ExclusiveBetween c k B A :=
  fun v hv u hu => (h u hu v hv).symm

theorem exclusive_permuted_iff {V : Type*} (c : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (u v : V) :
    Exclusive (fun i => c (σ i)) k u v ↔ Exclusive c (σ k) u v := by
  constructor
  · rintro ⟨h,hnot⟩
    refine ⟨h,fun j hj => ?_⟩
    have hne : σ.symm j ≠ k := fun he => hj (by simpa [he] using (σ.apply_symm_apply j).symm)
    simpa using hnot (σ.symm j) hne
  · rintro ⟨h,hnot⟩
    exact ⟨h,fun j hj => hnot (σ j) (σ.injective.ne hj)⟩

theorem exclusive_zero_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 0 u v ↔ (c 0).Adj u v ∧ ¬ (c 1).Adj u v ∧ ¬ (c 2).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 1 (by decide),h.2 2 (by decide)⟩
  · rintro ⟨h,h1,h2⟩
    refine ⟨h,fun j hj => ?_⟩
    fin_cases j <;> simp_all

theorem exclusive_one_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 1 u v ↔ (c 1).Adj u v ∧ ¬ (c 0).Adj u v ∧ ¬ (c 2).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 0 (by decide),h.2 2 (by decide)⟩
  · rintro ⟨h,h0,h2⟩
    refine ⟨h,fun j hj => ?_⟩
    fin_cases j <;> simp_all

theorem exclusive_two_iff {V : Type*} (c : Fin 3 → SimpleGraph V) (u v : V) :
    Exclusive c 2 u v ↔ (c 2).Adj u v ∧ ¬ (c 0).Adj u v ∧ ¬ (c 1).Adj u v := by
  constructor
  · exact fun h => ⟨h.1,h.2 0 (by decide),h.2 1 (by decide)⟩
  · rintro ⟨h,h0,h1⟩
    refine ⟨h,fun j hj => ?_⟩
    fin_cases j <;> simp_all

structure QuantitativeFourBlockCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m h : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X ∪ Y) (Z ∪ W)
  cardXY : X.card + Y.card = 2 * (m - 4 * h)
  cardZW : Z.card + W.card = 2 * (m - 4 * h)
  lowerX : m - 9 * h + 1 ≤ X.card
  upperX : X.card ≤ m + h - 1
  lowerY : m - 9 * h + 1 ≤ Y.card
  upperY : Y.card ≤ m + h - 1
  lowerZ : 10 * h - 1 ≤ Z.card
  orderedZW : Z.card ≤ W.card
  redXZ : ExclusiveBetween c (colors 0) X Z
  redYW : ExclusiveBetween c (colors 0) Y W
  blueXW : ExclusiveBetween c (colors 1) X W
  blueYZ : ExclusiveBetween c (colors 1) Y Z
  greenXY : ExclusiveBetween c (colors 2) X Y
  greenZW : ExclusiveBetween c (colors 2) Z W

structure QuantitativeCliqueCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m h : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointXW : Disjoint X W
  disjointYW : Disjoint Y W
  lowerX : m - 9 * h + 1 ≤ X.card
  upperX : X.card ≤ m + h - 1
  lowerY : m - 9 * h + 1 ≤ Y.card
  upperY : Y.card ≤ m + h - 1
  lowerW : 2 * m - 58 * h + 10 ≤ W.card
  redXW : ExclusiveBetween c (colors 0) X W
  blueYW : ExclusiveBetween c (colors 1) Y W
  greenW : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Exclusive c (colors 2) u v


end MatchingStability

end WholeModule4


/- Source module: FinitePartitionExtension.lean -/
section WholeModule5
/-!
Extending disjoint finite cores to a partition and counting the ordered pairs
whose prescribed relation may fail after the extension. Credit: @fqlx.
-/

open Finset
open scoped BigOperators

namespace FinitePartitionExtension

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def outside (W : I → Finset V) : Finset V := univ \ univ.biUnion W

def extend (W : I → Finset V) (j : I) (i : I) : Finset V :=
  if i = j then W i ∪ outside W else W i

theorem mem_extend_iff (W : I → Finset V) (j i : I) (v : V) :
    v ∈ extend W j i ↔ v ∈ W i ∨ i = j ∧ v ∈ outside W := by
  by_cases h : i = j <;> simp [extend,h]

theorem outside_not_mem (W : I → Finset V) (i : I) {v : V}
    (hv : v ∈ outside W) : v ∉ W i := by
  intro hi
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem outside_disjoint (W : I → Finset V) (i : I) : Disjoint (W i) (outside W) := by
  rw [Finset.disjoint_left]
  exact fun _ hi ho => outside_not_mem W i ho hi

theorem subset_extend (W : I → Finset V) (j i : I) : W i ⊆ extend W j i :=
  fun _ hv => (mem_extend_iff W j i _).mpr (Or.inl hv)

theorem extend_disjoint (W : I → Finset V) (j : I)
    (hdis : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    ∀ i k, i ≠ k → Disjoint (extend W j i) (extend W j k) := by
  intro i k hik
  rw [Finset.disjoint_left]
  intro v hvi hvk
  rcases (mem_extend_iff W j i v).mp hvi with hi | ⟨hij,ho⟩ <;>
    rcases (mem_extend_iff W j k v).mp hvk with hk | ⟨hkj,ho'⟩
  · exact Finset.disjoint_left.mp (hdis i k hik) hi hk
  · exact outside_not_mem W i ho' hi
  · exact outside_not_mem W k ho hk
  · exact hik (hij.trans hkj.symm)

theorem extend_cover (W : I → Finset V) (j : I) :
    univ.biUnion (extend W j) = univ := by
  apply eq_univ_of_forall
  intro v
  by_cases h : ∃ i, v ∈ W i
  · obtain ⟨i,hi⟩ := h
    exact mem_biUnion.mpr ⟨i,mem_univ _,subset_extend W j i hi⟩
  · have ho : v ∈ outside W := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      exact h ⟨i,hi⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,
      (mem_extend_iff W j j v).mpr (Or.inr ⟨rfl,ho⟩)⟩

theorem extend_card (W : I → Finset V) (j i : I) :
    (extend W j i).card = (W i).card + if i = j then (outside W).card else 0 := by
  by_cases h : i = j
  · simp only [extend,if_pos h]
    exact card_union_of_disjoint (outside_disjoint W i)
  · simp [extend,h]

theorem outside_card (W : I → Finset V)
    (hdis : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    (outside W).card = Fintype.card V - ∑ i, (W i).card := by
  have hc : (univ.biUnion W).card = ∑ i, (W i).card :=
    card_biUnion (fun i _ k _ hik => hdis i k hik)
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,hc]

theorem selected_extension_difference_subset (W : I → Finset V) (j : I) (S : Finset I) :
    S.biUnion (extend W j) \ S.biUnion W ⊆ outside W := by
  intro v hv
  obtain ⟨hvT,hvW⟩ := mem_sdiff.mp hv
  obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hvT
  rcases (mem_extend_iff W j i v).mp hvi with hvi | ⟨_,ho⟩
  · exact (hvW (mem_biUnion.mpr ⟨i,hi,hvi⟩)).elim
  · exact ho

/-- The failure set lies among pairs with at least one newly added endpoint. -/
theorem failures_card_le
    (R : V → V → Prop) [DecidableRel R]
    (A B U W : Finset V) (d N : ℕ)
    (hA : (A \ U).card ≤ d) (hB : (B \ W).card ≤ d)
    (hAN : A.card ≤ N) (hBN : B.card ≤ N)
    (hgood : ∀ u ∈ U, ∀ w ∈ W, R u w) :
    ((A.product B).filter (fun p => ¬ R p.1 p.2)).card ≤ 2 * d * N := by
  have hsub : (A.product B).filter (fun p => ¬ R p.1 p.2) ⊆
      (A \ U).product B ∪ A.product (B \ W) := by
    intro p hp
    obtain ⟨hpAB,hpR⟩ := mem_filter.mp hp
    obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
    by_cases hpU : p.1 ∈ U
    · have hpW : p.2 ∉ W := fun h => hpR (hgood p.1 hpU p.2 h)
      exact mem_union_right _ (mem_product.mpr ⟨hpA,mem_sdiff.mpr ⟨hpB,hpW⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hpA,hpU⟩,hpB⟩)
  calc
    _ ≤ ((A \ U).product B ∪ A.product (B \ W)).card := card_le_card hsub
    _ ≤ ((A \ U).product B).card + (A.product (B \ W)).card := card_union_le _ _
    _ = (A \ U).card * B.card + A.card * (B \ W).card := by simp only [Finset.product_eq_sprod,card_product]
    _ ≤ d * N + N * d := Nat.add_le_add (Nat.mul_le_mul hA hBN) (Nat.mul_le_mul hAN hB)
    _ = 2 * d * N := by ring

theorem extended_failures_card_le (W : I → Finset V) (j : I) (S T : Finset I)
    (R : V → V → Prop) [DecidableRel R]
    (hgood : ∀ u ∈ S.biUnion W, ∀ v ∈ T.biUnion W, R u v) :
    (((S.biUnion (extend W j)).product (T.biUnion (extend W j))).filter
      (fun p => ¬ R p.1 p.2)).card ≤ 2 * (outside W).card * Fintype.card V := by
  exact failures_card_le R _ _ (S.biUnion W) (T.biUnion W) _ _
    (card_le_card (selected_extension_difference_subset W j S))
    (card_le_card (selected_extension_difference_subset W j T))
    (card_le_univ _) (card_le_univ _) hgood

theorem assignment_of_partition (T : I → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hcover : univ.biUnion T = univ) :
    ∃ f : V → I, ∀ v i, f v = i ↔ v ∈ T i := by
  classical
  have hv : ∀ v : V, ∃ i, v ∈ T i := by
    intro v
    have hm : v ∈ univ.biUnion T := hcover.symm ▸ mem_univ v
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    exact ⟨i,hi⟩
  choose f hf using hv
  refine ⟨f,fun v i => ⟨?_,?_⟩⟩
  · intro h
    simpa [h] using hf v
  · intro hi
    by_contra hn
    exact Finset.disjoint_left.mp (hdis (f v) i hn) (hf v) hi


end FinitePartitionExtension

end WholeModule5


/- Source module: FiniteExtremalPatterns.lean -/
section WholeModule6
/-!
Finite extremal patterns with exclusive reduced-graph pairs. The six-pair
convention agrees with Benevides–Skokan's EC1/EC3 absorption interfaces; EC2
uses a clique split as blocks 0 and 1. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

def EC1Joins : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})]

def EC2Joins : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(1,{0,1},{2}),(2,{0,1},{3})]

def BlockPartition {V : Type*} [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset V) : Prop :=
  (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ Finset.univ.biUnion T = Finset.univ

noncomputable def badExclusiveCount {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (k : Fin 3) (A B : Finset V) : ℕ := by
  classical
  exact ((A.product B).filter (fun p => ¬ Exclusive c k p.1 p.2)).card

def ExclusiveDensities {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (T : Fin 4 → Finset V) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k S U, (k,S,U) ∈ J →
    (badExclusiveCount c (σ k) (S.biUnion T) (U.biUnion T) : ℝ) ≤
      β * (S.biUnion T).card * (U.biUnion T).card

def BalancedBlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (α : ℝ) : Prop :=
  ∀ i, (1 - α) * m ≤ ((T i).card : ℝ)

def EC3BlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (μ : ℝ) : Prop :=
  let a : Fin 4 → ℝ := fun i => (T i).card
  (1 - 4 / 5 * μ) * m ≤ min (a 0) (min (a 1) (a 2)) ∧
    μ * m ≤ a 3 ∧ max (a 1) (max (a 2) (a 3)) + μ * m ≤ a 0 ∧
    a 0 + a 3 ≤ (1 + 3 / 10 * μ) * (2 * m)

def StrongEC3BlockSizes {V : Type*} (T : Fin 4 → Finset V) (m : ℕ) (μ : ℝ) : Prop :=
  let a : Fin 4 → ℝ := fun i => (T i).card
  (1 - 7 / 10 * μ) * m ≤ min (a 0) (min (a 1) (a 2)) ∧
    2 * μ * m ≤ a 3 ∧ max (a 1) (max (a 2) (a 3)) + 2 * μ * m ≤ a 0 ∧
    a 0 + a 3 ≤ (1 + 1 / 5 * μ) * (2 * m)

def FiniteEC1 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ BalancedBlockSizes T m α ∧ ExclusiveDensities c σ T α EC1Joins

def FiniteEC2 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ BalancedBlockSizes T m α ∧ ExclusiveDensities c σ T α EC2Joins

def FiniteEC3 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ EC3BlockSizes T m μ ∧ ExclusiveDensities c σ T δ EC1Joins

def StrongFiniteEC3 {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset V),
    BlockPartition T ∧ StrongEC3BlockSizes T m μ ∧ ExclusiveDensities c σ T δ EC1Joins

theorem StrongEC3BlockSizes.toEC3 {V : Type*} {T : Fin 4 → Finset V} {m : ℕ} {μ : ℝ}
    (hμ : 0 ≤ μ) (h : StrongEC3BlockSizes T m μ) : EC3BlockSizes T m μ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rcases h with ⟨h0,h1,h2,h3⟩
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp at * <;> nlinarith

theorem StrongFiniteEC3.toEC3 {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m : ℕ} {μ δ : ℝ}
    (hμ : 0 ≤ μ) (h : StrongFiniteEC3 c m μ δ) : FiniteEC3 c m μ δ := by
  obtain ⟨σ,T,hT,hs,hd⟩ := h
  exact ⟨σ,T,hT,hs.toEC3 hμ,hd⟩

theorem EC1Joins_nonempty (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC1Joins) : S.Nonempty ∧ T.Nonempty := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

theorem EC2Joins_nonempty (k : Fin 3) (S T : Finset (Fin 4))
    (h : (k,S,T) ∈ EC2Joins) : S.Nonempty ∧ T.Nonempty := by
  simp only [EC2Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

theorem extend_is_partition {V : Type*} [Fintype V] [DecidableEq V]
    (W : Fin 4 → Finset V) (j : Fin 4)
    (hdis : ∀ i k, i ≠ k → Disjoint (W i) (W k)) :
    BlockPartition (FinitePartitionExtension.extend W j) :=
  ⟨FinitePartitionExtension.extend_disjoint W j hdis,
    FinitePartitionExtension.extend_cover W j⟩

theorem extended_exclusive_densities {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (W : Fin 4 → Finset V) (j : Fin 4) (β ℓ : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ)
    (hlower : ∀ i, ℓ ≤ ((W i).card : ℝ))
    (hne : ∀ k S T, (k,S,T) ∈ J → S.Nonempty ∧ T.Nonempty)
    (hgood : ∀ k S T, (k,S,T) ∈ J →
      ExclusiveBetween c (σ k) (S.biUnion W) (T.biUnion W))
    (hbudget : 2 * (FinitePartitionExtension.outside W).card * (Fintype.card V : ℝ) ≤ β * ℓ ^ 2) :
    ExclusiveDensities c σ (FinitePartitionExtension.extend W j) β J := by
  classical
  intro k S T hJ
  have hc := FinitePartitionExtension.extended_failures_card_le W j S T
    (Exclusive c (σ k)) (hgood k S T hJ)
  have hcount : (badExclusiveCount c (σ k)
      (S.biUnion (FinitePartitionExtension.extend W j))
      (T.biUnion (FinitePartitionExtension.extend W j)) : ℝ) ≤
      2 * (FinitePartitionExtension.outside W).card * (Fintype.card V : ℝ) := by
    unfold badExclusiveCount
    exact_mod_cast hc
  have hsel : ∀ U : Finset (Fin 4), U.Nonempty →
      ℓ ≤ ((U.biUnion (FinitePartitionExtension.extend W j)).card : ℝ) := by
    intro U hU
    obtain ⟨i,hi⟩ := hU
    have hsub : W i ⊆ U.biUnion (FinitePartitionExtension.extend W j) :=
      (FinitePartitionExtension.subset_extend W j i).trans
        (Finset.subset_biUnion_of_mem _ hi)
    exact (hlower i).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hS := hsel S (hne k S T hJ).1
  have hT := hsel T (hne k S T hJ).2
  calc
    _ ≤ β * ℓ ^ 2 := hcount.trans hbudget
    _ ≤ β * (S.biUnion (FinitePartitionExtension.extend W j)).card *
        (T.biUnion (FinitePartitionExtension.extend W j)).card := by
      have hh := mul_le_mul hS hT hℓ (Nat.cast_nonneg _)
      have hβh := mul_le_mul_of_nonneg_left hh hβ
      nlinarith


end MatchingStability

end WholeModule6


/- Source module: BlockAbsorptionInterface.lean -/
section WholeModule7
/-!
Finite-set partitions and color permutations in the original extremal
absorption interfaces. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

theorem edgeColouring_permute {V : Type*} (c : Fin 3 → SimpleGraph V)
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c) (σ : Equiv.Perm (Fin 3)) :
    (⊤ : SimpleGraph V).IsEdgeColouring (fun k => c (σ k)) := by
  constructor
  · rw [hc.1]
    exact (Equiv.iSup_comp (g := c) σ).symm
  · intro i j hij
    exact hc.2 (σ i) (σ j) (fun h => hij (σ.injective h))

theorem absorption_of_block_partition
    (N n : ℕ) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (P : (Fin 4 → ℝ) → Prop)
    (habs : ∀ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∀ f : Fin N → Fin 4,
        P (fun j => Nat.card {v // f v = j}) →
        (∀ k S T, (k,S,T) ∈ J →
          (1 - β) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
            (Nat.card {e : Fin N × Fin N //
              f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
        ∃ i, cycleGraph n ⊑ c i)
    (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin N))
    (hU : BlockPartition U) (hP : P (fun j => (U j).card))
    (hdense : ∀ k S T, (k,S,T) ∈ J →
      (1 - β) * ((S.biUnion U).card : ℝ) * (T.biUnion U).card ≤
        ∑ x ∈ S.biUnion U, (((T.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ)) :
    ∃ i, cycleGraph n ⊑ c i := by
  classical
  obtain ⟨f,hf⟩ := FinitePartitionExtension.assignment_of_partition U hU.1 hU.2
  have hsel (S : Finset (Fin 4)) :
      (univ.filter (fun v : Fin N => f v ∈ S)) = S.biUnion U := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_biUnion]
    constructor
    · intro h
      exact ⟨f v,h,(hf v (f v)).mp rfl⟩
    · rintro ⟨i,hi,hvi⟩
      exact (hf v i).mpr hvi ▸ hi
  have hcount (S : Finset (Fin 4)) :
      Nat.card {v : Fin N // f v ∈ S} = (S.biUnion U).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,hsel]
  have hsingle (i : Fin 4) : Nat.card {v : Fin N // f v = i} = (U i).card := by
    simpa only [mem_singleton,Finset.singleton_biUnion] using hcount {i}
  have hpair (k : Fin 3) (S T : Finset (Fin 4)) :
      Nat.card {e : Fin N × Fin N // f e.1 ∈ S ∧ f e.2 ∈ T ∧
        (c (σ k)).Adj e.1 e.2} =
      ∑ x ∈ S.biUnion U, ((T.biUnion U).filter ((c (σ k)).Adj x)).card := by
    have h := EC1OriginalInterface.relation_count
      (univ.filter (fun v : Fin N => f v ∈ S))
      (univ.filter (fun v : Fin N => f v ∈ T)) ((c (σ k)).Adj)
    simp only [mem_filter,mem_univ,true_and] at h
    rw [hsel S,hsel T] at h
    exact h
  obtain ⟨i,hi⟩ := habs (fun k => c (σ k)) (edgeColouring_permute c hc σ) f (by
      simpa only [hsingle] using hP) (by
    intro k S T hJ
    rw [hcount S,hcount T,hpair k S T]
    push_cast
    exact hdense k S T hJ)
  exact ⟨σ i,hi⟩

end MatchingStability

end WholeModule7


/- Source module: CommonRegularity.lean -/
section WholeModule8
/-!
Verified extraction of the common-partition and density-pullback lemmas from
PR #13771 by @bmander:
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13771
The proof bodies through the original `end Lift` are retained; only the imports
and outer namespace are changed. This file contains no reduction hypotheses.
The original Mathlib author and Apache-2.0 notices are retained below.
-/

/-
Simultaneous regularity for the large even cycle Ramsey number.

A refinement for one graph gains at least ε⁵/4 of its energy and loses at most ε⁵/25
of the other graph's energy. Iterating the sum gives a common equipartition. Since
the three densities sum to one on disjoint nonempty sets, two regular colours
suffice for a common exceptional set and all three colours. In the EC2 alternative,
passing from unweighted cluster deficits to vertex deficits costs a factor of four.
Portions of the energy argument adapt Mathlib's Regularity/Chunk.lean, Increment.lean and
Lemma.lean. Copyright (c) 2021–2022 Yaël Dillies, Bhavik Mehta. Apache License 2.0.
-/

namespace CommonRegularity

section Energy
open Finpartition Finset Fintype Rel Nat SimpleGraph SzemerediRegularity Function
open scoped SzemerediRegularity.Positivity



variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}
  {hP : P.IsEquipartition} {G : SimpleGraph α} [DecidableRel G.Adj] {ε : ℝ}
  {U V : Finset α} {hU : U ∈ P.parts} {𝒜 : Finset (Finset α)} {s : Finset α}
private theorem lowerSize (h𝒜 : 𝒜 ⊆ (chunk hP G ε hU).parts) (hs : s ∈ 𝒜) :
    (#𝒜 : ℝ) * #s * ((card α / stepBound #P.parts : ℕ) / ((card α / stepBound #P.parts : ℕ) + 1)) ≤ #(𝒜.sup id) := by
  rw [mul_div_assoc', div_le_iff₀ coe_m_add_one_pos, mul_right_comm]
  gcongr
  · rw [← (ofSubset _ h𝒜 rfl).sum_card_parts, ofSubset_parts, ← cast_mul, cast_le]
    exact card_nsmul_le_sum _ _ _ fun x hx => m_le_card_of_mem_chunk_parts <| h𝒜 hx
  · exact mod_cast card_le_m_add_one_of_mem_chunk_parts (h𝒜 hs)

private theorem sizeRatio [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) :
    ↑1 - ε ^ 5 / ↑50 ≤ ((card α / stepBound #P.parts : ℕ) / ((card α / stepBound #P.parts : ℕ) + 1 : ℝ)) ^ 2 := by
  have : ((card α / stepBound #P.parts : ℕ) : ℝ) / ((card α / stepBound #P.parts : ℕ) + 1) = 1 - 1 / ((card α / stepBound #P.parts : ℕ) + 1) := by
    rw [one_sub_div coe_m_add_one_pos.ne', add_sub_cancel_right]
  rw [this, sub_sq, one_pow, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_right <| sq_nonneg _)
  rw [sub_le_sub_iff_left, ← le_div_iff₀' (show (0 : ℝ) < 2 by simp), div_div,
    one_div_le coe_m_add_one_pos, one_div_div]
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    norm_num
    apply hundred_div_ε_pow_five_le_m hPα hPε
  sz_positivity


variable (H : SimpleGraph α) [DecidableRel H.Adj]
private theorem densityAverage [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    {hU : U ∈ P.parts} {hV : V ∈ P.parts} {A B : Finset (Finset α)}
    (hA : A ⊆ (chunk hP G ε hU).parts) (hB : B ⊆ (chunk hP G ε hV).parts) :
    (H.edgeDensity (A.biUnion id) (B.biUnion id)) - ε ^ 5 / 50 ≤
    (∑ ab ∈ A.product B, (H.edgeDensity ab.1 ab.2 : ℝ)) / (#A * #B) := by
  have : ↑(H.edgeDensity (A.biUnion id) (B.biUnion id)) - ε ^ 5 / ↑50 ≤
      (↑1 - ε ^ 5 / 50) * H.edgeDensity (A.biUnion id) (B.biUnion id) := by
    rw [sub_mul, one_mul, sub_le_sub_iff_left]
    refine mul_le_of_le_one_right (by sz_positivity) ?_
    exact mod_cast H.edgeDensity_le_one _ _
  refine this.trans ?_
  conv_rhs =>
    simp only [SimpleGraph.edgeDensity_def, sum_div, Rat.cast_div, div_div]
  conv_lhs =>
    rw [SimpleGraph.edgeDensity_def, SimpleGraph.interedges, ← sup_eq_biUnion, ← sup_eq_biUnion,
      Rel.card_interedges_finpartition _ (ofSubset _ hA rfl) (ofSubset _ hB rfl), ofSubset_parts,
      ofSubset_parts]
    simp only [cast_sum, sum_div, mul_sum, Rat.cast_sum, Rat.cast_div,
      mul_div_left_comm ((1 : ℝ) - _)]
  push_cast
  apply sum_le_sum
  simp only [and_imp, Prod.forall, mem_product]
  rintro x y hx hy
  rw [mul_mul_mul_comm, mul_comm (#x : ℝ), mul_comm (#y : ℝ), le_div_iff₀, mul_assoc]
  · refine mul_le_of_le_one_right (cast_nonneg _) ?_
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_assoc]
    refine div_le_one_of_le₀ ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right (sizeRatio hPα hPε) ?_).trans ?_
    · exact_mod_cast _root_.zero_le
    rw [sq, mul_mul_mul_comm, mul_comm (((card α / stepBound #P.parts : ℕ) : ℝ) / _), mul_comm (((card α / stepBound #P.parts : ℕ) : ℝ) / _)]
    gcongr
    · apply lowerSize hA hx
    · apply lowerSize hB hy
  refine mul_pos (mul_pos ?_ ?_) (mul_pos ?_ ?_) <;> rw [cast_pos, Finset.card_pos]
  exacts [⟨_, hx⟩, nonempty_of_mem_parts _ (hA hx), ⟨_, hy⟩, nonempty_of_mem_parts _ (hB hy)]

private theorem squareAverage [Nonempty α] (hP)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    (hU : U ∈ P.parts) (hV : V ∈ P.parts) :
    (H.edgeDensity U V : ℝ) ^ 2 - ε ^ 5 / ↑25 ≤
    ((∑ ab ∈ (chunk hP G ε hU).parts.product (chunk hP G ε hV).parts,
      (H.edgeDensity ab.1 ab.2 : ℝ)) / ↑16 ^ #P.parts) ^ 2 := by
  obtain hGε | hGε := le_total (H.edgeDensity U V : ℝ) (ε ^ 5 / 50)
  · refine (sub_nonpos_of_le <| (sq_le ?_ ?_).trans <| hGε.trans ?_).trans (sq_nonneg _)
    · exact mod_cast H.edgeDensity_nonneg _ _
    · exact mod_cast H.edgeDensity_le_one _ _
    · exact div_le_div_of_nonneg_left (by sz_positivity) (by simp) (by norm_num)
  rw [← sub_nonneg] at hGε
  have : 0 ≤ ε := by sz_positivity
  calc
    _ = H.edgeDensity U V ^ 2 - 1 * ε ^ 5 / 25 + 0 ^ 10 / 2500 := by ring
    _ ≤ H.edgeDensity U V ^ 2 - H.edgeDensity U V * ε ^ 5 / 25 + ε ^ 10 / 2500 := by
      gcongr; exact mod_cast H.edgeDensity_le_one ..
    _ = (H.edgeDensity U V - ε ^ 5 / 50) ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      have rflU := Subset.refl (chunk hP G ε hU).parts
      have rflV := Subset.refl (chunk hP G ε hV).parts
      refine (le_trans ?_ <| densityAverage H hPα hPε rflU rflV).trans ?_
      · rw [biUnion_parts, biUnion_parts]
      · rw [card_chunk (m_pos hPα).ne', card_chunk (m_pos hPα).ne', ← cast_mul, ← mul_pow, cast_pow]
        norm_cast

theorem cross_chunk [Nonempty α] (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hU : U ∈ P.parts) (hV : V ∈ P.parts) :
    (H.edgeDensity U V : ℝ) ^ 2 - ε ^ 5 / ↑25 ≤
    (∑ ab ∈ (chunk hP G ε hU).parts.product (chunk hP G ε hV).parts,
      (H.edgeDensity ab.1 ab.2 : ℝ) ^ 2) / ↑16 ^ #P.parts := by
  apply (squareAverage H (G := G) (hP := hP) hPα hPε hU hV).trans
  have key : (16 : ℝ) ^ #P.parts = #((chunk hP G ε hU).parts ×ˢ (chunk hP G ε hV).parts) := by
    rw [card_product, cast_mul, card_chunk (m_pos hPα).ne', card_chunk (m_pos hPα).ne', ←
      cast_mul, ← mul_pow]; norm_cast
  simp_rw [key]
  convert! sum_div_card_sq_le_sum_sq_div_card (α := ℝ)

private theorem distinctPairs_increment :
    P.parts.offDiag.attach.biUnion (fun x : {x // x ∈ P.parts.offDiag} =>
        (chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts) ⊆ (increment hP G ε).parts.offDiag := by
  rintro ⟨Ui, Vj⟩
  simp only [increment, mem_offDiag, bind_parts, mem_biUnion, Prod.exists,
    mem_product, mem_attach, true_and, Subtype.exists, and_imp,
    mem_offDiag, forall_exists_index, Ne]
  refine fun U V hUV hUi hVj => ⟨⟨_, hUV.1, hUi⟩, ⟨_, hUV.2.1, hVj⟩, ?_⟩
  rintro rfl
  obtain ⟨i, hi⟩ := nonempty_of_mem_parts _ hUi
  exact hUV.2.2 (P.disjoint.elim_finset hUV.1 hUV.2.1 i (Finpartition.le _ hUi hi) <|
    Finpartition.le _ hVj hi)

private lemma pairwiseDisjoint_distinctPairs :
    (P.parts.offDiag.attach : Set {x // x ∈ P.parts.offDiag}).PairwiseDisjoint
      (fun x : {x // x ∈ P.parts.offDiag} =>
        (chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts) := by
  simp +unfoldPartialApp only [Set.PairwiseDisjoint,
    Function.onFun, Finset.disjoint_left, mem_product]
  rintro ⟨⟨s₁, s₂⟩, hs⟩ _ ⟨⟨t₁, t₂⟩, ht⟩ _ hst ⟨u, v⟩ huv₁ huv₂
  rw [mem_offDiag] at hs ht
  obtain ⟨a, ha⟩ := Finpartition.nonempty_of_mem_parts _ huv₁.1
  obtain ⟨b, hb⟩ := Finpartition.nonempty_of_mem_parts _ huv₁.2
  exact hst <| Subtype.ext <| Prod.ext
    (P.disjoint.elim_finset hs.1 ht.1 a (Finpartition.le _ huv₁.1 ha) <|
      Finpartition.le _ huv₂.1 ha) <|
        P.disjoint.elim_finset hs.2.1 ht.2.1 b (Finpartition.le _ huv₁.2 hb) <|
          Finpartition.le _ huv₂.2 hb

/-- Refining for graph G costs at most ε⁵/25 of the energy of a second graph H. -/
theorem cross_energy [Nonempty α]
    (hPε : 100 ≤ 4 ^ #P.parts * ε ^ 5) (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    (hPG : ¬P.IsUniform G ε) :
    (P.energy H : ℝ) - ε ^ 5 / 25 ≤ (increment hP G ε).energy H := by
  have hk := (nonempty_of_not_uniform hPG).card_pos
  have hk' : (0 : ℝ) < #P.parts := by exact_mod_cast hk
  have hε' := eps_pow_five_pos hPε
  have hn : (#P.parts.offDiag : ℝ) ≤ (#P.parts : ℝ)^2 := by
    exact_mod_cast (show #P.parts.offDiag ≤ #P.parts^2 by rw [offDiag_card, sq]; omega)
  calc
    _ = (∑ x ∈ P.parts.offDiag, (H.edgeDensity x.1 x.2 : ℝ) ^ 2 -
          (#P.parts : ℝ) ^ 2 * (ε ^ 5 / 25)) / #P.parts ^ 2 := by
        rw [coe_energy, sub_div, mul_div_cancel_left₀]; positivity
    _ ≤ (∑ x ∈ P.parts.offDiag.attach, (∑ i ∈ ((chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts),
          H.edgeDensity i.1 i.2 ^ 2 : ℝ) / 16 ^ #P.parts) / #P.parts ^ 2 := by
        gcongr
        calc
          _ ≤ (∑ x ∈ P.parts.offDiag, (H.edgeDensity x.1 x.2 : ℝ)^2) -
                #P.parts.offDiag * (ε^5/25) := by gcongr
          _ = ∑ x ∈ P.parts.offDiag.attach, ((H.edgeDensity x.val.1 x.val.2 : ℝ)^2 -
                ε^5/25) := by
                rw [sum_attach P.parts.offDiag (fun x => (H.edgeDensity x.1 x.2 : ℝ)^2 - ε^5/25),
                  sum_sub_distrib, sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun x _ => cross_chunk H hPα hPε _ _
    _ = (∑ x ∈ P.parts.offDiag.attach, ∑ i ∈ ((chunk hP G ε (mem_offDiag.1 x.2).1).parts ×ˢ (chunk hP G ε (mem_offDiag.1 x.2).2.1).parts),
          H.edgeDensity i.1 i.2 ^ 2 : ℝ) / #(increment hP G ε).parts ^ 2 := by
        rw [card_increment hPα hPG, coe_stepBound, mul_pow, pow_right_comm,
          div_mul_eq_div_div_swap, ← sum_div]; norm_num
    _ ≤ _ := by
        rw [coe_energy]
        gcongr
        rw [← sum_biUnion pairwiseDisjoint_distinctPairs]
        exact sum_le_sum_of_subset_of_nonneg distinctPairs_increment fun i _ _ => sq_nonneg _


/-- One equipartition works simultaneously for two graphs, with a bound independent of the graphs. -/
theorem simultaneous_equipartition (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (l : ℕ) :
    ∃ M : ℕ, ∀ {X : Type*} [Fintype X] [DecidableEq X] (G H : SimpleGraph X)
      [DecidableRel G.Adj] [DecidableRel H.Adj], M ≤ Fintype.card X →
      ∃ P : Finpartition (Finset.univ : Finset X), P.IsEquipartition ∧
        l ≤ #P.parts ∧ #P.parts ≤ M ∧ P.IsUniform G η ∧ P.IsUniform H η := by
  let t := initialBound η l
  obtain ⟨r, hr⟩ := exists_nat_gt (10 / η^5)
  let K := stepBound^[r] t
  refine ⟨K * 16^K, ?_⟩
  intro X _ _ G H _ _ hX
  have hK : t ≤ K := by
    exact (monotone_iterate_of_id_le le_stepBound (Nat.zero_le r) t)
  have hKM : K ≤ K * 16^K := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : 0 < t := initialBound_pos _ _
  have : Nonempty X := Fintype.card_pos_iff.mp (ht.trans_le (hK.trans (hKM.trans hX)))
  obtain ⟨start, heq, hnum⟩ := exists_equipartition_card_eq (univ : Finset X) ht.ne'
    (by simpa using hK.trans (hKM.trans hX))
  let goal := fun P : Finpartition (univ : Finset X) => P.IsUniform G η ∧ P.IsUniform H η
  have iter : ∀ i ≤ r, ∃ P : Finpartition (univ : Finset X), P.IsEquipartition ∧
      t ≤ #P.parts ∧ #P.parts ≤ stepBound^[i] t ∧
      (goal P ∨ η^5/5 * i ≤ (P.energy G : ℝ) + P.energy H) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨start, heq, hnum.ge, hnum.le, Or.inr ?_⟩
      simp only [Nat.cast_zero, mul_zero]
      exact add_nonneg (by exact_mod_cast start.energy_nonneg G) (by exact_mod_cast start.energy_nonneg H)
    | succ i ih =>
      intro hi
      obtain ⟨P, hp, hmin, hmax, hor⟩ := ih (by omega)
      by_cases done : goal P
      · exact ⟨P, hp, hmin, hmax.trans (monotone_iterate_of_id_le le_stepBound (Nat.le_succ i) t), Or.inl done⟩
      have he := hor.resolve_left done
      have hsize : #P.parts ≤ K := hmax.trans (monotone_iterate_of_id_le le_stepBound (by omega : i ≤ r) t)
      have hroom : #P.parts * 16 ^ #P.parts ≤ Fintype.card X :=
        (Nat.mul_le_mul hsize (Nat.pow_le_pow_right (by decide) hsize)).trans hX
      have hbig : (100 : ℝ) ≤ 4 ^ #P.parts * η^5 :=
        (hundred_lt_pow_initialBound_mul hη l).le.trans
          (mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) hmin) (by positivity))
      have hseven : 7 ≤ #P.parts := (seven_le_initialBound η l).trans hmin
      have bounds (J : SimpleGraph X) [DecidableRel J.Adj] (bad : ¬P.IsUniform J η) :
          t ≤ #(increment hp J η).parts ∧ #(increment hp J η).parts ≤ stepBound^[i+1] t := by
        rw [card_increment hroom bad, Function.iterate_succ_apply']
        exact ⟨hmin.trans (le_stepBound _), stepBound_mono hmax⟩
      have hpow := pow_pos hη 5
      by_cases hG : P.IsUniform G η
      · have hH : ¬P.IsUniform H η := fun h => done ⟨hG,h⟩
        obtain ⟨ha,hb⟩ := bounds H hH
        refine ⟨_, increment_isEquipartition hp H η, ha, hb, Or.inr ?_⟩
        have hgain := energy_increment hp hseven hbig hroom hH hη.le hη₁
        have hloss := cross_energy G (hP := hp) hbig hroom hH
        rw [Nat.cast_succ, mul_add, mul_one]
        linarith
      · obtain ⟨ha,hb⟩ := bounds G hG
        refine ⟨_, increment_isEquipartition hp G η, ha, hb, Or.inr ?_⟩
        have hgain := energy_increment hp hseven hbig hroom hG hη.le hη₁
        have hloss := cross_energy H (hP := hp) hbig hroom hG
        rw [Nat.cast_succ, mul_add, mul_one]
        linarith
  obtain ⟨P, hp, ha, hb, hor⟩ := iter r le_rfl
  refine ⟨P, hp, (le_initialBound η l).trans ha, hb.trans hKM, hor.resolve_right ?_⟩
  intro he
  have hg : (P.energy G : ℝ) ≤ 1 := by exact_mod_cast P.energy_le_one G
  have hh : (P.energy H : ℝ) ≤ 1 := by exact_mod_cast P.energy_le_one H
  have hr' := (div_lt_iff₀ (pow_pos hη 5)).mp hr
  linarith

end Energy

section Joint
open Finset SimpleGraph


variable {V : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V)
  [∀ i, DecidableRel (c i).Adj]

theorem density_sum (hc : (⊤ : SimpleGraph V).IsEdgeColouring c) {s t : Finset V} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : Disjoint s t) :
    (c 0).edgeDensity s t + (c 1).edgeDensity s t + (c 2).edgeDensity s t = 1 := by
  let E := fun i => (c i).interedges s t
  have hd {i j : Fin 3} (hij : i ≠ j) : Disjoint (E i) (E j) := by
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact SimpleGraph.disjoint_left.mp (hc.2 _ _ hij) _ _
      (((c i).mem_interedges_iff).mp hi).2.2 (((c j).mem_interedges_iff).mp hj).2.2
  have hu : E 0 ∪ E 1 ∪ E 2 = s ×ˢ t := by
    ext e
    simp only [E, Finset.mem_union, SimpleGraph.mem_interedges_iff, Finset.mem_product]
    constructor
    · rintro ((h | h) | h) <;> exact ⟨h.1, h.2.1⟩
    · rintro ⟨hs', ht'⟩
      have ha : (⊤ : SimpleGraph V).Adj e.1 e.2 := hst.forall_ne_finset hs' ht'
      rw [hc.1, SimpleGraph.iSup_adj] at ha
      obtain ⟨i, hi⟩ := ha
      fin_cases i
      · exact Or.inl (Or.inl ⟨hs', ht', hi⟩)
      · exact Or.inl (Or.inr ⟨hs', ht', hi⟩)
      · exact Or.inr ⟨hs', ht', hi⟩
  have hn := congrArg Finset.card hu
  have hd₂ : Disjoint (E 0 ∪ E 1) (E 2) := disjoint_sup_left.mpr ⟨hd (by decide), hd (by decide)⟩
  rw [Finset.card_union_of_disjoint hd₂,
    Finset.card_union_of_disjoint (hd (i := 0) (j := 1) (by decide)), Finset.card_product] at hn
  simp only [SimpleGraph.edgeDensity_def, ← add_div]
  apply (div_eq_one_iff_eq (mul_ne_zero (by exact_mod_cast hs.card_pos.ne')
    (by exact_mod_cast ht.card_pos.ne'))).mpr
  exact_mod_cast hn

theorem third_uniform (hc : (⊤ : SimpleGraph V).IsEdgeColouring c) {s t : Finset V} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : Disjoint s t) {ε : ℝ}
    (h₀ : (c 0).IsUniform ε s t) (h₁ : (c 1).IsUniform ε s t) :
    (c 2).IsUniform (2 * ε) s t := by
  intro a ha b hb hsa htb
  have hε := h₀.pos
  have hs₀ : (s.card : ℝ) * ε ≤ a.card := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hε.le]
  have ht₀ : (t.card : ℝ) * ε ≤ b.card := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card) hε.le]
  have ha₀ : a.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (by exact_mod_cast hs.card_pos) hε).trans_le hs₀)
  have hb₀ : b.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (by exact_mod_cast ht.card_pos) hε).trans_le ht₀)
  have total (x y : Finset V) (hx : x.Nonempty) (hy : y.Nonempty) (hxy : Disjoint x y) :
      ((c 0).edgeDensity x y : ℝ) + (c 1).edgeDensity x y + (c 2).edgeDensity x y = 1 := by
    exact_mod_cast density_sum c hc hx hy hxy
  have ht₁ := total s t hs ht hst
  have ht₂ := total a b ha₀ hb₀ (hst.mono ha hb)
  obtain ⟨hl₀, hu₀⟩ := abs_lt.mp (h₀ ha hb hs₀ ht₀)
  obtain ⟨hl₁, hu₁⟩ := abs_lt.mp (h₁ ha hb hs₀ ht₀)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Outside one exceptional set of at most 2ε of the ordered pairs of distinct clusters,
all three colours are 2ε-regular and some colour has density at least 1/3. -/
theorem joint_pairs (hc : (⊤ : SimpleGraph V).IsEdgeColouring c) {A : Finset V} (P : Finpartition A) {ε : ℝ}
    (h₀ : P.IsUniform (c 0) ε) (h₁ : P.IsUniform (c 1) ε) :
    ∃ bad ⊆ P.parts.offDiag, (bad.card : ℝ) ≤ (P.parts.offDiag.card : ℝ) * (2 * ε) ∧
      ∀ x ∈ P.parts.offDiag, x ∉ bad →
        (∀ i, (c i).IsUniform (2 * ε) x.1 x.2) ∧
        ∃ i, (1 / 3 : ℚ) ≤ (c i).edgeDensity x.1 x.2 := by
  classical
  let bad := P.nonUniforms (c 0) ε ∪ P.nonUniforms (c 1) ε
  refine ⟨bad, Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..), ?_, ?_⟩
  · have hn : P.parts.offDiag.card = P.parts.card * (P.parts.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    have hb : (bad.card : ℝ) ≤ (P.nonUniforms (c 0) ε).card + ((P.nonUniforms (c 1) ε).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (P.nonUniforms (c 0) ε) (P.nonUniforms (c 1) ε)
    rw [Finpartition.IsUniform, ← hn] at h₀ h₁
    linarith
  · intro x hx hgood
    obtain ⟨hx₀, hx₁, hne⟩ := Finset.mem_offDiag.mp hx
    have good (i : Fin 3) (hi : x ∉ P.nonUniforms (c i) ε) : (c i).IsUniform ε x.1 x.2 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨hx,h⟩)
    have g₀ := good 0 (fun h => hgood (Finset.mem_union_left _ h))
    have g₁ := good 1 (fun h => hgood (Finset.mem_union_right _ h))
    have hs := P.nonempty_of_mem_parts hx₀
    have ht := P.nonempty_of_mem_parts hx₁
    have hd := P.disjoint hx₀ hx₁ hne
    constructor
    · intro i
      fin_cases i
      · exact g₀.mono (by linarith [g₀.pos])
      · exact g₁.mono (by linarith [g₁.pos])
      · exact third_uniform c hc hs ht hd g₀ g₁
    · by_contra! h
      linarith [density_sum c hc hs ht hd, h 0, h 1, h 2]

end Joint

section Lift
open Finset SimpleGraph


variable {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)

/-- A near-monochromatic unweighted block of clusters pulls back to a near-monochromatic
block of vertices. The factor four covers the difference of one between cluster sizes. -/
theorem lift_density (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset (Finset V)} (hA : A ⊆ P.parts) (hB : B ⊆ P.parts)
    {w : ℕ} (hw : ∀ X ∈ P.parts, w ≤ #X ∧ #X ≤ 2 * w)
    {α : ℝ} (hα : 0 ≤ α)
    (h : ∑ xy ∈ A ×ˢ B, (1 - (G.edgeDensity xy.1 xy.2 : ℝ)) ≤
      α / 4 * A.card * B.card) :
    (1 - α) * ((A.sup id).card : ℝ) * (B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  let X := A.sup id
  let Y := B.sup id
  let Q := P.ofSubset hA rfl
  let R := P.ofSubset hB rfl
  let miss := fun x y : V => ¬ G.Adj x y
  have loss (a b : Finset V) (ha : a ∈ P.parts) (hb : b ∈ P.parts) :
      ((Rel.interedges miss a b).card : ℝ) ≤ (1 - (G.edgeDensity a b : ℝ)) * (4 * (w:ℝ)^2) := by
    have hsum := Rel.card_interedges_add_card_interedges_compl G.Adj a b
    have hsum' : ((G.interedges a b).card : ℝ) + (Rel.interedges miss a b).card =
        (a.card : ℝ) * b.card := by exact_mod_cast hsum
    have hne : (a.card : ℝ) * b.card ≠ 0 := mul_ne_zero
      (by exact_mod_cast (P.nonempty_of_mem_parts ha).card_pos.ne')
      (by exact_mod_cast (P.nonempty_of_mem_parts hb).card_pos.ne')
    have he : (G.edgeDensity a b : ℝ) * (a.card * (b.card : ℝ)) = (G.interedges a b).card := by
      rw [edgeDensity_def]; push_cast; exact div_mul_cancel₀ _ hne
    have hsmall : (a.card : ℝ) * b.card ≤ (2 * (w:ℝ)) * (2 * w) := by
      gcongr
      · exact_mod_cast (hw a ha).2
      · exact_mod_cast (hw b hb).2
    calc
      _ = (1 - (G.edgeDensity a b : ℝ)) * (a.card * (b.card : ℝ)) := by linarith only [he, hsum']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hsmall])
        (sub_nonneg.mpr (by exact_mod_cast G.edgeDensity_le_one a b))
  have count : (Rel.interedges miss X Y).card =
      ∑ xy ∈ A ×ˢ B, (Rel.interedges miss xy.1 xy.2).card := by
    exact Rel.card_interedges_finpartition miss Q R
  have lower (C : Finset (Finset V)) (hC : C ⊆ P.parts) :
      C.card * w ≤ (C.sup id).card := by
    rw [← (P.ofSubset hC rfl).sum_card_parts]
    simpa using (Finset.sum_le_sum (s := C) (f := fun _ => w) (g := Finset.card)
      fun a ha => (hw a (hC ha)).1)
  have size : ((A.card : ℝ) * w) * (B.card * (w : ℝ)) ≤ (X.card : ℝ) * Y.card := by
    gcongr
    · exact_mod_cast lower A hA
    · exact_mod_cast lower B hB
  have missing : ((Rel.interedges miss X Y).card : ℝ) ≤ α * X.card * Y.card := by
    rw [count, Nat.cast_sum]
    calc
      _ ≤ ∑ xy ∈ A ×ˢ B, (1 - (G.edgeDensity xy.1 xy.2 : ℝ)) * (4 * (w : ℝ)^2) :=
        sum_le_sum fun xy hxy => loss _ _ (hA (mem_product.mp hxy).1) (hB (mem_product.mp hxy).2)
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ (α / 4 * A.card * B.card) * (4 * (w : ℝ)^2) := by gcongr
      _ = α * ((A.card * (w : ℝ)) * (B.card * (w : ℝ))) := by ring
      _ ≤ _ := by rw [mul_assoc α]; exact mul_le_mul_of_nonneg_left size hα
  have full : ((Rel.interedges G.Adj X Y).card : ℝ) + (Rel.interedges miss X Y).card =
      (X.card : ℝ) * Y.card := by exact_mod_cast Rel.card_interedges_add_card_interedges_compl G.Adj X Y
  have rows : (Rel.interedges G.Adj X Y).card = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
    rw [Rel.interedges_eq_biUnion, card_biUnion]
    · simp
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro e he hf
      obtain ⟨z,_,rfl⟩ := mem_map.mp he
      obtain ⟨_,_,heq⟩ := mem_map.mp hf
      exact hxy (congrArg Prod.fst heq).symm
  change (1 - α) * (X.card : ℝ) * Y.card ≤ ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)
  rw [← Nat.cast_sum, ← rows]
  linarith only [full, missing]

end Lift

end CommonRegularity

end WholeModule8


/- Source module: ReducedMulticoloring.lean -/
section WholeModule9
/-!
The reduced graph retains every sufficiently dense color on each jointly
regular pair. Keeping all such colors is necessary for the later exclusivity
argument. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace ReducedMulticoloring

variable {V I : Type*} [DecidableEq V]

def graph (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) : SimpleGraph I where
  Adj u v := u ≠ v ∧ (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
    d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, fun j => (h.2.1 j).symm, ?_⟩
    simpa only [SimpleGraph.edgeDensity_comm] using h.2.2⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

noncomputable instance graphDecidable
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) :
    DecidableRel (graph c parts η d k).Adj := Classical.decRel _

theorem graph_adj (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3) (u v : I) :
    (graph c parts η d k).Adj u v ↔ u ≠ v ∧
      (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
      d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := Iff.rfl

theorem edge_of_good_pair
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (hd : d ≤ 1 / 3)
    {u v : I} (hne : u ≠ v)
    (hregular : ∀ j, (c j).IsUniform η (parts u) (parts v))
    (hdense : ∃ j, (1 / 3 : ℚ) ≤ (c j).edgeDensity (parts u) (parts v)) :
    ∃ j, (graph c parts η d j).Adj u v := by
  obtain ⟨j,hj⟩ := hdense
  refine ⟨j,hne,hregular,hd.trans ?_⟩
  have hj' : ((1 / 3 : ℚ) : ℝ) ≤
      ((c j).edgeDensity (parts u) (parts v) : ℝ) := by exact_mod_cast hj
  norm_num at hj'
  exact hj'

theorem missing_degree_sum_eq [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph I) [∀ k, DecidableRel (c k).Adj] :
    (univ.filter (fun e : I × I => e.1 ≠ e.2 ∧ ∀ k, ¬ (c k).Adj e.1 e.2)).card =
      ∑ u : I, (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

theorem missing_sum_le_bad [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (parts : I → Finset V) (η d : ℝ) (hd : d ≤ 1 / 3)
    (bad : Finset (I × I))
    (hgood : ∀ u v, u ≠ v → (u,v) ∉ bad →
      (∀ j, (c j).IsUniform η (parts u) (parts v)) ∧
      ∃ j, (1 / 3 : ℚ) ≤ (c j).edgeDensity (parts u) (parts v)) :
    (∑ u : I, (univ.filter (fun v => u ≠ v ∧
      ∀ k, ¬ (graph c parts η d k).Adj u v)).card) ≤ bad.card := by
  classical
  rw [← missing_degree_sum_eq]
  apply card_le_card
  intro e he
  obtain ⟨_,hne,hno⟩ := mem_filter.mp he
  by_contra hbad
  obtain ⟨hr,hdense⟩ := hgood e.1 e.2 hne hbad
  obtain ⟨k,hk⟩ := edge_of_good_pair c parts η d hd hne hr hdense
  exact hno k hk

/-- All missing reduced pairs belong to the one exceptional set supplied by
simultaneous regularity. This is a count of ordered pairs. -/
theorem missing_pairs_le
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    {A : Finset V} (P : Finpartition A) (η d : ℝ) (hd : d ≤ 1 / 3)
    (bad : Finset (Finset V × Finset V))
    (hgood : ∀ x ∈ P.parts.offDiag, x ∉ bad →
      (∀ j, (c j).IsUniform η x.1 x.2) ∧
      ∃ j, (1 / 3 : ℚ) ≤ (c j).edgeDensity x.1 x.2) :
    let R := graph c (fun U : P.parts => (U : Finset V)) η d
    (univ.filter (fun e : P.parts × P.parts =>
      e.1 ≠ e.2 ∧ ∀ k, ¬ (R k).Adj e.1 e.2)).card ≤ bad.card := by
  classical
  dsimp only
  apply card_le_card_of_injOn (fun e => ((e.1 : Finset V), (e.2 : Finset V)))
  · intro e he
    obtain ⟨_,hne,hno⟩ := mem_filter.mp he
    by_contra hb
    have hp : ((e.1 : Finset V), (e.2 : Finset V)) ∈ P.parts.offDiag :=
      mem_offDiag.mpr ⟨e.1.property,e.2.property,
        fun h => hne (Subtype.ext h)⟩
    obtain ⟨hr,hdense⟩ := hgood _ hp hb
    obtain ⟨k,hk⟩ := edge_of_good_pair c (fun U : P.parts => (U : Finset V))
      η d hd hne hr hdense
    exact hno k hk
  · intro e _ f _ hef
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hef))
      (Subtype.ext (congrArg Prod.snd hef))

theorem jointly_regular_missing_sum
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    {A : Finset V} (P : Finpartition A) (ε d : ℝ) (hd : d ≤ 1 / 3)
    (h₀ : P.IsUniform (c 0) ε) (h₁ : P.IsUniform (c 1) ε) :
    let R := graph c (fun U : P.parts => (U : Finset V)) (2 * ε) d
    ((∑ U : P.parts,
      (univ.filter (fun W => U ≠ W ∧ ∀ k, ¬ (R k).Adj U W)).card : ℕ) : ℝ) ≤
      (P.parts.offDiag.card : ℝ) * (2 * ε) := by
  classical
  dsimp only
  obtain ⟨bad,_,hbad,hgood⟩ := CommonRegularity.joint_pairs c hc P h₀ h₁
  have hcount := missing_pairs_le c P (2 * ε) d hd bad hgood
  dsimp only at hcount
  rw [missing_degree_sum_eq] at hcount
  exact (Nat.cast_le.mpr hcount).trans hbad

/-- If no other color occurs on a jointly regular reduced pair, the host
pair has density at least 1−2d in the remaining color. -/
theorem exclusive_density
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (k : Fin 3)
    {u v : I} (hne : u ≠ v) (hu : (parts u).Nonempty) (hv : (parts v).Nonempty)
    (hdis : Disjoint (parts u) (parts v))
    (hregular : ∀ j, (c j).IsUniform η (parts u) (parts v))
    (hother : ∀ j, j ≠ k → ¬ (graph c parts η d j).Adj u v) :
    1 - 2 * d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := by
  have hsmall (j : Fin 3) (hj : j ≠ k) :
      ((c j).edgeDensity (parts u) (parts v) : ℝ) < d := by
    by_contra! h
    exact hother j hj ⟨hne,hregular,h⟩
  have hsum : ((c 0).edgeDensity (parts u) (parts v) : ℝ) +
      (c 1).edgeDensity (parts u) (parts v) +
      (c 2).edgeDensity (parts u) (parts v) = 1 := by
    exact_mod_cast CommonRegularity.density_sum c hc hu hv hdis
  fin_cases k
  · change 1 - 2 * d ≤ ((c 0).edgeDensity (parts u) (parts v) : ℝ)
    have h₁ := hsmall 1 (by decide)
    have h₂ := hsmall 2 (by decide)
    linarith
  · change 1 - 2 * d ≤ ((c 1).edgeDensity (parts u) (parts v) : ℝ)
    have h₀ := hsmall 0 (by decide)
    have h₂ := hsmall 2 (by decide)
    linarith
  · change 1 - 2 * d ≤ ((c 2).edgeDensity (parts u) (parts v) : ℝ)
    have h₀ := hsmall 0 (by decide)
    have h₁ := hsmall 1 (by decide)
    linarith

end ReducedMulticoloring

end WholeModule9


/- Source module: FourBlockExtremalGeometry.lean -/
section WholeModule10
/-! Canonical block and colour orders for the two four-core regimes.
Credit: @fqlx. -/

open SimpleGraph Finset
open scoped BigOperators

namespace MatchingStability

theorem four_blocks_disjoint {V : Type*} [DecidableEq V]
    (A B C D : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hCD : Disjoint C D) :
    ∀ i j : Fin 4, i ≠ j → Disjoint (![A,B,C,D] i) (![A,B,C,D] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

namespace QuantitativeFourBlockCore

variable {V : Type*} [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m h : ℕ}

def ec1Blocks (p : QuantitativeFourBlockCore c m h) : Fin 4 → Finset V :=
  ![p.X,p.Z,p.Y,p.W]

def ec3Blocks (p : QuantitativeFourBlockCore c m h) : Fin 4 → Finset V :=
  ![p.W,p.X,p.Y,p.Z]

def ec3Colors (p : QuantitativeFourBlockCore c m h) : Equiv.Perm (Fin 3) :=
  ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)).trans p.colors

theorem ec1Blocks_disjoint (p : QuantitativeFourBlockCore c m h) :
    ∀ i j, i ≠ j → Disjoint (p.ec1Blocks i) (p.ec1Blocks j) := by
  exact four_blocks_disjoint p.X p.Z p.Y p.W
    (p.disjointSides.mono subset_union_left subset_union_left) p.disjointXY
    (p.disjointSides.mono subset_union_left subset_union_right)
    (p.disjointSides.mono subset_union_right subset_union_left).symm p.disjointZW
    (p.disjointSides.mono subset_union_right subset_union_right)

theorem ec3Blocks_disjoint (p : QuantitativeFourBlockCore c m h) :
    ∀ i j, i ≠ j → Disjoint (p.ec3Blocks i) (p.ec3Blocks j) := by
  exact four_blocks_disjoint p.W p.X p.Y p.Z
    (p.disjointSides.mono subset_union_left subset_union_right).symm
    (p.disjointSides.mono subset_union_right subset_union_right).symm p.disjointZW.symm
    p.disjointXY (p.disjointSides.mono subset_union_left subset_union_left)
    (p.disjointSides.mono subset_union_right subset_union_left)

theorem ec1Blocks_good (p : QuantitativeFourBlockCore c m h)
    (k : Fin 3) (S T : Finset (Fin 4)) (hJ : (k,S,T) ∈ EC1Joins) :
    ExclusiveBetween c (p.colors k) (S.biUnion p.ec1Blocks) (T.biUnion p.ec1Blocks) := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hJ
  rcases hJ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [ec1Blocks] using p.redXZ
  · simpa [ec1Blocks] using p.redYW
  · simpa [ec1Blocks] using p.blueXW
  · simpa [ec1Blocks] using p.blueYZ.symm
  · simpa [ec1Blocks] using p.greenXY
  · simpa [ec1Blocks] using p.greenZW

theorem ec3Blocks_good (p : QuantitativeFourBlockCore c m h)
    (k : Fin 3) (S T : Finset (Fin 4)) (hJ : (k,S,T) ∈ EC1Joins) :
    ExclusiveBetween c (p.ec3Colors k) (S.biUnion p.ec3Blocks) (T.biUnion p.ec3Blocks) := by
  simp only [EC1Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hJ
  rcases hJ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.blueXW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.blueYZ
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.greenZW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.greenXY
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.redYW.symm
  · simpa [ec3Blocks,ec3Colors,Equiv.swap_apply_def] using p.redXZ

theorem ec1Blocks_outside_card [Fintype V] (p : QuantitativeFourBlockCore c m h)
    (hV : Fintype.card V = 4 * m) (hm : 4 * h ≤ m) :
    (FinitePartitionExtension.outside p.ec1Blocks).card = 16 * h := by
  rw [FinitePartitionExtension.outside_card _ p.ec1Blocks_disjoint,hV]
  rw [Fin.sum_univ_four]
  change 4 * m - (p.X.card + p.Z.card + p.Y.card + p.W.card) = 16 * h
  have hXY := p.cardXY
  have hZW := p.cardZW
  omega

theorem ec3Blocks_outside_card [Fintype V] (p : QuantitativeFourBlockCore c m h)
    (hV : Fintype.card V = 4 * m) (hm : 4 * h ≤ m) :
    (FinitePartitionExtension.outside p.ec3Blocks).card = 16 * h := by
  rw [FinitePartitionExtension.outside_card _ p.ec3Blocks_disjoint,hV]
  rw [Fin.sum_univ_four]
  change 4 * m - (p.W.card + p.X.card + p.Y.card + p.Z.card) = 16 * h
  have hXY := p.cardXY
  have hZW := p.cardZW
  omega

end QuantitativeFourBlockCore


end MatchingStability

end WholeModule10


/- Source module: FiniteRegimeArithmetic.lean -/
section WholeModule11
/-! Explicit quantitative margins for the three extremal regimes.
Credit: @fqlx. -/

namespace MatchingStability

structure RegimeParameters (m h : ℕ) (α μ δ : ℝ) : Prop where
  positiveH : 1 ≤ h
  largeM : 1000 * h ≤ m
  alpha_pos : 0 < α
  alpha_small : α ≤ 1 / 100
  mu_pos : 0 < μ
  mu_small : μ ≤ α / 1000
  delta_pos : 0 < δ
  hAlpha : (h : ℝ) ≤ α * m / 100000
  hMu : (h : ℝ) ≤ μ * m / 10000
  hDelta : (h : ℝ) ≤ δ * μ ^ 2 * m / 100000

namespace RegimeParameters

variable {m h : ℕ} {α μ δ : ℝ}

theorem m_pos (p : RegimeParameters m h α μ δ) : 0 < m := by
  have := p.positiveH
  have := p.largeM
  omega

theorem mu_le_half (p : RegimeParameters m h α μ δ) : μ ≤ 1 / 2 := by
  have := p.mu_small
  have := p.alpha_small
  linarith

theorem tau_gap (p : RegimeParameters m h α μ δ) :
    10 * μ * m ≤ α / 100 * m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.mu_small hm
  nlinarith

theorem cast_lower (p : RegimeParameters m h α μ δ) (x : ℕ)
    (hx : m - 9 * h + 1 ≤ x) :
    (m : ℝ) - 9 * h + 1 ≤ x := by
  have hm := p.largeM
  have hn : m + 1 ≤ x + 9 * h := by omega
  have hr : (m : ℝ) + 1 ≤ (x : ℝ) + 9 * h := by exact_mod_cast hn
  linarith

theorem cast_upper (p : RegimeParameters m h α μ δ) (x : ℕ)
    (hx : x ≤ m + h - 1) :
    (x : ℝ) ≤ m + h - 1 := by
  have hm := p.m_pos
  have hn : x + 1 ≤ m + h := by omega
  have hr : (x : ℝ) + 1 ≤ (m : ℝ) + h := by exact_mod_cast hn
  linarith

theorem balanced_lower_of_near_m (p : RegimeParameters m h α μ δ) (x : ℝ)
    (hx : (m : ℝ) - 9 * h ≤ x) :
    (1 - α) * m ≤ x ∧ (m : ℝ) / 2 ≤ x := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hαm := mul_nonneg p.alpha_pos.le hm
  have hαupper := mul_le_mul_of_nonneg_right p.alpha_small hm
  have hh := p.hAlpha
  constructor <;> nlinarith

theorem ec1_budget (p : RegimeParameters m h α μ δ) :
    128 * (h : ℝ) * m ≤ α * ((m : ℝ) / 2) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.hAlpha hm
  have hn := mul_nonneg p.alpha_pos.le (sq_nonneg (m : ℝ))
  nlinarith

theorem ec2_budget (p : RegimeParameters m h α μ δ) (e : ℝ)
    (he : e ≤ α / 100 * m + 80 * h) :
    8 * e * m ≤ α * ((m : ℝ) / 2) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.hAlpha hm
  have he' := mul_le_mul_of_nonneg_right he hm
  have hn := mul_nonneg p.alpha_pos.le (sq_nonneg (m : ℝ))
  nlinarith

theorem ec3_budget (p : RegimeParameters m h α μ δ) :
    128 * (h : ℝ) * m ≤ δ * (μ * m) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right p.hDelta hm
  have hn := mul_nonneg p.delta_pos.le (sq_nonneg (μ * (m : ℝ)))
  nlinarith

theorem strong_ec3_numeric (p : RegimeParameters m h α μ δ)
    (a b c d : ℝ)
    (had : a + d = 2 * m + 8 * h)
    (hbl : (m : ℝ) - 9 * h + 1 ≤ b) (hcl : (m : ℝ) - 9 * h + 1 ≤ c)
    (hbu : b ≤ m + h - 1) (hcu : c ≤ m + h - 1)
    (hdl : α / 100 * m ≤ d) (hdu : d ≤ (1 - α / 100) * m) :
    (1 - 7 / 10 * μ) * m ≤ min a (min b c) ∧
      2 * μ * m ≤ d ∧ max b (max c d) + 2 * μ * m ≤ a ∧
      a + d ≤ (1 + 1 / 5 * μ) * (2 * m) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hμm := mul_nonneg p.mu_pos.le hm
  have hαm := mul_nonneg p.alpha_pos.le hm
  have hgap := p.tau_gap
  have hsmall := p.hMu
  have hA : (1 - 7 / 10 * μ) * m ≤ a := by nlinarith
  have hB : (1 - 7 / 10 * μ) * m ≤ b := by nlinarith
  have hC : (1 - 7 / 10 * μ) * m ≤ c := by nlinarith
  have hb : b ≤ a - 2 * μ * m := by nlinarith
  have hc : c ≤ a - 2 * μ * m := by nlinarith
  have hd : d ≤ a - 2 * μ * m := by nlinarith
  refine ⟨le_min hA (le_min hB hC),?_,?_,?_⟩
  · nlinarith
  · have hmax := max_le hb (max_le hc hd)
    linarith
  · nlinarith

end RegimeParameters


end MatchingStability

end WholeModule11


/- Source module: EssentialVertex.lean -/
section WholeModule12
/-!
Finite matching prerequisites for the connected-matching stability argument.

The essential-vertex argument uses the existing proved Tutte theorem.  It is
independent of all Erdős problem declarations and uses no additional axioms.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem perfect_matching_of_complete_unmatched_join
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching)
    (U W : Set V) (hd : Disjoint U W)
    (hcover : U ∪ W = M.vertsᶜ) (hcard : U.ncard = W.ncard)
    (hjoin : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w) :
    ∃ P : G.Subgraph, P.IsPerfectMatching := by
  classical
  let f : U ≃ W := Fintype.equivOfCardEq (by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hcard)
  obtain ⟨N, hNv, hN⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (G := G) hd f (fun u => hjoin u u.property (f u) (f u).property)
  refine ⟨M ⊔ N, hM.sup hN ?_, ?_⟩
  · rw [hM.support_eq_verts, hN.support_eq_verts, hNv, hcover]
    exact disjoint_compl_right
  · rw [Subgraph.isSpanning_iff, Subgraph.verts_sup, hNv, hcover]
    exact M.verts.union_compl_self

theorem matching_restriction_of_perfect_matching
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (M : H.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.vertsᶜ.ncard ≤ (Set.range f)ᶜ.ncard := by
  classical
  let N : G.Subgraph := {
    verts := {v | ∃ w, M.Adj (f v) (f w)}
    Adj := fun v w => M.Adj (f v) (f w)
    adj_sub := fun h => f.map_adj_iff.mp (M.adj_sub h)
    edge_vert := fun {v w} h => ⟨w, h⟩
    symm.symm := fun _ _ h => h.symm }
  have hN : N.IsMatching := by
    rintro v ⟨w, hvw⟩
    refine ⟨w, hvw, ?_⟩
    intro z hvz
    exact f.injective (hM.1.eq_of_adj_left hvz hvw)
  choose mate hmate using (Subgraph.isPerfectMatching_iff.mp hM)
  let outside : ↥(N.vertsᶜ) → ↥((Set.range f)ᶜ) := fun v =>
    ⟨mate (f v), by
      rintro ⟨w, hw⟩
      apply v.property
      exact ⟨w, hw ▸ (hmate (f v)).1⟩⟩
  have hinj : Function.Injective outside := by
    intro v w hvw
    apply Subtype.ext
    apply f.injective
    have hm : mate (f v) = mate (f w) := congrArg Subtype.val hvw
    exact hM.1.eq_of_adj_right ((hmate (f v)).1)
      (hm.symm ▸ (hmate (f w)).1)
  refine ⟨N, hN, ?_⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective outside hinj

theorem tutte_violator_congr_outside
    {V : Type*} [Fintype V] {G H : SimpleGraph V} (S : Set V)
    (h : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y ↔ H.Adj x y) :
    G.IsTutteViolator S ↔ H.IsTutteViolator S := by
  have heq : ((⊤ : G.Subgraph).deleteVerts S).coe =
      ((⊤ : H.Subgraph).deleteVerts S).coe := by
    ext x y
    change ((⊤ : G.Subgraph).deleteVerts S).Adj x.val y.val ↔
      ((⊤ : H.Subgraph).deleteVerts S).Adj x.val y.val
    constructor
    · intro hxy
      exact Subgraph.deleteVerts_adj.mpr ⟨by trivial,x.property.2,by trivial,y.property.2,
        (h x x.property.2 y y.property.2).mp (Subgraph.deleteVerts_adj.mp hxy).2.2.2.2⟩
    · intro hxy
      exact Subgraph.deleteVerts_adj.mpr ⟨by trivial,x.property.2,by trivial,y.property.2,
        (h x x.property.2 y y.property.2).mpr (Subgraph.deleteVerts_adj.mp hxy).2.2.2.2⟩
  have hc := congrArg (fun K : SimpleGraph ((⊤ : G.Subgraph).deleteVerts S).verts =>
    K.oddComponents.ncard) heq
  unfold SimpleGraph.IsTutteViolator
  exact ⟨fun hs => hs.trans_eq hc,fun hs => hs.trans_eq hc.symm⟩

theorem odd_components_le_one_of_preconnected
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Preconnected) :
    G.oddComponents.ncard ≤ 1 := by
  letI := hG.subsingleton_connectedComponent
  exact Set.ncard_le_one_of_subsingleton _

theorem universal_extension_matching_free
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m q : ℕ)
    (hcard : Fintype.card V = 2 * m + q + 2)
    (hno : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * m) :
    ((Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ).IsMatchingFree := by
  classical
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  let f : G ↪g H := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := by
      intro x y
      by_cases hxy : G.Adj x y
      · simp [H, hxy, hxy.ne]
      · simp [H, hxy] }
  intro P hP
  obtain ⟨M, hM, hcompl⟩ := matching_restriction_of_perfect_matching f P hP
  have hc : M.vertsᶜ.ncard ≤ q := by
    change M.vertsᶜ.ncard ≤ (Set.range (Sum.inl : V → V ⊕ Fin q))ᶜ.ncard at hcompl
    simpa only [Set.compl_range_inl,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] using hcompl
  have hm := hno M hM
  have hsum := Set.ncard_add_ncard_compl M.verts
  simp only [Nat.card_eq_fintype_card] at hsum
  omega

theorem universal_extension_barrier_meets_original
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (hG : G.Connected) (heven : Even (Fintype.card V + Fintype.card W))
    (S : Set (V ⊕ W))
    (hS : ((Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ).IsTutteViolator S) :
    ∃ v : V, Sum.inl v ∈ S := by
  classical
  by_contra! hnot
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ
  let K := ((⊤ : H.Subgraph).deleteVerts S).coe
  let old : G →g K := {
    toFun := fun v => ⟨Sum.inl v, by exact ⟨by trivial, hnot v⟩⟩
    map_rel' := by
      intro v w hvw
      exact Subgraph.deleteVerts_adj.mpr
        ⟨by trivial, hnot v, by trivial, hnot w, by simpa [H, hvw.ne] using hvw⟩ }
  obtain ⟨v₀⟩ := hG.nonempty
  have hreach : ∀ x, K.Reachable (old v₀) x := by
    rintro ⟨x, hx⟩
    cases x with
    | inl v =>
      have he : (⟨Sum.inl v,hx⟩ : ((⊤ : H.Subgraph).deleteVerts S).verts) = old v := by
        apply Subtype.ext
        rfl
      rw [he]
      exact (hG v₀ v).map old
    | inr w =>
      apply SimpleGraph.Adj.reachable
      exact Subgraph.deleteVerts_adj.mpr
        ⟨by trivial, hnot v₀, by trivial, hx.2, by simp [H]⟩
  have hK : K.Preconnected := fun x y => (hreach x).symm.trans (hreach y)
  have hle := odd_components_le_one_of_preconnected K hK
  have hlt : S.ncard < K.oddComponents.ncard := hS
  have hs0 : S.ncard = 0 := by omega
  have hsEmpty : S = ∅ := (Set.ncard_eq_zero (s := S) (Set.toFinite S)).mp hs0
  have hcardK : Nat.card ((⊤ : H.Subgraph).deleteVerts S).verts =
      Fintype.card V + Fintype.card W := by
    rw [hsEmpty, Subgraph.deleteVerts_empty]
    simp [Nat.card_eq_fintype_card]
  have hodd : Odd K.oddComponents.ncard := by
    have hc : K.oddComponents.ncard = 1 := by omega
    simp [hc]
  have := (odd_ncard_oddComponents K).mp hodd
  exact (Nat.not_odd_iff_even.mpr heven) (hcardK ▸ this)

theorem exists_essential_vertex
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (hsize : 2 * m + 2 ≤ Fintype.card V)
    (hno : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * m) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  classical
  let q := Fintype.card V - (2 * m + 2)
  have hcard : Fintype.card V = 2 * m + q + 2 := by omega
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  have hfree : H.IsMatchingFree := universal_extension_matching_free G m q hcard hno
  obtain ⟨S, hS⟩ : ∃ S, H.IsTutteViolator S := by
    by_contra! hn
    obtain ⟨P, hP⟩ := (SimpleGraph.tutte (G := H)).mpr hn
    exact hfree P hP
  have heven : Even (Fintype.card V + Fintype.card (Fin q)) := by
    simp only [Fintype.card_fin]
    exact ⟨m + q + 1, by omega⟩
  obtain ⟨v, hvS⟩ := universal_extension_barrier_meets_original G hG heven S hS
  refine ⟨v, ?_⟩
  intro M hM hlarge
  by_contra hv
  have hMcard : M.verts.ncard = 2 * m := le_antisymm (hno M hM) hlarge
  let J := H ⊔ SimpleGraph.fromRel (fun x _ : V ⊕ Fin q => x = Sum.inl v)
  let f : G →g J := {
    toFun := Sum.inl
    map_rel' := by
      intro x y hxy
      exact Or.inl (by simpa [H, hxy.ne] using hxy) }
  let N := M.map f
  have hN : N.IsMatching := hM.map f Sum.inl_injective
  have hNv : N.verts = Sum.inl '' M.verts := rfl
  let U : Set (V ⊕ Fin q) := Sum.inl '' (M.vertsᶜ \ {v})
  let W : Set (V ⊕ Fin q) := insert (Sum.inl v) (Set.range Sum.inr)
  have hd : Disjoint U W := by
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, rfl⟩ hw
    rcases hw with h | ⟨w, hw⟩
    · exact hu.2 (Sum.inl_injective h)
    · cases hw
  have hcover : U ∪ W = N.vertsᶜ := by
    rw [hNv]
    ext x
    cases x with
    | inl u =>
      by_cases huv : u = v
      · simp [U, W, huv, hv]
      · simp [U, W, huv]
    | inr w => simp [U, W]
  have hcomplcard : M.vertsᶜ.ncard = q + 2 := by
    have hh := Set.ncard_add_ncard_compl M.verts
    simp only [Nat.card_eq_fintype_card] at hh
    omega
  have hUcard : U.ncard = q + 1 := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    rw [Set.ncard_sdiff_singleton_of_mem hv, hcomplcard]
    omega
  have hWcard : W.ncard = q + 1 := by
    rw [Set.ncard_insert_of_notMem (by simp : Sum.inl v ∉ Set.range
      (Sum.inr : Fin q → V ⊕ Fin q))]
    rw [Set.ncard_range_of_injective Sum.inr_injective]
    simp
  have hjoin : ∀ x ∈ U, ∀ y ∈ W, J.Adj x y := by
    rintro x ⟨u, hu, rfl⟩ y hy
    rcases hy with rfl | ⟨w, rfl⟩
    · right
      exact ⟨by simpa using hu.2, Or.inr rfl⟩
    · left
      simp [H]
  obtain ⟨P, hP⟩ := perfect_matching_of_complete_unmatched_join J N hN U W hd
    hcover (hUcard.trans hWcard.symm) hjoin
  have hJS : J.IsTutteViolator S :=
    (tutte_violator_congr_outside S (G := H) (H := J) (by
      intro x hx y hy
      change H.Adj x y ↔ H.Adj x y ∨ (x ≠ y ∧ (x = Sum.inl v ∨ y = Sum.inl v))
      have hnx : x ≠ Sum.inl v := fun h => hx (h.symm ▸ hvS)
      have hny : y ≠ Sum.inl v := fun h => hy (h.symm ▸ hvS)
      simp [hnx, hny])).mp hS
  exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hP S hJS


end MatchingStability

end WholeModule12


/- Source module: MatchingTrimming.lean -/
section WholeModule13
/-!
Choosing an exact number of edges from a finite matching.
The erase-two-endpoints induction follows the matching-pair extraction method
in the accepted luczak_asymptotic_even.R1.H2 proof, with an arbitrary vertex
type and a closed vertex-set conclusion instead of an ordered list of edges.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem matching_closed_subset_card
    {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (k : ℕ) (S : Finset V)
    (hSverts : ∀ x ∈ S, x ∈ M.verts)
    (hSclosed : ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S)
    (hScard : 2 * k ≤ S.card) :
    ∃ T : Finset V, T ⊆ S ∧ T.card = 2 * k ∧
      ∀ x ∈ T, ∀ y, M.Adj x y → y ∈ T := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, huvAdj, _⟩ := hM (hSverts u huS)
    have hvS : v ∈ S := hSclosed u huS v huvAdj
    have huv : u ≠ v := huvAdj.ne
    let S' := (S.erase u).erase v
    have hS'sub : S' ⊆ S := by
      intro x hx
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hS'closed : ∀ x ∈ S', ∀ y, M.Adj x y → y ∈ S' := by
      intro x hx y hxy
      have hxv : x ≠ v := Finset.ne_of_mem_erase hx
      have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        hSclosed x (hS'sub hx) y hxy⟩⟩
      · rintro rfl
        exact hxu (hM.eq_of_adj_right hxy huvAdj)
      · rintro rfl
        exact hxv (hM.eq_of_adj_right hxy huvAdj.symm)
    have hS'card : 2 * k ≤ S'.card := by
      have hc1 := Finset.card_erase_of_mem huS
      have hc2 := Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩ : v ∈ S.erase u)
      change 2 * k ≤ ((S.erase u).erase v).card
      omega
    obtain ⟨T, hTsub, hTcard, hTclosed⟩ := ih S'
      (fun x hx => hSverts x (hS'sub hx)) hS'closed hS'card
    have huT : u ∉ T := by
      intro h
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hTsub h)) rfl
    have hvT : v ∉ T := by
      intro h
      exact Finset.ne_of_mem_erase (hTsub h) rfl
    refine ⟨insert u (insert v T), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact huS
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hvS
      · exact hS'sub (hTsub hx)
    · simp [Finset.card_insert_of_notMem, huT, hvT, huv, hTcard]
      omega
    · intro x hx y hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hy : y = v := hM.eq_of_adj_left hxy huvAdj
        simp [hy]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hy : y = u := hM.eq_of_adj_left hxy huvAdj.symm
        simp [hy]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hTclosed x hx y hxy))

theorem exists_submatching_card
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) (k : ℕ) (hk : 2 * k ≤ M.verts.ncard) :
    ∃ N : G.Subgraph, N ≤ M ∧ N.IsMatching ∧ N.verts.ncard = 2 * k := by
  classical
  obtain ⟨T, hTsub, hTcard, hTclosed⟩ := matching_closed_subset_card M hM k
    M.verts.toFinset (by simp) (by
      intro x hx y hxy
      simpa using hxy.snd_mem)
    (by simpa only [Set.ncard_eq_toFinset_card'] using hk)
  let N := M.induce (T : Set V)
  have hsub : N ≤ M := by
    constructor
    · intro x hx
      exact Set.mem_toFinset.mp (hTsub hx)
    · intro x y h
      exact h.2.2
  have hN : N.IsMatching := by
    intro x hx
    obtain ⟨y, hxy, huniq⟩ := hM (hsub.1 hx)
    refine ⟨y, ⟨hx, hTclosed x hx y hxy, hxy⟩, ?_⟩
    intro z hz
    exact huniq z hz.2.2
  refine ⟨N, hsub, hN, ?_⟩
  simpa [N] using hTcard


end MatchingStability

end WholeModule13


/- Source module: FiniteMatchingCover.lean -/
section WholeModule14
/-!
Finite bipartite vertex covers and conversion between edge families and
SimpleGraph matchings. The theorem `finite_konig_cover` is copied verbatim
apart from its name from the accepted proof
`proofs/Erdos1088.erdos_1088.lean`, theorem `E1088.konig_cover`.
The matching adapters are new. Credit for the new adapters: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem finite_konig_cover {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α)
    (N : α → Finset β) (m : ℕ)
    (hno : ∀ M : Finset (α × β), (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1) →
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q) → M.card < m) :
    ∃ A ⊆ L, ∃ B : Finset β, (∀ a ∈ L, a ∉ A → N a ⊆ B) ∧ A.card + B.card < m := by
  classical
  have hm : 0 < m := hno ∅ (by simp) (by simp)
  by_cases hβ : Nonempty β
  swap
  · exact ⟨∅, empty_subset _, ∅, fun a _ _ b _ => (hβ ⟨b⟩).elim, by simpa using hm⟩
  obtain ⟨b0⟩ := hβ
  obtain ⟨S, hS, hmax⟩ := exists_max_image L.powerset
    (fun S => (S.card : ℤ) - (S.biUnion N).card) ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at hS
  set d : ℤ := (S.card : ℤ) - (S.biUnion N).card with hd
  have hd0 : 0 ≤ d := by
    have := hmax ∅ (empty_mem_powerset _); simpa using this
  set d' := d.toNat with hd'
  have hdd : (d' : ℤ) = d := Int.toNat_of_nonneg hd0
  let t : {a // a ∈ L} → Finset (β ⊕ Fin d') := fun a => (N a.1).disjSum Finset.univ
  have hHall : ∀ s : Finset {a // a ∈ L}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · simp
    set s' := s.map (Function.Embedding.subtype _) with hs'
    have hs'L : s' ⊆ L := by
      intro a ha; obtain ⟨x, -, rfl⟩ := mem_map.1 ha; exact x.2
    have hsub : (s'.biUnion N).disjSum (Finset.univ : Finset (Fin d')) ⊆ s.biUnion t := by
      intro z hz
      rcases z with b | i
      · rw [inl_mem_disjSum, mem_biUnion] at hz
        obtain ⟨a, ha, hb⟩ := hz
        obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
        exact mem_biUnion.2 ⟨x, hx, inl_mem_disjSum.2 hb⟩
      · exact mem_biUnion.2 ⟨a0, ha0, inr_mem_disjSum.2 (mem_univ _)⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 := hmax s' (mem_powerset.2 hs'L)
    have h3 : s'.card = s.card := card_map _
    have : (s.card : ℤ) ≤ (s'.biUnion N).card + d' := by rw [hdd]; omega
    omega
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  set Ll := (Finset.univ : Finset {a // a ∈ L}).filter fun a => (f a).isLeft with hLl
  set Lr := (Finset.univ : Finset {a // a ∈ L}).filter fun a => ¬ (f a).isLeft with hLr
  let g : {a // a ∈ L} → β := fun a => Sum.elim id (fun _ => b0) (f a)
  have hgL : ∀ a ∈ Ll, f a = Sum.inl (g a) := by
    intro a ha
    have := (mem_filter.1 ha).2
    simp only [g]
    rcases h : f a with b | i
    · rfl
    · rw [h] at this; simp at this
  set M := Ll.image fun a => (a.1, g a) with hM
  have hMprop : ∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ N p.1 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    refine ⟨a.2, ?_⟩
    have := hft a
    rw [hgL a ha] at this
    exact inl_mem_disjSum.1 this
  have hMinj : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2 → p = q := by
    intro p hp q hq h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hq
    rcases h with h | h
    · have : a = a' := Subtype.ext h
      rw [this]
    · have : f a = f a' := by rw [hgL a ha, hgL a' ha']; simp only at h; rw [h]
      rw [hfinj this]
  have hMcard : M.card = Ll.card :=
    card_image_of_injective _ (fun a a' h => Subtype.ext (Prod.ext_iff.1 h).1)
  have hLrcard : Lr.card ≤ d' := by
    have hmaps : ∀ a ∈ Lr, f a ∈ (Finset.univ : Finset (Fin d')).map Function.Embedding.inr := by
      intro a ha
      have := (mem_filter.1 ha).2
      rcases h : f a with b | i
      · rw [h] at this; simp at this
      · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
    have := card_le_card_of_injOn f hmaps (fun x _ y _ h => hfinj h)
    simpa using this
  have hsplit : Ll.card + Lr.card = L.card := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  have hMlt := hno M hMprop hMinj
  refine ⟨L \ S, sdiff_subset, S.biUnion N, ?_, ?_⟩
  · intro a ha haA
    have haS : a ∈ S := by
      by_contra h; exact haA (mem_sdiff.2 ⟨ha, h⟩)
    exact subset_biUnion_of_mem N haS
  · rw [card_sdiff_of_subset hS]
    have hSL := card_le_card hS
    have : ((L.card - S.card + (S.biUnion N).card : ℕ) : ℤ) = L.card - d := by
      push_cast [Nat.cast_sub hSL]; rw [hd]; ring
    have h4 : (L.card : ℤ) - d < m := by rw [← hdd]; omega
    omega

theorem matching_of_injective_endpoints
    {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (left right : I → V) (hleft : Function.Injective left) (hright : Function.Injective right)
    (hdisj : ∀ i j, left i ≠ right j) (hedges : ∀ i, G.Adj (left i) (right i)) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts = Set.range left ∪ Set.range right ∧ M.verts.ncard = 2 * Fintype.card I := by
  classical
  let eL := Equiv.ofInjective left hleft
  let eR := Equiv.ofInjective right hright
  let e : Set.range left ≃ Set.range right := eL.symm.trans eR
  have hd : Disjoint (Set.range left) (Set.range right) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, h⟩
    exact hdisj i j h.symm
  have hadj : ∀ x : Set.range left, G.Adj x (e x) := by
    intro x
    have hx : left (eL.symm x) = x := Equiv.apply_ofInjective_symm hleft x
    change G.Adj x (right (eL.symm x))
    rw [← hx]
    exact hedges _
  obtain ⟨M, hMv, hM⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hd e hadj
  refine ⟨M, hM, hMv, ?_⟩
  rw [hMv, Set.ncard_union_eq hd, Set.ncard_range_of_injective hleft,
    Set.ncard_range_of_injective hright, Nat.card_eq_fintype_card]
  omega

theorem bipartite_vertex_cover
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hdisj : Disjoint A B) (s : ℕ)
    (hbound : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * s) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card + Y.card < s ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ X ∨ b ∈ Y := by
  classical
  let neighbors : V → Finset V := fun a => B.filter (G.Adj a)
  have hno : ∀ P : Finset (V × V),
      (∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ neighbors p.1) →
      (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 ∨ p.2 = q.2 → p = q) → P.card < s := by
    intro P hP huniq
    let left : P → V := fun p => p.val.1
    let right : P → V := fun p => p.val.2
    have hleft : Function.Injective left := by
      intro p q h
      exact Subtype.ext (huniq p p.property q q.property (Or.inl h))
    have hright : Function.Injective right := by
      intro p q h
      exact Subtype.ext (huniq p p.property q q.property (Or.inr h))
    have hd : ∀ p q, left p ≠ right q := by
      intro p q h
      have hqB : right q ∈ B := (Finset.mem_filter.mp (hP q q.property).2).1
      have hpB : left p ∈ B := h.symm ▸ hqB
      exact Finset.disjoint_left.mp hdisj (hP p p.property).1
        hpB
    have he : ∀ p, G.Adj (left p) (right p) := fun p =>
      (Finset.mem_filter.mp (hP p p.property).2).2
    obtain ⟨M, hM, _, hc⟩ := matching_of_injective_endpoints G left right hleft hright hd he
    have hlt := hbound M hM
    simp only [Fintype.card_coe] at hc
    omega
  obtain ⟨X, hXA, Y₀, hcover, hcard⟩ := finite_konig_cover A neighbors s hno
  refine ⟨X, hXA, Y₀ ∩ B, Finset.inter_subset_right, ?_, ?_⟩
  · have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := Y₀) (s₂ := B))
    omega
  · intro a ha b hb hab
    by_cases hx : a ∈ X
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_inter.mpr
        ⟨hcover a ha hx (Finset.mem_filter.mpr ⟨hb, hab⟩), hb⟩)


end MatchingStability

end WholeModule14


/- Source module: ConnectedMatchingSupport.lean -/
section WholeModule15
/-!
Common connected-matching interface and finite saturation existence.
Credit: @fqlx. The matching-size convention counts edges: a size-s matching
covers at least 2s vertices in one connected component.
-/

open SimpleGraph Set

namespace MatchingStability

def HasCM {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ 2*s ≤ M.verts.ncard ∧
    ∀ u∈M.verts, ∀ v∈M.verts, G.Reachable u v

theorem HasCM.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {s : ℕ} (h : HasCM G s) (f : G →g H) (hf : Function.Injective f) : HasCM H s := by
  obtain ⟨M,hM,hsize,hcon⟩ := h
  refine ⟨M.map f,hM.map f hf,?_,?_⟩
  · simpa only [Subgraph.map_verts,Set.ncard_image_of_injective M.verts hf] using hsize
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact (hcon u hu v hv).map f

theorem HasCM.mono {V : Type*} {G H : SimpleGraph V} {s : ℕ}
    (h : HasCM G s) (hle : G≤ H) : HasCM H s :=
  h.map (Hom.ofLE hle) Function.injective_id

theorem HasCM.of_preconnected {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hG : G.Preconnected) (M : G.Subgraph) (hM : M.IsMatching)
    (hsize : 2*s≤ M.verts.ncard) : HasCM G s :=
  ⟨M,hM,hsize,fun u _ v _ => hG u v⟩

theorem not_hasCM_iff_of_preconnected {V : Type*} {G : SimpleGraph V} (s : ℕ)
    (hG : G.Preconnected) :
    ¬ HasCM G s ↔ ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2*s := by
  constructor
  · intro h M hM
    by_contra hsize
    exact h (HasCM.of_preconnected hG M hM (by omega))
  · rintro h ⟨M,hM,hsize,_⟩
    exact (Nat.not_lt_of_ge hsize) (h M hM)

theorem component_matching_bound {V : Type*} {G : SimpleGraph V} (s : ℕ)
    (h : ¬ HasCM G s) (C : G.ConnectedComponent)
    (M : C.toSimpleGraph.Subgraph) (hM : M.IsMatching) : M.verts.ncard < 2*s := by
  by_contra hsize
  have hC : HasCM C.toSimpleGraph s :=
    HasCM.of_preconnected C.connected_toSimpleGraph.preconnected M hM (by omega)
  exact h (hC.map C.toSimpleGraph_hom Subtype.val_injective)

/-- Every finite multicolouring with no connected s-matching extends to one
maximal with that property. Edges may carry more than one colour. -/
theorem exists_maximal_multicolouring {V : Type*} [Finite V]
    (c : Fin 3 → SimpleGraph V) (s : ℕ) (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∀ D : Fin 3 → SimpleGraph V, C≤ D → (∀ k, ¬ HasCM (D k) s) → D=C := by
  obtain ⟨C,hcC,hC⟩ := Finite.exists_le_maximal
    (p:=fun C : Fin 3 → SimpleGraph V => ∀ k, ¬ HasCM (C k) s) hno
  exact ⟨C,hcC,hC.1,fun D hCD hD => le_antisymm (hC.2 hD hCD) hCD⟩

end MatchingStability

end WholeModule15


/- Source module: BipartiteConnectedMatching.lean -/
section WholeModule16
/-!
Connected matching constructions used in the exact two-color bipartite
classification. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

theorem HasCM.of_complete_join
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (hd : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : HasCM G s := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ V, Set.range f ⊆ A :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hA)
  obtain ⟨g, hg⟩ : ∃ g : Fin s ↪ V, Set.range g ⊆ B :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hB)
  have hfA : ∀ i, f i ∈ A := fun i => hf ⟨i, rfl⟩
  have hgB : ∀ i, g i ∈ B := fun i => hg ⟨i, rfl⟩
  have hdisj : ∀ i j, f i ≠ g j := by
    intro i j h
    exact Finset.disjoint_left.mp hd (hfA i) (h.symm ▸ hgB j)
  obtain ⟨M, hM, hMv, hc⟩ := matching_of_injective_endpoints G f g
    f.injective g.injective hdisj (fun i => hjoin (f i) (hfA i) (g i) (hgB i))
  refine ⟨M, hM, by simpa using hc.ge, ?_⟩
  intro u hu v hv
  rw [hMv] at hu hv
  rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (hjoin (f i) (hfA i) (g i) (hgB i)).reachable.trans
      (hjoin (f j) (hfA j) (g i) (hgB i)).symm.reachable
  · exact (hjoin (f i) (hfA i) (g j) (hgB j)).reachable
  · exact (hjoin (f j) (hfA j) (g i) (hgB i)).symm.reachable
  · exact (hjoin (f i) (hfA i) (g i) (hgB i)).symm.reachable.trans
      (hjoin (f i) (hfA i) (g j) (hgB j)).reachable

theorem matching_bound_of_edges_in_one_component
    {V : Type*} {G : SimpleGraph V} (s : ℕ) (hno : ¬ HasCM G s)
    (C : G.ConnectedComponent) (hC : ∀ u v, G.Adj u v → u ∈ C.supp) :
    ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * s := by
  intro M hM
  by_contra! hbig
  apply hno
  refine ⟨M, hM, hbig, ?_⟩
  intro u hu v hv
  obtain ⟨u', huu', _⟩ := hM hu
  obtain ⟨v', hvv', _⟩ := hM hv
  exact C.reachable_of_mem_supp (hC u u' huu'.adj_sub) (hC v v' hvv'.adj_sub)

theorem HasCM.of_complete_join_and_extra_edge
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (hd : Disjoint A B) (hA : s ≤ A.card) (hB : s + 1 ≤ B.card)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (x y : V) (hxA : x ∉ A) (hxB : x ∉ B) (hyB : y ∈ B)
    (hxy : G.Adj x y) : HasCM G (s + 1) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ V, Set.range f ⊆ A :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hA)
  have hBerase : s ≤ (B.erase y).card := by
    rw [Finset.card_erase_of_mem hyB]
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin s ↪ V, Set.range g ⊆ B.erase y :=
    Function.Embedding.exists_of_card_le_finset (by simpa using hBerase)
  have hfA : ∀ i, f i ∈ A := fun i => hf ⟨i, rfl⟩
  have hgB : ∀ i, g i ∈ B := fun i => Finset.mem_of_mem_erase (hg ⟨i, rfl⟩)
  have hgNe : ∀ i, g i ≠ y := fun i => Finset.ne_of_mem_erase (hg ⟨i, rfl⟩)
  let left : Option (Fin s) → V
    | none => x
    | some i => f i
  let right : Option (Fin s) → V
    | none => y
    | some i => g i
  have hleft : Function.Injective left := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have hh : x = f j := h
        exact (hxA (hh.symm ▸ hfA j)).elim
    | some i =>
      cases j with
      | none =>
        have hh : f i = x := h
        exact (hxA (hh ▸ hfA i)).elim
      | some j => exact congrArg some (f.injective h)
  have hright : Function.Injective right := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hgNe j (show y = g j from h).symm).elim
    | some i =>
      cases j with
      | none => exact (hgNe i h).elim
      | some j => exact congrArg some (g.injective h)
  have hrightB : ∀ i, right i ∈ B := by
    intro i
    cases i with
    | none => exact hyB
    | some i => exact hgB i
  have hdisj : ∀ i j, left i ≠ right j := by
    intro i j h
    have hmem : left i ∈ B := h.symm ▸ hrightB j
    cases i with
    | none => exact hxB hmem
    | some i => exact Finset.disjoint_left.mp hd (hfA i) hmem
  have hedges : ∀ i, G.Adj (left i) (right i) := by
    intro i
    cases i with
    | none => exact hxy
    | some i => exact hjoin (f i) (hfA i) (g i) (hgB i)
  obtain ⟨M, hM, hMv, hc⟩ := matching_of_injective_endpoints G left right
    hleft hright hdisj hedges
  have hleftReach : ∀ i, G.Reachable (left i) y := by
    intro i
    cases i with
    | none => exact hxy.reachable
    | some i => exact (hjoin (f i) (hfA i) y hyB).reachable
  have hrightReach : ∀ i, G.Reachable (right i) y := by
    intro i
    cases i with
    | none => exact SimpleGraph.Reachable.rfl
    | some i =>
      exact (hjoin (f i) (hfA i) (g i) (hgB i)).symm.reachable.trans
        (hjoin (f i) (hfA i) y hyB).reachable
  have hreach : ∀ u ∈ M.verts, G.Reachable u y := by
    intro u hu
    rw [hMv] at hu
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hleftReach i
    · exact hrightReach i
  refine ⟨M, hM, ?_, fun u hu v hv => (hreach u hu).trans (hreach v hv).symm⟩
  simpa using hc.ge


end MatchingStability

end WholeModule16


/- Source module: ConnectedMatchingBridges.lean -/
section WholeModule17
/-!
Joining disjoint matching families through an edge between their connected
regions. Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem HasCM.of_two_matchings
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M N : G.Subgraph) (hM : M.IsMatching) (hN : N.IsMatching)
    (hd : Disjoint M.verts N.verts) (s t : ℕ)
    (hsizeM : 2 * s ≤ M.verts.ncard) (hsizeN : 2 * t ≤ N.verts.ncard)
    (x y : V) (hMr : ∀ u ∈ M.verts, G.Reachable u x)
    (hNr : ∀ v ∈ N.verts, G.Reachable v y) (hxy : G.Reachable x y) :
    HasCM G (s + t) := by
  have hsup : (M ⊔ N).IsMatching := hM.sup hN (by
    simpa only [hM.support_eq_verts, hN.support_eq_verts] using hd)
  have hcard : (M ⊔ N).verts.ncard = M.verts.ncard + N.verts.ncard := by
    rw [Subgraph.verts_sup, Set.ncard_union_eq hd]
  have hr : ∀ u ∈ (M ⊔ N).verts, G.Reachable u x := by
    intro u hu
    rcases hu with hu | hu
    · exact hMr u hu
    · exact (hNr u hu).trans hxy.symm
  exact ⟨M ⊔ N, hsup, by omega, fun u hu v hv => (hr u hu).trans (hr v hv).symm⟩

theorem matching_in_complete_join
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (s : ℕ)
    (hd : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * s ≤ M.verts.ncard ∧
      M.verts ⊆ (A : Set V) ∪ (B : Set V) ∧
      ∀ u ∈ M.verts, ∀ x ∈ (A : Set V) ∪ (B : Set V), G.Reachable u x := by
  classical
  let H := G.between (A : Set V) (B : Set V)
  obtain ⟨M₀, hM₀, hsize, _⟩ := HasCM.of_complete_join H A B s hd hA hB
    (fun a ha b hb => ⟨hjoin a ha b hb, Or.inl ⟨ha, hb⟩⟩)
  let M := M₀.map (Hom.ofLE (G.between_le (s := (A : Set V)) (t := (B : Set V))))
  have hM : M.IsMatching := hM₀.map_ofLE G.between_le
  have hMv : M.verts = M₀.verts := by simp [M, Subgraph.map_verts]
  refine ⟨M, hM, by simpa only [hMv] using hsize, ?_, ?_⟩
  · intro u hu
    rw [hMv] at hu
    obtain ⟨v, huv, _⟩ := hM₀ hu
    rcases huv.adj_sub.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro u hu x hx
    rw [hMv] at hu
    obtain ⟨v, huv, _⟩ := hM₀ hu
    rcases huv.adj_sub.2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩ <;>
      rcases hx with hxA | hxB
    · exact huv.adj_sub.1.reachable.trans (hjoin x hxA v hvB).symm.reachable
    · exact (hjoin u huA x hxB).reachable
    · exact (hjoin x hxA u huB).symm.reachable
    · exact huv.adj_sub.1.reachable.trans (hjoin v hvA x hxB).reachable

theorem HasCM.of_bridged_complete_joins
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B C D : Finset V) (s t : ℕ)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hregions : Disjoint ((A : Set V) ∪ (B : Set V)) ((C : Set V) ∪ (D : Set V)))
    (hA : s ≤ A.card) (hB : s ≤ B.card) (hC : t ≤ C.card) (hD : t ≤ D.card)
    (hjoinAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hjoinCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (hx : x ∈ (A : Set V) ∪ (B : Set V))
    (hy : y ∈ (C : Set V) ∪ (D : Set V)) (hxy : G.Adj x y) :
    HasCM G (s + t) := by
  obtain ⟨M, hM, hsizeM, hsubM, hrM⟩ := matching_in_complete_join G A B s hAB hA hB hjoinAB
  obtain ⟨N, hN, hsizeN, hsubN, hrN⟩ := matching_in_complete_join G C D t hCD hC hD hjoinCD
  exact HasCM.of_two_matchings G M N hM hN (hregions.mono hsubM hsubN) s t
    hsizeM hsizeN x y (fun u hu => hrM u hu x hx) (fun v hv => hrN v hv y hy) hxy.reachable


end MatchingStability

end WholeModule17


/- Source module: StripCliqueCleanup.lean -/
section WholeModule18
/-!
Quantitative cleaning of a red/blue strip into a clique of the third colour.
This is the finite matching argument in Section 4 of
`finite_matching_stability_blueprint.md`, based on Letzter's connected-matching
method. The constants count deleted vertices, not matching edges.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

/-- An internal matching can be extended through a complete join, with every
matching edge in the same connected component. -/
theorem HasCM.of_internal_matching_and_join
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X W : Finset V) (s : ℕ)
    (hdis : Disjoint X W) (hX : X.Nonempty) (hXs : X.card ≤ s)
    (hcapacity : 2 * s ≤ W.card + X.card)
    (hjoin : ∀ x ∈ X, ∀ w ∈ W, G.Adj x w)
    (M : G.Subgraph) (hM : M.IsMatching)
    (hMW : M.verts ⊆ (W : Set V))
    (hsize : 2 * (s - X.card) ≤ M.verts.ncard) :
    HasCM G s := by
  classical
  obtain ⟨N, hNM, hN, hNsize⟩ := exists_submatching_card M hM (s - X.card) hsize
  have hNW : N.verts ⊆ (W : Set V) := hNM.1.trans hMW
  have hNfin : N.verts.toFinset ⊆ W := by
    intro x hx
    exact hNW (Set.mem_toFinset.mp hx)
  have hNcard : N.verts.toFinset.card = 2 * (s - X.card) := by
    simpa only [← Set.ncard_eq_toFinset_card'] using hNsize
  let B := W \ N.verts.toFinset
  have hBcard : X.card ≤ B.card := by
    have hc : B.card = W.card - N.verts.toFinset.card :=
      Finset.card_sdiff_of_subset hNfin
    omega
  have hXB : Disjoint X B := hdis.mono_right Finset.sdiff_subset
  obtain ⟨J, hJ, hJsize, hJsub, hJreach⟩ :=
    matching_in_complete_join G X B X.card hXB le_rfl hBcard
      (fun x hx w hw => hjoin x hx w ((Finset.mem_sdiff.mp hw).1))
  have hNJ : Disjoint N.verts J.verts := by
    rw [Set.disjoint_left]
    intro u huN huJ
    rcases hJsub huJ with huX | huB
    · exact Finset.disjoint_left.mp hdis huX (hNW huN)
    · exact (Finset.mem_sdiff.mp huB).2 (Set.mem_toFinset.mpr huN)
  obtain ⟨x, hx⟩ := hX
  have hCM := HasCM.of_two_matchings G N J hN hJ hNJ (s - X.card) X.card
    (le_of_eq hNsize.symm) hJsize x x
    (fun u hu => (hjoin x hx u (hNW hu)).symm.reachable)
    (fun u hu => hJreach u hu x (Or.inl hx)) SimpleGraph.Reachable.rfl
  simpa only [Nat.sub_add_cancel hXs] using hCM

/-- Endpoints of a maximal matching cover every edge. If no matching has
`ell` edges, this uses at most `2 * (ell - 1)` vertices. -/
theorem exists_small_cover_of_internal_matching_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (W : Finset V) (ell : ℕ) (hell : 1 ≤ ell)
    (hbound : ∀ M : G.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * ell) :
    ∃ D : Finset V, D ⊆ W ∧ D.card ≤ 2 * (ell - 1) ∧
      ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → u ∈ D ∨ v ∈ D := by
  classical
  have hbot : (⊥ : G.Subgraph).IsMatching ∧
      (⊥ : G.Subgraph).verts ⊆ (W : Set V) := by
    constructor
    · intro v hv
      exact hv.elim
    · exact Set.empty_subset _
  obtain ⟨M, _, hmax⟩ := Finite.exists_le_maximal
    (p := fun M : G.Subgraph => M.IsMatching ∧ M.verts ⊆ (W : Set V)) hbot
  have hM := hmax.1.1
  have hMW := hmax.1.2
  refine ⟨M.verts.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hMW (Set.mem_toFinset.mp hx)
  · have hlt := hbound M hM hMW
    rw [Set.ncard_eq_toFinset_card'] at hlt
    obtain ⟨k, hk⟩ := hM.even_card
    omega
  · intro u hu v hv huv
    by_contra hn
    push Not at hn
    have huM : u ∉ M.verts := by simpa using hn.1
    have hvM : v ∉ M.verts := by simpa using hn.2
    let E := G.subgraphOfAdj huv
    have hE : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
    have hEM : Disjoint M.verts E.verts := by
      rw [Set.disjoint_left]
      intro z hzM hzE
      have hz : z = u ∨ z = v := by simpa [E, subgraphOfAdj_verts] using hzE
      rcases hz with rfl | rfl
      · exact huM hzM
      · exact hvM hzM
    have hsup : (M ⊔ E).IsMatching := hM.sup hE (by
      simpa only [hM.support_eq_verts, hE.support_eq_verts] using hEM)
    have hsupW : (M ⊔ E).verts ⊆ (W : Set V) := by
      intro z hz
      rcases hz with hzM | hzE
      · exact hMW hzM
      · have hz : z = u ∨ z = v := by simpa [E, subgraphOfAdj_verts] using hzE
        rcases hz with rfl | rfl
        · exact hu
        · exact hv
    have hle : M ⊔ E ≤ M := hmax.2 ⟨hsup, hsupW⟩ le_sup_left
    apply huM
    exact hle.1 (Or.inr (by simp [E, subgraphOfAdj_verts]))

/-- Removing the endpoints of two small internal matchings leaves a clique
in the third colour. The two endpoint sets are chosen independently. -/
theorem strip_clique_cleanup
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (s : ℕ)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXs : X.card < s) (hYs : Y.card < s)
    (hcapX : 2 * s ≤ W.card + X.card)
    (hcapY : 2 * s ≤ W.card + Y.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R s) (hnoB : ¬ HasCM B s) :
    ∃ W' : Finset V, W' ⊆ W ∧
      W.card ≤ W'.card + 2 * (s - X.card - 1) + 2 * (s - Y.card - 1) ∧
      G.IsClique (W' : Set V) := by
  classical
  have hRbound : ∀ M : R.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * (s - X.card) := by
    intro M hM hMW
    by_contra hn
    exact hnoR (HasCM.of_internal_matching_and_join R X W s hXW hX hXs.le
      hcapX hred M hM hMW (by omega))
  have hBbound : ∀ M : B.Subgraph, M.IsMatching →
      M.verts ⊆ (W : Set V) → M.verts.ncard < 2 * (s - Y.card) := by
    intro M hM hMW
    by_contra hn
    exact hnoB (HasCM.of_internal_matching_and_join B Y W s hYW hY hYs.le
      hcapY hblue M hM hMW (by omega))
  obtain ⟨D_R, hDRW, hDRcard, hDRcover⟩ :=
    exists_small_cover_of_internal_matching_bound R W (s - X.card) (by omega) hRbound
  obtain ⟨D_B, hDBW, hDBcard, hDBcover⟩ :=
    exists_small_cover_of_internal_matching_bound B W (s - Y.card) (by omega) hBbound
  let W' := W \ (D_R ∪ D_B)
  refine ⟨W', Finset.sdiff_subset, ?_, ?_⟩
  · have hDW : D_R ∪ D_B ⊆ W := Finset.union_subset hDRW hDBW
    have hc : W'.card = W.card - (D_R ∪ D_B).card :=
      Finset.card_sdiff_of_subset hDW
    have hu := Finset.card_union_le D_R D_B
    have hl := Finset.card_le_card hDW
    omega
  · intro u hu v hv huv
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
    have huD : u ∉ D_R ∪ D_B := (Finset.mem_sdiff.mp hu).2
    have hvD : v ∉ D_R ∪ D_B := (Finset.mem_sdiff.mp hv).2
    rcases hcover u huW v hvW huv with hr | hb | hg
    · rcases hDRcover u huW v hvW hr with hur | hvr
      · exact (huD (Finset.mem_union_left _ hur)).elim
      · exact (hvD (Finset.mem_union_left _ hvr)).elim
    · rcases hDBcover u huW v hvW hb with hub | hvb
      · exact (huD (Finset.mem_union_right _ hub)).elim
      · exact (hvD (Finset.mem_union_right _ hvb)).elim
    · exact hg


end MatchingStability

end WholeModule18


/- Source module: StripCliqueQuantitative.lean -/
section WholeModule19
/-!
The numerical strip-cleaning bound used in the finite stability theorem.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

/-- At the stability scale `s = m + h`, strip cleaning loses at most
`40h - 8` vertices and leaves a clique on at least `2m - 58h + 10` vertices. -/
theorem strip_clique_cleanup_quantitative
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hXupper : X.card ≤ m + h - 1)
    (hYupper : Y.card ≤ m + h - 1)
    (hWlower : 2 * (m - 9 * h + 1) ≤ W.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R (m + h)) (hnoB : ¬ HasCM B (m + h)) :
    ∃ W' : Finset V, W' ⊆ W ∧
      2 * m - 58 * h + 10 ≤ W'.card ∧ G.IsClique (W' : Set V) := by
  obtain ⟨W', hW'W, hloss, hclique⟩ := strip_clique_cleanup R B G X Y W (m + h)
    hXW hYW (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (by omega) (by omega) (by omega) (by omega)
    hred hblue hcover hnoR hnoB
  refine ⟨W', hW'W, ?_, hclique⟩
  omega


end MatchingStability

end WholeModule19


/- Source module: StripCliqueExclusive.lean -/
section WholeModule20
/-!
Exclusive-colour versions of strip cleaning, needed when the reduced graph is
multicoloured. Applying the cleaning proof to `G \ (R ⊔ B)` records absence
of both other colours, not just the presence of the third one.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem three_colour_cover_sdiff
    {V : Type*} (R B G : SimpleGraph V) (u v : V)
    (h : R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) :
    R.Adj u v ∨ B.Adj u v ∨ (G \ (R ⊔ B)).Adj u v := by
  by_cases hr : R.Adj u v
  · exact Or.inl hr
  by_cases hb : B.Adj u v
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ⟨(h.resolve_left hr).resolve_left hb, ?_⟩)
  exact fun h => h.elim hr hb

theorem strip_clique_cleanup_exclusive
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (s : ℕ)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXs : X.card < s) (hYs : Y.card < s)
    (hcapX : 2 * s ≤ W.card + X.card)
    (hcapY : 2 * s ≤ W.card + Y.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R s) (hnoB : ¬ HasCM B s) :
    ∃ W' : Finset V, W' ⊆ W ∧
      W.card ≤ W'.card + 2 * (s - X.card - 1) + 2 * (s - Y.card - 1) ∧
      (G \ (R ⊔ B)).IsClique (W' : Set V) :=
  strip_clique_cleanup R B (G \ (R ⊔ B)) X Y W s hXW hYW hX hY hXs hYs
    hcapX hcapY hred hblue
    (fun u hu v hv hne => three_colour_cover_sdiff R B G u v (hcover u hu v hv hne))
    hnoR hnoB

theorem strip_clique_cleanup_quantitative_exclusive
    {V : Type*} [Fintype V] (R B G : SimpleGraph V)
    (X Y W : Finset V) (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hXupper : X.card ≤ m + h - 1)
    (hYupper : Y.card ≤ m + h - 1)
    (hWlower : 2 * (m - 9 * h + 1) ≤ W.card)
    (hred : ∀ x ∈ X, ∀ w ∈ W, R.Adj x w)
    (hblue : ∀ y ∈ Y, ∀ w ∈ W, B.Adj y w)
    (hcover : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R (m + h)) (hnoB : ¬ HasCM B (m + h)) :
    ∃ W' : Finset V, W' ⊆ W ∧
      2 * m - 58 * h + 10 ≤ W'.card ∧ (G \ (R ⊔ B)).IsClique (W' : Set V) :=
  strip_clique_cleanup_quantitative R B (G \ (R ⊔ B)) X Y W m h hh hm hXW hYW
    hXlower hYlower hXupper hYupper hWlower hred hblue
    (fun u hu v hv hne => three_colour_cover_sdiff R B G u v (hcover u hu v hv hne))
    hnoR hnoB


end MatchingStability

end WholeModule20


/- Source module: FourCoreExtremal.lean -/
section WholeModule21
/-!
The balanced and intermediate-size regimes of an exclusive four-class core,
and the exclusive clique obtained in the small-class regime.
Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability
namespace QuantitativeFourBlockCore

variable {V : Type*} [Fintype V] [DecidableEq V]
  {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}

theorem W_lower_real (p : QuantitativeFourBlockCore c m h) (hm : 4 * h ≤ m) :
    (m : ℝ) - 4 * h ≤ p.W.card := by
  have hzw := p.cardZW
  have ho := p.orderedZW
  have hn : m ≤ p.W.card + 4 * h := by omega
  have hr : (m : ℝ) ≤ (p.W.card : ℝ) + 4 * h := by exact_mod_cast hn
  linarith

theorem toEC1 (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hZ : (1 - α / 100) * m ≤ (p.Z.card : ℝ)) : FiniteEC1 c m α := by
  have hm4 : 4 * h ≤ m := by have hh := a.largeM; omega
  have hx := a.balanced_lower_of_near_m (p.X.card : ℝ) (by
    have hh := a.cast_lower p.X.card p.lowerX
    linarith)
  have hy := a.balanced_lower_of_near_m (p.Y.card : ℝ) (by
    have hh := a.cast_lower p.Y.card p.lowerY
    linarith)
  have hw := a.balanced_lower_of_near_m (p.W.card : ℝ) (by
    have hh := p.W_lower_real hm4
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hαm := mul_nonneg a.alpha_pos.le hm0
  have hαupper := mul_le_mul_of_nonneg_right a.alpha_small hm0
  have hz : (1 - α) * m ≤ (p.Z.card : ℝ) ∧ (m : ℝ) / 2 ≤ p.Z.card := by
    constructor <;> nlinarith
  have hsizes : ∀ i, (1 - α) * m ≤ ((p.ec1Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · exact hx.1
    · exact hz.1
    · exact hy.1
    · exact hw.1
  have hcores : ∀ i, (m : ℝ) / 2 ≤ ((p.ec1Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · exact hx.2
    · exact hz.2
    · exact hy.2
    · exact hw.2
  let T := FinitePartitionExtension.extend p.ec1Blocks 3
  refine ⟨p.colors,T,extend_is_partition _ _ p.ec1Blocks_disjoint,?_,?_⟩
  · intro i
    exact (hsizes i).trans (Nat.cast_le.mpr (card_le_card
      (FinitePartitionExtension.subset_extend p.ec1Blocks 3 i)))
  · apply extended_exclusive_densities c p.colors p.ec1Blocks 3 α ((m : ℝ) / 2)
      EC1Joins a.alpha_pos.le (by positivity) hcores EC1Joins_nonempty p.ec1Blocks_good
    rw [p.ec1Blocks_outside_card hV hm4,hV]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [a.ec1_budget]

theorem toStrongEC3 (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hZlower : α / 100 * m ≤ (p.Z.card : ℝ))
    (hZupper : (p.Z.card : ℝ) ≤ (1 - α / 100) * m) :
    StrongFiniteEC3 c m μ δ := by
  have hm4 : 4 * h ≤ m := by have hh := a.largeM; omega
  have hO := p.ec3Blocks_outside_card hV hm4
  let T := FinitePartitionExtension.extend p.ec3Blocks 0
  have hT0 : (T 0).card = p.W.card + 16 * h := by
    change (FinitePartitionExtension.extend p.ec3Blocks 0 0).card = _
    rw [FinitePartitionExtension.extend_card,hO]
    simp [ec3Blocks]
  have hT1 : (T 1).card = p.X.card := by simp [T,FinitePartitionExtension.extend,ec3Blocks]
  have hT2 : (T 2).card = p.Y.card := by simp [T,FinitePartitionExtension.extend,ec3Blocks]
  have hT3 : (T 3).card = p.Z.card := by simp [T,FinitePartitionExtension.extend,ec3Blocks]
  have hADnat : (T 0).card + (T 3).card = 2 * m + 8 * h := by
    have hh := p.cardZW
    omega
  have hAD : ((T 0).card : ℝ) + (T 3).card = 2 * m + 8 * h := by exact_mod_cast hADnat
  have hXl := a.cast_lower p.X.card p.lowerX
  have hYl := a.cast_lower p.Y.card p.lowerY
  have hXu := a.cast_upper p.X.card p.upperX
  have hYu := a.cast_upper p.Y.card p.upperY
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hμm := mul_nonneg a.mu_pos.le hm0
  have hhalf := mul_le_mul_of_nonneg_right a.mu_le_half hm0
  have hsmall := a.hMu
  have hWl := p.W_lower_real hm4
  have hgap := a.tau_gap
  have hcores : ∀ i, μ * m ≤ ((p.ec3Blocks i).card : ℝ) := by
    intro i
    fin_cases i
    · change μ * m ≤ (p.W.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.X.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.Y.card : ℝ)
      nlinarith
    · change μ * m ≤ (p.Z.card : ℝ)
      nlinarith
  refine ⟨p.ec3Colors,T,extend_is_partition _ _ p.ec3Blocks_disjoint,?_,?_⟩
  · exact a.strong_ec3_numeric _ _ _ _ hAD
      (by simpa [hT1] using hXl) (by simpa [hT2] using hYl)
      (by simpa [hT1] using hXu) (by simpa [hT2] using hYu)
      (by simpa [hT3] using hZlower) (by simpa [hT3] using hZupper)
  · apply extended_exclusive_densities c p.ec3Colors p.ec3Blocks 0 δ (μ * m)
      EC1Joins a.delta_pos.le hμm hcores EC1Joins_nonempty p.ec3Blocks_good
    rw [hO,hV]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [a.ec3_budget]

theorem smallZ_exclusive_clique (p : QuantitativeFourBlockCore c m h)
    (a : RegimeParameters m h α μ δ)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h))
    (hZ : (p.Z.card : ℝ) ≤ α / 100 * m) :
    ∃ W' : Finset V, W' ⊆ p.W ∧
      (2 - α / 100) * m - 58 * h ≤ (W'.card : ℝ) ∧
      ∀ u ∈ W', ∀ v ∈ W', u ≠ v → Exclusive c (p.colors 2) u v := by
  have hlarge := a.largeM
  have hposH := a.positiveH
  have hm4 : 4 * h ≤ m := by omega
  have hxy := p.lowerX
  have hyy := p.lowerY
  have hxup := p.upperX
  have hyup := p.upperY
  have hXl := a.cast_lower p.X.card p.lowerX
  have hYl := a.cast_lower p.Y.card p.lowerY
  have hsumNat : p.Z.card + p.W.card + 8 * h = 2 * m := by
    have hh := p.cardZW
    omega
  have hsum : (p.Z.card : ℝ) + p.W.card + 8 * h = 2 * m := by exact_mod_cast hsumNat
  have hlargeR : 1000 * (h : ℝ) ≤ m := by exact_mod_cast hlarge
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hαupper := mul_le_mul_of_nonneg_right a.alpha_small hm0
  have hcapX : 2 * (m + h) ≤ p.W.card + p.X.card := by
    have hr : 2 * ((m : ℝ) + h) ≤ (p.W.card : ℝ) + p.X.card := by nlinarith
    exact_mod_cast hr
  have hcapY : 2 * (m + h) ≤ p.W.card + p.Y.card := by
    have hr : 2 * ((m : ℝ) + h) ≤ (p.W.card : ℝ) + p.Y.card := by nlinarith
    exact_mod_cast hr
  have hpermCover : ∀ u ∈ p.W, ∀ v ∈ p.W, u ≠ v →
      (c (p.colors 0)).Adj u v ∨ (c (p.colors 1)).Adj u v ∨ (c (p.colors 2)).Adj u v := by
    intro u _ v _ huv
    obtain ⟨k,hk⟩ := hcover u v huv
    obtain ⟨i,hi⟩ : ∃ i, (c (p.colors i)).Adj u v :=
      ⟨p.colors.symm k,by simpa using hk⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨W',hW'W,hloss,hclique⟩ := strip_clique_cleanup_exclusive
    (c (p.colors 0)) (c (p.colors 1)) (c (p.colors 2)) p.Y p.X p.W (m + h)
    (p.disjointSides.mono subset_union_right subset_union_right)
    (p.disjointSides.mono subset_union_left subset_union_right)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (by omega) (by omega) hcapY hcapX
    (fun y hy w hw => (p.redYW y hy w hw).1)
    (fun x hx w hw => (p.blueXW x hx w hw).1)
    hpermCover (hno (p.colors 0)) (hno (p.colors 1))
  have hlose : p.W.card ≤ W'.card + 40 * h := by omega
  have hloseR : (p.W.card : ℝ) ≤ (W'.card : ℝ) + 40 * h := by exact_mod_cast hlose
  refine ⟨W',hW'W,by nlinarith,?_⟩
  intro u hu v hv huv
  have hc := hclique hu hv huv
  apply (exclusive_permuted_iff c p.colors 2 u v).mp
  apply (exclusive_two_iff (fun i => c (p.colors i)) u v).mpr
  exact ⟨hc.1,fun hr => hc.2 (Or.inl hr),fun hb => hc.2 (Or.inr hb)⟩

end QuantitativeFourBlockCore


end MatchingStability

end WholeModule21


/- Source module: CliqueExtremalEC2.lean -/
section WholeModule22
/-!
The clique-core branch of quantitative stability gives the EC2 pattern.
Split the exclusive green clique into two almost equal blocks, retain X and
Y as the red and blue partner blocks, and assign all remaining vertices to
the X block. The density loss is paid by the explicit regime budget.
New proof: @fqlx.
-/

open SimpleGraph Finset
open scoped BigOperators

namespace MatchingStability

theorem finite_ec2_of_weak_clique_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (p : RegimeParameters m h α μ δ) (hV : Fintype.card V=4*m)
    (σ : Equiv.Perm (Fin 3)) (X Y W : Finset V)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hX : m-9*h+1 ≤ X.card) (hY : m-9*h+1 ≤ Y.card)
    (hW : (2-α/100)*m-58*h ≤ (W.card : ℝ))
    (hred : ExclusiveBetween c (σ 0) X W)
    (hblue : ExclusiveBetween c (σ 1) Y W)
    (hgreen : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Exclusive c (σ 2) u v) :
    FiniteEC2 c m α := by
  classical
  obtain ⟨W₀,hW₀,hW₀card⟩ := exists_subset_card_eq (Nat.div_le_self W.card 2)
  let W₁ := W\W₀
  have hW₁ : W₁ ⊆ W := sdiff_subset
  have hsplit : W₀.card+W₁.card=W.card := by
    simpa only [W₁,Nat.add_comm] using card_sdiff_add_card_eq_card hW₀
  have hhalf : W.card ≤ 2*W₀.card+1 := by omega
  have horder : W₀.card ≤ W₁.card := by omega
  have hWunion : W₀∪W₁=W := union_sdiff_of_subset hW₀
  have hWdis : Disjoint W₀ W₁ := disjoint_sdiff_self_right
  let U : Fin 4 → Finset V := ![W₀,W₁,X,Y]
  let τ : Equiv.Perm (Fin 3) :=
    ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)).trans σ
  have hUdis : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    exact four_blocks_disjoint W₀ W₁ X Y hWdis
      (hXW.mono_right hW₀).symm (hYW.mono_right hW₀).symm
      (hXW.mono_right hW₁).symm (hYW.mono_right hW₁).symm hXY
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast p.positiveH
  have hαm := mul_le_mul_of_nonneg_right p.alpha_small hm
  have hsmall := p.hAlpha
  have hXreal := p.cast_lower X.card hX
  have hYreal := p.cast_lower Y.card hY
  have hhalfReal : (W.card : ℝ) ≤ 2*(W₀.card : ℝ)+1 := by exact_mod_cast hhalf
  have hbalanced₀ : (1-α)*m ≤ (W₀.card : ℝ) := by nlinarith
  have hhalf₀ : (m : ℝ)/2 ≤ W₀.card := by nlinarith
  have hbalancedX := p.balanced_lower_of_near_m (X.card : ℝ) (by linarith)
  have hbalancedY := p.balanced_lower_of_near_m (Y.card : ℝ) (by linarith)
  have hUlower : ∀ i, (1-α)*m ≤ ((U i).card : ℝ) ∧ (m : ℝ)/2 ≤ (U i).card := by
    intro i
    fin_cases i
    · exact ⟨hbalanced₀,hhalf₀⟩
    · exact ⟨hbalanced₀.trans (Nat.cast_le.mpr horder),
        hhalf₀.trans (Nat.cast_le.mpr horder)⟩
    · exact hbalancedX
    · exact hbalancedY
  have hcount : (FinitePartitionExtension.outside U).card+W.card+X.card+Y.card=4*m := by
    have hu : (univ.biUnion U).card=∑ i, (U i).card :=
      card_biUnion (fun i _ j _ hij => hUdis i j hij)
    have he := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion U))
    rw [card_univ,hV,hu] at he
    change (FinitePartitionExtension.outside U).card+∑ i, (U i).card=4*m at he
    rw [Fin.sum_univ_four] at he
    change (FinitePartitionExtension.outside U).card+
      (W₀.card+W₁.card+X.card+Y.card)=4*m at he
    omega
  have hcountReal : ((FinitePartitionExtension.outside U).card : ℝ)+W.card+X.card+Y.card=4*m := by
    exact_mod_cast hcount
  have houtside : ((FinitePartitionExtension.outside U).card : ℝ) ≤ α/100*m+80*h := by
    nlinarith
  have hgood : ∀ k S T, (k,S,T) ∈ EC2Joins →
      ExclusiveBetween c (τ k) (S.biUnion U) (T.biUnion U) := by
    intro k S T hJ
    simp only [EC2Joins,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hJ
    rcases hJ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have hg : ExclusiveBetween c (σ 2) W₀ W₁ := by
        intro u hu v hv
        exact hgreen u (hW₀ hu) v (hW₁ hv) (hWdis.forall_ne_finset hu hv)
      simpa [U,τ,Equiv.swap_apply_def] using hg
    · simpa [U,τ,Equiv.swap_apply_def,hWunion] using hred.symm
    · simpa [U,τ,Equiv.swap_apply_def,hWunion] using hblue.symm
  refine ⟨τ,FinitePartitionExtension.extend U 2,extend_is_partition U 2 hUdis,?_,?_⟩
  · intro i
    exact (hUlower i).1.trans (Nat.cast_le.mpr
      (card_le_card (FinitePartitionExtension.subset_extend U 2 i)))
  · apply extended_exclusive_densities c τ U 2 α ((m : ℝ)/2) EC2Joins
      p.alpha_pos.le (by positivity) (fun i => (hUlower i).2) EC2Joins_nonempty hgood
    have hb := p.ec2_budget ((FinitePartitionExtension.outside U).card : ℝ) houtside
    rw [hV,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

theorem QuantitativeCliqueCore.toEC2
    {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}
    (q : QuantitativeCliqueCore c m h) (a : RegimeParameters m h α μ δ)
    (hV : Fintype.card V=4*m) : FiniteEC2 c m α := by
  apply finite_ec2_of_weak_clique_core c a hV q.colors q.X q.Y q.W
    q.disjointXY q.disjointXW q.disjointYW q.lowerX q.lowerY
    _ q.redXW q.blueYW q.greenW
  have hW := q.lowerW
  have hm := a.largeM
  have hWnat : 2*m+10 ≤ q.W.card+58*h := by omega
  have hWreal : 2*(m : ℝ)+10 ≤ q.W.card+58*h := by exact_mod_cast hWnat
  have hαm := mul_nonneg a.alpha_pos.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

end MatchingStability

end WholeModule22


/- Source module: BipartiteComponentRectangle.lean -/
section WholeModule23
/-!
The exact two-by-two component pattern in a complete bipartite graph covered
by two colors, when both colors have multiple nontrivial components.  This
pure label lemma isolates the finite classification step from graph APIs.
Credit: @fqlx.
-/

namespace MatchingStability

theorem bipartite_component_rectangle
    {A B R C : Type*} (rA : A → R) (rB : B → R) (bA : A → C) (bB : B → C)
    (hcover : ∀ a b, rA a = rB b ∨ bA a = bB b)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (hblue₀ : bA a₀ = bB b₀) (hblue₁ : bA a₁ = bB b₁)
    (hbne : bA a₀ ≠ bA a₁)
    (hrvary : ∃ a a', rA a ≠ rA a') :
    rA a₀ ≠ rA a₁ ∧
      (∀ a, (rA a = rA a₀ ∧ bA a = bA a₀) ∨
        (rA a = rA a₁ ∧ bA a = bA a₁)) ∧
      (∀ b, (rB b = rA a₁ ∧ bB b = bA a₀) ∨
        (rB b = rA a₀ ∧ bB b = bA a₁)) := by
  classical
  have hr₀₁ : rA a₀ = rB b₁ := (hcover a₀ b₁).resolve_right
    (fun h => hbne (h.trans hblue₁.symm))
  have hr₁₀ : rA a₁ = rB b₀ := (hcover a₁ b₀).resolve_right
    (fun h => hbne (hblue₀.trans h.symm))
  have hleft : ∀ a, if bA a = bA a₀ then rA a = rA a₀ else rA a = rA a₁ := by
    intro a
    split_ifs with h
    · exact ((hcover a b₁).resolve_right
        (fun h' => hbne (h.symm.trans (h'.trans hblue₁.symm)))).trans hr₀₁.symm
    · exact ((hcover a b₀).resolve_right
        (fun h' => h (h'.trans hblue₀.symm))).trans hr₁₀.symm
  have hright : ∀ b, if bB b = bA a₀ then rB b = rA a₁ else rB b = rA a₀ := by
    intro b
    split_ifs with h
    · exact ((hcover a₁ b).resolve_right
        (fun h' => hbne (h.symm.trans h'.symm))).symm
    · exact ((hcover a₀ b).resolve_right (fun h' => h h'.symm)).symm
  have hrne : rA a₀ ≠ rA a₁ := by
    intro heq
    obtain ⟨a, a', hne⟩ := hrvary
    have ha : rA a = rA a₀ := by
      simpa [heq] using hleft a
    have ha' : rA a' = rA a₀ := by
      simpa [heq] using hleft a'
    exact hne (ha.trans ha'.symm)
  refine ⟨hrne, ?_, ?_⟩
  · intro a
    by_cases h : bA a = bA a₀
    · exact Or.inl ⟨by simpa [h] using hleft a, h⟩
    · have hr : rA a = rA a₁ := by simpa [h] using hleft a
      have hb : bA a = bB b₁ := (hcover a b₁).resolve_left
        (fun h' => hrne (hr₀₁.trans (h'.symm.trans hr)))
      exact Or.inr ⟨hr, hb.trans hblue₁.symm⟩
  · intro b
    by_cases h : bB b = bA a₀
    · exact Or.inl ⟨by simpa [h] using hright b, h⟩
    · have hr : rB b = rA a₀ := by simpa [h] using hright b
      have hb : bA a₁ = bB b := (hcover a₁ b).resolve_left
        (fun h' => hrne (hr.symm.trans h'.symm))
      exact Or.inr ⟨hr, hb.symm⟩


end MatchingStability

end WholeModule23


/- Source module: BipartiteExactClassification.lean -/
section WholeModule24
/-!
The finite two-color bipartite classification underlying Letzter's Lemma 5.2.
This file keeps the graph-theoretic matching assertions explicit. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

theorem bipartite_strip_of_ordinary_matching_bound
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (hd : Disjoint A D) (hA : A.card = 2 * m) (hD : D.card = 2 * m + 1)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ∀ M : R.Subgraph, M.IsMatching → M.verts.ncard < 2 * (m + 1))
    (hB : ¬ HasCM B (m + 1)) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ d ∈ D, R.Adj x d ∧ ¬ B.Adj x d) ∧
      (∀ y ∈ Y, ∀ d ∈ D, B.Adj y d ∧ ¬ R.Adj y d) := by
  classical
  obtain ⟨X, hXA, E, hED, hXE, hRedCover⟩ := bipartite_vertex_cover R A D hd (m + 1) hR
  have hXle : X.card ≤ m := by omega
  have hEle : E.card ≤ m := by omega
  have hDminus : m + 1 ≤ (D \ E).card := by
    rw [Finset.card_sdiff_of_subset hED]
    omega
  have hBlueMinus : ∀ a ∈ A \ X, ∀ d ∈ D \ E, B.Adj a d := by
    intro a ha d hd'
    have ha' := Finset.mem_sdiff.mp ha
    have hd'' := Finset.mem_sdiff.mp hd'
    apply (hcover a ha'.1 d hd''.1).resolve_left
    intro h
    rcases hRedCover a ha'.1 d hd''.1 h with hx | he
    · exact ha'.2 hx
    · exact hd''.2 he
  have hAminus : (A \ X).card ≤ m := by
    by_contra! hbig
    exact hB (HasCM.of_complete_join B (A \ X) (D \ E) (m + 1)
      (hd.mono Finset.sdiff_subset Finset.sdiff_subset) (by omega) hDminus hBlueMinus)
  have hcardX : X.card = m := by
    have hh := Finset.card_sdiff_of_subset hXA
    have hx := Finset.card_le_card hXA
    omega
  have hEempty : E = ∅ := Finset.card_eq_zero.mp (by omega)
  let Y := A \ X
  have hYcard : Y.card = m := by
    dsimp [Y]
    rw [Finset.card_sdiff_of_subset hXA]
    omega
  have hBlue : ∀ y ∈ Y, ∀ d ∈ D, B.Adj y d ∧ ¬ R.Adj y d := by
    intro y hy d hd'
    have hy' := Finset.mem_sdiff.mp hy
    have hnot : ¬ R.Adj y d := by
      intro h
      rcases hRedCover y hy'.1 d hd' h with hx | he
      · exact hy'.2 hx
      · simpa [hEempty] using he
    exact ⟨(hcover y hy'.1 d hd').resolve_left hnot, hnot⟩
  have hRed : ∀ x ∈ X, ∀ d ∈ D, R.Adj x d ∧ ¬ B.Adj x d := by
    intro x hx d hd'
    have hxA := hXA hx
    have hnot : ¬ B.Adj x d := by
      intro h
      apply hB
      exact HasCM.of_complete_join_and_extra_edge B Y D m
        (hd.mono Finset.sdiff_subset Finset.Subset.rfl) hYcard.ge (by omega)
        (fun y hy d hd' => (hBlue y hy d hd').1) x d
        (by simpa [Y, hx] using hx) (fun hxD => Finset.disjoint_left.mp hd hxA hxD) hd' h
    exact ⟨(hcover x hxA d hd').resolve_right hnot, hnot⟩
  refine ⟨X, Y, ?_, ?_, hcardX, hYcard, hRed, hBlue⟩
  · exact disjoint_sdiff_self_right
  · exact Finset.union_sdiff_of_subset hXA

theorem bipartite_components_dichotomy
    {V : Type*} (G : SimpleGraph V) (A D : Finset V) (v₀ : V)
    (hbip : G.IsBipartiteWith (A : Set V) (D : Set V)) :
    (∃ C : G.ConnectedComponent, ∀ u v, G.Adj u v → u ∈ C.supp) ∨
    (∃ a₀ ∈ A, ∃ d₀ ∈ D, ∃ a₁ ∈ A, ∃ d₁ ∈ D,
      G.Adj a₀ d₀ ∧ G.Adj a₁ d₁ ∧
      G.connectedComponentMk a₀ ≠ G.connectedComponentMk a₁) := by
  classical
  by_cases hex : ∃ a ∈ A, ∃ d ∈ D, G.Adj a d
  · obtain ⟨a, ha, d, hd, had⟩ := hex
    by_cases hall : ∀ x ∈ A, ∀ y ∈ D, G.Adj x y →
        G.connectedComponentMk x = G.connectedComponentMk a
    · refine Or.inl ⟨G.connectedComponentMk a, ?_⟩
      intro u v huv
      rcases hbip.mem_of_adj huv with h | h
      · exact hall u h.1 v h.2 huv
      · exact (ConnectedComponent.sound huv.reachable).trans (hall v h.2 u h.1 huv.symm)
    · push_neg at hall
      obtain ⟨a', ha', d', hd', had', hne⟩ := hall
      exact Or.inr ⟨a, ha, d, hd, a', ha', d', hd', had, had', hne.symm⟩
  · refine Or.inl ⟨G.connectedComponentMk v₀, ?_⟩
    intro u v huv
    exfalso
    rcases hbip.mem_of_adj huv with h | h
    · exact hex ⟨u, h.1, v, h.2, huv⟩
    · exact hex ⟨v, h.2, u, h.1, huv.symm⟩

theorem edge_of_component_ne
    {V : Type*} {R B : SimpleGraph V} {u v : V}
    (hcover : R.Adj u v ∨ B.Adj u v)
    (hne : B.connectedComponentMk u ≠ B.connectedComponentMk v) :
    R.Adj u v ∧ ¬ B.Adj u v := by
  have hnot : ¬ B.Adj u v := fun h => hne (ConnectedComponent.sound h.reachable)
  exact ⟨hcover.resolve_right hnot, hnot⟩

theorem bipartite_rectangle_of_component_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (hd : Disjoint A D) (hA : A.card = 2 * m) (hD : D.card = 2 * m + 1)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ¬ HasCM R (m + 1)) (hB : ¬ HasCM B (m + 1))
    (a₀ a₁ d₀ d₁ : V) (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D)
    (hb₀ : B.Adj a₀ d₀) (hb₁ : B.Adj a₁ d₁)
    (hbne : B.connectedComponentMk a₀ ≠ B.connectedComponentMk a₁)
    (hrvary : ∃ a ∈ A, ∃ a' ∈ A, R.connectedComponentMk a ≠ R.connectedComponentMk a') :
    ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
  classical
  have hc : ∀ a : A, ∀ d : D,
      R.connectedComponentMk a = R.connectedComponentMk d ∨
      B.connectedComponentMk a = B.connectedComponentMk d := by
    intro a d
    rcases hcover a a.property d d.property with h | h
    · exact Or.inl (ConnectedComponent.sound h.reachable)
    · exact Or.inr (ConnectedComponent.sound h.reachable)
  obtain ⟨hrne, hLeft, hRight⟩ := bipartite_component_rectangle
    (fun a : A => R.connectedComponentMk a) (fun d : D => R.connectedComponentMk d)
    (fun a : A => B.connectedComponentMk a) (fun d : D => B.connectedComponentMk d)
    hc ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
    (ConnectedComponent.sound hb₀.reachable) (ConnectedComponent.sound hb₁.reachable) hbne
    (by obtain ⟨a, ha, a', ha', h⟩ := hrvary; exact ⟨⟨a, ha⟩, ⟨a', ha'⟩, h⟩)
  let X := A.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Y := A \ X
  let W := D.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Z := D \ W
  have hXA : X ⊆ A := Finset.filter_subset _ _
  have hYA : Y ⊆ A := Finset.sdiff_subset
  have hWD : W ⊆ D := Finset.filter_subset _ _
  have hZD : Z ⊆ D := Finset.sdiff_subset
  have hXlabels : ∀ x ∈ X, R.connectedComponentMk x = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk x = B.connectedComponentMk a₀ := by
    intro x hx
    rcases hLeft ⟨x, hXA hx⟩ with h | h
    · exact h
    · exact (hbne ((Finset.mem_filter.mp hx).2.symm.trans h.2)).elim
  have hYlabels : ∀ y ∈ Y, R.connectedComponentMk y = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk y = B.connectedComponentMk a₁ := by
    intro y hy
    rcases hLeft ⟨y, hYA hy⟩ with h | h
    · exact ((Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hYA hy, h.2⟩)).elim
    · exact h
  have hWlabels : ∀ w ∈ W, R.connectedComponentMk w = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk w = B.connectedComponentMk a₀ := by
    intro w hw
    rcases hRight ⟨w, hWD hw⟩ with h | h
    · exact h
    · exact (hbne ((Finset.mem_filter.mp hw).2.symm.trans h.2)).elim
  have hZlabels : ∀ z ∈ Z, R.connectedComponentMk z = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk z = B.connectedComponentMk a₁ := by
    intro z hz
    rcases hRight ⟨z, hZD hz⟩ with h | h
    · exact ((Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hZD hz, h.2⟩)).elim
    · exact h
  have hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z := by
    intro x hx z hz
    apply edge_of_component_ne (hcover x (hXA hx) z (hZD hz))
    rw [(hXlabels x hx).2, (hZlabels z hz).2]
    exact hbne
  have hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w := by
    intro y hy w hw
    apply edge_of_component_ne (hcover y (hYA hy) w (hWD hw))
    rw [(hYlabels y hy).2, (hWlabels w hw).2]
    exact hbne.symm
  have hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w := by
    intro x hx w hw
    apply edge_of_component_ne (hcover x (hXA hx) w (hWD hw)).symm
    rw [(hXlabels x hx).1, (hWlabels w hw).1]
    exact hrne
  have hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z := by
    intro y hy z hz
    apply edge_of_component_ne (hcover y (hYA hy) z (hZD hz)).symm
    rw [(hYlabels y hy).1, (hZlabels z hz).1]
    exact hrne.symm
  have hXYcard : X.card + Y.card = 2 * m := by
    have hh := Finset.card_sdiff_of_subset hXA
    have hx := Finset.card_le_card hXA
    change X.card + (A \ X).card = 2 * m
    omega
  have hZWcard : Z.card + W.card = 2 * m + 1 := by
    have hh := Finset.card_sdiff_of_subset hWD
    have hw := Finset.card_le_card hWD
    change (D \ W).card + W.card = 2 * m + 1
    omega
  have hcards : X.card = m ∧ Y.card = m := by
    by_cases hw : m + 1 ≤ W.card
    · have hx : X.card ≤ m := by
        by_contra! hbig
        exact hB (HasCM.of_complete_join B X W (m + 1) (hd.mono hXA hWD)
          (by omega) hw (fun x hx w hw => (hBXW x hx w hw).1))
      have hy : Y.card ≤ m := by
        by_contra! hbig
        exact hR (HasCM.of_complete_join R Y W (m + 1) (hd.mono hYA hWD)
          (by omega) hw (fun y hy w hw => (hRYW y hy w hw).1))
      omega
    · have hz : m + 1 ≤ Z.card := by omega
      have hx : X.card ≤ m := by
        by_contra! hbig
        exact hR (HasCM.of_complete_join R X Z (m + 1) (hd.mono hXA hZD)
          (by omega) hz (fun x hx z hz => (hRXZ x hx z hz).1))
      have hy : Y.card ≤ m := by
        by_contra! hbig
        exact hB (HasCM.of_complete_join B Y Z (m + 1) (hd.mono hYA hZD)
          (by omega) hz (fun y hy z hz => (hBYZ y hy z hz).1))
      omega
  exact ⟨X, Y, Z, W, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hXA,
    disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hWD,
    hcards.1, hcards.2, hRXZ, hRYW, hBXW, hBYZ⟩

theorem bipartite_two_color_exact
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V) (A D : Finset V) (m : ℕ)
    (hd : Disjoint A D) (hA : A.card = 2 * m) (hD : D.card = 2 * m + 1)
    (hRbip : R.IsBipartiteWith (A : Set V) (D : Set V))
    (hBbip : B.IsBipartiteWith (A : Set V) (D : Set V))
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ¬ HasCM R (m + 1)) (hB : ¬ HasCM B (m + 1)) :
    ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧ Z.card ≤ m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
  classical
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  have hrect : ∃ X Y Z W : Finset V, Disjoint X Y ∧ X ∪ Y = A ∧
      Disjoint Z W ∧ Z ∪ W = D ∧ X.card = m ∧ Y.card = m ∧
      (∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z) ∧
      (∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w) ∧
      (∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z) := by
    rcases bipartite_components_dichotomy R A D v₀ hRbip with hOneR | hTwoR
    · obtain ⟨C, hC⟩ := hOneR
      obtain ⟨X, Y, hXY, hUnion, hXcard, hYcard, hRed, hBlue⟩ :=
        bipartite_strip_of_ordinary_matching_bound R B A D m hd hA hD hcover
          (matching_bound_of_edges_in_one_component (m + 1) hR C hC) hB
      refine ⟨Y, X, ∅, D, hXY.symm, by simpa [Finset.union_comm] using hUnion,
        by simp, by simp, hYcard, hXcard, ?_, hRed, hBlue, ?_⟩ <;> simp
    · rcases bipartite_components_dichotomy B A D v₀ hBbip with hOneB | hTwoB
      · obtain ⟨C, hC⟩ := hOneB
        obtain ⟨X, Y, hXY, hUnion, hXcard, hYcard, hBlue, hRed⟩ :=
          bipartite_strip_of_ordinary_matching_bound B R A D m hd hA hD
            (fun a ha d hd => (hcover a ha d hd).symm)
            (matching_bound_of_edges_in_one_component (m + 1) hB C hC) hR
        refine ⟨X, Y, ∅, D, hXY, hUnion, by simp, by simp,
          hXcard, hYcard, ?_, hRed, hBlue, ?_⟩ <;> simp
      · obtain ⟨r₀, hr₀, _, _, r₁, hr₁, _, _, _, _, hrne⟩ := hTwoR
        obtain ⟨a₀, ha₀, d₀, hd₀, a₁, ha₁, d₁, hd₁, hb₀, hb₁, hbne⟩ := hTwoB
        exact bipartite_rectangle_of_component_witnesses R B A D m hd hA hD hcover hR hB
          a₀ a₁ d₀ d₁ ha₀ ha₁ hd₀ hd₁ hb₀ hb₁ hbne ⟨r₀, hr₀, r₁, hr₁, hrne⟩
  obtain ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard,
    hRXZ, hRYW, hBXW, hBYZ⟩ := hrect
  by_cases hZ : Z.card ≤ m
  · exact ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard,
      hZ, hRXZ, hRYW, hBXW, hBYZ⟩
  · have hW : W.card ≤ m := by
      have hh := Finset.card_union_of_disjoint hZW
      rw [hZWunion, hD] at hh
      omega
    exact ⟨Y, X, W, Z, hXY.symm, by simpa [Finset.union_comm] using hXYunion,
      hZW.symm, by simpa [Finset.union_comm] using hZWunion, hYcard, hXcard,
      hW, hRYW, hRXZ, hBYZ, hBXW⟩


end MatchingStability

end WholeModule24


/- Source module: ConnectedMatchingCore.lean -/
section WholeModule25
/-!
The four-block conclusion used in the finite connected-matching induction.
Its vertices need not exhaust the ambient type, so it can be transported
from an induced subgraph and then augmented by an outside vertex.
Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

structure FourBlockCore {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) where
  colors : Equiv.Perm (Fin 3)
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X ∪ Y) (Z ∪ W)
  cardX : X.card = m
  cardY : Y.card = m
  cardZ : Z.card ≤ m
  cardZW : Z.card + W.card = 2 * m + 1
  redXZ : ∀ x ∈ X, ∀ z ∈ Z, (c (colors 0)).Adj x z
  redYW : ∀ y ∈ Y, ∀ w ∈ W, (c (colors 0)).Adj y w
  blueXW : ∀ x ∈ X, ∀ w ∈ W, (c (colors 1)).Adj x w
  blueYZ : ∀ y ∈ Y, ∀ z ∈ Z, (c (colors 1)).Adj y z
  greenZW : ∀ z ∈ Z, ∀ w ∈ W, (c (colors 2)).Adj z w
  greenXY : Z.Nonempty → ∀ x ∈ X, ∀ y ∈ Y, (c (colors 2)).Adj x y
  greenW : m + 2 ≤ W.card → (c (colors 2)).IsClique (W : Set V)

theorem FourBlockCore.card_union
    {V : Type*} [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m : ℕ}
    (p : FourBlockCore c m) : ((p.X ∪ p.Y) ∪ (p.Z ∪ p.W)).card = 4 * m + 1 := by
  rw [Finset.card_union_of_disjoint p.disjointSides,
    Finset.card_union_of_disjoint p.disjointXY, Finset.card_union_of_disjoint p.disjointZW,
    p.cardX, p.cardY, p.cardZW]
  omega

theorem FourBlockCore.exists_outside
    {V : Type*} [Fintype V] [DecidableEq V] {c : Fin 3 → SimpleGraph V} {m : ℕ}
    (p : FourBlockCore c m) (hsize : 4 * m + 1 < Fintype.card V) :
    ∃ v : V, v ∉ (p.X ∪ p.Y) ∪ (p.Z ∪ p.W) := by
  by_contra! h
  have heq : (p.X ∪ p.Y) ∪ (p.Z ∪ p.W) = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  have hh := p.card_union
  rw [heq, Finset.card_univ] at hh
  omega

def FourBlockCore.map
    {V U : Type*} [DecidableEq V] [DecidableEq U]
    {c : Fin 3 → SimpleGraph V} {d : Fin 3 → SimpleGraph U} {m : ℕ}
    (p : FourBlockCore c m) (f : V ↪ U)
    (hmap : ∀ k u v, (c k).Adj u v → (d k).Adj (f u) (f v)) : FourBlockCore d m where
  colors := p.colors
  X := p.X.map f
  Y := p.Y.map f
  Z := p.Z.map f
  W := p.W.map f
  disjointXY := (Finset.disjoint_map f).mpr p.disjointXY
  disjointZW := (Finset.disjoint_map f).mpr p.disjointZW
  disjointSides := by
    rw [← Finset.map_union, ← Finset.map_union]
    exact (Finset.disjoint_map f).mpr p.disjointSides
  cardX := by simpa using p.cardX
  cardY := by simpa using p.cardY
  cardZ := by simpa using p.cardZ
  cardZW := by simpa using p.cardZW
  redXZ := by
    intro x hx z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    exact hmap _ _ _ (p.redXZ a ha b hb)
  redYW := by
    intro y hy w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
    exact hmap _ _ _ (p.redYW a ha b hb)
  blueXW := by
    intro x hx w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
    exact hmap _ _ _ (p.blueXW a ha b hb)
  blueYZ := by
    intro y hy z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    exact hmap _ _ _ (p.blueYZ a ha b hb)
  greenZW := by
    intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
    exact hmap _ _ _ (p.greenZW a ha b hb)
  greenXY := by
    intro hZ x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hmap _ _ _ (p.greenXY (Finset.map_nonempty.mp hZ) a ha b hb)
  greenW := by
    intro hW x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hmap _ _ _ (p.greenW (by simpa using hW) ha hb (fun h => hxy (congrArg f h)))

def FourBlockCore.zero
    {V : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V) (v : V) : FourBlockCore c 0 where
  colors := Equiv.refl _
  X := ∅
  Y := ∅
  Z := ∅
  W := {v}
  disjointXY := by simp
  disjointZW := by simp
  disjointSides := by simp
  cardX := by simp
  cardY := by simp
  cardZ := by simp
  cardZW := by simp
  redXZ := by simp
  redYW := by simp
  blueXW := by simp
  blueYZ := by simp
  greenZW := by simp
  greenXY := by simp
  greenW := by simp


end MatchingStability

end WholeModule25


/- Source module: SaturatedStar.lean -/
section WholeModule26
/-!
The star structure of a maximal graph without a perfect matching, derived
directly from Mathlib's proved Tutte theorem.  This is the saturation step used
after adjoining universal vertices in connected-matching stability arguments.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem odd_components_ncard_eq_of_reachable_eq
    {V : Type*} {G H : SimpleGraph V} (h : G.Reachable = H.Reachable) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  change
    ({c : Quot G.Reachable | Odd ({v : V | Quot.mk G.Reachable v = c} : Set V).ncard} :
      Set (Quot G.Reachable)).ncard =
    ({c : Quot H.Reachable | Odd ({v : V | Quot.mk H.Reachable v = c} : Set V).ncard} :
      Set (Quot H.Reachable)).ncard
  rw [h]

theorem reachable_eq_of_adj_reachable
    {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hadj : ∀ x y, H.Adj x y → G.Reachable x y) :
    G.Reachable = H.Reachable := by
  ext x y
  constructor
  · exact fun h => h.mono hle
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih => exact (hadj u v huv).trans ih

theorem tutte_violator_deleted_not_preconnected
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) (S : Set V) (hS : G.IsTutteViolator S) :
    ¬((⊤ : G.Subgraph).deleteVerts S).coe.Preconnected := by
  classical
  intro hK
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  have hle := odd_components_le_one_of_preconnected K hK
  have hlt : S.ncard < K.oddComponents.ncard := hS
  have hs0 : S.ncard = 0 := by omega
  have hsEmpty : S = ∅ := (Set.ncard_eq_zero (s := S) (Set.toFinite S)).mp hs0
  have hcardK : Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts = Fintype.card V := by
    rw [hsEmpty, Subgraph.deleteVerts_empty]
    simp [Nat.card_eq_fintype_card]
  have hodd : Odd K.oddComponents.ncard := by
    have hc : K.oddComponents.ncard = 1 := by omega
    simp [hc]
  have := (odd_ncard_oddComponents K).mp hodd
  exact (Nat.not_odd_iff_even.mpr heven) (hcardK ▸ this)

theorem universal_vertices_subset_tutte_violator
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) (S : Set V) (hS : G.IsTutteViolator S) :
    G.universalVerts ⊆ S := by
  intro v hv
  by_contra hvS
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  let u : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨v, by exact ⟨by trivial, hvS⟩⟩
  have hu : K.IsUniversal u := by
    intro w huw
    exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, hvS, by trivial, w.property.2,
      hv (fun h => huw (Subtype.ext h))⟩
  apply tutte_violator_deleted_not_preconnected G heven S hS
  intro x y
  exact (SimpleGraph.Reachable.of_isUniversal x hu).symm.trans
    (SimpleGraph.Reachable.of_isUniversal y hu)

theorem maximal_perfect_matching_free_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hfree : G.IsMatchingFree)
    (hmax : ∀ H : SimpleGraph V, G < H → ∃ M : H.Subgraph, M.IsPerfectMatching) :
    ∃ S : Set V, G.IsTutteViolator S ∧ S ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts S).coe.IsClique C.supp := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, G.IsTutteViolator S := by
    by_contra! hn
    obtain ⟨M, hM⟩ := (SimpleGraph.tutte (G := G)).mpr hn
    exact hfree M hM
  let K := ((⊤ : G.Subgraph).deleteVerts S).coe
  let J : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ (x ∈ S ∨ y ∈ S ∨
      ∃ hx : x ∉ S, ∃ hy : y ∉ S,
        K.Reachable ⟨x, ⟨by trivial, hx⟩⟩ ⟨y, ⟨by trivial, hy⟩⟩)
    symm.symm := by
      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hx | hy | ⟨hx, hy, hr⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hy
      · exact Or.inr (Or.inr ⟨hy, hx, hr.symm⟩)
    loopless.irrefl := fun _ h => h.1 rfl }
  have hle : G ≤ J := by
    intro x y hxy
    refine ⟨hxy.ne, ?_⟩
    by_cases hx : x ∈ S
    · exact Or.inl hx
    by_cases hy : y ∈ S
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨hx, hy,
      (show K.Adj ⟨x, ⟨by trivial, hx⟩⟩ ⟨y, ⟨by trivial, hy⟩⟩ from
        Subgraph.deleteVerts_adj.mpr ⟨by trivial, hx, by trivial, hy, hxy⟩).reachable⟩)
  have hreach : K.Reachable = ((⊤ : J.Subgraph).deleteVerts S).coe.Reachable := by
    apply reachable_eq_of_adj_reachable (G := K)
      (H := ((⊤ : J.Subgraph).deleteVerts S).coe)
      (Subgraph.deleteVerts_mono' (G := G) (G' := J) S hle)
    intro x y hxy
    have hJ : J.Adj x y := Subgraph.coe_adj_sub _ _ _ hxy
    rcases hJ.2 with hx | hy | ⟨hx, hy, hr⟩
    · exact (x.property.2 hx).elim
    · exact (y.property.2 hy).elim
    · exact hr
  have hJS : J.IsTutteViolator S := by
    have hc := odd_components_ncard_eq_of_reachable_eq hreach
    change S.ncard < K.oddComponents.ncard at hS
    change S.ncard < ((⊤ : J.Subgraph).deleteVerts S).coe.oddComponents.ncard
    exact hS.trans_eq hc
  have hge : J ≤ G := by
    by_contra hn
    obtain ⟨M, hM⟩ := hmax J (lt_of_le_not_ge hle hn)
    exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hM S hJS
  refine ⟨S, hS, ?_, ?_⟩
  · intro x hx y hxy
    exact hge ⟨hxy, Or.inl hx⟩
  · intro C x hx y hy hxy
    exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
      y.property.2, hge ⟨fun h => hxy (Subtype.ext h),
        Or.inr (Or.inr ⟨x.property.2, y.property.2, C.reachable_of_mem_supp hx hy⟩)⟩⟩


end MatchingStability

end WholeModule26


/- Source module: UniversalMatchingStar.lean -/
section WholeModule27
/-!
Universal-vertex extensions convert the absence of a fixed-size ordinary
matching into the absence of a perfect matching.  Pulling back the saturated
perfect-matching-free star structure then gives the corresponding ordinary
matching theorem.  All finite graph facts used here are proved in Mathlib or
the imported scratch modules.  Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem universal_extension_adj_original
    {V W : Type*} (G : SimpleGraph V) (x y : V) :
    ((Gᶜ ⊕g (⊥ : SimpleGraph W))ᶜ).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
  by_cases hxy : G.Adj x y
  · simp [hxy, hxy.ne]
  · simp [hxy]

theorem universal_extension_perfect_matching_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k q : ℕ)
    (hcard : Fintype.card V = 2 * k + q) :
    (∃ P : ((Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ).Subgraph, P.IsPerfectMatching) ↔
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard := by
  classical
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  let f : G ↪g H := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := universal_extension_adj_original G _ _ }
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨M, hM, hcompl⟩ := matching_restriction_of_perfect_matching f P hP
    change M.vertsᶜ.ncard ≤ (Set.range (Sum.inl : V → V ⊕ Fin q))ᶜ.ncard at hcompl
    have hc : M.vertsᶜ.ncard ≤ q := by
      simpa only [Set.compl_range_inl, Set.ncard_range_of_injective Sum.inr_injective,
        Nat.card_eq_fintype_card, Fintype.card_fin] using hcompl
    have hsum := Set.ncard_add_ncard_compl M.verts
    simp only [Nat.card_eq_fintype_card] at hsum
    exact ⟨M, hM, by omega⟩
  · rintro ⟨M, hM, hbig⟩
    obtain ⟨M₀, _, hM₀, hM₀card⟩ := exists_submatching_card M hM k hbig
    let N := M₀.map f.toHom
    have hN : N.IsMatching := hM₀.map f.toHom f.injective
    have hNv : N.verts = Sum.inl '' M₀.verts := rfl
    let U : Set (V ⊕ Fin q) := Sum.inl '' M₀.vertsᶜ
    let W : Set (V ⊕ Fin q) := Set.range Sum.inr
    have hd : Disjoint U W := by
      rw [Set.disjoint_left]
      rintro x ⟨u, _, rfl⟩ ⟨w, hw⟩
      cases hw
    have hcover : U ∪ W = N.vertsᶜ := by
      rw [hNv]
      ext x
      cases x <;> simp [U, W]
    have hUcard : U.ncard = q := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      have hsum := Set.ncard_add_ncard_compl M₀.verts
      simp only [Nat.card_eq_fintype_card] at hsum
      omega
    have hWcard : W.ncard = q := by
      rw [Set.ncard_range_of_injective Sum.inr_injective]
      simp
    apply perfect_matching_of_complete_unmatched_join H N hN U W hd hcover
      (hUcard.trans hWcard.symm)
    rintro x ⟨u, _, rfl⟩ y ⟨w, rfl⟩
    simp [H]

theorem star_structure_comap_embedding
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set W) (hS : S ⊆ H.universalVerts)
    (hclique : ∀ C : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent,
      ((⊤ : H.Subgraph).deleteVerts S).coe.IsClique C.supp) :
    f ⁻¹' S ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts (f ⁻¹' S)).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts (f ⁻¹' S)).coe.IsClique C.supp := by
  let A := f ⁻¹' S
  let K := ((⊤ : G.Subgraph).deleteVerts A).coe
  let L := ((⊤ : H.Subgraph).deleteVerts S).coe
  let e : K ↪g L := {
    toFun := fun x => ⟨f x, by exact ⟨by trivial, x.property.2⟩⟩
    inj' := by
      intro x y h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
          y.property.2, f.map_adj_iff.mp (Subgraph.coe_adj_sub _ _ _ h)⟩
      · intro h
        exact Subgraph.deleteVerts_adj.mpr ⟨by trivial, x.property.2, by trivial,
          y.property.2, f.map_adj_iff.mpr (Subgraph.coe_adj_sub _ _ _ h)⟩ }
  constructor
  · intro x hx y hxy
    exact f.map_adj_iff.mp (hS hx (f.injective.ne hxy))
  · intro C x hx y hy hxy
    have hr := (C.reachable_of_mem_supp hx hy).map e.toHom
    let D := L.connectedComponentMk (e x)
    have hxD : e x ∈ D.supp := rfl
    have hyD : e y ∈ D.supp := ConnectedComponent.sound hr.symm
    exact e.map_adj_iff.mp (hclique D hxD hyD (e.injective.ne hxy))

theorem maximal_matching_free_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hsize : 2 * k ≤ Fintype.card V)
    (hfree : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard < 2 * k)
    (hmax : ∀ F : SimpleGraph V, G < F →
      ∃ M : F.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard) :
    ∃ A : Set V, A ⊆ G.universalVerts ∧
      ∀ C : ((⊤ : G.Subgraph).deleteVerts A).coe.ConnectedComponent,
        ((⊤ : G.Subgraph).deleteVerts A).coe.IsClique C.supp := by
  classical
  let q := Fintype.card V - 2 * k
  have hcard : Fintype.card V = 2 * k + q := by omega
  let H := (Gᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ
  have hHfree : H.IsMatchingFree := by
    intro P hP
    obtain ⟨M, hM, hbig⟩ := (universal_extension_perfect_matching_iff G k q hcard).mp ⟨P, hP⟩
    exact (hfree M hM).not_ge hbig
  obtain ⟨J, hHJ, hJfree, hJmax⟩ := SimpleGraph.exists_maximal_isMatchingFree hHfree
  let F := J.comap (Sum.inl : V → V ⊕ Fin q)
  have hGF : G ≤ F := by
    intro x y hxy
    exact hHJ ((universal_extension_adj_original G x y).mpr hxy)
  have hFJ : ((Fᶜ ⊕g (⊥ : SimpleGraph (Fin q)))ᶜ) ≤ J := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (universal_extension_adj_original F x y).mp hxy
      | inr y => exact hHJ (by simp [H])
    | inr x =>
      cases y with
      | inl y => exact hHJ (by simp [H])
      | inr y => exact hHJ (by simpa [H] using hxy.ne)
  have hFfree : ∀ M : F.Subgraph, M.IsMatching → M.verts.ncard < 2 * k := by
    intro M hM
    by_contra! hbig
    obtain ⟨P, hP⟩ := (universal_extension_perfect_matching_iff F k q hcard).mpr ⟨M, hM, hbig⟩
    exact hJfree.mono hFJ P hP
  have hFG : F ≤ G := by
    by_contra hn
    obtain ⟨M, hM, hbig⟩ := hmax F (lt_of_le_not_ge hGF hn)
    exact (hFfree M hM).not_ge hbig
  let f : G ↪g J := {
    toFun := Sum.inl
    inj' := Sum.inl_injective
    map_rel_iff' := by
      intro x y
      exact ⟨fun h => hFG h, fun h => hGF h⟩ }
  obtain ⟨S, _, hS, hclique⟩ := maximal_perfect_matching_free_star J hJfree hJmax
  exact ⟨f ⁻¹' S, star_structure_comap_embedding f S hS hclique⟩


end MatchingStability

end WholeModule27


/- Source module: ConnectedMatchingDeletion.lean -/
section WholeModule28
/-!
Deleting one essential vertex from the unique component containing a large
connected matching. This is the induction step's matching-theoretic input.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem matching_card_even
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) :
    Even M.verts.ncard := by
  classical
  simpa only [← Set.ncard_eq_toFinset_card'] using hM.even_card

theorem matching_card_le_of_lt_two_succ
    {V : Type*} [Fintype V] {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (m : ℕ) (hcard : M.verts.ncard < 2 * (m + 1)) : M.verts.ncard ≤ 2 * m := by
  obtain ⟨k, hk⟩ := matching_card_even M hM
  omega

theorem exists_essential_vertex_of_no_larger_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m : ℕ) (hsize : 2 * m + 2 ≤ Fintype.card V) (hno : ¬ HasCM G (m + 1)) :
    ∃ v : V, ∀ M : G.Subgraph, M.IsMatching →
      2 * m ≤ M.verts.ncard → v ∈ M.verts := by
  apply exists_essential_vertex G hG m hsize
  intro M hM
  exact matching_card_le_of_lt_two_succ M hM m
    ((not_hasCM_iff_of_preconnected (m + 1) hG.preconnected).mp hno M hM)

theorem matching_induce_with_verts
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (S : Set V) (hMS : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧
      N.verts = Subtype.val ⁻¹' M.verts ∧ N.verts.ncard = M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N, ?_, rfl, ?_⟩
  · intro v hv
    obtain ⟨w, hvw, huniq⟩ := hM hv
    refine ⟨⟨w, hMS hvw.snd_mem⟩, hvw, ?_⟩
    intro z hz
    exact Subtype.ext (huniq z hz)
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v hv
    exact ⟨⟨v, hMS hv⟩, rfl⟩

theorem HasCM.exists_component
    {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s) (h : HasCM G s) :
    ∃ C : G.ConnectedComponent, HasCM C.toSimpleGraph s := by
  obtain ⟨M, hM, hsize, hcon⟩ := h
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.verts.ncard ≠ 0)
  let C := G.connectedComponentMk v
  have hMC : M.verts ⊆ C.supp := by
    intro u hu
    exact ConnectedComponent.sound (hcon u hu v hv)
  obtain ⟨N, hN, _, hcard⟩ := matching_induce_with_verts G M hM C.supp hMC
  refine ⟨C, HasCM.of_preconnected C.connected_toSimpleGraph.preconnected N hN ?_⟩
  simpa only [hcard] using hsize

theorem component_unique_of_large_CM_components
    {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V ≤ 4 * m + 3)
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard)
    (C D : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph m)
    (hD : HasCM D.toSimpleGraph m) : C = D := by
  by_contra hne
  have hd : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have hc := hlarge C hC
  have hd' := hlarge D hD
  have hsum := Set.ncard_union_eq hd
  have hbound := Set.ncard_le_card (C.supp ∪ D.supp)
  simp only [Nat.card_eq_fintype_card] at hbound
  omega

theorem exists_vertex_killing_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (hm : 1 ≤ m)
    (hsize : Fintype.card V ≤ 4 * m + 3) (hno : ¬ HasCM G (m + 1))
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard) :
    ∃ v : V, ¬ HasCM (G.induce ({v}ᶜ : Set V)) m := by
  classical
  by_cases hCM : HasCM G m
  swap
  · refine ⟨v₀, fun h => hCM (h.map (Embedding.induce _).toHom Subtype.val_injective)⟩
  obtain ⟨C, hC⟩ := hCM.exists_component hm
  have hCsize : 2 * m + 2 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    change 2 * m + 2 ≤ Nat.card C.supp
    simpa only [Nat.card_coe_set_eq] using hlarge C hC
  have hCno : ¬ HasCM C.toSimpleGraph (m + 1) := fun h =>
    hno (h.map C.toSimpleGraph_hom Subtype.val_injective)
  obtain ⟨v, hv⟩ := exists_essential_vertex_of_no_larger_CM C.toSimpleGraph
    C.connected_toSimpleGraph m hCsize hCno
  refine ⟨v, ?_⟩
  rintro ⟨M, hM, hMsize, hMcon⟩
  let f : (G.induce ({(v : V)}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  let N := M.map f
  have hN : N.IsMatching := hM.map f Subtype.val_injective
  have hNv : N.verts = Subtype.val '' M.verts := rfl
  have hNsize : 2 * m ≤ N.verts.ncard := by
    rw [hNv, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hMsize
  have hNcon : ∀ u ∈ N.verts, ∀ w ∈ N.verts, G.Reachable u w := by
    simp only [hNv, Set.mem_image]
    rintro u ⟨u', hu', rfl⟩ w ⟨w', hw', rfl⟩
    exact (hMcon u' hu' w' hw').map f
  have hvNot : (v : V) ∉ N.verts := by
    rw [hNv]
    rintro ⟨w, _, hw⟩
    exact w.property hw
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.verts.ncard ≠ 0)
  let D := G.connectedComponentMk u
  have hND : N.verts ⊆ D.supp := by
    intro w hw
    exact ConnectedComponent.sound (hNcon w hw u hu)
  obtain ⟨N_D, hN_D, _, hN_Dcard⟩ := matching_induce_with_verts G N hN D.supp hND
  have hD : HasCM D.toSimpleGraph m :=
    HasCM.of_preconnected D.connected_toSimpleGraph.preconnected N_D hN_D
      (by simpa only [hN_Dcard] using hNsize)
  have hDC : D = C := component_unique_of_large_CM_components G m hsize hlarge D C hD hC
  have hNC : N.verts ⊆ C.supp := hDC ▸ hND
  obtain ⟨N_C, hN_C, hN_Cverts, hN_Ccard⟩ := matching_induce_with_verts G N hN C.supp hNC
  have hvC := hv N_C hN_C (by simpa only [hN_Ccard] using hNsize)
  rw [hN_Cverts] at hvC
  exact hvNot hvC


end MatchingStability

end WholeModule28


/- Source module: ConnectedMatchingBalancedCut.lean -/
section WholeModule29
/-!
Balanced cuts missing one color, and the four-block conclusion obtained from
the exact two-color bipartite classification. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

def BalancedMissingCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ A D : Finset V, Disjoint A D ∧ A ∪ D = Finset.univ ∧
    A.card = 2 * m ∧ D.card = 2 * m + 1 ∧
    ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d

theorem component_large_of_no_balanced_cut
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V = 4 * m + 1) (hnoCut : ¬ BalancedMissingCut G m)
    (C : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph m) :
    2 * m + 2 ≤ C.supp.ncard := by
  classical
  by_contra! hsmall
  have hlower : 2 * m ≤ C.supp.ncard := by
    obtain ⟨M, _, hMsize, _⟩ := hC
    have hbound := Set.ncard_le_card M.verts
    change M.verts.ncard ≤ Nat.card C.supp at hbound
    simp only [Nat.card_coe_set_eq] at hbound
    omega
  let T := C.supp.toFinset
  have hTcard : T.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hNotJoin : ∀ u ∈ T, ∀ v ∈ Finset.univ \ T, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hvC := C.mem_supp_of_adj_mem_supp (by simpa [T] using hu) huv
    exact (Finset.mem_sdiff.mp hv).2 (by simpa [T] using hvC)
  have hCases : T.card = 2 * m ∨ T.card = 2 * m + 1 := by omega
  apply hnoCut
  rcases hCases with hT | hT
  · refine ⟨T, Finset.univ \ T, disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), hT, ?_, hNotJoin⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsize, hT]
    omega
  · refine ⟨Finset.univ \ T, T, disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ _), ?_, hT, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsize, hT]
      omega
    · intro u hu v hv huv
      exact hNotJoin v hv u hu huv.symm

theorem three_color_cover_permuted
    {V : Type*} (c : Fin 3 → SimpleGraph V) (σ : Equiv.Perm (Fin 3))
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) {u v : V} (hne : u ≠ v) :
    (c (σ 0)).Adj u v ∨ (c (σ 1)).Adj u v ∨ (c (σ 2)).Adj u v := by
  obtain ⟨k, hk⟩ := hcover u v hne
  obtain ⟨j, hj⟩ : ∃ j, (c (σ j)).Adj u v := ⟨σ.symm k, by simpa using hk⟩
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

theorem four_block_core_of_balanced_cut
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + 1))
    (i : Fin 3) (hcut : BalancedMissingCut (c i) m) :
    Nonempty (FourBlockCore c m) := by
  classical
  obtain ⟨A, D, hAD, _, hAcard, hDcard, hMissing⟩ := hcut
  let σ := Equiv.swap i (2 : Fin 3)
  let R := c (σ 0)
  let B := c (σ 1)
  let H := c (σ 2)
  have hGreen : σ 2 = i := by simp [σ]
  have hCoverRB : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d := by
    intro a ha d hd
    have hne : a ≠ d := fun h => Finset.disjoint_left.mp hAD ha (h.symm ▸ hd)
    rcases three_color_cover_permuted c σ hcover hne with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hMissing a ha d hd (by simpa only [hGreen] using h)).elim
  let R' := R.between (A : Set V) (D : Set V)
  let B' := B.between (A : Set V) (D : Set V)
  have hADset : Disjoint (A : Set V) (D : Set V) := by
    simpa using hAD
  have hRbip : R'.IsBipartiteWith (A : Set V) (D : Set V) := R.between_isBipartiteWith hADset
  have hBbip : B'.IsBipartiteWith (A : Set V) (D : Set V) := B.between_isBipartiteWith hADset
  have hR'no : ¬ HasCM R' (m + 1) := fun h => hno (σ 0) (h.mono R.between_le)
  have hB'no : ¬ HasCM B' (m + 1) := fun h => hno (σ 1) (h.mono B.between_le)
  have hCross : ∀ a ∈ A, ∀ d ∈ D, R'.Adj a d ∨ B'.Adj a d := by
    intro a ha d hd
    rcases hCoverRB a ha d hd with h | h
    · exact Or.inl ⟨h, Or.inl ⟨ha, hd⟩⟩
    · exact Or.inr ⟨h, Or.inl ⟨ha, hd⟩⟩
  obtain ⟨X, Y, Z, W, hXY, hXYunion, hZW, hZWunion, hXcard, hYcard, hZcard,
    hRXZ', hRYW', hBXW', hBYZ'⟩ := bipartite_two_color_exact R' B' A D m hAD hAcard hDcard
      hRbip hBbip hCross hR'no hB'no
  have hSides : Disjoint (X ∪ Y) (Z ∪ W) := by rw [hXYunion, hZWunion]; exact hAD
  have hXZ : Disjoint X Z := hSides.mono Finset.subset_union_left Finset.subset_union_left
  have hXW : Disjoint X W := hSides.mono Finset.subset_union_left Finset.subset_union_right
  have hYZ : Disjoint Y Z := hSides.mono Finset.subset_union_right Finset.subset_union_left
  have hYW : Disjoint Y W := hSides.mono Finset.subset_union_right Finset.subset_union_right
  have hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z := fun x hx z hz => (hRXZ' x hx z hz).1.1
  have hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w := fun y hy w hw => (hRYW' y hy w hw).1.1
  have hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w := fun x hx w hw => (hBXW' x hx w hw).1.1
  have hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z := fun y hy z hz => (hBYZ' y hy z hz).1.1
  have hZWcard : Z.card + W.card = 2 * m + 1 := by
    rw [← Finset.card_union_of_disjoint hZW, hZWunion, hDcard]
  have hWlarge : m + 1 ≤ W.card := by omega
  have hRedRegions : Disjoint ((X : Set V) ∪ (Z : Set V)) ((Y : Set V) ∪ (W : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXW hu hu'
    · exact Finset.disjoint_left.mp hYZ hu' hu
    · exact Finset.disjoint_left.mp hZW hu hu'
  have hBlueRegions : Disjoint ((X : Set V) ∪ (W : Set V)) ((Y : Set V) ∪ (Z : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXZ hu hu'
    · exact Finset.disjoint_left.mp hYW hu' hu
    · exact Finset.disjoint_left.mp hZW hu' hu
  have hNoRed : Z.Nonempty → ∀ u ∈ (X : Set V) ∪ (Z : Set V),
      ∀ v ∈ (Y : Set V) ∪ (W : Set V), ¬ R.Adj u v := by
    intro hZ u hu v hv huv
    have hz : 1 ≤ Z.card := Finset.card_pos.mpr hZ
    have hcm := HasCM.of_bridged_complete_joins R X Z Y W 1 m hXZ hYW hRedRegions
      (by omega) hz hYcard.ge (by omega) hRXZ hRYW u v hu hv huv
    exact hno (σ 0) (by simpa only [Nat.add_comm 1 m] using hcm)
  have hNoBlue : Z.Nonempty → ∀ u ∈ (X : Set V) ∪ (W : Set V),
      ∀ v ∈ (Y : Set V) ∪ (Z : Set V), ¬ B.Adj u v := by
    intro hZ u hu v hv huv
    have hz : 1 ≤ Z.card := Finset.card_pos.mpr hZ
    exact hno (σ 1) (HasCM.of_bridged_complete_joins B X W Y Z m 1 hXW hYZ hBlueRegions
      hXcard.ge (by omega) (by omega) hz hBXW hBYZ u v hu hv huv)
  have hHZW : ∀ z ∈ Z, ∀ w ∈ W, H.Adj z w := by
    intro z hz w hw
    have hne : z ≠ w := fun h => Finset.disjoint_left.mp hZW hz (h.symm ▸ hw)
    rcases three_color_cover_permuted c σ hcover hne with h | h | h
    · exact (hNoRed ⟨z, hz⟩ z (Or.inr hz) w (Or.inr hw) h).elim
    · exact (hNoBlue ⟨z, hz⟩ w (Or.inr hw) z (Or.inr hz) h.symm).elim
    · exact h
  have hHXY : Z.Nonempty → ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y := by
    intro hZ x hx y hy
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hXY hx (h.symm ▸ hy)
    rcases three_color_cover_permuted c σ hcover hne with h | h | h
    · exact (hNoRed hZ x (Or.inl hx) y (Or.inl hy) h).elim
    · exact (hNoBlue hZ x (Or.inl hx) y (Or.inl hy) h).elim
    · exact h
  have hHW : m + 2 ≤ W.card → H.IsClique (W : Set V) := by
    intro hW u hu v hv huv
    have hWminus : m + 1 ≤ (W.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      omega
    have hvErase : v ∈ W.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hnotR : ¬ R.Adj u v := by
      intro h
      exact hno (σ 0) (HasCM.of_complete_join_and_extra_edge R Y (W.erase u) m
        (hYW.mono_right (Finset.erase_subset u W)) hYcard.ge hWminus
        (fun y hy w hw => hRYW y hy w (Finset.mem_of_mem_erase hw)) u v
        (fun huY => Finset.disjoint_left.mp hYW huY hu) (Finset.notMem_erase _ _)
        hvErase h)
    have hnotB : ¬ B.Adj u v := by
      intro h
      exact hno (σ 1) (HasCM.of_complete_join_and_extra_edge B X (W.erase u) m
        (hXW.mono_right (Finset.erase_subset u W)) hXcard.ge hWminus
        (fun x hx w hw => hBXW x hx w (Finset.mem_of_mem_erase hw)) u v
        (fun huX => Finset.disjoint_left.mp hXW huX hu) (Finset.notMem_erase _ _)
        hvErase h)
    rcases three_color_cover_permuted c σ hcover huv with h | h | h
    · exact (hnotR h).elim
    · exact (hnotB h).elim
    · exact h
  exact ⟨{
    colors := σ, X := X, Y := Y, Z := Z, W := W,
    disjointXY := hXY, disjointZW := hZW, disjointSides := hSides,
    cardX := hXcard, cardY := hYcard, cardZ := hZcard, cardZW := hZWcard,
    redXZ := hRXZ, redYW := hRYW, blueXW := hBXW, blueYZ := hBYZ,
    greenZW := hHZW, greenXY := hHXY, greenW := hHW }⟩


end MatchingStability

end WholeModule29


/- Source module: FourBlockAugmentation.lean -/
section WholeModule30
/-!
Augment the four-block core by one outside vertex. The only new construction
is a matching in a complete join to a clique, with one prescribed outside
edge. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem HasCM.of_join_clique_and_extra_edge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (m : ℕ)
    (hdis : Disjoint A B) (hA : A.card ≤ m) (hcard : A.card+B.card=2*m+1)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hclique : G.IsClique (B : Set V))
    (v w : V) (hvA : v ∉ A) (hvB : v ∉ B) (hw : w ∈ B) (hvw : G.Adj v w) :
    HasCM G (m+1) := by
  classical
  have hBerase : A.card ≤ (B.erase w).card := by
    have hc := card_erase_add_one hw
    omega
  obtain ⟨U,hUB,hUcard⟩ := exists_subset_card_eq hBerase
  have hUB' : U ⊆ B := hUB.trans (erase_subset w B)
  have hAU : Disjoint (A : Set V) (U : Set V) := by
    apply Set.disjoint_left.mpr
    intro x hxA hxU
    exact Finset.disjoint_left.mp hdis hxA (hUB' hxU)
  let f : (A : Set V) ≃ (U : Set V) := Fintype.equivOfCardEq (by simpa using hUcard.symm)
  obtain ⟨M₁,hM₁v,hM₁⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hAU f
    (fun x => hjoin x x.property (f x) (hUB' (f x).property))
  let R := B.erase w \ U
  have hRsub : R ⊆ B := sdiff_subset.trans (erase_subset w B)
  have hRcard : R.card=2*(m-A.card) := by
    have h1:=card_erase_add_one hw
    have h2:=card_sdiff_add_card_eq_card hUB
    change R.card+U.card=(B.erase w).card at h2
    omega
  have hReven : Even (R : Set V).ncard := by
    rw [show (R : Set V).ncard=R.card by simp,hRcard]
    exact even_two_mul _
  have hRclique : G.IsClique (R : Set V) :=
    fun x hx y hy hxy => hclique (hRsub hx) (hRsub hy) hxy
  obtain ⟨M₂,hM₂v,hM₂⟩ := (hRclique.even_iff_exists_isMatching (Set.toFinite _)).mp hReven
  have hMdisV : Disjoint M₁.verts M₂.verts := by
    rw [hM₁v,hM₂v]
    apply Set.disjoint_left.mpr
    intro x hx hxR
    rcases hx with hxA | hxU
    · exact Finset.disjoint_left.mp hdis hxA (hRsub hxR)
    · exact (mem_sdiff.mp hxR).2 hxU
  have hMdis : Disjoint M₁.support M₂.support := by
    rw [hM₁.support_eq_verts,hM₂.support_eq_verts]
    exact hMdisV
  let M := M₁ ⊔ M₂
  have hM : M.IsMatching := hM₁.sup hM₂ hMdis
  have hMv : M.verts = (A : Set V) ∪ (B.erase w : Set V) := by
    rw [show M.verts=M₁.verts∪M₂.verts from rfl,hM₁v,hM₂v]
    ext x
    simp only [Set.mem_union,mem_coe,R,mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.imp_right (fun hx=> hUB hx)
      · exact Or.inr h.1
    · rintro (ha | hb)
      · exact Or.inl (Or.inl ha)
      · by_cases hxU : x∈U
        · exact Or.inl (Or.inr hxU)
        · exact Or.inr ⟨hb,hxU⟩
  have hMcard : M.verts.ncard=2*m := by
    rw [hMv,← coe_union]
    simp only [Set.ncard_coe_finset]
    rw [card_union_of_disjoint (hdis.mono_right (erase_subset w B))]
    have h:=card_erase_add_one hw
    omega
  have hvM : v ∉ M.verts := by
    rw [hMv]
    rintro (h | h)
    · exact hvA h
    · exact hvB (mem_of_mem_erase h)
  have hwM : w ∉ M.verts := by
    rw [hMv]
    rintro (h | h)
    · exact Finset.disjoint_left.mp hdis h hw
    · exact notMem_erase w B h
  let E := G.subgraphOfAdj hvw
  have hE : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj hvw
  have hMEv : Disjoint M.verts E.verts := by
    rw [show E.verts=({v,w} : Set V) from rfl]
    apply Set.disjoint_left.mpr
    intro x hx hxE
    rcases hxE with h | h
    · exact hvM (h ▸ hx)
    · exact hwM (h ▸ hx)
  have hME : Disjoint M.support E.support := by
    rw [hM.support_eq_verts,hE.support_eq_verts]
    exact hMEv
  have hEcard : E.verts.ncard=2 := by
    change ({v,w} : Set V).ncard=2
    simp [hvw.ne]
  have hreach : ∀ x ∈ (M⊔E).verts, G.Reachable x w := by
    intro x hx
    change x∈M.verts ∨ x∈E.verts at hx
    rcases hx with hx | hx
    · rw [hMv] at hx
      rcases hx with hxA | hxB
      · exact (hjoin x hxA w hw).reachable
      · exact (hclique (mem_of_mem_erase hxB) hw (ne_of_mem_erase hxB)).reachable
    · change x=v ∨ x=w at hx
      rcases hx with rfl | rfl
      · exact hvw.reachable
      · exact Reachable.rfl
  refine ⟨M⊔E,hM.sup hE hME,?_,fun x hx y hy=>(hreach x hx).trans (hreach y hy).symm⟩
  rw [Subgraph.verts_sup,Set.ncard_union_eq hMEv,hMcard,hEcard]
  omega

/-- One outside vertex augments the odd four-block core to a connected
matching with one additional edge, in some color. -/
theorem FourBlockCore.augment
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (m : ℕ) (p : FourBlockCore c m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (v : V) (hv : v ∉ (p.X∪p.Y)∪(p.Z∪p.W)) :
    ∃ k, HasCM (c k) (m+1) := by
  classical
  have hW : m+1 ≤ p.W.card := by have h1:=p.cardZ; have h2:=p.cardZW; omega
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < p.W.card)
  have hvX : v ∉ p.X := fun h=> hv (mem_union_left _ (mem_union_left _ h))
  have hvY : v ∉ p.Y := fun h=> hv (mem_union_left _ (mem_union_right _ h))
  have hvZ : v ∉ p.Z := fun h=> hv (mem_union_right _ (mem_union_left _ h))
  have hvW : v ∉ p.W := fun h=> hv (mem_union_right _ (mem_union_right _ h))
  have hvw : v ≠ w := fun h=> hvW (h.symm ▸ hw)
  obtain ⟨k,hk⟩ := hcover v w hvw
  obtain ⟨i,rfl⟩ := p.colors.surjective k
  fin_cases i
  · refine ⟨p.colors 0,?_⟩
    exact HasCM.of_complete_join_and_extra_edge (c (p.colors 0)) p.Y p.W m
      (p.disjointSides.mono subset_union_right subset_union_right) p.cardY.ge hW
      p.redYW v w hvY hvW hw hk
  · refine ⟨p.colors 1,?_⟩
    exact HasCM.of_complete_join_and_extra_edge (c (p.colors 1)) p.X p.W m
      (p.disjointSides.mono subset_union_left subset_union_right) p.cardX.ge hW
      p.blueXW v w hvX hvW hw hk
  · refine ⟨p.colors 2,?_⟩
    by_cases hWlarge : m+2 ≤ p.W.card
    · exact HasCM.of_join_clique_and_extra_edge (c (p.colors 2)) p.Z p.W m
        p.disjointZW p.cardZ p.cardZW p.greenZW (p.greenW hWlarge) v w hvZ hvW hw hk
    · have hZ : m ≤ p.Z.card := by have h:=p.cardZW; omega
      exact HasCM.of_complete_join_and_extra_edge (c (p.colors 2)) p.Z p.W m
        p.disjointZW hZ hW p.greenZW v w hvZ hvW hw hk


end MatchingStability

end WholeModule30


/- Source module: FiniteConnectedMatchingClassification.lean -/
section WholeModule31
/-!
The complete finite induction behind Letzter's Lemma 5.1, including its
connected-matching Ramsey consequence. The argument works for multicolored
complete graphs. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

universe u

theorem finite_connected_matching_classification (m : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V),
      Fintype.card V = 4 * m + 1 →
      (∀ a b, a ≠ b → ∃ k, (c k).Adj a b) →
      (∀ k, ¬ HasCM (c k) (m + 1)) → Nonempty (FourBlockCore c m) := by
  induction m with
  | zero =>
    intro V _ _ c hsize _ _
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨FourBlockCore.zero c v⟩
  | succ n ih =>
    intro V _ _ c hsize hcover hno
    classical
    by_cases hcut : ∃ i, BalancedMissingCut (c i) (n + 1)
    · obtain ⟨i, hi⟩ := hcut
      exact four_block_core_of_balanced_cut c (n + 1) hcover hno i hi
    · have hNoCut : ∀ i, ¬ BalancedMissingCut (c i) (n + 1) := fun i hi => hcut ⟨i, hi⟩
      have hlarge : ∀ i, ∀ C : (c i).ConnectedComponent, HasCM C.toSimpleGraph (n + 1) →
          2 * (n + 1) + 2 ≤ C.supp.ncard := by
        intro i C hC
        exact component_large_of_no_balanced_cut (c i) (n + 1) hsize (hNoCut i) C hC
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hdelete : ∀ i, ∃ v : V, ¬ HasCM ((c i).induce ({v}ᶜ : Set V)) (n + 1) := by
        intro i
        exact exists_vertex_killing_CM (c i) v₀ (n + 1) (by omega) (by omega) (hno i) (hlarge i)
      choose v hv using hdelete
      let D : Finset V := Finset.univ.image v
      have hDcard : D.card ≤ 3 := by
        exact (Finset.card_image_le).trans (by simp)
      let S : Set V := (D : Set V)ᶜ
      have hScard : 4 * n + 2 ≤ Fintype.card S := by
        have hsum := Set.ncard_add_ncard_compl (D : Set V)
        have hs : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
        change D.card + S.ncard = Fintype.card V at hsum
        omega
      let G : Fin 3 → SimpleGraph S := fun i => (c i).induce S
      have hGcover : ∀ a b : S, a ≠ b → ∃ k, (G k).Adj a b := by
        intro a b hab
        exact hcover a b (Subtype.val_injective.ne hab)
      have hGno : ∀ i, ¬ HasCM (G i) (n + 1) := by
        intro i h
        have hS : S ⊆ ({v i}ᶜ : Set V) := by
          intro x hx hxi
          have hmem : v i ∈ D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          exact hx (hxi.symm ▸ hmem)
        exact hv i (h.map ((c i).induceHomOfLE hS).toHom ((c i).induceHomOfLE hS).injective)
      obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq
        (show 4 * n + 1 ≤ (Finset.univ : Finset S).card by simpa using (by omega : 4 * n + 1 ≤ Fintype.card S))
      let H : Fin 3 → SimpleGraph T := fun i => (G i).induce (T : Set S)
      have hHsize : Fintype.card T = 4 * n + 1 := by simpa using hTcard
      have hHcover : ∀ a b : T, a ≠ b → ∃ k, (H k).Adj a b := by
        intro a b hab
        exact hGcover a b (Subtype.val_injective.ne hab)
      have hHno : ∀ k, ¬ HasCM (H k) (n + 1) := fun k h =>
        hGno k (h.map (Embedding.induce _).toHom Subtype.val_injective)
      obtain ⟨p⟩ := ih H hHsize hHcover hHno
      let pS : FourBlockCore G n := p.map (Function.Embedding.subtype _) (fun _ _ _ h => h)
      obtain ⟨x, hx⟩ := pS.exists_outside (by omega)
      obtain ⟨k, hk⟩ := FourBlockCore.augment G n pS hGcover x hx
      exact (hGno k hk).elim

theorem complete_three_color_hasCM
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (hsize : Fintype.card V = 4 * m + 1)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) :
    ∃ k, HasCM (c k) m := by
  classical
  by_contra! hno
  have hnoLarger : ∀ k, ¬ HasCM (c k) (m + 1) := by
    rintro k ⟨M, hM, hcard, hcon⟩
    exact hno k ⟨M, hM, by omega, hcon⟩
  obtain ⟨p⟩ := finite_connected_matching_classification m c hsize hcover hnoLarger
  have hYW : Disjoint p.Y p.W :=
    p.disjointSides.mono Finset.subset_union_right Finset.subset_union_right
  have hW : m ≤ p.W.card := by have hz := p.cardZ; have hzw := p.cardZW; omega
  exact hno (p.colors 0) (HasCM.of_complete_join (c (p.colors 0)) p.Y p.W m
    hYW p.cardY.ge hW p.redYW)

theorem complete_three_color_hasCM_of_card_le
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V) (m : ℕ)
    (hsize : 4 * m + 1 ≤ Fintype.card V)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v) :
    ∃ k, HasCM (c k) m := by
  classical
  obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq
    (show 4 * m + 1 ≤ (Finset.univ : Finset V).card by simpa using hsize)
  let d : Fin 3 → SimpleGraph T := fun i => (c i).induce (T : Set V)
  have hTsize : Fintype.card T = 4 * m + 1 := by simpa using hTcard
  have hTcover : ∀ a b : T, a ≠ b → ∃ k, (d k).Adj a b := by
    intro a b hab
    exact hcover a b (Subtype.val_injective.ne hab)
  obtain ⟨k, hk⟩ := complete_three_color_hasCM d m hTsize hTcover
  exact ⟨k, hk.map (Embedding.induce _).toHom Subtype.val_injective⟩


end MatchingStability

end WholeModule31


/- Source module: LargeMissingCut.lean -/
section WholeModule32
/-!
Repeated essential-vertex deletion gives a large cut missing one color.
This quantitative step uses the complete finite connected-matching theorem,
with no regularity or asymptotic assumption. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

universe u

/-- Two disjoint large vertex sets with no graph edge between them. -/
def LargeMissingCut {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ 2 * r ≤ A.card ∧ 2 * r ≤ B.card ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem exists_vertex_killing_CM_of_unique_component
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) (hm : 1 ≤ m)
    (hno : ¬ HasCM G (m + 1))
    (hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      2 * m + 2 ≤ C.supp.ncard)
    (hunique : ∀ C D : G.ConnectedComponent, HasCM C.toSimpleGraph m →
      HasCM D.toSimpleGraph m → C = D) :
    ∃ v : V, ¬ HasCM (G.induce ({v}ᶜ : Set V)) m := by
  classical
  by_cases hCM : HasCM G m
  swap
  · refine ⟨v₀, fun h => hCM (h.map (Embedding.induce _).toHom Subtype.val_injective)⟩
  obtain ⟨C, hC⟩ := hCM.exists_component hm
  have hCsize : 2 * m + 2 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    change 2 * m + 2 ≤ Nat.card C.supp
    simpa only [Nat.card_coe_set_eq] using hlarge C hC
  have hCno : ¬ HasCM C.toSimpleGraph (m + 1) := fun h =>
    hno (h.map C.toSimpleGraph_hom Subtype.val_injective)
  obtain ⟨v, hv⟩ := exists_essential_vertex_of_no_larger_CM C.toSimpleGraph
    C.connected_toSimpleGraph m hCsize hCno
  refine ⟨v, ?_⟩
  rintro ⟨M, hM, hMsize, hMcon⟩
  let f : (G.induce ({(v : V)}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  let N := M.map f
  have hN : N.IsMatching := hM.map f Subtype.val_injective
  have hNv : N.verts = Subtype.val '' M.verts := rfl
  have hNsize : 2 * m ≤ N.verts.ncard := by
    rw [hNv, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hMsize
  have hNcon : ∀ u ∈ N.verts, ∀ w ∈ N.verts, G.Reachable u w := by
    simp only [hNv, Set.mem_image]
    rintro u ⟨u', hu', rfl⟩ w ⟨w', hw', rfl⟩
    exact (hMcon u' hu' w' hw').map f
  have hvNot : (v : V) ∉ N.verts := by
    rw [hNv]
    rintro ⟨w, _, hw⟩
    exact w.property hw
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.verts.ncard ≠ 0)
  let D := G.connectedComponentMk u
  have hND : N.verts ⊆ D.supp := by
    intro w hw
    exact ConnectedComponent.sound (hNcon w hw u hu)
  obtain ⟨N_D, hN_D, _, hN_Dcard⟩ := matching_induce_with_verts G N hN D.supp hND
  have hD : HasCM D.toSimpleGraph m :=
    HasCM.of_preconnected D.connected_toSimpleGraph.preconnected N_D hN_D
      (by simpa only [hN_Dcard] using hNsize)
  have hDC : D = C := hunique D C hD hC
  have hNC : N.verts ⊆ C.supp := hDC ▸ hND
  obtain ⟨N_C, hN_C, hN_Cverts, hN_Ccard⟩ := matching_induce_with_verts G N hN C.supp hNC
  have hvC := hv N_C hN_C (by simpa only [hN_Ccard] using hNsize)
  rw [hN_Cverts] at hvC
  exact hvNot hvC


theorem LargeMissingCut.map
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (h : LargeMissingCut G r) (f : G ↪g H) : LargeMissingCut H r := by
  classical
  obtain ⟨A, B, hAB, hA, hB, hno⟩ := h
  refine ⟨A.map f.toEmbedding, B.map f.toEmbedding, ?_, by simpa using hA,
    by simpa using hB, ?_⟩
  · simpa using hAB
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact hno a' ha' b' hb' (f.map_rel_iff.mp hab)

theorem component_size_of_CM
    {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (C : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph t) :
    2 * t ≤ C.supp.ncard := by
  obtain ⟨M, _, hMsize, _⟩ := hC
  have hbound := Set.ncard_le_card M.verts
  change M.verts.ncard ≤ Nat.card C.supp at hbound
  simp only [Nat.card_coe_set_eq] at hbound
  omega

theorem component_unique_of_no_large_missing_cut
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (hrt : r ≤ t)
    (hnoCut : ¬ LargeMissingCut G r)
    (C D : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph t)
    (hD : HasCM D.toSimpleGraph t) : C = D := by
  classical
  by_contra hne
  have hdisj : Disjoint C.supp D.supp := pairwise_disjoint_supp_connectedComponent G hne
  have hCsize := component_size_of_CM G t C hC
  have hDsize := component_size_of_CM G t D hD
  apply hnoCut
  refine ⟨C.supp.toFinset, D.supp.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa using hdisj
  · simpa only [← Set.ncard_eq_toFinset_card'] using (by omega : 2 * r ≤ C.supp.ncard)
  · simpa only [← Set.ncard_eq_toFinset_card'] using (by omega : 2 * r ≤ D.supp.ncard)
  · intro a ha b hb hab
    have hbC := C.mem_supp_of_adj_mem_supp (by simpa using ha) hab
    exact Set.disjoint_left.mp hdisj hbC (by simpa using hb)

theorem component_large_of_no_large_missing_cut
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (hrt : r ≤ t)
    (hsize : 2 * r + 2 * (t + 1) ≤ Fintype.card V + 1)
    (hnoCut : ¬ LargeMissingCut G r)
    (C : G.ConnectedComponent) (hC : HasCM C.toSimpleGraph t) :
    2 * t + 2 ≤ C.supp.ncard := by
  classical
  by_contra! hsmall
  have hlower := component_size_of_CM G t C hC
  let A := C.supp.toFinset
  have hAcard : A.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' _).symm
  apply hnoCut
  refine ⟨A, Finset.univ \ A, disjoint_sdiff_self_right, by omega, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · intro a ha b hb hab
    have hbC := C.mem_supp_of_adj_mem_supp (by simpa [A] using ha) hab
    exact (Finset.mem_sdiff.mp hb).2 (by simpa [A] using hbC)


end MatchingStability

end WholeModule32


/- Source module: RepeatedCMDeletion.lean -/
section WholeModule33
/-!
Independent essential-vertex deletions in the three colors produce a large
two-color cut. The exact loss is three times the matching-threshold gap.
Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

universe u

theorem delete_to_lower_CM_threshold (r : ℕ) (hr : 1 ≤ r) (s : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      r ≤ s → 2 * r + 2 * s ≤ Fintype.card V + 1 →
      ¬ HasCM G s → ¬ LargeMissingCut G r →
      ∃ D : Finset V, D.card ≤ s - r ∧
        ¬ HasCM (G.induce ((D : Set V)ᶜ)) r := by
  induction s with
  | zero =>
    intro V _ _ G hrs
    omega
  | succ t ih =>
    intro V _ _ G hrs hsize hno hnoCut
    classical
    by_cases hrt : r ≤ t
    · have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hlarge : ∀ C : G.ConnectedComponent, HasCM C.toSimpleGraph t →
          2 * t + 2 ≤ C.supp.ncard :=
        component_large_of_no_large_missing_cut G r t hrt hsize hnoCut
      have hunique : ∀ C D : G.ConnectedComponent, HasCM C.toSimpleGraph t →
          HasCM D.toSimpleGraph t → C = D :=
        component_unique_of_no_large_missing_cut G r t hrt hnoCut
      obtain ⟨v, hv⟩ := exists_vertex_killing_CM_of_unique_component G v₀ t
        (by omega) hno hlarge hunique
      let S : Set V := ({v} : Set V)ᶜ
      let H := G.induce S
      have hScard : Fintype.card S + 1 = Fintype.card V := by
        have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
        have hs : S.ncard = Fintype.card S := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp only [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
        change 1 + S.ncard = Fintype.card V at hsum
        omega
      have hHsize : 2 * r + 2 * t ≤ Fintype.card S + 1 := by omega
      have hHnoCut : ¬ LargeMissingCut H r := fun h =>
        hnoCut (h.map (Embedding.induce S))
      obtain ⟨D', hD'card, hD'no⟩ := ih H hrt hHsize hv hHnoCut
      let D : Finset V := insert v (D'.map (Function.Embedding.subtype S))
      have hvNot : v ∉ D'.map (Function.Embedding.subtype S) := by
        rintro h
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
        exact x.property hx
      have hDcard : D.card ≤ t + 1 - r := by
        have hc : D.card = D'.card + 1 := by
          simp only [D, Finset.card_insert_of_notMem hvNot, Finset.card_map]
        omega
      refine ⟨D, hDcard, ?_⟩
      intro hCM
      have hNotV : ∀ x : ↥((D : Set V)ᶜ), (x : V) ≠ v := by
        intro x hx
        exact x.property (by simp [D, hx])
      let g : ↥((D : Set V)ᶜ) → S := fun x => ⟨x, hNotV x⟩
      have hg : ∀ x : ↥((D : Set V)ᶜ), g x ∉ D' := by
        intro x hx
        apply x.property
        apply Finset.mem_insert_of_mem
        exact Finset.mem_map.mpr ⟨g x, hx, rfl⟩
      let f : (G.induce ((D : Set V)ᶜ)) →g (H.induce ((D' : Set S)ᶜ)) := {
        toFun := fun x => ⟨g x, hg x⟩
        map_rel' := fun h => h }
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z : ↥((D' : Set S)ᶜ) => z.val.val) hxy
      exact hD'no (hCM.map f hf)
    · have heq : r = t + 1 := by omega
      refine ⟨∅, by simp, ?_⟩
      intro h
      exact hno (heq ▸ h.map (Embedding.induce _).toHom Subtype.val_injective)

theorem large_missing_cut_of_complete_three_color
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsize : 3 * s + r + 1 ≤ Fintype.card V)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ k, LargeMissingCut (c k) r := by
  classical
  by_contra! hnoCut
  have hsize' : 2 * r + 2 * s ≤ Fintype.card V + 1 := by omega
  have hdel : ∀ k, ∃ D : Finset V, D.card ≤ s - r ∧
      ¬ HasCM ((c k).induce ((D : Set V)ᶜ)) r := by
    intro k
    exact delete_to_lower_CM_threshold r hr s (c k) hrs hsize' (hno k) (hnoCut k)
  choose D hDcard hDno using hdel
  let E := (D 0 ∪ D 1) ∪ D 2
  have hEcard : E.card ≤ 3 * (s - r) := by
    have h01 := Finset.card_union_le (D 0) (D 1)
    have h012 := Finset.card_union_le (D 0 ∪ D 1) (D 2)
    have h0 := hDcard 0
    have h1 := hDcard 1
    have h2 := hDcard 2
    change (D 0 ∪ D 1 ∪ D 2).card ≤ 3 * (s - r)
    omega
  have hDE : ∀ k, D k ⊆ E := by
    intro k
    fin_cases k
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  let T : Set V := (E : Set V)ᶜ
  let d : Fin 3 → SimpleGraph T := fun k => (c k).induce T
  have hTcard : 4 * r + 1 ≤ Fintype.card T := by
    have hsum := Set.ncard_add_ncard_compl (E : Set V)
    have ht : T.ncard = Fintype.card T := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
    change E.card + T.ncard = Fintype.card V at hsum
    omega
  have hdcover : ∀ u v : T, u ≠ v → ∃ k, (d k).Adj u v := by
    intro u v huv
    exact hcover u v (Subtype.val_injective.ne huv)
  obtain ⟨k, hk⟩ := complete_three_color_hasCM_of_card_le d r hTcard hdcover
  have hTD : T ⊆ ((D k : Set V)ᶜ) := by
    intro x hx hxD
    exact hx (hDE k hxD)
  exact hDno k (hk.map ((c k).induceHomOfLE hTD).toHom
    ((c k).induceHomOfLE hTD).injective)

theorem quantitative_large_missing_cut
    {V : Type u} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hsize : Fintype.card V = 4 * m)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    ∃ k, LargeMissingCut (c k) (m - 4 * h) := by
  apply large_missing_cut_of_complete_three_color c (m - 4 * h) (m + h)
    (by omega) (by omega) (by omega) hcover hno


end MatchingStability

end WholeModule33


/- Source module: QuantitativeBipartiteCore.lean -/
section WholeModule34
/-!
Output structures and normalization of the quantitative two-colour bipartite
classification. New proofs: @fqlx, following the quantitative complete-graph
stability argument recorded in finite_matching_stability_blueprint.md.
-/

open SimpleGraph Finset

namespace MatchingStability

def ExclusiveJoin {V : Type*} (R B : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∧ ¬ B.Adj x y

theorem ExclusiveJoin.symm {V : Type*} {R B : SimpleGraph V} {X Y : Finset V}
    (h : ExclusiveJoin R B X Y) : ExclusiveJoin R B Y X := by
  intro y hy x hx
  exact ⟨(h x hx y hy).1.symm,fun hxy => (h x hx y hy).2 hxy.symm⟩

structure TwoColourRectangle {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r : ℕ) where
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointZW : Disjoint Z W
  disjointSides : Disjoint (X∪Y) (Z∪W)
  cardXY : X.card+Y.card=2*r
  cardZW : Z.card+W.card=2*r
  nonemptyX : X.Nonempty
  nonemptyY : Y.Nonempty
  nonemptyZ : Z.Nonempty
  nonemptyW : W.Nonempty
  redXZ : ExclusiveJoin R B X Z
  redYW : ExclusiveJoin R B Y W
  blueXW : ExclusiveJoin B R X W
  blueYZ : ExclusiveJoin B R Y Z

def TwoColourRectangle.transpose
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r : ℕ}
    (p : TwoColourRectangle R B r) : TwoColourRectangle R B r where
  X := p.Z
  Y := p.W
  Z := p.X
  W := p.Y
  disjointXY := p.disjointZW
  disjointZW := p.disjointXY
  disjointSides := p.disjointSides.symm
  cardXY := p.cardZW
  cardZW := p.cardXY
  nonemptyX := p.nonemptyZ
  nonemptyY := p.nonemptyW
  nonemptyZ := p.nonemptyX
  nonemptyW := p.nonemptyY
  redXZ := p.redXZ.symm
  redYW := p.redYW.symm
  blueXW := p.blueYZ.symm
  blueYZ := p.blueXW.symm

def TwoColourRectangle.switch
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r : ℕ}
    (p : TwoColourRectangle R B r) : TwoColourRectangle R B r where
  X := p.Y
  Y := p.X
  Z := p.W
  W := p.Z
  disjointXY := p.disjointXY.symm
  disjointZW := p.disjointZW.symm
  disjointSides := by simpa only [union_comm] using p.disjointSides
  cardXY := by rw [add_comm]; exact p.cardXY
  cardZW := by rw [add_comm]; exact p.cardZW
  nonemptyX := p.nonemptyY
  nonemptyY := p.nonemptyX
  nonemptyZ := p.nonemptyW
  nonemptyW := p.nonemptyZ
  redXZ := p.redYW
  redYW := p.redXZ
  blueXW := p.blueYZ
  blueYZ := p.blueXW

structure QuantitativeRectangle {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r s : ℕ) extends TwoColourRectangle R B r where
  lowerX : 2*r+1-s ≤ X.card
  upperX : X.card ≤ s-1
  lowerY : 2*r+1-s ≤ Y.card
  upperY : Y.card ≤ s-1
  orderedZW : Z.card ≤ W.card

structure QuantitativeStrip {V : Type*} [DecidableEq V]
    (R B : SimpleGraph V) (r s : ℕ) where
  X : Finset V
  Y : Finset V
  W : Finset V
  disjointXY : Disjoint X Y
  disjointXW : Disjoint X W
  disjointYW : Disjoint Y W
  lowerX : 2*r+1-s ≤ X.card
  upperX : X.card ≤ s-1
  lowerY : 2*r+1-s ≤ Y.card
  upperY : Y.card ≤ s-1
  lowerW : 2*(2*r+1-s) ≤ W.card
  redXW : ExclusiveJoin R B X W
  blueYW : ExclusiveJoin B R Y W

def QuantitativeStrip.swapColours
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {r s : ℕ}
    (p : QuantitativeStrip B R r s) : QuantitativeStrip R B r s where
  X := p.Y
  Y := p.X
  W := p.W
  disjointXY := p.disjointXY.symm
  disjointXW := p.disjointYW
  disjointYW := p.disjointXW
  lowerX := p.lowerY
  upperX := p.upperY
  lowerY := p.lowerX
  upperY := p.upperX
  lowerW := p.lowerW
  redXW := p.blueYW
  blueYW := p.redXW

theorem TwoColourRectangle.quantitative
    {V : Type*} [Fintype V] [DecidableEq V] {R B : SimpleGraph V} {r s : ℕ}
    (hs : 1 ≤ s) (p : TwoColourRectangle R B r)
    (hR : ¬ HasCM R s) (hB : ¬ HasCM B s) :
    Nonempty (QuantitativeRectangle R B r s) := by
  have hxz : Disjoint p.X p.Z := p.disjointSides.mono subset_union_left subset_union_left
  have hxw : Disjoint p.X p.W := p.disjointSides.mono subset_union_left subset_union_right
  have hyz : Disjoint p.Y p.Z := p.disjointSides.mono subset_union_right subset_union_left
  have hyw : Disjoint p.Y p.W := p.disjointSides.mono subset_union_right subset_union_right
  have hsmall : ∃ q : TwoColourRectangle R B r, q.X.card ≤ s-1 ∧ q.Y.card ≤ s-1 := by
    by_cases hx : p.X.card ≤ s-1
    · by_cases hy : p.Y.card ≤ s-1
      · exact ⟨p,hx,hy⟩
      · have hybig : s ≤ p.Y.card := by omega
        have hz : p.Z.card ≤ s-1 := by
          by_contra! hn
          exact hB (HasCM.of_complete_join B p.Y p.Z s hyz hybig (by omega)
            (fun y hy z hz => (p.blueYZ y hy z hz).1))
        have hw : p.W.card ≤ s-1 := by
          by_contra! hn
          exact hR (HasCM.of_complete_join R p.Y p.W s hyw hybig (by omega)
            (fun y hy w hw => (p.redYW y hy w hw).1))
        exact ⟨p.transpose,hz,hw⟩
    · have hxbig : s ≤ p.X.card := by omega
      have hz : p.Z.card ≤ s-1 := by
        by_contra! hn
        exact hR (HasCM.of_complete_join R p.X p.Z s hxz hxbig (by omega)
          (fun x hx z hz => (p.redXZ x hx z hz).1))
      have hw : p.W.card ≤ s-1 := by
        by_contra! hn
        exact hB (HasCM.of_complete_join B p.X p.W s hxw hxbig (by omega)
          (fun x hx w hw => (p.blueXW x hx w hw).1))
      exact ⟨p.transpose,hz,hw⟩
  obtain ⟨q,hx,hy⟩ := hsmall
  have hsum := q.cardXY
  have hlx : 2*r+1-s ≤ q.X.card := by omega
  have hly : 2*r+1-s ≤ q.Y.card := by omega
  by_cases horder : q.Z.card ≤ q.W.card
  · exact ⟨{
      toTwoColourRectangle := q
      lowerX := hlx
      upperX := hx
      lowerY := hly
      upperY := hy
      orderedZW := horder }⟩
  · exact ⟨{
      toTwoColourRectangle := q.switch
      lowerX := hly
      upperX := hy
      lowerY := hlx
      upperY := hx
      orderedZW := le_of_not_ge horder }⟩

end MatchingStability

end WholeModule34


/- Source module: BipartiteMatchingAppend.lean -/
section WholeModule35
/-!
Append an arbitrary bipartite matching to a complete join while preserving
connectedness. This supplies the second König-cover step in quantitative
two-colour bipartite stability. New proof: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem HasCM.of_bipartite_family_and_complete_join
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y D : Finset V) (P : Finset (V×V))
    (hXY : Disjoint X Y) (hXD : Disjoint X D) (hYD : Disjoint Y D)
    (hY : Y.Nonempty)
    (hP : ∀ e ∈ P, e.1 ∈ X ∧ e.2 ∈ D ∧ G.Adj e.1 e.2)
    (huniq : ∀ p ∈ P, ∀ q ∈ P, p.1=q.1 ∨ p.2=q.2 → p=q)
    (hjoin : ∀ y ∈ Y, ∀ d ∈ D, G.Adj y d)
    (hsize : Y.card+P.card ≤ D.card) :
    HasCM G (Y.card+P.card) := by
  classical
  let T := P.image Prod.snd
  have hTD : T ⊆ D := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (hP p hp).2.1
  have hTcard : T.card = P.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    exact huniq p hp q hq (Or.inr he)
  have hDminus : Y.card ≤ (D\T).card := by
    rw [card_sdiff_of_subset hTD,hTcard]
    omega
  obtain ⟨M,hM,hMsize,hMsub,hMr⟩ := matching_in_complete_join G Y (D\T) Y.card
    (hYD.mono_right sdiff_subset) le_rfl hDminus
    (fun y hy d hd => hjoin y hy d (mem_sdiff.mp hd).1)
  let left : P → V := fun p => p.val.1
  let right : P → V := fun p => p.val.2
  have hleft : Function.Injective left := by
    intro p q h
    exact Subtype.ext (huniq p p.property q q.property (Or.inl h))
  have hright : Function.Injective right := by
    intro p q h
    exact Subtype.ext (huniq p p.property q q.property (Or.inr h))
  have hends : ∀ p q, left p ≠ right q := by
    intro p q he
    apply Finset.disjoint_left.mp hXD (hP p p.property).1
    change left p ∈ D
    rw [he]
    exact (hP q q.property).2.1
  obtain ⟨N,hN,hNv,hNcard⟩ := matching_of_injective_endpoints G left right
    hleft hright hends (fun p => (hP p p.property).2.2)
  have hNsub : N.verts ⊆ (X : Set V) ∪ (T : Set V) := by
    intro v hv
    rw [hNv] at hv
    rcases hv with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact Or.inl (hP p p.property).1
    · exact Or.inr (mem_image.mpr ⟨p,p.property,rfl⟩)
  have hregions : Disjoint ((Y : Set V) ∪ ((D\T : Finset V) : Set V))
      ((X : Set V) ∪ (T : Set V)) := by
    rw [Set.disjoint_left]
    intro v hv hw
    rcases hv with hy | hd
    · rcases hw with hx | ht
      · exact Finset.disjoint_left.mp hXY hx hy
      · exact Finset.disjoint_left.mp hYD hy (hTD ht)
    · have hd' := mem_sdiff.mp hd
      rcases hw with hx | ht
      · exact Finset.disjoint_left.mp hXD hx hd'.1
      · exact hd'.2 ht
  obtain ⟨y,hy⟩ := hY
  have hNr : ∀ v ∈ N.verts, G.Reachable v y := by
    intro v hv
    rw [hNv] at hv
    rcases hv with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact (hP p p.property).2.2.reachable.trans
        (hjoin y hy (right p) (hP p p.property).2.1).symm.reachable
    · exact (hjoin y hy (right p) (hP p p.property).2.1).symm.reachable
  exact HasCM.of_two_matchings G M N hM hN (hregions.mono hMsub hNsub)
    Y.card P.card hMsize (by simpa only [Fintype.card_coe] using hNcard.ge)
    y y (fun v hv => hMr v hv y (Or.inl hy)) hNr Reachable.rfl

/-- A large complete join forces a small vertex cover for all extra blue
edges from a disjoint left class. The threshold is exactly `s-|Y|`. -/
theorem cover_extra_edges_beside_complete_join
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y D : Finset V) (s : ℕ)
    (hXY : Disjoint X Y) (hXD : Disjoint X D) (hYD : Disjoint Y D)
    (hY : Y.Nonempty) (hYsmall : Y.card < s) (hD : s ≤ D.card)
    (hjoin : ∀ y ∈ Y, ∀ d ∈ D, G.Adj y d) (hno : ¬ HasCM G s) :
    ∃ A ⊆ X, ∃ B ⊆ D, A.card+B.card < s-Y.card ∧
      ∀ x ∈ X, ∀ d ∈ D, G.Adj x d → x ∈ A ∨ d ∈ B := by
  classical
  let neighbors : V → Finset V := fun x => D.filter (G.Adj x)
  have hbound : ∀ P : Finset (V×V),
      (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ neighbors p.1) →
      (∀ p ∈ P, ∀ q ∈ P, p.1=q.1 ∨ p.2=q.2 → p=q) → P.card < s-Y.card := by
    intro P hP huniq
    by_contra! hlarge
    obtain ⟨Q,hQP,hQcard⟩ := exists_subset_card_eq hlarge
    have hQ : ∀ p ∈ Q, p.1 ∈ X ∧ p.2 ∈ D ∧ G.Adj p.1 p.2 := by
      intro p hp
      have hh := hP p (hQP hp)
      exact ⟨hh.1,(mem_filter.mp hh.2).1,(mem_filter.mp hh.2).2⟩
    have hsum : Y.card+Q.card=s := by omega
    have hcm := HasCM.of_bipartite_family_and_complete_join G X Y D Q
      hXY hXD hYD hY hQ
      (fun p hp q hq h => huniq p (hQP hp) q (hQP hq) h)
      hjoin (by omega)
    rw [hsum] at hcm
    exact hno hcm
  obtain ⟨A,hAX,B₀,hcover,hcard⟩ := finite_konig_cover X neighbors (s-Y.card) hbound
  refine ⟨A,hAX,B₀∩D,inter_subset_right,?_,?_⟩
  · have hh := card_le_card (inter_subset_left (s₁ := B₀) (s₂ := D))
    omega
  · intro x hx d hd hxd
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (mem_inter.mpr
        ⟨hcover x hx ha (mem_filter.mpr ⟨hd,hxd⟩),hd⟩)

end MatchingStability

end WholeModule35


/- Source module: QuantitativeBipartiteStrip.lean -/
section WholeModule36
/-!
The two König-cover argument for a quantitative bipartite strip. The coupled
cover bounds preserve the large right class: its size is at least twice the
lower bound on either left class. New proofs: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem quantitative_strip_of_oriented_cover
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D X E : Finset V) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r < s) (hcap : 3*s ≤ 4*r+2)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hXA : X ⊆ A) (hED : E ⊆ D)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hRedCover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d → a ∈ X ∨ d ∈ E)
    (hfirstSize : X.card+E.card < s) (hlarge : 2*r+1-s ≤ X.card)
    (hB : ¬ HasCM B s) : Nonempty (QuantitativeStrip R B r s) := by
  classical
  let Y := A\X
  let D₀ := D\E
  have hXle := card_le_card hXA
  have hEle := card_le_card hED
  have hYcard : Y.card=A.card-X.card := card_sdiff_of_subset hXA
  have hD₀card : D₀.card=D.card-E.card := card_sdiff_of_subset hED
  have hYlow : 2*r+1-s ≤ Y.card := by omega
  have hYhigh : Y.card < s := by omega
  have hYpos : Y.Nonempty := card_pos.mp (by omega)
  have hD₀large : s ≤ D₀.card := by omega
  have hXY : Disjoint X Y := disjoint_sdiff_self_right
  have hXD₀ : Disjoint X D₀ := hd.mono hXA sdiff_subset
  have hYD₀ : Disjoint Y D₀ := hd.mono sdiff_subset sdiff_subset
  have hBlue : ExclusiveJoin B R Y D₀ := by
    intro y hy d hd'
    have hy' := mem_sdiff.mp hy
    have hd'' := mem_sdiff.mp hd'
    have hnot : ¬ R.Adj y d := by
      intro h
      rcases hRedCover y hy'.1 d hd''.1 h with hx | he
      · exact hy'.2 hx
      · exact hd''.2 he
    exact ⟨(hcover y hy'.1 d hd''.1).resolve_left hnot,hnot⟩
  obtain ⟨P,hPX,Q,hQD₀,hsecondSize,hBlueCover⟩ :=
    cover_extra_edges_beside_complete_join B X Y D₀ s hXY hXD₀ hYD₀
      hYpos hYhigh hD₀large (fun y hy d hd => (hBlue y hy d hd).1) hB
  let X' := X\P
  let W := D₀\Q
  have hPle := card_le_card hPX
  have hQle := card_le_card hQD₀
  have hX'card : X'.card=X.card-P.card := card_sdiff_of_subset hPX
  have hWcard : W.card=D₀.card-Q.card := card_sdiff_of_subset hQD₀
  have hX'low : 2*r+1-s ≤ X'.card := by omega
  have hWhigh : 2*(2*r+1-s) ≤ W.card := by omega
  have hRed : ExclusiveJoin R B X' W := by
    intro x hx w hw
    have hx' := mem_sdiff.mp hx
    have hw' := mem_sdiff.mp hw
    have hnot : ¬ B.Adj x w := by
      intro h
      rcases hBlueCover x hx'.1 w hw'.1 h with hp | hq
      · exact hx'.2 hp
      · exact hw'.2 hq
    exact ⟨(hcover x (hXA hx'.1) w (mem_sdiff.mp hw'.1).1).resolve_right hnot,hnot⟩
  exact ⟨{
    X := X'
    Y := Y
    W := W
    disjointXY := hXY.mono_left sdiff_subset
    disjointXW := hXD₀.mono sdiff_subset sdiff_subset
    disjointYW := hYD₀.mono_right sdiff_subset
    lowerX := hX'low
    upperX := by omega
    lowerY := hYlow
    upperY := by omega
    lowerW := hWhigh
    redXW := hRed
    blueYW := fun y hy w hw => hBlue y hy w (mem_sdiff.mp hw).1 }⟩

/-- If all red matchings are small, two applications of König's theorem
produce the quantitative red/blue strip. -/
theorem quantitative_strip_of_ordinary_matching_bound
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r < s) (hcap : 3*s ≤ 4*r+2)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ∀ M : R.Subgraph, M.IsMatching → M.verts.ncard < 2*s)
    (hB : ¬ HasCM B s) : Nonempty (QuantitativeStrip R B r s) := by
  classical
  obtain ⟨X,hXA,E,hED,hsize,hRedCover⟩ := bipartite_vertex_cover R A D hd s hR
  by_cases hlarge : 2*r+1-s ≤ X.card
  · exact quantitative_strip_of_oriented_cover R B A D X E r s hr hrs hcap hd hA hD
      hXA hED hcover hRedCover hsize hlarge hB
  · have hElarge : 2*r+1-s ≤ E.card := by
      by_contra hn
      have hXle := card_le_card hXA
      have hEle := card_le_card hED
      have hAXcard := card_sdiff_of_subset hXA
      have hDEcard := card_sdiff_of_subset hED
      apply hB
      apply HasCM.of_complete_join B (A\X) (D\E) s
        (hd.mono sdiff_subset sdiff_subset) (by omega) (by omega)
      intro a ha d hd'
      have ha' := mem_sdiff.mp ha
      have hd'' := mem_sdiff.mp hd'
      apply (hcover a ha'.1 d hd''.1).resolve_left
      intro h
      rcases hRedCover a ha'.1 d hd''.1 h with hx | he
      · exact ha'.2 hx
      · exact hd''.2 he
    apply quantitative_strip_of_oriented_cover R B D A E X r s hr hrs hcap
      hd.symm hD hA hED hXA
    · intro d hd' a ha
      exact (hcover a ha d hd').imp Adj.symm Adj.symm
    · intro d hd' a ha h
      exact (hRedCover a ha d hd' h.symm).symm
    · omega
    · exact hElarge
    · exact hB

end MatchingStability

end WholeModule36


/- Source module: QuantitativeBipartiteClassification.lean -/
section WholeModule37
/-!
Quantitative two-colour bipartite classification: an exact nonempty rectangle
or a large exclusive red/blue strip. The label split reuses the proved
BipartiteExactClassification argument; the quantitative normalization and
double-cover branch are new. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem two_colour_rectangle_of_component_witnesses
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r : ℕ)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (a₀ a₁ d₀ d₁ : V) (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D)
    (hb₀ : B.Adj a₀ d₀) (hb₁ : B.Adj a₁ d₁)
    (hbne : B.connectedComponentMk a₀ ≠ B.connectedComponentMk a₁)
    (hrvary : ∃ a ∈ A, ∃ a' ∈ A,
      R.connectedComponentMk a ≠ R.connectedComponentMk a') :
    Nonempty (TwoColourRectangle R B r) := by
  classical
  have hc : ∀ a : A, ∀ d : D,
      R.connectedComponentMk a = R.connectedComponentMk d ∨
      B.connectedComponentMk a = B.connectedComponentMk d := by
    intro a d
    rcases hcover a a.property d d.property with h | h
    · exact Or.inl (ConnectedComponent.sound h.reachable)
    · exact Or.inr (ConnectedComponent.sound h.reachable)
  obtain ⟨hrne, hLeft, hRight⟩ := bipartite_component_rectangle
    (fun a : A => R.connectedComponentMk a) (fun d : D => R.connectedComponentMk d)
    (fun a : A => B.connectedComponentMk a) (fun d : D => B.connectedComponentMk d)
    hc ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
    (ConnectedComponent.sound hb₀.reachable) (ConnectedComponent.sound hb₁.reachable) hbne
    (by obtain ⟨a, ha, a', ha', h⟩ := hrvary; exact ⟨⟨a, ha⟩, ⟨a', ha'⟩, h⟩)
  let X := A.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Y := A \ X
  let W := D.filter (fun x => B.connectedComponentMk x = B.connectedComponentMk a₀)
  let Z := D \ W
  have hXA : X ⊆ A := Finset.filter_subset _ _
  have hYA : Y ⊆ A := Finset.sdiff_subset
  have hWD : W ⊆ D := Finset.filter_subset _ _
  have hZD : Z ⊆ D := Finset.sdiff_subset
  have hXlabels : ∀ x ∈ X, R.connectedComponentMk x = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk x = B.connectedComponentMk a₀ := by
    intro x hx
    rcases hLeft ⟨x, hXA hx⟩ with h | h
    · exact h
    · exact (hbne ((Finset.mem_filter.mp hx).2.symm.trans h.2)).elim
  have hYlabels : ∀ y ∈ Y, R.connectedComponentMk y = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk y = B.connectedComponentMk a₁ := by
    intro y hy
    rcases hLeft ⟨y, hYA hy⟩ with h | h
    · exact ((Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hYA hy, h.2⟩)).elim
    · exact h
  have hWlabels : ∀ w ∈ W, R.connectedComponentMk w = R.connectedComponentMk a₁ ∧
      B.connectedComponentMk w = B.connectedComponentMk a₀ := by
    intro w hw
    rcases hRight ⟨w, hWD hw⟩ with h | h
    · exact h
    · exact (hbne ((Finset.mem_filter.mp hw).2.symm.trans h.2)).elim
  have hZlabels : ∀ z ∈ Z, R.connectedComponentMk z = R.connectedComponentMk a₀ ∧
      B.connectedComponentMk z = B.connectedComponentMk a₁ := by
    intro z hz
    rcases hRight ⟨z, hZD hz⟩ with h | h
    · exact ((Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hZD hz, h.2⟩)).elim
    · exact h
  have hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z ∧ ¬ B.Adj x z := by
    intro x hx z hz
    apply edge_of_component_ne (hcover x (hXA hx) z (hZD hz))
    rw [(hXlabels x hx).2, (hZlabels z hz).2]
    exact hbne
  have hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w ∧ ¬ B.Adj y w := by
    intro y hy w hw
    apply edge_of_component_ne (hcover y (hYA hy) w (hWD hw))
    rw [(hYlabels y hy).2, (hWlabels w hw).2]
    exact hbne.symm
  have hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w ∧ ¬ R.Adj x w := by
    intro x hx w hw
    apply edge_of_component_ne (hcover x (hXA hx) w (hWD hw)).symm
    rw [(hXlabels x hx).1, (hWlabels w hw).1]
    exact hrne
  have hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z ∧ ¬ R.Adj y z := by
    intro y hy z hz
    apply edge_of_component_ne (hcover y (hYA hy) z (hZD hz)).symm
    rw [(hYlabels y hy).1, (hZlabels z hz).1]
    exact hrne.symm
  exact ⟨{
    X := X
    Y := Y
    Z := Z
    W := W
    disjointXY := disjoint_sdiff_self_right
    disjointZW := disjoint_sdiff_self_left
    disjointSides := by
      change Disjoint (X∪(A\X)) ((D\W)∪W)
      rw [union_sdiff_of_subset hXA,sdiff_union_of_subset hWD]
      exact hd
    cardXY := by
      have hh := card_sdiff_of_subset hXA
      have hx := card_le_card hXA
      change X.card+(A\X).card=2*r
      omega
    cardZW := by
      have hh := card_sdiff_of_subset hWD
      have hw := card_le_card hWD
      change (D\W).card+W.card=2*r
      omega
    nonemptyX := ⟨a₀,mem_filter.mpr ⟨ha₀,rfl⟩⟩
    nonemptyY := ⟨a₁,mem_sdiff.mpr ⟨ha₁,fun hx => hbne (mem_filter.mp hx).2.symm⟩⟩
    nonemptyZ := ⟨d₁,mem_sdiff.mpr ⟨hd₁,fun hw => hbne
      ((mem_filter.mp hw).2.symm.trans (ConnectedComponent.sound hb₁.reachable).symm)⟩⟩
    nonemptyW := ⟨d₀,mem_filter.mpr ⟨hd₀,(ConnectedComponent.sound hb₀.reachable).symm⟩⟩
    redXZ := hRXZ
    redYW := hRYW
    blueXW := hBXW
    blueYZ := hBYZ }⟩

/-- Two-colour stability on a complete balanced bipartite graph.  The
matching threshold is slightly larger than half a side; all conclusions
retain exclusive colours, even when the input is a multicolouring. -/
theorem quantitative_bipartite_classification
    {V : Type*} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    (A D : Finset V) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r < s) (hcap : 3*s ≤ 4*r+2)
    (hd : Disjoint A D) (hA : A.card=2*r) (hD : D.card=2*r)
    (hRbip : R.IsBipartiteWith (A : Set V) (D : Set V))
    (hBbip : B.IsBipartiteWith (A : Set V) (D : Set V))
    (hcover : ∀ a ∈ A, ∀ d ∈ D, R.Adj a d ∨ B.Adj a d)
    (hR : ¬ HasCM R s) (hB : ¬ HasCM B s) :
    Nonempty (QuantitativeRectangle R B r s) ∨
      Nonempty (QuantitativeStrip R B r s) := by
  classical
  obtain ⟨v₀,_⟩ := card_pos.mp (by omega : 0 < D.card)
  rcases bipartite_components_dichotomy R A D v₀ hRbip with hOneR | hTwoR
  · obtain ⟨C,hC⟩ := hOneR
    exact Or.inr (quantitative_strip_of_ordinary_matching_bound R B A D r s hr hrs hcap
      hd hA hD hcover (matching_bound_of_edges_in_one_component s hR C hC) hB)
  · rcases bipartite_components_dichotomy B A D v₀ hBbip with hOneB | hTwoB
    · obtain ⟨C,hC⟩ := hOneB
      obtain ⟨p⟩ := quantitative_strip_of_ordinary_matching_bound B R A D r s hr hrs hcap
        hd hA hD (fun a ha d hd => (hcover a ha d hd).symm)
        (matching_bound_of_edges_in_one_component s hB C hC) hR
      exact Or.inr ⟨p.swapColours⟩
    · obtain ⟨a₀,ha₀,d₀,hd₀,a₁,ha₁,d₁,hd₁,hb₀,hb₁,hbne⟩ := hTwoB
      obtain ⟨a,ha,d,hd',a',ha',d',hd'',_,_,hrne⟩ := hTwoR
      obtain ⟨p⟩ := two_colour_rectangle_of_component_witnesses R B A D r hd hA hD hcover
        a₀ a₁ d₀ d₁ ha₀ ha₁ hd₀ hd₁ hb₀ hb₁ hbne ⟨a,ha,a',ha',hrne⟩
      exact Or.inl (p.quantitative (by omega) hR hB)

end MatchingStability

end WholeModule37


/- Source module: RectangleThirdColour.lean -/
section WholeModule38
/-!
Forcing the third colour on the two remaining joins of a two-colour rectangle.
Every forbidden extra edge would connect two disjoint complete-join matchings.
Credit: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem rectangle_third_colour
    {V : Type*} [Fintype V] [DecidableEq V] (R B G : SimpleGraph V)
    (X Y Z W : Finset V) (s : ℕ)
    (hXY : Disjoint X Y) (hZW : Disjoint Z W)
    (hSides : Disjoint (X ∪ Y) (Z ∪ W))
    (hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z)
    (hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w)
    (hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w)
    (hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z)
    (hRsize : s ≤ min X.card Z.card + min Y.card W.card)
    (hBsize : s ≤ min X.card W.card + min Y.card Z.card)
    (hcover : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R s) (hnoB : ¬ HasCM B s) :
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y) ∧
    (∀ z ∈ Z, ∀ w ∈ W, G.Adj z w ∧ ¬ R.Adj z w ∧ ¬ B.Adj z w) := by
  have hXZ : Disjoint X Z := hSides.mono Finset.subset_union_left Finset.subset_union_left
  have hXW : Disjoint X W := hSides.mono Finset.subset_union_left Finset.subset_union_right
  have hYZ : Disjoint Y Z := hSides.mono Finset.subset_union_right Finset.subset_union_left
  have hYW : Disjoint Y W := hSides.mono Finset.subset_union_right Finset.subset_union_right
  have hRedRegions : Disjoint ((X : Set V) ∪ (Z : Set V)) ((Y : Set V) ∪ (W : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXW hu hu'
    · exact Finset.disjoint_left.mp hYZ hu' hu
    · exact Finset.disjoint_left.mp hZW hu hu'
  have hBlueRegions : Disjoint ((X : Set V) ∪ (W : Set V)) ((Y : Set V) ∪ (Z : Set V)) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact Finset.disjoint_left.mp hXY hu hu'
    · exact Finset.disjoint_left.mp hXZ hu hu'
    · exact Finset.disjoint_left.mp hYW hu' hu
    · exact Finset.disjoint_left.mp hZW hu' hu
  have hNoRed : ∀ u ∈ (X : Set V) ∪ (Z : Set V),
      ∀ v ∈ (Y : Set V) ∪ (W : Set V), ¬ R.Adj u v := by
    intro u hu v hv huv
    obtain ⟨M,hM,hcard,hcon⟩ := HasCM.of_bridged_complete_joins R X Z Y W
      (min X.card Z.card) (min Y.card W.card) hXZ hYW hRedRegions
      (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
      hRXZ hRYW u v hu hv huv
    exact hnoR ⟨M,hM,by omega,hcon⟩
  have hNoBlue : ∀ u ∈ (X : Set V) ∪ (W : Set V),
      ∀ v ∈ (Y : Set V) ∪ (Z : Set V), ¬ B.Adj u v := by
    intro u hu v hv huv
    obtain ⟨M,hM,hcard,hcon⟩ := HasCM.of_bridged_complete_joins B X W Y Z
      (min X.card W.card) (min Y.card Z.card) hXW hYZ hBlueRegions
      (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _)
      hBXW hBYZ u v hu hv huv
    exact hnoB ⟨M,hM,by omega,hcon⟩
  constructor
  · intro x hx y hy
    have hr := hNoRed x (Or.inl hx) y (Or.inl hy)
    have hb := hNoBlue x (Or.inl hx) y (Or.inl hy)
    have hne : x ≠ y := fun he => Finset.disjoint_left.mp hXY hx (he.symm ▸ hy)
    exact ⟨((hcover x y hne).resolve_left hr).resolve_left hb,hr,hb⟩
  · intro z hz w hw
    have hr := hNoRed z (Or.inr hz) w (Or.inr hw)
    have hb : ¬ B.Adj z w := fun h => hNoBlue w (Or.inr hw) z (Or.inr hz) h.symm
    have hne : z ≠ w := fun he => Finset.disjoint_left.mp hZW hz (he.symm ▸ hw)
    exact ⟨((hcover z w hne).resolve_left hr).resolve_left hb,hr,hb⟩

theorem rectangle_third_colour_quantitative
    {V : Type*} [Fintype V] [DecidableEq V] (R B G : SimpleGraph V)
    (X Y Z W : Finset V) (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXY : Disjoint X Y) (hZW : Disjoint Z W)
    (hSides : Disjoint (X ∪ Y) (Z ∪ W))
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hZWcard : Z.card + W.card = 2 * (m - 4 * h))
    (hZWorder : Z.card ≤ W.card) (hZlower : 10 * h - 1 ≤ Z.card)
    (hRXZ : ∀ x ∈ X, ∀ z ∈ Z, R.Adj x z)
    (hRYW : ∀ y ∈ Y, ∀ w ∈ W, R.Adj y w)
    (hBXW : ∀ x ∈ X, ∀ w ∈ W, B.Adj x w)
    (hBYZ : ∀ y ∈ Y, ∀ z ∈ Z, B.Adj y z)
    (hcover : ∀ u v : V, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hnoR : ¬ HasCM R (m + h)) (hnoB : ¬ HasCM B (m + h)) :
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ∧ ¬ R.Adj x y ∧ ¬ B.Adj x y) ∧
    (∀ z ∈ Z, ∀ w ∈ W, G.Adj z w ∧ ¬ R.Adj z w ∧ ¬ B.Adj z w) := by
  apply rectangle_third_colour R B G X Y Z W (m + h) hXY hZW hSides
    hRXZ hRYW hBXW hBYZ ?_ ?_ hcover hnoR hnoB <;> omega


end MatchingStability

end WholeModule38


/- Source module: QuantitativeCompleteClassification.lean -/
section WholeModule39
/-!
Quantitative finite stability for complete three-multicoloured graphs.
The proof combines independent essential-vertex deletions, the two-colour
bipartite classification, and explicit matching-based cleaning. It preserves
exclusive colours, as required when passing back from a completed reduced
multicolouring. Credit: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

theorem exclusive_join_of_between_missing
    {V : Type*} (R B G : SimpleGraph V) (A D X Y : Finset V)
    (hmissing : ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d)
    (hjoin : ExclusiveJoin (R.between (A : Set V) (D : Set V))
      (B.between (A : Set V) (D : Set V)) X Y) :
    ∀ x ∈ X, ∀ y ∈ Y, R.Adj x y ∧ ¬ B.Adj x y ∧ ¬ G.Adj x y := by
  intro x hx y hy
  obtain ⟨⟨hR, hside⟩, hB⟩ := hjoin x hx y hy
  refine ⟨hR, fun h => hB ⟨h, hside⟩, ?_⟩
  rcases hside with ⟨hxA, hyD⟩ | ⟨hxD, hyA⟩
  · exact hmissing x hxA y hyD
  · exact fun h => hmissing y hyA x hxD h.symm

theorem quantitative_clique_core_of_strip
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (σ : Equiv.Perm (Fin 3)) (X Y W : Finset V) (m h : ℕ)
    (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hXlower : m - 9 * h + 1 ≤ X.card)
    (hYlower : m - 9 * h + 1 ≤ Y.card)
    (hXupper : X.card ≤ m + h - 1)
    (hYupper : Y.card ≤ m + h - 1)
    (hWlower : 2 * (m - 9 * h + 1) ≤ W.card)
    (hred : ExclusiveBetween c (σ 0) X W)
    (hblue : ExclusiveBetween c (σ 1) Y W)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    Nonempty (QuantitativeCliqueCore c m h) := by
  obtain ⟨W', hW', hW'card, hclique⟩ := strip_clique_cleanup_quantitative_exclusive
    (c (σ 0)) (c (σ 1)) (c (σ 2)) X Y W m h hh hm hXW hYW
    hXlower hYlower hXupper hYupper hWlower
    (fun x hx w hw => (hred x hx w hw).1)
    (fun y hy w hw => (hblue y hy w hw).1)
    (fun u _ v _ hne => three_color_cover_permuted c σ hcover hne)
    (hno (σ 0)) (hno (σ 1))
  exact ⟨{
    colors := σ
    X := X
    Y := Y
    W := W'
    disjointXY := hXY
    disjointXW := hXW.mono_right hW'
    disjointYW := hYW.mono_right hW'
    lowerX := hXlower
    upperX := hXupper
    lowerY := hYlower
    upperY := hYupper
    lowerW := hW'card
    redXW := fun x hx w hw => hred x hx w (hW' hw)
    blueYW := fun y hy w hw => hblue y hy w (hW' hw)
    greenW := by
      intro u hu v hv hne
      have hadj := hclique hu hv hne
      apply (exclusive_permuted_iff c σ 2 u v).mp
      apply (exclusive_two_iff (fun k => c (σ k)) u v).mpr
      exact ⟨hadj.1, fun h => hadj.2 (Or.inl h), fun h => hadj.2 (Or.inr h)⟩ }⟩

theorem quantitative_complete_three_color_classification
    {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    (m h : ℕ) (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hsize : Fintype.card V = 4 * m)
    (hcover : ∀ u v, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    Nonempty (QuantitativeFourBlockCore c m h) ∨
      Nonempty (QuantitativeCliqueCore c m h) := by
  classical
  obtain ⟨i, U, T, hUT, hUcard, hTcard, hMissing⟩ :=
    quantitative_large_missing_cut c m h hh hm hsize hcover hno
  obtain ⟨A, hAU, hAcard⟩ := Finset.exists_subset_card_eq hUcard
  obtain ⟨D, hDT, hDcard⟩ := Finset.exists_subset_card_eq hTcard
  have hAD : Disjoint A D := hUT.mono hAU hDT
  let σ := Equiv.swap i (2 : Fin 3)
  let R := c (σ 0)
  let B := c (σ 1)
  let G := c (σ 2)
  let R' := R.between (A : Set V) (D : Set V)
  let B' := B.between (A : Set V) (D : Set V)
  have hGreen : σ 2 = i := by simp [σ]
  have hGmissing : ∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d := by
    intro a ha d hd
    simpa only [G, hGreen] using hMissing a (hAU ha) d (hDT hd)
  have hCover3 : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v :=
    fun _ _ hne => three_color_cover_permuted c σ hcover hne
  have hCoverRB : ∀ a ∈ A, ∀ d ∈ D, R'.Adj a d ∨ B'.Adj a d := by
    intro a ha d hd
    have hne : a ≠ d := fun he => Finset.disjoint_left.mp hAD ha (he.symm ▸ hd)
    rcases hCover3 a d hne with hr | hb | hg
    · exact Or.inl ⟨hr, Or.inl ⟨ha, hd⟩⟩
    · exact Or.inr ⟨hb, Or.inl ⟨ha, hd⟩⟩
    · exact (hGmissing a ha d hd hg).elim
  have hADset : Disjoint (A : Set V) (D : Set V) := by simpa using hAD
  have hR'no : ¬ HasCM R' (m + h) := fun h => hno (σ 0) (h.mono R.between_le)
  have hB'no : ¬ HasCM B' (m + h) := fun h => hno (σ 1) (h.mono B.between_le)
  have hLower : 2 * (m - 4 * h) + 1 - (m + h) = m - 9 * h + 1 := by omega
  have hRedTransfer : ∀ X Y, ExclusiveJoin R' B' X Y →
      ExclusiveBetween c (σ 0) X Y := by
    intro X Y hj x hx y hy
    apply (exclusive_permuted_iff c σ 0 x y).mp
    apply (exclusive_zero_iff (fun k => c (σ k)) x y).mpr
    exact exclusive_join_of_between_missing R B G A D X Y hGmissing hj x hx y hy
  have hBlueTransfer : ∀ X Y, ExclusiveJoin B' R' X Y →
      ExclusiveBetween c (σ 1) X Y := by
    intro X Y hj x hx y hy
    apply (exclusive_permuted_iff c σ 1 x y).mp
    apply (exclusive_one_iff (fun k => c (σ k)) x y).mpr
    exact exclusive_join_of_between_missing B R G A D X Y hGmissing hj x hx y hy
  rcases quantitative_bipartite_classification R' B' A D (m - 4 * h) (m + h)
      (by omega) (by omega) (by omega) hAD hAcard hDcard
      (R.between_isBipartiteWith hADset) (B.between_isBipartiteWith hADset)
      hCoverRB hR'no hB'no with hrect | hstrip
  · obtain ⟨p⟩ := hrect
    have hXlower : m - 9 * h + 1 ≤ p.X.card := by simpa only [hLower] using p.lowerX
    have hYlower : m - 9 * h + 1 ≤ p.Y.card := by simpa only [hLower] using p.lowerY
    have hRXZ := hRedTransfer p.X p.Z p.redXZ
    have hRYW := hRedTransfer p.Y p.W p.redYW
    have hBXW := hBlueTransfer p.X p.W p.blueXW
    have hBYZ := hBlueTransfer p.Y p.Z p.blueYZ
    by_cases hZlarge : 10 * h - 1 ≤ p.Z.card
    · obtain ⟨hGreenXY, hGreenZW⟩ := rectangle_third_colour_quantitative R B G
        p.X p.Y p.Z p.W m h hh hm p.disjointXY p.disjointZW p.disjointSides
        hXlower hYlower p.cardZW p.orderedZW hZlarge
        (fun x hx z hz => (hRXZ x hx z hz).1)
        (fun y hy w hw => (hRYW y hy w hw).1)
        (fun x hx w hw => (hBXW x hx w hw).1)
        (fun y hy z hz => (hBYZ y hy z hz).1)
        hCover3 (hno (σ 0)) (hno (σ 1))
      exact Or.inl ⟨{
        colors := σ
        X := p.X
        Y := p.Y
        Z := p.Z
        W := p.W
        disjointXY := p.disjointXY
        disjointZW := p.disjointZW
        disjointSides := p.disjointSides
        cardXY := p.cardXY
        cardZW := p.cardZW
        lowerX := hXlower
        upperX := p.upperX
        lowerY := hYlower
        upperY := p.upperY
        lowerZ := hZlarge
        orderedZW := p.orderedZW
        redXZ := hRXZ
        redYW := hRYW
        blueXW := hBXW
        blueYZ := hBYZ
        greenXY := by
          intro x hx y hy
          apply (exclusive_permuted_iff c σ 2 x y).mp
          exact (exclusive_two_iff (fun k => c (σ k)) x y).mpr (hGreenXY x hx y hy)
        greenZW := by
          intro z hz w hw
          apply (exclusive_permuted_iff c σ 2 z w).mp
          exact (exclusive_two_iff (fun k => c (σ k)) z w).mpr (hGreenZW z hz w hw) }⟩
    · have hWlower : 2 * (m - 9 * h + 1) ≤ p.W.card := by
        have hsum := p.cardZW
        omega
      exact Or.inr (quantitative_clique_core_of_strip c σ p.Y p.X p.W m h hh hm
        p.disjointXY.symm
        (p.disjointSides.mono Finset.subset_union_right Finset.subset_union_right)
        (p.disjointSides.mono Finset.subset_union_left Finset.subset_union_right)
        hYlower hXlower p.upperY p.upperX hWlower hRYW hBXW hcover hno)
  · obtain ⟨p⟩ := hstrip
    have hXlower : m - 9 * h + 1 ≤ p.X.card := by simpa only [hLower] using p.lowerX
    have hYlower : m - 9 * h + 1 ≤ p.Y.card := by simpa only [hLower] using p.lowerY
    have hWlower : 2 * (m - 9 * h + 1) ≤ p.W.card := by simpa only [hLower] using p.lowerW
    exact Or.inr (quantitative_clique_core_of_strip c σ p.X p.Y p.W m h hh hm
      p.disjointXY p.disjointXW p.disjointYW hXlower hYlower p.upperX p.upperY
      hWlower (hRedTransfer p.X p.W p.redXW) (hBlueTransfer p.Y p.W p.blueYW) hcover hno)


end MatchingStability

end WholeModule39


/- Source module: FiniteExtremalStability.lean -/
section WholeModule40
/-!
Quantitative finite three-colour stability with explicit exclusive-density
bounds and colour permutations. This completes the finite-regime conversion;
regularity and the cycle embedding are separate host-graph steps.
Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem QuantitativeFourBlockCore.toEC2_of_smallZ
    {V : Type*} [Fintype V] [DecidableEq V]
    {c : Fin 3 → SimpleGraph V} {m h : ℕ} {α μ δ : ℝ}
    (p : QuantitativeFourBlockCore c m h) (a : RegimeParameters m h α μ δ)
    (hV : Fintype.card V = 4 * m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h))
    (hZ : (p.Z.card : ℝ) ≤ α / 100 * m) : FiniteEC2 c m α := by
  obtain ⟨W',hW'W,hsize,hclique⟩ := p.smallZ_exclusive_clique a hcover hno hZ
  exact finite_ec2_of_weak_clique_core c a hV p.colors p.Y p.X W'
    p.disjointXY.symm
    ((p.disjointSides.mono subset_union_right subset_union_right).mono_right hW'W)
    ((p.disjointSides.mono subset_union_left subset_union_right).mono_right hW'W)
    p.lowerY p.lowerX hsize
    (fun y hy w hw => p.redYW y hy w (hW'W hw))
    (fun x hx w hw => p.blueXW x hx w (hW'W hw)) hclique

theorem quantitative_finite_stability_of_noCM
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v)
    (hno : ∀ k, ¬ HasCM (c k) (m + h)) :
    FiniteEC1 c m α ∨ FiniteEC2 c m α ∨ StrongFiniteEC3 c m μ δ := by
  classical
  rcases quantitative_complete_three_color_classification c m h a.positiveH a.largeM hV
      hcover hno with hp | hq
  · obtain ⟨p⟩ := hp
    by_cases hZlarge : (1 - α / 100) * m ≤ (p.Z.card : ℝ)
    · exact Or.inl (p.toEC1 a hV hZlarge)
    · by_cases hZsmall : (p.Z.card : ℝ) ≤ α / 100 * m
      · exact Or.inr (Or.inl (p.toEC2_of_smallZ a hV hcover hno hZsmall))
      · exact Or.inr (Or.inr (p.toStrongEC3 a hV (le_of_not_ge hZsmall)
          (le_of_not_ge hZlarge)))
  · obtain ⟨q⟩ := hq
    exact Or.inr (Or.inl (q.toEC2 a hV))

/-- Every complete three-multicolouring has the specified large connected
matching or one of the three exclusive extremal partitions. -/
theorem quantitative_finite_stability
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) {m h : ℕ} {α μ δ : ℝ}
    (a : RegimeParameters m h α μ δ) (hV : Fintype.card V = 4 * m)
    (hcover : ∀ u v : V, u ≠ v → ∃ k, (c k).Adj u v) :
    (∃ k, HasCM (c k) (m + h)) ∨
      FiniteEC1 c m α ∨ FiniteEC2 c m α ∨ StrongFiniteEC3 c m μ δ := by
  classical
  by_cases hCM : ∃ k, HasCM (c k) (m + h)
  · exact Or.inl hCM
  · exact Or.inr (quantitative_finite_stability_of_noCM c a hV hcover
      (fun k hk => hCM ⟨k,hk⟩))


end MatchingStability

end WholeModule40


/- Source module: StabilityNumerics.lean -/
section WholeModule41
/-!
Numerical bookkeeping for the regularity/connected-matching argument.
The margin in the matching threshold pays for cluster rounding and for the
small core deletion. Credit: @fqlx.
-/

namespace StabilityNumerics

theorem matching_threshold_embeds
    (N t : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 100)
    (ht : 16 ≤ θ * t) (hN : 4 * (t : ℝ) ≤ θ * N) :
    let s := t / 4 + Nat.ceil (θ * t)
    let w := N / t
    1 ≤ s ∧ (N : ℝ) / 2 ≤ (1 - θ / 4) * (2 * (s : ℝ) * (w : ℝ)) := by
  dsimp only
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    norm_num [this] at ht
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hsceil : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have hspos : 1 ≤ t / 4 + Nat.ceil (θ * t) := by
    have : (1 : ℝ) ≤ Nat.ceil (θ * t) := by linarith
    have : 1 ≤ Nat.ceil (θ * t) := by exact_mod_cast this
    omega
  refine ⟨hspos,?_⟩
  have hdiv4 : (t : ℝ) ≤ 4 * ((t / 4 : ℕ) : ℝ) + 3 := by
    have he := Nat.div_add_mod t 4
    have hm := Nat.mod_lt t (by omega : 0 < 4)
    exact_mod_cast (show t ≤ 4 * (t / 4) + 3 by omega)
  have hs : (1 / 2 + θ) * (t : ℝ) ≤
      2 * ((t / 4 + Nat.ceil (θ * t) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hw : (1 - θ / 4) * (N : ℝ) ≤
      ((N / t : ℕ) : ℝ) * t := by
    have he := Nat.div_add_mod N t
    rw [Nat.mul_comm] at he
    have hm := Nat.mod_lt N htpos
    have hround : (N : ℝ) ≤ ((N / t : ℕ) : ℝ) * t + t := by
      exact_mod_cast (show N ≤ (N / t) * t + t by omega)
    nlinarith
  have hδ : 0 ≤ 1 - θ / 4 := by linarith
  have hcoef : (1 / 2 : ℝ) ≤ (1 - θ / 4) ^ 2 * (1 / 2 + θ) := by
    have hsquare := mul_le_mul_of_nonneg_right hθsmall hθ.le
    nlinarith [sq_nonneg θ, mul_nonneg hθ.le (sq_nonneg θ)]
  have hA := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (N / t) : (0 : ℝ) ≤ _)
  have hB := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 1 / 2 + θ by linarith)
  have hAB : (1 / 2 + θ) * ((1 - θ / 4) * (N : ℝ)) ≤
      2 * ((t / 4 + Nat.ceil (θ * t) : ℕ) : ℝ) * ((N / t : ℕ) : ℝ) := by
    nlinarith [hA,hB]
  have hC := mul_le_mul_of_nonneg_left hAB hδ
  have hD := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N : (0 : ℝ) ≤ _)
  nlinarith [hC,hD]

theorem rounded_core_parameters
    (t m : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 100)
    (ht : 16 ≤ θ * t) (hmle : 4 * m ≤ t)
    (hloss : (t : ℝ) ≤ 4 * m + θ * t) :
    let s := t / 4 + Nat.ceil (θ * t)
    let h := s - m
    s = m + h ∧ 1 ≤ h ∧ (t : ℝ) / 5 ≤ m ∧ (h : ℝ) ≤ 10 * θ * m := by
  dsimp only
  have hmdiv : m ≤ t / 4 := by omega
  have hsceil : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have hsceil' : (Nat.ceil (θ * t) : ℝ) < θ * t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hhpos : 1 ≤ Nat.ceil (θ * t) := by
    exact_mod_cast (show (1 : ℝ) ≤ Nat.ceil (θ * t) by linarith)
  have hsge : m ≤ t / 4 + Nat.ceil (θ * t) := by omega
  have he : t / 4 + Nat.ceil (θ * t) =
      m + (t / 4 + Nat.ceil (θ * t) - m) := by omega
  have heR : ((t / 4 : ℕ) : ℝ) + Nat.ceil (θ * t) =
      (m : ℝ) + ((t / 4 + Nat.ceil (θ * t) - m : ℕ) : ℝ) := by
    exact_mod_cast he
  have hdiv : 4 * ((t / 4 : ℕ) : ℝ) ≤ t := by
    exact_mod_cast Nat.mul_div_le t 4
  have hmR : (t : ℝ) / 5 ≤ m := by
    have hmul := mul_le_mul_of_nonneg_right hθsmall (Nat.cast_nonneg t : (0 : ℝ) ≤ _)
    nlinarith
  have hhR : ((t / 4 + Nat.ceil (θ * t) - m : ℕ) : ℝ) ≤ 2 * θ * t := by
    nlinarith
  refine ⟨he,by omega,hmR,?_⟩
  have hbound := mul_le_mul_of_nonneg_left hmR hθ.le
  nlinarith

end StabilityNumerics

end WholeModule41


/- Source module: TransferParameters.lean -/
section WholeModule42
/-!
One compatible choice of constants for the finite stability, regularity,
host-density and block-size transfers. Credit: @fqlx.
-/

namespace MatchingStability

structure TransferParameters (α μ δ θ d : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_small : α ≤ 1
  mu_pos : 0 < μ
  mu_small : μ ≤ α / 100000
  delta_pos : 0 < δ
  theta_pos : 0 < θ
  theta_small : θ ≤ 1 / 10000
  theta_mu : 1000000 * θ ≤ μ
  theta_alpha : 100000000 * θ ≤ α
  theta_delta : 100000000 * θ ≤ δ * μ ^ 2
  density_alpha : 1000 * θ ≤ α * μ ^ 2
  density_delta : 1000 * θ ≤ δ * μ ^ 2
  d_pos : 0 < d
  d_alpha : d ≤ α / 100
  d_delta : d ≤ δ / 100

theorem exists_transfer_parameters (α μ δ : ℝ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ)
    (hμsmall : μ ≤ α / 100000) (hδ : 0 < δ) :
    ∃ θ d : ℝ, TransferParameters α μ δ θ d := by
  let θ := min (1 / 1000000 : ℝ)
    (min (μ / 1000000) (min (α * μ ^ 2 / 100000000) (δ * μ ^ 2 / 100000000)))
  let d := min α δ / 100
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ht₀ : θ ≤ 1 / 1000000 := min_le_left _ _
  have htμ : θ ≤ μ / 1000000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htα : θ ≤ α * μ ^ 2 / 100000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htδ : θ ≤ δ * μ ^ 2 / 100000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ₁ : μ ≤ 1 := by linarith
  have hμsq : μ ^ 2 ≤ 1 := by nlinarith
  have hαprod := mul_le_mul_of_nonneg_left hμsq hα.le
  have hd : 0 < d := div_pos (lt_min hα hδ) (by norm_num)
  have hdα : d ≤ α / 100 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdδ : d ≤ δ / 100 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨θ,d,hα,hα₁,hμ,hμsmall,hδ,hθ,?_,?_,?_,?_,?_,?_,hd,hdα,hdδ⟩ <;> nlinarith

namespace TransferParameters

variable {α μ δ θ d : ℝ} (p : TransferParameters α μ δ θ d)

include p

theorem mu_le_one : μ ≤ 1 := by
  have := p.mu_small
  have := p.alpha_small
  linarith

theorem d_le_third : d ≤ 1 / 3 := by
  have := p.d_alpha
  have := p.alpha_small
  linarith

theorem regime {m h : ℕ} (hh : 1 ≤ h) (hm : 1000 * h ≤ m)
    (hsmall : (h : ℝ) ≤ 10 * θ * m) :
    RegimeParameters m h (α / 100) μ (δ / 100) := by
  have hα := p.alpha_pos
  have hδ := p.delta_pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have htα := mul_le_mul_of_nonneg_right p.theta_alpha hm0
  have htμ := mul_le_mul_of_nonneg_right p.theta_mu hm0
  have htδ := mul_le_mul_of_nonneg_right p.theta_delta hm0
  have hθm := mul_nonneg p.theta_pos.le hm0
  refine ⟨hh,hm,by positivity,?_,p.mu_pos,?_,by positivity,?_,?_,?_⟩
  · have := p.alpha_small
    linarith
  · have := p.mu_small
    linarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem balanced_minimum {K : Type*} (T : Fin 4 → Finset K) (m : ℕ)
    (hs : BalancedBlockSizes T m (α / 100)) :
    ∀ i, μ * m ≤ ((T i).card : ℝ) := by
  intro i
  have hsum : μ ≤ 1 - α / 100 := by
    have := p.mu_small
    have := p.alpha_small
    linarith
  exact (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg m)).trans (hs i)

theorem strong_ec3_minimum {K : Type*} (T : Fin 4 → Finset K) (m : ℕ)
    (hs : StrongEC3BlockSizes T m μ) :
    ∀ i, μ * m ≤ ((T i).card : ℝ) := by
  have hsum : μ ≤ 1 - 7 / 10 * μ := by
    have := p.mu_small
    have := p.alpha_small
    linarith
  have hsmall := (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg m)).trans hs.1
  have hD : μ * m ≤ ((T 3).card : ℝ) := by
    have hh := hs.2.1
    have hn := mul_nonneg p.mu_pos.le (Nat.cast_nonneg m : (0 : ℝ) ≤ _)
    linarith
  intro i
  fin_cases i
  · exact hsmall.trans (min_le_left _ _)
  · exact hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  · exact hD

end TransferParameters

end MatchingStability

end WholeModule42


/- Source module: HostReducedData.lean -/
section WholeModule43
/-!
The checked finite information passed from regularity and completion to the
host transfer and absorption steps. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

def HostDensities {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset V) (β : ℝ)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) : Prop :=
  ∀ k S T, (k,S,T) ∈ J →
    (1 - β) * ((S.biUnion U).card : ℝ) * (T.biUnion U).card ≤
      ∑ x ∈ S.biUnion U, (((T.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ)

def HostEC1 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ BalancedBlockSizes U M α ∧ HostDensities c σ U α EC1Joins

def HostEC2 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ BalancedBlockSizes U M α ∧ HostDensities c σ U α EC2Joins

def HostEC3 (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (μ δ : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 4 → Finset (Fin (4 * M))),
    BlockPartition U ∧ EC3BlockSizes U M μ ∧ HostDensities c σ U δ EC1Joins

structure HostReducedData (M : ℕ) (c : Fin 3 → SimpleGraph (Fin (4 * M)))
    [∀ k, DecidableRel (c k).Adj] (α μ δ θ d : ℝ) where
  t : ℕ
  t_pos : 1 ≤ t
  w : ℕ
  w_pos : 1 ≤ w
  epsilon : ℝ
  parts : Fin t → Finset (Fin (4 * M))
  parts_disjoint : Pairwise (fun i j => Disjoint (parts i) (parts j))
  parts_cover : univ.biUnion parts = univ
  parts_size : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1
  parts_nonempty : ∀ i, (parts i).Nonempty
  weight_bound : w * t ≤ 4 * M
  host_rounding : 4 * (t : ℝ) ≤ θ * (4 * M)
  irregular : Finset (Fin t × Fin t)
  irregular_card : (irregular.card : ℝ) ≤ θ * (t : ℝ) ^ 2
  regular : ∀ u v, u ≠ v → (u,v) ∉ irregular →
    ∀ k, (c k).IsUniform (2 * epsilon) (parts u) (parts v)
  m : ℕ
  m_lower : (t : ℝ) / 5 ≤ m
  core_embedding : Fin (4 * m) ↪ Fin t
  core_colors : Fin 3 → SimpleGraph (Fin (4 * m))
  core_loss : ((t - 4 * m : ℕ) : ℝ) ≤ θ * t
  preserves : ∀ k a b,
    (ReducedMulticoloring.graph c parts (2 * epsilon) d k).Adj
      (core_embedding a) (core_embedding b) → (core_colors k).Adj a b
  alternatives : FiniteEC1 core_colors m (α / 100) ∨
    FiniteEC2 core_colors m (α / 100) ∨ StrongFiniteEC3 core_colors m μ (δ / 100)

end MatchingStability

end WholeModule43


/- Source module: MatchingInduceSupport.lean -/
section WholeModule44
open SimpleGraph Set

namespace MatchingStability

/-- Restrict a matching to a vertex set containing all its vertices, without
changing the number of covered vertices. -/
theorem matching_induce_of_verts_subset
    {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (S : Set V) (hMS : M.verts ⊆ S) :
    ∃ N : (G.induce S).Subgraph, N.IsMatching ∧ N.verts.ncard=M.verts.ncard := by
  let N : (G.induce S).Subgraph := {
    verts := Subtype.val ⁻¹' M.verts
    Adj := fun u v => M.Adj u.val v.val
    adj_sub := fun h => M.adj_sub h
    edge_vert := fun h => M.edge_vert h
    symm.symm := fun _ _ h => h.symm }
  refine ⟨N,?_,?_⟩
  · intro v hv
    obtain ⟨w,hvw,huniq⟩ := hM hv
    refine ⟨⟨w,hMS (M.edge_vert hvw.symm)⟩,hvw,?_⟩
    intro z hz
    apply Subtype.ext
    exact huniq z hz
  · apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro v hv
    exact ⟨⟨v,hMS hv⟩,rfl⟩

theorem not_hasCM_iff_component_bounds
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ) (hs : 1 ≤ s) :
    ¬ HasCM G s ↔ ∀ C : G.ConnectedComponent,
      ∀ M : C.toSimpleGraph.Subgraph, M.IsMatching → M.verts.ncard < 2*s := by
  constructor
  · exact fun h C M hM => component_matching_bound s h C M hM
  · intro h
    rintro ⟨M,hM,hsize,hcon⟩
    have hpos : 0< M.verts.ncard := by omega
    obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    let C := G.connectedComponentMk v
    have hMC : M.verts ⊆ C.supp := by
      intro u hu
      exact ConnectedComponent.sound (hcon u hu v hv)
    obtain ⟨N,hN,hcard⟩ := matching_induce_of_verts_subset G M hM C.supp hMC
    have hbound := h C N hN
    rw [hcard] at hbound
    omega

end MatchingStability

end WholeModule44


/- Source module: ConnectedMatchingModify.lean -/
section WholeModule45
open SimpleGraph Set

namespace MatchingStability

theorem reachable_mem_of_closed
    {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    {u v : V} (h : G.Reachable u v) (hu : u ∈ S) : v ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | @cons u w v huw p ih => exact ih (hclosed u w hu huw)

theorem reachable_outside_modification
    {V : Type*} (G H : SimpleGraph V) (S : Set V)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (hchange : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    {u v : V} (h : H.Reachable u v) (hu : u ∉ S) : G.Reachable u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons u w v huw p ih =>
    have hG : G.Adj u w := (hchange u w huw).resolve_right (fun hw => hu hw.1)
    have hw : w ∉ S := fun hw => hu (hclosed w u hw hG.symm)
    exact hG.reachable.trans (ih hw)

/-- Adding arbitrary edges inside a closed set of fewer than `2s` vertices
cannot create a connected `s`-matching. -/
theorem no_hasCM_of_small_closed_modification
    {V : Type*} [Finite V] (G H : SimpleGraph V) (s : ℕ) (S : Set V)
    (hno : ¬ HasCM G s) (hsmall : S.ncard < 2*s)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (hchange : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S)) :
    ¬ HasCM H s := by
  classical
  rintro ⟨M,hM,hsize,hcon⟩
  by_cases hin : ∃ u ∈ M.verts, u ∈ S
  · obtain ⟨u,hu,huS⟩ := hin
    have hclosedH : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y hx hxy
      rcases hchange x y hxy with h | h
      · exact hclosed x y hx h
      · exact h.2
    have hMS : M.verts ⊆ S := fun v hv =>
      reachable_mem_of_closed H S hclosedH (hcon u hu v hv) huS
    have hb := Set.ncard_le_ncard hMS
    omega
  · have hout : ∀ u ∈ M.verts, u ∉ S := by simpa only [not_exists, not_and] using hin
    let N : G.Subgraph := {
      verts := M.verts
      Adj := M.Adj
      adj_sub := fun {u v} huv => (hchange u v (M.adj_sub huv)).resolve_right
        (fun h => hout u (M.edge_vert huv) h.1)
      edge_vert := M.edge_vert
      symm.symm := fun _ _ h => h.symm }
    apply hno
    refine ⟨N,hM,hsize,?_⟩
    exact fun u hu v hv =>
      reachable_outside_modification G H S hclosed hchange (hcon u hu v hv) (hout u hu)

def fillInside {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm.symm := by
    intro u v h
    rcases h with h | ⟨hne,hu,hv⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm,hv,hu⟩
  loopless.irrefl := by
    intro v h
    rcases h with h | h
    · exact G.irrefl h
    · exact h.1 rfl

theorem le_fillInside {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G ≤ fillInside G S := fun _ _ h => Or.inl h

/-- In a maximal graph without a connected `s`-matching, two different
components cannot both have fewer than `s` vertices. -/
theorem small_components_unique
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C D : G.ConnectedComponent)
    (hC : C.supp.ncard < s) (hD : D.supp.ncard < s) : C = D := by
  classical
  by_contra hCD
  let S := C.supp ∪ D.supp
  have hs : S.ncard < 2*s := by
    have hh := Set.ncard_union_le C.supp D.supp
    change (C.supp ∪ D.supp).ncard < 2*s
    omega
  have hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu huv
    rcases hu with hu | hu
    · exact Or.inl ((C.mem_supp_congr_adj huv).mp hu)
    · exact Or.inr ((D.mem_supp_congr_adj huv).mp hu)
  have hHno : ¬ HasCM (fillInside G S) s :=
    no_hasCM_of_small_closed_modification G (fillInside G S) s S hno hs hclosed
      (fun _ _ h => h.elim Or.inl (fun h => Or.inr h.2))
  have hH := hmax (fillInside G S) (le_fillInside G S) hHno
  obtain ⟨u,hu⟩ := C.nonempty_supp
  obtain ⟨v,hv⟩ := D.nonempty_supp
  have hne : u ≠ v := by
    intro he
    subst v
    exact hCD (hu.symm.trans hv)
  have hadj : (fillInside G S).Adj u v := Or.inr ⟨hne,Or.inl hu,Or.inr hv⟩
  rw [hH] at hadj
  exact hCD (hu.symm.trans ((ConnectedComponent.sound hadj.reachable).trans hv))

end MatchingStability

end WholeModule45


/- Source module: ConnectedMatchingSaturated.lean -/
section WholeModule46
/-!
Componentwise saturation for a graph maximal without a connected matching.
The ordinary matching star theorem is proved in UniversalMatchingStar from
Mathlib's Tutte theorem. New connecting proofs: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

/-- A modification inside a closed vertex set preserves the connected
matching bound if its induced graph preserves the ordinary matching bound. -/
theorem no_hasCM_of_closed_modification
    {V : Type*} [Finite V] (G H : SimpleGraph V) (s : ℕ) (S : Set V)
    (hno : ¬ HasCM G s)
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    (hchange : ∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    (hinside : ∀ M : (H.induce S).Subgraph,
      M.IsMatching → M.verts.ncard < 2*s) :
    ¬ HasCM H s := by
  classical
  rintro ⟨M,hM,hsize,hcon⟩
  by_cases hin : ∃ u ∈ M.verts, u ∈ S
  · obtain ⟨u,hu,huS⟩ := hin
    have hclosedH : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y hx hxy
      rcases hchange x y hxy with h | h
      · exact hclosed x y hx h
      · exact h.2
    have hMS : M.verts ⊆ S := fun v hv =>
      reachable_mem_of_closed H S hclosedH (hcon u hu v hv) huS
    obtain ⟨N,hN,hcard⟩ := matching_induce_of_verts_subset H M hM S hMS
    have hbound := hinside N hN
    rw [hcard] at hbound
    omega
  · have hout : ∀ u ∈ M.verts, u ∉ S := by
      simpa only [not_exists, not_and] using hin
    let N : G.Subgraph := {
      verts := M.verts
      Adj := M.Adj
      adj_sub := fun {u v} huv => (hchange u v (M.adj_sub huv)).resolve_right
        (fun h => hout u (M.edge_vert huv) h.1)
      edge_vert := M.edge_vert
      symm.symm := fun _ _ h => h.symm }
    apply hno
    refine ⟨N,hM,hsize,?_⟩
    exact fun u hu v hv =>
      reachable_outside_modification G H S hclosed hchange
        (hcon u hu v hv) (hout u hu)

/-- The graph induced by a component of a maximal connected-matching-free
graph is maximal with the corresponding ordinary matching bound. -/
theorem component_maximal_matching_free
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) (F : SimpleGraph C)
    (hle : C.toSimpleGraph ≤ F)
    (hfree : ∀ M : F.Subgraph, M.IsMatching → M.verts.ncard < 2*s) :
    F = C.toSimpleGraph := by
  classical
  let H := G ⊔ F.spanningCoe
  have hGH : G ≤ H := le_sup_left
  have hind : H.induce C.supp = F := by
    ext x y
    change (G.Adj x.val y.val ∨ F.spanningCoe.Adj x.val y.val) ↔ F.Adj x y
    constructor
    · rintro (h | h)
      · exact hle h
      · exact (SimpleGraph.map_adj_apply (f := Function.Embedding.subtype C.supp)).mp h
    · intro h
      exact Or.inr ((SimpleGraph.map_adj_apply (f := Function.Embedding.subtype C.supp)).mpr h)
  have hHno : ¬ HasCM H s := by
    apply no_hasCM_of_closed_modification G H s C.supp hno
    · exact fun u v hu huv => (C.mem_supp_congr_adj huv).mp hu
    · intro u v huv
      rcases huv with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Subgraph.mem_of_adj_spanningCoe F h,
          Subgraph.mem_of_adj_spanningCoe F h.symm⟩
    · rw [hind]
      exact hfree
  have hHG := hmax H hGH hHno
  rw [hHG] at hind
  exact hind.symm

theorem component_matching_saturated
    {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) (F : SimpleGraph C) (hlt : C.toSimpleGraph < F) :
    ∃ M : F.Subgraph, M.IsMatching ∧ 2*s ≤ M.verts.ncard := by
  by_contra! hn
  exact hlt.ne (component_maximal_matching_free G s hno hmax C F hlt.le hn).symm

/-- Every component has universal head vertices and clique tail components,
including components too small to contain the forbidden matching. -/
theorem component_matching_star
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G)
    (C : G.ConnectedComponent) :
    ∃ A : Set C, A ⊆ C.toSimpleGraph.universalVerts ∧
      ∀ D : ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.ConnectedComponent,
        ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.IsClique D.supp := by
  classical
  by_cases hsize : 2*s ≤ Fintype.card C
  · exact maximal_matching_free_star C.toSimpleGraph s hsize
      (component_matching_bound s hno C)
      (component_matching_saturated G s hno hmax C)
  · have htop : C.toSimpleGraph = ⊤ := by
      symm
      apply component_maximal_matching_free G s hno hmax C ⊤ le_top
      intro M _
      have hcard := Set.ncard_le_card M.verts
      simp only [Nat.card_eq_fintype_card] at hcard
      omega
    refine ⟨Set.univ,?_,?_⟩
    · intro x _ y hxy
      simpa only [htop,SimpleGraph.top_adj] using hxy
    · intro D x _ y _ _
      exact (x.property.2 (Set.mem_univ _)).elim

end MatchingStability

end WholeModule46


/- Source module: MatchingStarLabels.lean -/
section WholeModule47
/-!
Finite labels for a graph with universal head vertices and clique tails.
Tail labels are representatives from the original vertex type; their number
is unrestricted. New proof: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

noncomputable def starLeafLabel {V : Type*} (G : SimpleGraph V) (A : Set V)
    (v : V) : Option V := by
  classical
  exact if hv : v ∈ A then none else
    some ((((⊤ : G.Subgraph).deleteVerts A).coe.connectedComponentMk
      ⟨v,⟨by trivial,hv⟩⟩).out.val)

theorem star_leaf_form
    {V : Type*} (G : SimpleGraph V) (A : Set V)
    (hA : A ⊆ G.universalVerts)
    (hclique : ∀ C : ((⊤ : G.Subgraph).deleteVerts A).coe.ConnectedComponent,
      ((⊤ : G.Subgraph).deleteVerts A).coe.IsClique C.supp) :
    ∀ u v, G.Adj u v ↔ u ≠ v ∧
      (u ∈ A ∨ v ∈ A ∨ starLeafLabel G A u = starLeafLabel G A v) := by
  classical
  let K := ((⊤ : G.Subgraph).deleteVerts A).coe
  intro u v
  constructor
  · intro huv
    refine ⟨huv.ne,?_⟩
    by_cases hu : u ∈ A
    · exact Or.inl hu
    by_cases hv : v ∈ A
    · exact Or.inr (Or.inl hv)
    right
    right
    let x : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨u,⟨by trivial,hu⟩⟩
    let y : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨v,⟨by trivial,hv⟩⟩
    have hxy : K.Adj x y :=
      Subgraph.deleteVerts_adj.mpr ⟨by trivial,hu,by trivial,hv,huv⟩
    have hc := ConnectedComponent.sound hxy.reachable
    simpa only [starLeafLabel,dif_neg hu,dif_neg hv] using
      congrArg (fun C : K.ConnectedComponent => some C.out.val) hc
  · rintro ⟨hne,hhead | hhead | hleaf⟩
    · exact hA hhead hne
    · exact (hA hhead hne.symm).symm
    · by_cases hu : u ∈ A
      · exact hA hu hne
      by_cases hv : v ∈ A
      · exact (hA hv hne.symm).symm
      let x : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨u,⟨by trivial,hu⟩⟩
      let y : ((⊤ : G.Subgraph).deleteVerts A).verts := ⟨v,⟨by trivial,hv⟩⟩
      have hval : (K.connectedComponentMk x).out.val =
          (K.connectedComponentMk y).out.val := by
        apply Option.some.inj
        simpa only [starLeafLabel,dif_neg hu,dif_neg hv] using hleaf
      have hout : (K.connectedComponentMk x).out = (K.connectedComponentMk y).out :=
        Subtype.ext hval
      have hc : K.connectedComponentMk x = K.connectedComponentMk y := by
        calc
          K.connectedComponentMk x = K.connectedComponentMk (K.connectedComponentMk x).out :=
            (K.connectedComponentMk x).out_eq.symm
          _ = K.connectedComponentMk (K.connectedComponentMk y).out := congrArg _ hout
          _ = K.connectedComponentMk y := (K.connectedComponentMk y).out_eq
      have hxy : K.Adj x y := hclique (K.connectedComponentMk x) rfl hc.symm
        (fun he => hne (congrArg Subtype.val he))
      exact Subgraph.coe_adj_sub _ _ _ hxy

end MatchingStability

end WholeModule47


/- Source module: ConnectedMatchingStarLabels.lean -/
section WholeModule48
/-!
Finite vertex labels for saturated connected-matching-free graphs.  Component
labels are the actual connected components, while every tail label is an
optional original vertex. New proof: @fqlx.
-/

open SimpleGraph Set

namespace MatchingStability

theorem component_star_representation
    {V : Type*} (G : SimpleGraph V)
    (hstar : ∀ C : G.ConnectedComponent,
      ∃ A : Set C, A ⊆ C.toSimpleGraph.universalVerts ∧
        ∀ D : ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.ConnectedComponent,
          ((⊤ : C.toSimpleGraph.Subgraph).deleteVerts A).coe.IsClique D.supp) :
    ∃ head : V → Prop, ∃ leaf : V → Option V,
      ∀ u v, G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v ∧
        (head u ∨ head v ∨ leaf u = leaf v) := by
  classical
  choose A hA hclique using hstar
  let head : V → Prop := fun u =>
    (⟨u,rfl⟩ : G.connectedComponentMk u) ∈ A (G.connectedComponentMk u)
  let leaf : V → Option V := fun u =>
    (starLeafLabel (G.connectedComponentMk u).toSimpleGraph
      (A (G.connectedComponentMk u)) ⟨u,rfl⟩).map Subtype.val
  have head_component (C : G.ConnectedComponent) (u : V) (hu : u ∈ C.supp) :
      head u ↔ (⟨u,hu⟩ : C) ∈ A C := by
    change G.connectedComponentMk u = C at hu
    subst C
    rfl
  have leaf_component (C : G.ConnectedComponent) (u : V) (hu : u ∈ C.supp) :
      leaf u = (starLeafLabel C.toSimpleGraph (A C) ⟨u,hu⟩).map Subtype.val := by
    change G.connectedComponentMk u = C at hu
    subst C
    rfl
  have component_form (C : G.ConnectedComponent) (u v : V)
      (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
      G.Adj u v ↔ u ≠ v ∧ (head u ∨ head v ∨ leaf u = leaf v) := by
    have hleaf : leaf u = leaf v ↔
        starLeafLabel C.toSimpleGraph (A C) ⟨u,hu⟩ =
          starLeafLabel C.toSimpleGraph (A C) ⟨v,hv⟩ := by
      rw [leaf_component C u hu,leaf_component C v hv]
      exact (Option.map_injective Subtype.val_injective).eq_iff
    have h := star_leaf_form C.toSimpleGraph (A C) (hA C) (hclique C)
      ⟨u,hu⟩ ⟨v,hv⟩
    simpa only [head_component C u hu,head_component C v hv,hleaf,
      ne_eq,Subtype.mk.injEq,C.toSimpleGraph_adj hu hv] using h
  refine ⟨head,leaf,?_⟩
  intro u v
  constructor
  · intro huv
    have hc := ConnectedComponent.sound huv.reachable
    exact ⟨huv.ne,hc,
      ((component_form (G.connectedComponentMk u) u v rfl hc.symm).mp huv).2⟩
  · rintro ⟨hne,hc,hhead⟩
    exact (component_form (G.connectedComponentMk u) u v rfl hc.symm).mpr ⟨hne,hhead⟩

/-- A finite saturated graph without a connected s-matching has the exact
head-and-tail adjacency form needed by the completion argument. -/
theorem maximal_no_connected_matching_representation
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G) :
    ∃ head : V → Prop, ∃ leaf : V → Option V,
      ∀ u v, G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v ∧
        (head u ∨ head v ∨ leaf u = leaf v) :=
  component_star_representation G (component_matching_star G s hno hmax)

end MatchingStability

end WholeModule48


/- Source module: ConnectedMatchingComponents.lean -/
section WholeModule49
open SimpleGraph Set Finset
open scoped BigOperators

namespace MatchingStability

/-- A saturated graph with no connected `s`-matching on at most `b*s`
vertices has at most `b+1` components. At most one can be smaller than `s`. -/
theorem component_count_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s b : ℕ) (hs : 1 ≤ s)
    (hsize : Fintype.card V ≤ b*s) (hno : ¬ HasCM G s)
    (hmax : ∀ H : SimpleGraph V, G ≤ H → ¬ HasCM H s → H = G) :
    Nat.card G.ConnectedComponent ≤ b+1 := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  let L : Finset G.ConnectedComponent := univ.filter (fun C => s ≤ C.supp.ncard)
  let T : Finset G.ConnectedComponent := univ.filter (fun C => C.supp.ncard < s)
  have hT : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro C hC D hD
    exact small_components_unique G s hno hmax C D
      (mem_filter.mp hC).2 (mem_filter.mp hD).2
  have hd : (L : Set G.ConnectedComponent).PairwiseDisjoint
      (fun C => C.supp.toFinset) := by
    intro C _ D _ hCD
    exact Set.disjoint_toFinset.mpr (G.pairwise_disjoint_supp_connectedComponent hCD)
  have hsum : (∑ C ∈ L, C.supp.ncard) ≤ Fintype.card V := by
    simp_rw [Set.ncard_eq_toFinset_card']
    rw [← Finset.card_biUnion hd]
    exact card_le_univ _
  have hmul : L.card*s ≤ Fintype.card V := by
    calc
      L.card*s = ∑ _C ∈ L, s := by simp
      _ ≤ ∑ C ∈ L, C.supp.ncard := sum_le_sum (fun C hC => (mem_filter.mp hC).2)
      _ ≤ Fintype.card V := hsum
  have hL : L.card ≤ b := by nlinarith
  have hcover : L ∪ T = Finset.univ := by
    apply Finset.ext
    intro C
    simp only [L,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact le_or_gt s C.supp.ncard
  have hbound : Fintype.card G.ConnectedComponent ≤ L.card+T.card := by
    rw [← card_univ,← hcover]
    exact card_union_le ..
  rw [Nat.card_eq_fintype_card]
  omega

/-- Maximality of a multicolouring gives maximality in every single colour. -/
theorem maximal_colour_of_multicolouring
    {V : Type*} (c : Fin 3 → SimpleGraph V) (s : ℕ)
    (hno : ∀ k, ¬ HasCM (c k) s)
    (hmax : ∀ D : Fin 3 → SimpleGraph V, c ≤ D →
      (∀ k, ¬ HasCM (D k) s) → D=c)
    (k : Fin 3) (H : SimpleGraph V) (hle : c k ≤ H) (hH : ¬ HasCM H s) : H=c k := by
  classical
  let D := Function.update c k H
  have hleD : c ≤ D := by
    intro j
    by_cases hj : j=k
    · subst j; simpa [D] using hle
    · simp [D,Function.update_of_ne hj]
  have hD : ∀ j, ¬ HasCM (D j) s := by
    intro j
    by_cases hj : j=k
    · subst j; simpa [D] using hH
    · simpa [D,Function.update_of_ne hj] using hno j
  have hh := congrFun (hmax D hleD hD) k
  simpa [D] using hh

end MatchingStability

end WholeModule49


/- Source module: ConnectedMatchingCompletionLabels.lean -/
section WholeModule50
/-!
The bounded-label multicolouring produced by saturation, ready for the
quantitative completion argument. New proof: @fqlx.
-/

open SimpleGraph

namespace MatchingStability

/-- Saturating a connected-matching-free multicolouring on at most `b*s`
vertices gives at most `b+1` component labels in each colour. Tail labels can
always be chosen in the common finite type `Option V`. -/
theorem exists_saturated_star_multicolouring
    {V : Type*} [Fintype V] (c : Fin 3 → SimpleGraph V) (s b : ℕ)
    (hs : 1 ≤ s) (hsize : Fintype.card V ≤ b*s)
    (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∃ comp : Fin 3 → V → Fin (b+1),
      ∃ head : Fin 3 → V → Prop,
      ∃ leaf : Fin 3 → V → Option V,
        ∀ k u v, (C k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
          (head k u ∨ head k v ∨ leaf k u = leaf k v) := by
  classical
  obtain ⟨C,hcC,hC,hmax⟩ := exists_maximal_multicolouring c s hno
  have hmaxC (k : Fin 3) :
      ∀ H : SimpleGraph V, C k ≤ H → ¬ HasCM H s → H = C k :=
    maximal_colour_of_multicolouring C s hC hmax k
  have hemb (k : Fin 3) : Nonempty ((C k).ConnectedComponent ↪ Fin (b+1)) := by
    letI := Fintype.ofFinite (C k).ConnectedComponent
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      component_count_le (C k) s b hs hsize (hC k) (hmaxC k)
  let emb (k : Fin 3) : (C k).ConnectedComponent ↪ Fin (b+1) :=
    Classical.choice (hemb k)
  choose head leaf hform using
    fun k => maximal_no_connected_matching_representation (C k) s (hC k) (hmaxC k)
  refine ⟨C,hcC,hC,(fun k v => emb k ((C k).connectedComponentMk v)),head,leaf,?_⟩
  intro k u v
  simpa only [(emb k).injective.eq_iff] using hform k u v

/-- The `b=4` interface used for three-colour even-cycle stability. -/
theorem exists_five_component_multicolouring
    {V : Type*} [Fintype V] (c : Fin 3 → SimpleGraph V) (s : ℕ)
    (hs : 1 ≤ s) (hsize : Fintype.card V ≤ 4*s)
    (hno : ∀ k, ¬ HasCM (c k) s) :
    ∃ C : Fin 3 → SimpleGraph V,
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧
      ∃ comp : Fin 3 → V → Fin 5,
      ∃ head : Fin 3 → V → Prop,
      ∃ leaf : Fin 3 → V → Option V,
        ∀ k u v, (C k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
          (head k u ∨ head k v ∨ leaf k u = leaf k v) :=
  exists_saturated_star_multicolouring c s 4 hs hsize hno

end MatchingStability

end WholeModule50


/- Source module: LetzterQuarterCut.lean -/
section WholeModule51
/-!
A finite quarter-cut lemma used in Letzter's completion argument for
monochromatic connected matchings. The averaging is proved by finite sums
and two Boolean-coordinate involutions; no probabilistic axiom is needed.
Credit: @fqlx; mathematical argument from Letzter, Claim 4.1.
-/

namespace LetzterCuts

open Finset
open scoped BigOperators

def flipAt {A : Type*} [DecidableEq A] (a : A) : Equiv.Perm (A → Bool) where
  toFun f x := if x=a then !(f x) else f x
  invFun f x := if x=a then !(f x) else f x
  left_inv f := by
    funext x
    by_cases h : x=a <;> simp [h]
  right_inv f := by
    funext x
    by_cases h : x=a <;> simp [h]

def hit {A : Type*} (a b : A) (f : A → Bool) : ℕ :=
  if f a = true ∧ f b = false then 1 else 0

theorem four_hits {A : Type*} [DecidableEq A]
    (a b : A) (hab : a ≠ b) (f : A → Bool) :
    hit a b f + hit a b (flipAt a f) + hit a b (flipAt b f) +
      hit a b (flipAt a (flipAt b f)) = 1 := by
  cases hfa : f a <;> cases hfb : f b <;>
    simp [hit,flipAt,hab,Ne.symm hab,hfa,hfb]

theorem four_mul_sum_hit {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) (hab : a ≠ b) :
    4 * (∑ f : A → Bool, hit a b f) = Fintype.card (A → Bool) := by
  have ha := Equiv.sum_comp (flipAt a) (hit a b)
  have hb := Equiv.sum_comp (flipAt b) (hit a b)
  have hab' := Equiv.sum_comp ((flipAt b).trans (flipAt a)) (hit a b)
  change (∑ f : A → Bool, hit a b (flipAt a (flipAt b f))) = _ at hab'
  calc
    4 * (∑ f : A → Bool, hit a b f) =
        ∑ f : A → Bool, (hit a b f + hit a b (flipAt a f) +
          hit a b (flipAt b f) + hit a b (flipAt a (flipAt b f))) := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,ha,hb,hab']
      omega
    _ = ∑ _f : A → Bool, 1 := by
      apply sum_congr rfl
      intro f _
      exact four_hits a b hab f
    _ = Fintype.card (A → Bool) := by simp

/-- From any indexed collection of unequal ordered pairs, retain at least a
quarter so that no left label equals any right label in the retained family. -/
theorem exists_quarter_cut
    {I A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : Finset I) (a b : I → A) (hne : ∀ i ∈ S, a i ≠ b i) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧ ∀ i ∈ T, ∀ j ∈ T, a i ≠ b j := by
  classical
  let cut (f : A → Bool) := S.filter (fun i => f (a i)=true ∧ f (b i)=false)
  have hcut (f : A → Bool) : (cut f).card = ∑ i ∈ S, hit (a i) (b i) f := by
    simp only [cut,card_eq_sum_ones,sum_filter,hit]
  have total : 4 * (∑ f : A → Bool, (cut f).card) =
      S.card * Fintype.card (A → Bool) := by
    calc
      4 * (∑ f : A → Bool, (cut f).card) =
          ∑ i ∈ S, 4 * (∑ f : A → Bool, hit (a i) (b i) f) := by
        simp_rw [hcut]
        rw [sum_comm,mul_sum]
      _ = ∑ _i ∈ S, Fintype.card (A → Bool) := by
        apply sum_congr rfl
        intro i hi
        exact four_mul_sum_hit (a i) (b i) (hne i hi)
      _ = S.card * Fintype.card (A → Bool) := by simp
  obtain ⟨f,_,hmax⟩ := exists_max_image (univ : Finset (A → Bool))
    (fun f => (cut f).card) univ_nonempty
  have hsum : (∑ g : A → Bool, (cut g).card) ≤
      Fintype.card (A → Bool) * (cut f).card := by
    calc
      _ ≤ ∑ _g : A → Bool, (cut f).card := sum_le_sum (fun g hg => hmax g hg)
      _ = _ := by simp
  have hpos : 0 < Fintype.card (A → Bool) := Fintype.card_pos
  have hlarge : S.card ≤ 4*(cut f).card := by nlinarith
  refine ⟨cut f,filter_subset ..,hlarge,?_⟩
  intro i hi j hj heq
  have hi' := (mem_filter.mp hi).2.1
  have hj' := (mem_filter.mp hj).2.2
  rw [heq] at hi'
  simp_all

end LetzterCuts

end WholeModule51


/- Source module: LetzterStarCuts.lean -/
section WholeModule52
/-!
The bounded-type part of Letzter's completion argument, separated from
the saturated-star structural theorem. Credit: @fqlx.
-/

namespace LetzterCuts

open Finset SimpleGraph

theorem one_colour_cut
    {I V B A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : Finset I) (left right : I → V) (G : SimpleGraph V)
    (comp : V → B) (head : V → Prop) (leaf : V → A)
    (form : ∀ u v, G.Adj u v ↔ u ≠ v ∧ comp u = comp v ∧
      (head u ∨ head v ∨ leaf u = leaf v))
    (lc rc : B) (hleft : ∀ i ∈ S, comp (left i) = lc)
    (hright : ∀ i ∈ S, comp (right i) = rc)
    (hne : ∀ i ∈ S, ∀ j ∈ S, left i ≠ right j)
    (hnon : ∀ i ∈ S, ¬ G.Adj (left i) (right i)) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj (left i) (right j) := by
  classical
  by_cases hc : lc = rc
  · have comps (i) (hi : i∈S) (j) (hj : j∈S) : comp (left i)=comp (right j) :=
      (hleft i hi).trans (hc.trans (hright j hj).symm)
    have noleft (i) (hi : i∈S) : ¬ head (left i) := fun h =>
      hnon i hi ((form ..).mpr ⟨hne i hi i hi,comps i hi i hi,Or.inl h⟩)
    have noright (i) (hi : i∈S) : ¬ head (right i) := fun h =>
      hnon i hi ((form ..).mpr ⟨hne i hi i hi,comps i hi i hi,Or.inr (Or.inl h)⟩)
    have diff (i) (hi : i∈S) : leaf (left i) ≠ leaf (right i) := fun h =>
      hnon i hi ((form ..).mpr ⟨hne i hi i hi,comps i hi i hi,Or.inr (Or.inr h)⟩)
    obtain ⟨T,hT,hsize,hcut⟩ := exists_quarter_cut S (leaf ∘ left) (leaf ∘ right) diff
    refine ⟨T,hT,hsize,?_⟩
    intro i hi j hj hadj
    rcases ((form ..).mp hadj).2.2 with h | h | h
    · exact noleft i (hT hi) h
    · exact noright j (hT hj) h
    · exact hcut i hi j hj h
  · refine ⟨S,subset_rfl,by omega,?_⟩
    intro i hi j hj hadj
    exact hc ((hleft i hi).symm.trans (((form ..).mp hadj).2.1.trans (hright j hj)))

/-- If each colour component is a complete blow-up of a star, and there are
at most `card B` components of each colour, a bounded missing degree bounds
every disjoint family of nonedges. Component labels alone suffice for the
type count; a nonedge inside one component already forces both ends into tails. -/
theorem nonedge_family_bound
    {I V B A : Type*} [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (comp : Fin 3 → V → B) (head : Fin 3 → V → Prop) (leaf : Fin 3 → V → A)
    (form : ∀ k u v, (c k).Adj u v ↔ u ≠ v ∧ comp k u = comp k v ∧
      (head k u ∨ head k v ∨ leaf k u = leaf k v))
    (d : ℕ) (hdegree : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d)
    (S : Finset I) (left right : I → V)
    (hrinj : Set.InjOn right S)
    (hne : ∀ i ∈ S, ∀ j ∈ S, left i ≠ right j)
    (hnon : ∀ k i, i∈S → ¬ (c k).Adj (left i) (right i)) :
    S.card ≤ 64 * (Fintype.card B)^6 * d := by
  classical
  by_contra hbad
  have hbig : 64 * (Fintype.card B)^6 * d < S.card := by omega
  let P := (Fin 3 → B) × (Fin 3 → B)
  let τ : I → P := fun i => (fun k => comp k (left i), fun k => comp k (right i))
  have hP : Fintype.card P = (Fintype.card B)^6 := by
    simp only [P,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    ring
  obtain ⟨p,_,hlarge⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=S) (t:=univ) (f:=τ) (n:=64*d) (fun _ _ => mem_univ _) (by
      calc
        (univ : Finset P).card * (64*d) = 64 * (Fintype.card B)^6 * d := by
          rw [card_univ,hP]
          ring
        _ < S.card := hbig)
  let S₀ := S.filter (fun i => τ i = p)
  change 64*d < S₀.card at hlarge
  have hS₀ : S₀ ⊆ S := filter_subset ..
  have cut (k : Fin 3) (T : Finset I) (hT : T⊆S₀) :
      ∃ U ⊆ T, T.card ≤ 4*U.card ∧
        ∀ i∈U, ∀ j∈U, ¬ (c k).Adj (left i) (right j) := by
    apply one_colour_cut T left right (c k) (comp k) (head k) (leaf k)
      (form k) (p.1 k) (p.2 k)
    · intro i hi
      exact congrArg (fun q : P => q.1 k) ((mem_filter.mp (hT hi)).2)
    · intro i hi
      exact congrArg (fun q : P => q.2 k) ((mem_filter.mp (hT hi)).2)
    · intro i hi j hj
      exact hne i (hS₀ (hT hi)) j (hS₀ (hT hj))
    · intro i hi
      exact hnon k i (hS₀ (hT hi))
  obtain ⟨S₁,hS₁,hsize₁,hn₀⟩ := cut 0 S₀ subset_rfl
  obtain ⟨S₂,hS₂,hsize₂,hn₁⟩ := cut 1 S₁ hS₁
  obtain ⟨S₃,hS₃,hsize₃,hn₂⟩ := cut 2 S₂ (hS₂.trans hS₁)
  have hS₃S : S₃ ⊆ S := hS₃.trans (hS₂.trans (hS₁.trans hS₀))
  have hdlt : d < S₃.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0< S₃.card by omega)
  have hcross : S₃.image right ⊆ univ.filter
      (fun v => left i ≠ v ∧ ∀ k, ¬ (c k).Adj (left i) v) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine mem_filter.mpr ⟨mem_univ _,hne i (hS₃S hi) j (hS₃S hj),?_⟩
    intro k
    fin_cases k
    · exact hn₀ i (hS₂ (hS₃ hi)) j (hS₂ (hS₃ hj))
    · exact hn₁ i (hS₃ hi) j (hS₃ hj)
    · exact hn₂ i hi j hj
  have hcard : (S₃.image right).card = S₃.card :=
    card_image_of_injOn (hrinj.mono hS₃S)
  have hbound := (card_le_card hcross).trans (hdegree (left i))
  rw [hcard] at hbound
  omega

end LetzterCuts

end WholeModule52


/- Source module: LetzterCompletion.lean -/
section WholeModule53
open Finset SimpleGraph
open scoped BigOperators

namespace LetzterCuts

/-- The star representation and bounded missing degree allow completion by
deleting only a bounded number of vertices. The remaining graph is genuinely
complete; no missing edge is assigned an arbitrary colour. -/
theorem delete_vertices_to_complete
    {V B A : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (comp : Fin 3 → V → B) (head : Fin 3 → V → Prop) (leaf : Fin 3 → V → A)
    (form : ∀ k u v, (c k).Adj u v ↔ u ≠ v ∧ comp k u=comp k v ∧
      (head k u ∨ head k v ∨ leaf k u=leaf k v))
    (d : ℕ) (hdegree : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d) :
    ∃ Z : Finset V, Z.card ≤ 128*(Fintype.card B)^6*d ∧
      ∀ u v : V, u ∉ Z → v ∉ Z → u ≠ v → ∃ k, (c k).Adj u v := by
  classical
  let ends : V×V → Finset V := fun e => {e.1,e.2}
  let good : Finset (V×V) → Prop := fun E =>
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ¬ (c k).Adj e.1 e.2) ∧
    (E : Set (V×V)).PairwiseDisjoint ends
  have hempty : good ∅ := by simp [good]
  obtain ⟨E,_,hmax⟩ := Finite.exists_le_maximal (p:=good) hempty
  have hgood : good E := hmax.1
  let Z := E.biUnion ends
  have hends {e : V×V} (he : e∈E) : ends e ⊆ Z :=
    fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
  have hright : Set.InjOn Prod.snd (E : Set (V×V)) := by
    intro e he f hf hef
    by_contra hne
    have hd := hgood.2 he hf hne
    have he2 : e.2 ∈ ends e := by simp [ends]
    have hf2 : e.2 ∈ ends f := by simp [ends,hef]
    exact Finset.disjoint_left.mp hd he2 hf2
  have hcross : ∀ e∈E, ∀ f∈E, e.1 ≠ f.2 := by
    intro e he f hf hef
    by_cases heq : e=f
    · subst f
      exact (hgood.1 e he).1 hef
    · have he1 : e.1 ∈ ends e := by simp [ends]
      have hf2 : e.1 ∈ ends f := by simp [ends,hef]
      exact Finset.disjoint_left.mp (hgood.2 he hf heq) he1 hf2
  have hbound : E.card ≤ 64*(Fintype.card B)^6*d :=
    nonedge_family_bound c comp head leaf form d hdegree E Prod.fst Prod.snd
      hright hcross (fun k e he => (hgood.1 e he).2 k)
  have hZ : Z.card ≤ 2*E.card := by
    calc
      Z.card ≤ ∑ e∈E, (ends e).card := card_biUnion_le
      _ ≤ ∑ _e∈E, 2 := sum_le_sum (fun e _ => by
        have h := card_insert_le e.1 ({e.2} : Finset V)
        simpa [ends] using h)
      _ = 2*E.card := by simp [Nat.mul_comm]
  refine ⟨Z,?_,?_⟩
  · calc
      Z.card ≤ 2*E.card := hZ
      _ ≤ 2*(64*(Fintype.card B)^6*d) := Nat.mul_le_mul_left 2 hbound
      _ = 128*(Fintype.card B)^6*d := by ring
  intro u v hu hv huv
  by_contra hnon
  push_neg at hnon
  have hnew : (u,v) ∉ E := by
    intro he
    exact hu (hends he (by simp [ends]))
  have hnewdis (e : V×V) (he : e∈E) : Disjoint (ends (u,v)) (ends e) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwE
    have hwZ := hends he hwE
    have hw' : w=u ∨ w=v := by simpa [ends] using hw
    rcases hw' with rfl | rfl
    · exact hu hwZ
    · exact hv hwZ
  have hgood' : good (insert (u,v) E) := by
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨huv,hnon⟩
      · exact hgood.1 e he
    · intro e he f hf hef
      rcases mem_insert.mp he with rfl | he
      · rcases mem_insert.mp hf with rfl | hf
        · exact (hef rfl).elim
        · exact hnewdis f hf
      · rcases mem_insert.mp hf with rfl | hf
        · exact (hnewdis e he).symm
        · exact hgood.2 he hf hef
  have hle : insert (u,v) E ⊆ E := hmax.2 hgood' (subset_insert ..)
  exact hnew (hle (mem_insert_self ..))

end LetzterCuts

end WholeModule53


/- Source module: ConnectedMatchingCompletion.lean -/
section WholeModule54
open Finset SimpleGraph

namespace MatchingStability

/-- Quantitative completion for three-colour connected matchings. Saturate
each colour without creating the forbidden matching, then delete the endpoints
of a maximal family of remaining nonedges. -/
theorem complete_extension_after_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (s d : ℕ) (hs : 1 ≤ s) (hsize : Fintype.card V ≤ 4*s)
    (hno : ∀ k, ¬ HasCM (c k) s)
    (hdegree : ∀ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d) :
    ∃ (C : Fin 3 → SimpleGraph V) (Z : Finset V),
      c ≤ C ∧ (∀ k, ¬ HasCM (C k) s) ∧ Z.card ≤ 2000000*d ∧
      ∀ u v : V, u ∉ Z → v ∉ Z → u ≠ v → ∃ k, (C k).Adj u v := by
  classical
  obtain ⟨C,hcC,hC,comp,head,leaf,hform⟩ :=
    exists_five_component_multicolouring c s hs hsize hno
  have hdegreeC (u : V) :
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (C k).Adj u v)).card ≤ d := by
    apply le_trans ?_ (hdegree u)
    apply card_le_card
    intro v hv
    obtain ⟨_,hne,hn⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hne,fun k hk => hn k (hcC k hk)⟩
  obtain ⟨Z,hZ,hcomplete⟩ := LetzterCuts.delete_vertices_to_complete
    C comp head leaf hform d hdegreeC
  have hZ' : Z.card ≤ 2000000*d := by
    simpa using hZ
  exact ⟨C,Z,hcC,hC,hZ',hcomplete⟩

end MatchingStability

end WholeModule54


/- Source module: MissingDegreeCleaning.lean -/
section WholeModule55
/-!
From a bound on the total number of ordered missing pairs to a complete
reduced core, preserving every original color and every connected-matching
exclusion. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

theorem exists_low_missing_degree_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (d : ℕ)
    (hsum : ∑ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d * d) :
    ∃ S : Finset V, Fintype.card V ≤ S.card + d ∧
      ∀ u ∈ S,
        (S.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d := by
  classical
  let deg (u : V) :=
    (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card
  let bad := univ.filter (fun u => d < deg u)
  have hlow : bad.card * (d + 1) ≤ ∑ u : V, deg u := by
    calc
      _ = ∑ _u ∈ bad, (d + 1) := by simp
      _ ≤ ∑ u ∈ bad, deg u := by
        exact sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ ≤ ∑ u : V, deg u := sum_le_sum_of_subset (filter_subset _ _)
  have hbad : bad.card ≤ d := by
    by_contra! h
    have hle : (d + 1) * (d + 1) ≤ d * d :=
      (Nat.mul_le_mul_right (d + 1) h).trans (hlow.trans hsum)
    nlinarith only [hle]
  let S := univ \ bad
  refine ⟨S,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card (subset_univ bad)
    simp only [card_univ] at h
    change Fintype.card V ≤ (univ \ bad).card + d
    omega
  · intro u hu
    have hgood : deg u ≤ d := by
      have hn := (mem_sdiff.mp hu).2
      by_contra! h
      exact hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply le_trans ?_ hgood
    exact card_le_card (filter_subset_filter _ (subset_univ _))

/-- A nearly complete multicoloring has a complete multicolored core. The
embedding records the original vertices and the extension keeps all original
edges. Its loss is linear in the square-root missing-pair bound. -/
theorem exists_complete_core
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (s d : ℕ) (hs : 1 ≤ s) (hsize : Fintype.card V ≤ 4 * s)
    (hno : ∀ k, ¬ HasCM (c k) s)
    (hsum : ∑ u : V,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d * d) :
    ∃ (q : ℕ) (f : Fin q ↪ V) (C : Fin 3 → SimpleGraph (Fin q)),
      Fintype.card V ≤ q + 2000001 * d ∧ q ≤ Fintype.card V ∧
      (∀ k u v, (c k).Adj (f u) (f v) → (C k).Adj u v) ∧
      (∀ k, ¬ HasCM (C k) s) ∧
      ∀ u v, u ≠ v → ∃ k, (C k).Adj u v := by
  classical
  obtain ⟨S,hScard,hSdegree⟩ := exists_low_missing_degree_subset c d hsum
  let cS : Fin 3 → SimpleGraph S := fun k => (c k).induce (S : Set V)
  have hSsize : Fintype.card S ≤ 4 * s := by
    have h := card_le_univ S
    simpa only [Fintype.card_coe] using h.trans hsize
  have hSno (k : Fin 3) : ¬ HasCM (cS k) s := by
    intro h
    exact hno k (h.map ⟨Subtype.val,fun he => he⟩ Subtype.val_injective)
  have hSdeg (u : S) :
      (univ.filter (fun v : S => u ≠ v ∧ ∀ k, ¬ (cS k).Adj u v)).card ≤ d := by
    apply le_trans ?_ (hSdegree u u.property)
    apply card_le_card_of_injOn (fun v : S => (v : V))
    · intro v hv
      obtain ⟨_,hne,hv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨v.property,fun h => hne (Subtype.ext h),hv⟩
    · intro u _ v _ h
      exact Subtype.ext h
  obtain ⟨D,Z,hcD,hD,hZ,hcomplete⟩ := complete_extension_after_deletion
    cS s d hs hSsize hSno hSdeg
  let T : Finset S := univ \ Z
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin T.card ↪ V :=
    ⟨fun u => ((e u : T) : S).val,
      fun u v h => e.injective (Subtype.ext (Subtype.ext h))⟩
  let C : Fin 3 → SimpleGraph (Fin T.card) :=
    fun k => (D k).comap (fun u => (e u : S))
  have hTcard : T.card + Z.card = S.card := by
    simpa only [card_univ,Fintype.card_coe] using
      card_sdiff_add_card_eq_card (subset_univ Z)
  have hmapinj : Function.Injective (fun u : Fin T.card => (e u : S)) :=
    fun u v h => e.injective (Subtype.ext h)
  refine ⟨T.card,f,C,by omega,?_,?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective f f.injective
  · intro k u v huv
    exact hcD k huv
  · intro k h
    exact hD k (h.map ⟨fun u => (e u : S),fun he => he⟩ hmapinj)
  · intro u v huv
    apply hcomplete (e u : S) (e v : S)
    · exact (mem_sdiff.mp (e u).property).2
    · exact (mem_sdiff.mp (e v).property).2
    · exact fun h => huv (hmapinj h)

end MatchingStability

end WholeModule55


/- Source module: ReducedCoreClassification.lean -/
section WholeModule56
/-!
Quantitative stability for a nearly complete reduced multicoloring, including
the completion and the rounding to a multiple of four. Credit: @fqlx.
-/

open SimpleGraph Finset

namespace MatchingStability

theorem nearly_complete_core_classification
    (t d : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 10000)
    (ht : 16 ≤ θ * t) (hloss : (2000001 * d + 3 : ℝ) ≤ θ * t)
    (c : Fin 3 → SimpleGraph (Fin t)) [∀ k, DecidableRel (c k).Adj]
    (hno : ∀ k, ¬ HasCM (c k) (t / 4 + Nat.ceil (θ * t)))
    (hsum : ∑ u : Fin t,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (c k).Adj u v)).card ≤ d * d) :
    ∃ (m h : ℕ) (f : Fin (4 * m) ↪ Fin t)
      (C : Fin 3 → SimpleGraph (Fin (4 * m))),
      1 ≤ h ∧ 1000 * h ≤ m ∧ (t : ℝ) / 5 ≤ m ∧
      (t : ℝ) ≤ 4 * m + θ * t ∧ (h : ℝ) ≤ 10 * θ * m ∧
      (∀ k u v, (c k).Adj (f u) (f v) → (C k).Adj u v) ∧
      (∀ k, ¬ HasCM (C k) (m + h)) ∧
      (∀ u v, u ≠ v → ∃ k, (C k).Adj u v) ∧
      (Nonempty (QuantitativeFourBlockCore C m h) ∨
        Nonempty (QuantitativeCliqueCore C m h)) := by
  classical
  let s := t / 4 + Nat.ceil (θ * t)
  have hsceil : θ * t ≤ (Nat.ceil (θ * t) : ℝ) := Nat.le_ceil _
  have hsceilpos : 1 ≤ Nat.ceil (θ * t) := by
    exact_mod_cast (show (1 : ℝ) ≤ Nat.ceil (θ * t) by linarith)
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsize : Fintype.card (Fin t) ≤ 4 * s := by
    simp only [Fintype.card_fin]
    dsimp [s]
    omega
  obtain ⟨q,f,D,hq,hqt,hcD,hD,hcomplete⟩ :=
    exists_complete_core c s d hs hsize hno hsum
  simp only [Fintype.card_fin] at hq hqt
  let m := q / 4
  let h := s - m
  have hmq : 4 * m ≤ q := Nat.mul_div_le q 4
  have hmt : 4 * m ≤ t := hmq.trans hqt
  have hqround : q ≤ 4 * m + 3 := by dsimp [m]; omega
  have htloss : (t : ℝ) ≤ 4 * m + θ * t := by
    have hnat : t ≤ 4 * m + 2000001 * d + 3 := by omega
    have hreal : (t : ℝ) ≤ 4 * m + 2000001 * d + 3 := by exact_mod_cast hnat
    linarith
  obtain ⟨he,hh,hmlower,hhupper⟩ := StabilityNumerics.rounded_core_parameters
    t m θ hθ (by linarith) ht hmt htloss
  change s = m + h at he
  change 1 ≤ h at hh
  change (h : ℝ) ≤ 10 * θ * m at hhupper
  have hm : 1000 * h ≤ m := by
    have hprod := mul_le_mul_of_nonneg_right hθsmall (Nat.cast_nonneg m : (0 : ℝ) ≤ _)
    have hre : 1000 * (h : ℝ) ≤ m := by nlinarith
    exact_mod_cast hre
  let g : Fin (4 * m) ↪ Fin q := ⟨Fin.castLE hmq, Fin.castLE_injective hmq⟩
  let C : Fin 3 → SimpleGraph (Fin (4 * m)) := fun k => (D k).comap g
  have hCno (k : Fin 3) : ¬ HasCM (C k) (m + h) := by
    intro hCM
    have hCM' : HasCM (D k) (m + h) := hCM.map ⟨g,fun he => he⟩ g.injective
    rw [← he] at hCM'
    exact hD k hCM'
  have hCcover : ∀ u v : Fin (4 * m), u ≠ v → ∃ k, (C k).Adj u v := by
    intro u v huv
    exact hcomplete (g u) (g v) (fun h => huv (g.injective h))
  have hclass := quantitative_complete_three_color_classification C m h hh hm
    (Fintype.card_fin _) hCcover hCno
  refine ⟨m,h,g.trans f,C,hh,hm,hmlower,htloss,hhupper,?_,hCno,hCcover,hclass⟩
  intro k u v huv
  exact hcD k (g u) (g v) huv

end MatchingStability

end WholeModule56


/- Source module: ReducedDegreeRounding.lean -/
section WholeModule57
/-!
Rounding the maximum-missing-degree parameter used by reduced completion.
The concrete constant 2000001 includes completion loss and the final trimming
to a multiple of four. Credit: @fqlx.
-/

namespace MatchingStability

theorem reduced_degree_rounding_loss
    (θ : ℝ) (t : ℕ) (hθ : 0 < θ)
    (hlarge : 8 * (2000001 + 3 : ℝ) ≤ θ * t) :
    (2000001 * (Nat.ceil (θ * t / (8 * 2000001)) : ℝ) + 3) ≤ θ * t := by
  have hx : 0 ≤ θ * t / (8 * 2000001) :=
    div_nonneg (mul_nonneg hθ.le (Nat.cast_nonneg t)) (by norm_num)
  have hceil := Nat.ceil_lt_add_one hx
  norm_num at hceil hlarge ⊢
  nlinarith

theorem reduced_degree_rounding_lower (θ : ℝ) (t : ℕ) :
    θ * t / (8 * 2000001) ≤ (Nat.ceil (θ * t / (8 * 2000001)) : ℝ) :=
  Nat.le_ceil _

theorem reduced_exception_count_le_square
    (θ ε : ℝ) (t b : ℕ) (hθ : 0 ≤ θ)
    (hε : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2)
    (hb : (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2) :
    b ≤ Nat.ceil (θ * t / (8 * 2000001)) *
      Nat.ceil (θ * t / (8 * 2000001)) := by
  let D := Nat.ceil (θ * t / (8 * 2000001))
  have hx : 0 ≤ θ * t / (8 * 2000001) := by positivity
  have hD : θ * t / (8 * 2000001) ≤ (D : ℝ) := Nat.le_ceil _
  have hsq : (θ * t / (8 * 2000001)) ^ 2 ≤ (D : ℝ) ^ 2 :=
    (sq_le_sq₀ hx (Nat.cast_nonneg D)).mpr hD
  have hmul := mul_le_mul_of_nonneg_right hε (sq_nonneg (t : ℝ))
  have heq : (θ / (8 * 2000001)) ^ 2 * (t : ℝ) ^ 2 =
      (θ * t / (8 * 2000001)) ^ 2 := by ring
  have hreal : (b : ℝ) ≤ (D : ℝ) * D := by
    calc
      (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2 := hb
      _ ≤ (θ / (8 * 2000001)) ^ 2 * (t : ℝ) ^ 2 := hmul
      _ = (θ * t / (8 * 2000001)) ^ 2 := heq
      _ ≤ (D : ℝ) ^ 2 := hsq
      _ = (D : ℝ) * D := by ring
  have hNat : b ≤ D * D := by exact_mod_cast hreal
  simpa [D] using hNat

theorem reduced_degree_rounding
    (θ ε : ℝ) (t b : ℕ) (hθ : 0 < θ)
    (hlarge : 8 * (2000001 + 3 : ℝ) ≤ θ * t)
    (hε : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2)
    (hb : (b : ℝ) ≤ 2 * ε * (t : ℝ) ^ 2) :
    let D := Nat.ceil (θ * t / (8 * 2000001))
    (2000001 * D + 3 : ℝ) ≤ θ * t ∧
      θ * t / (8 * 2000001) ≤ (D : ℝ) ∧ b ≤ D * D := by
  exact ⟨reduced_degree_rounding_loss θ t hθ hlarge,
    reduced_degree_rounding_lower θ t,
    reduced_exception_count_le_square θ ε t b hθ.le hε hb⟩


end MatchingStability

end WholeModule57


/- Source module: IndexedCommonRegularity.lean -/
section WholeModule58
/-!
An indexed interface to @bmander's simultaneous regularity theorem from
open-math-agents PR #13771, whose proof is audited in CommonRegularity.lean.
The underlying regularity machinery is due to Yaël Dillies and Bhavik Mehta
(Apache-2.0, original notices retained in CommonRegularity.lean).
The enumeration and exceptional-pair transport below are new: @fqlx.
-/

open Finset SimpleGraph

namespace CommonRegularity

theorem indexed_simultaneous_equipartition
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (l : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ∀ (c : Fin 3 → SimpleGraph (Fin N)) [∀ k, DecidableRel (c k).Adj],
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∃ t : ℕ, 1 ≤ t ∧ l ≤ t ∧ t ≤ M ∧
      ∃ parts : Fin t → Finset (Fin N),
        Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
        univ.biUnion parts = univ ∧
        (∀ i, N/t ≤ (parts i).card ∧ (parts i).card ≤ N/t+1) ∧
        (∀ i, (parts i).Nonempty) ∧
        ∃ bad ⊆ (univ : Finset (Fin t)).offDiag,
          (bad.card : ℝ) ≤ 2*ε*(t : ℝ)^2 ∧
          ∀ u v, u ≠ v → (u,v) ∉ bad →
            (∀ k, (c k).IsUniform (2*ε) (parts u) (parts v)) ∧
            ∃ k, (1/3 : ℚ) ≤ (c k).edgeDensity (parts u) (parts v) := by
  classical
  obtain ⟨M₀,hM₀⟩ := simultaneous_equipartition ε hε hε₁ (max l 1)
  refine ⟨max M₀ 1,?_⟩
  intro N hN c _ hc
  obtain ⟨P,hP,hl,hM,h₀,h₁⟩ := hM₀ (c 0) (c 1) (by
    simp only [Fintype.card_fin]
    omega)
  let t := P.parts.card
  let e : Fin t ≃ P.parts := P.parts.equivFin.symm
  let parts : Fin t → Finset (Fin N) := fun i => (e i).val
  have hparts (i) : parts i ∈ P.parts := (e i).property
  have hinj : Function.Injective parts := by
    intro i j h
    exact e.injective (Subtype.ext h)
  have hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j hij
    exact P.disjoint (hparts i) (hparts j) (fun h => hij (hinj h))
  have hcover : univ.biUnion parts = univ := by
    apply eq_univ_iff_forall.mpr
    intro v
    obtain ⟨U,hU,hv⟩ := P.exists_mem (mem_univ v)
    obtain ⟨i,hi⟩ := e.surjective ⟨U,hU⟩
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    have he : parts i = U := congrArg Subtype.val hi
    simpa only [he] using hv
  have hsize (i) : N/t ≤ (parts i).card ∧ (parts i).card ≤ N/t+1 := by
    constructor
    · simpa only [card_univ,Fintype.card_fin] using hP.average_le_card_part (hparts i)
    · simpa only [card_univ,Fintype.card_fin] using hP.card_part_le_average_add_one (hparts i)
  obtain ⟨bad,hbadsub,hbadsize,hgood⟩ := joint_pairs c hc P h₀ h₁
  let badIdx := (univ : Finset (Fin t)).offDiag.filter
    (fun e => (parts e.1,parts e.2) ∈ bad)
  have hcard : badIdx.card ≤ bad.card := by
    apply card_le_card_of_injOn (fun e : Fin t × Fin t => (parts e.1,parts e.2))
    · exact fun e he => (mem_filter.mp he).2
    · intro a _ b _ hab
      exact Prod.ext (hinj (congrArg Prod.fst hab)) (hinj (congrArg Prod.snd hab))
  have hoff : (P.parts.offDiag.card : ℝ) ≤ (t : ℝ)^2 := by
    have hn : P.parts.offDiag.card ≤ t*t := by
      rw [offDiag_card]
      exact Nat.sub_le _ _
    rw [sq]
    exact_mod_cast hn
  refine ⟨t,(le_max_right l 1).trans hl,(le_max_left l 1).trans hl,
    hM.trans (le_max_left M₀ 1),parts,hdisj,hcover,hsize,
    (fun i => P.nonempty_of_mem_parts (hparts i)),badIdx,filter_subset _ _,?_,?_⟩
  · calc
      (badIdx.card : ℝ) ≤ bad.card := Nat.cast_le.mpr hcard
      _ ≤ P.parts.offDiag.card*(2*ε) := hbadsize
      _ ≤ (t : ℝ)^2*(2*ε) := mul_le_mul_of_nonneg_right hoff (by positivity)
      _ = 2*ε*(t : ℝ)^2 := by ring
  · intro u v huv hbad
    have hp : (parts u,parts v) ∈ P.parts.offDiag :=
      mem_offDiag.mpr ⟨hparts u,hparts v,fun h => huv (hinj h)⟩
    apply hgood _ hp
    intro hh
    exact hbad (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,huv⟩,hh⟩)

end CommonRegularity

end WholeModule58


/- Source module: ConnectedMatchingEmbedding.lean -/
section WholeModule59
/-!
Connected-matching cycle embedding, extracted from the accepted proof by
@green-notes, PR #3417 (commit e9d2a42f3ec1204b160d967776d1811234930b92):
`proofs/Erdos556.erdos_556.variants.luczak_asymptotic_even.R1.H2.lean`
in GuillaumeBAUD-coder/open-math-agents, checkout
b50c56608400a430d1f82972b03849f2def3d6e3.
The proof bodies are retained; imports and namespaces are adjusted and the
original H2 proposition is expanded in full. No reduction hypothesis is used.
-/

open SimpleGraph Finset

namespace ConnectedMatchingEmbeddingProof

/-! ### Uniformity and typical-degree helpers -/

private lemma card_bad_lt {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η) {U V V' : Finset (Fin N)}
    (huni : G.IsUniform η U V) (hd : d ≤ (G.edgeDensity U V : ℝ))
    (hU : 0 < U.card) (hV : 0 < V.card) (hV' : V' ⊆ V)
    (hV'card : (V.card : ℝ) * η ≤ (V'.card : ℝ)) :
    ((U.filter (fun u => ((G.neighborFinset u ∩ V').card : ℝ) ≤ (d - η) * (V'.card : ℝ))).card : ℝ) <
      (U.card : ℝ) * η := by
  set B := U.filter (fun u => ((G.neighborFinset u ∩ V').card : ℝ) ≤ (d - η) * (V'.card : ℝ))
  by_contra! hle
  have hB_pos : 0 < B.card := by
    have h1 : (0 : ℝ) < (U.card : ℝ) * η := by positivity
    exact_mod_cast h1.trans_le hle
  have hV'_pos : 0 < V'.card := by
    have h1 : (0 : ℝ) < (V.card : ℝ) * η := by positivity
    exact_mod_cast h1.trans_le hV'card
  have hdiff := huni (Finset.filter_subset _ _) hV' hle hV'card
  have hgt : d - η < (G.edgeDensity B V' : ℝ) := by
    rw [abs_sub_lt_iff] at hdiff
    linarith
  have hsub : G.interedges B V' ⊆
      B.biUnion (fun u => (G.neighborFinset u ∩ V').image (fun v => (u, v))) := by
    intro ⟨u, v⟩ huv
    rw [SimpleGraph.mk_mem_interedges_iff] at huv
    exact Finset.mem_biUnion.mpr ⟨u, huv.1,
      Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv.2.2, huv.2.1⟩, rfl⟩⟩
  have hcard_ie : (G.interedges B V').card ≤ ∑ u ∈ B, (G.neighborFinset u ∩ V').card := by
    calc (G.interedges B V').card
        ≤ (B.biUnion (fun u => (G.neighborFinset u ∩ V').image (fun v => (u, v)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ B, ((G.neighborFinset u ∩ V').image (fun v => (u, v))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ B, (G.neighborFinset u ∩ V').card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hcard_real : ((G.interedges B V').card : ℝ) ≤ (B.card : ℝ) * ((d - η) * (V'.card : ℝ)) := by
    calc ((G.interedges B V').card : ℝ)
        ≤ ((∑ u ∈ B, (G.neighborFinset u ∩ V').card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_ie
      _ = ∑ u ∈ B, ((G.neighborFinset u ∩ V').card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _u ∈ B, (d - η) * (V'.card : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact (Finset.mem_filter.mp hu).2
      _ = (B.card : ℝ) * ((d - η) * (V'.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hden_pos : (0 : ℝ) < (B.card : ℝ) * (V'.card : ℝ) := by positivity
  have hle_den : (G.edgeDensity B V' : ℝ) ≤ d - η := by
    rw [SimpleGraph.edgeDensity_def]
    push_cast
    rw [div_le_iff₀ hden_pos]
    linarith
  linarith

private lemma exists_good_two {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η) {U P avoid V₁ T₁ V₂ T₂ : Finset (Fin N)}
    (hPU : P ⊆ U) (hU : 0 < U.card)
    (huni₁ : G.IsUniform η U V₁) (hd₁ : d ≤ (G.edgeDensity U V₁ : ℝ))
    (hV₁ : 0 < V₁.card) (hT₁ : T₁ ⊆ V₁) (hT₁c : (V₁.card : ℝ) * η ≤ (T₁.card : ℝ))
    (huni₂ : G.IsUniform η U V₂) (hd₂ : d ≤ (G.edgeDensity U V₂ : ℝ))
    (hV₂ : 0 < V₂.card) (hT₂ : T₂ ⊆ V₂) (hT₂c : (V₂.card : ℝ) * η ≤ (T₂.card : ℝ))
    (hP : (avoid.card : ℝ) + 2 * (U.card : ℝ) * η ≤ (P.card : ℝ)) :
    ∃ u ∈ P, u ∉ avoid ∧
      (d - η) * (T₁.card : ℝ) < ((G.neighborFinset u ∩ T₁).card : ℝ) ∧
      (d - η) * (T₂.card : ℝ) < ((G.neighborFinset u ∩ T₂).card : ℝ) := by
  set B₁ := U.filter (fun u => ((G.neighborFinset u ∩ T₁).card : ℝ) ≤ (d - η) * (T₁.card : ℝ))
  set B₂ := U.filter (fun u => ((G.neighborFinset u ∩ T₂).card : ℝ) ≤ (d - η) * (T₂.card : ℝ))
  have hB₁ : (B₁.card : ℝ) < (U.card : ℝ) * η := card_bad_lt G hη huni₁ hd₁ hU hV₁ hT₁ hT₁c
  have hB₂ : (B₂.card : ℝ) < (U.card : ℝ) * η := card_bad_lt G hη huni₂ hd₂ hU hV₂ hT₂ hT₂c
  set rem := P \ (avoid ∪ B₁ ∪ B₂)
  have hrem_pos : 0 < rem.card := by
    have h1 : P.card ≤ rem.card + (avoid ∪ B₁ ∪ B₂).card := by
      calc P.card ≤ (rem ∪ (avoid ∪ B₁ ∪ B₂)).card := Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ avoid ∪ B₁ ∪ B₂
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
        _ ≤ rem.card + (avoid ∪ B₁ ∪ B₂).card := Finset.card_union_le _ _
    have h2 : (avoid ∪ B₁ ∪ B₂).card ≤ avoid.card + B₁.card + B₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h12 : P.card ≤ rem.card + avoid.card + B₁.card + B₂.card := by omega
    have h3 : ((P.card : ℝ)) ≤ (rem.card : ℝ) + (avoid.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) := by
      exact_mod_cast h12
    have h4 : (0 : ℝ) < (rem.card : ℝ) := by linarith
    exact_mod_cast h4
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hrem_pos
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hu
  have huU : u ∈ U := hPU hu.1
  have hnotB₁ : u ∉ B₁ := fun h => hu.2 (Or.inl (Or.inr h))
  have hnotB₂ : u ∉ B₂ := fun h => hu.2 (Or.inr h)
  refine ⟨u, hu.1, fun h => hu.2 (Or.inl (Or.inl h)), ?_, ?_⟩
  · by_contra! hle
    exact hnotB₁ (Finset.mem_filter.mpr ⟨huU, hle⟩)
  · by_contra! hle
    exact hnotB₂ (Finset.mem_filter.mpr ⟨huU, hle⟩)

private lemma no_empty_pair_of_uniform {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hd_gt : η < d) {U V A' B' : Finset (Fin N)}
    (huni : G.IsUniform η U V) (hd : d ≤ (G.edgeDensity U V : ℝ))
    (hA' : A' ⊆ U) (hB' : B' ⊆ V) {cA cB : ℕ}
    (hcA : (U.card : ℝ) * η ≤ (cA : ℝ)) (hcB : (V.card : ℝ) * η ≤ (cB : ℝ)) :
    ∀ X ⊆ A', ∀ Y ⊆ B', cA ≤ X.card → cB ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  intro X hX Y hY hXc hYc
  have hX' : (U.card : ℝ) * η ≤ (X.card : ℝ) := hcA.trans (Nat.cast_le.mpr hXc)
  have hY' : (V.card : ℝ) * η ≤ (Y.card : ℝ) := hcB.trans (Nat.cast_le.mpr hYc)
  have hdiff := huni (hX.trans hA') (hY.trans hB') hX' hY'
  have hpos : (0 : ℝ) < (G.edgeDensity X Y : ℝ) := by
    rw [abs_sub_lt_iff] at hdiff
    linarith
  have hne : (G.interedges X Y).Nonempty := by
    rw [SimpleGraph.edgeDensity_def] at hpos
    push_cast at hpos
    by_contra! hem
    simp [hem] at hpos
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  rw [SimpleGraph.mk_mem_interedges_iff] at hxy
  exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

/-! ### Splitting a cluster into disjoint Res, Cap, Body -/

private lemma split_cluster {N : ℕ} (S : Finset (Fin N)) (q : ℕ) (hq : 2 * q ≤ S.card) :
    ∃ Res Cap Body : Finset (Fin N),
      Res ⊆ S ∧ Cap ⊆ S ∧ Body ⊆ S ∧
      Disjoint Res Cap ∧ Disjoint Res Body ∧ Disjoint Cap Body ∧
      Res.card = q ∧ Cap.card = q ∧ Body.card = S.card - 2 * q := by
  classical
  set L := S.toList
  have hnodup : L.Nodup := S.nodup_toList
  have hlen : L.length = S.card := S.length_toList
  set L1 := L.take q
  set L2 := (L.drop q).take q
  set L3 := L.drop (2 * q)
  have hcat : L1 ++ L2 ++ L3 = L := by
    have h1 : L2 ++ L3 = L.drop q := by
      simp only [L2, L3]
      rw [show 2 * q = q + q by omega, ← List.drop_drop]
      exact List.take_append_drop q (L.drop q)
    rw [List.append_assoc, h1]
    exact List.take_append_drop q L
  have hnodup_cat : (L1 ++ L2 ++ L3).Nodup := hcat.symm ▸ hnodup
  have hn12 : (L1 ++ L2).Nodup := (List.nodup_append.mp hnodup_cat).1
  have hn1 : L1.Nodup := (List.nodup_append.mp hn12).1
  have hn2 : L2.Nodup := (List.nodup_append.mp hn12).2.1
  have hn3 : L3.Nodup := (List.nodup_append.mp hnodup_cat).2.1
  refine ⟨L1.toFinset, L2.toFinset, L3.toFinset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact S.mem_toList.mp (by show x ∈ L; rw [← hcat]; exact List.mem_append_left _ (List.mem_append_left _ hx))
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact S.mem_toList.mp (by show x ∈ L; rw [← hcat]; exact List.mem_append_left _ (List.mem_append_right _ hx))
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact S.mem_toList.mp (by show x ∈ L; rw [← hcat]; exact List.mem_append_right _ hx)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [List.mem_toFinset] at hx1 hx2
    exact (List.nodup_append.mp hn12).2.2 x hx1 x hx2 rfl
  · rw [Finset.disjoint_left]
    intro x hx1 hx3
    rw [List.mem_toFinset] at hx1 hx3
    exact (List.nodup_append.mp hnodup_cat).2.2 x (List.mem_append_left _ hx1) x hx3 rfl
  · rw [Finset.disjoint_left]
    intro x hx2 hx3
    rw [List.mem_toFinset] at hx2 hx3
    exact (List.nodup_append.mp hnodup_cat).2.2 x (List.mem_append_right _ hx2) x hx3 rfl
  · rw [List.toFinset_card_of_nodup hn1, List.length_take, hlen]
    omega
  · rw [List.toFinset_card_of_nodup hn2, List.length_take, List.length_drop, hlen]
    omega
  · rw [List.toFinset_card_of_nodup hn3, List.length_drop, hlen]

/-! ### DFS long alternating path lemma -/

private noncomputable def bipartAdj {N : ℕ} (G : SimpleGraph (Fin N))
    (A' B' : Finset (Fin N)) (x y : Fin N) : Prop :=
  ((x ∈ A' ∧ y ∈ B') ∨ (x ∈ B' ∧ y ∈ A')) ∧ G.Adj x y

private lemma bipartAdj_symm {N : ℕ} {G : SimpleGraph (Fin N)} {A' B' : Finset (Fin N)}
    {x y : Fin N} (h : bipartAdj G A' B' x y) : bipartAdj G A' B' y x :=
  ⟨by rcases h.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [exact Or.inr ⟨hy, hx⟩; exact Or.inl ⟨hy, hx⟩],
    h.2.symm⟩

open Classical in
private noncomputable def dfsStep {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A' B' : Finset (Fin N)) (cA cB : ℕ)
    (P : List (Fin N)) (D W : Finset (Fin N)) :
    List (Fin N) × Finset (Fin N) × Finset (Fin N) :=
  if _ : cA ≤ (D ∩ A').card ∨ cB ≤ (D ∩ B').card then (P, D, W)
  else match P with
  | [] => ([], D, W)
  | v :: rest =>
    if hex : ∃ w ∈ W, bipartAdj G A' B' v w then
      dfsStep G A' B' cA cB (hex.choose :: v :: rest) D (W.erase hex.choose)
    else
      dfsStep G A' B' cA cB rest (insert v D) W
termination_by 2 * W.card + P.length
decreasing_by
  · have hc : (W.erase hex.choose).card < W.card := Finset.card_erase_lt_of_mem hex.choose_spec.1
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]
    omega

open Classical in
private lemma dfsStep_spec {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A' B' : Finset (Fin N)) (hdisj : Disjoint A' B') (cA cB : ℕ)
    (a₀ : Fin N) (ha₀ : a₀ ∈ A') (hdeg₀ : cB ≤ (G.neighborFinset a₀ ∩ B').card) :
    ∀ n : ℕ, ∀ (P : List (Fin N)) (D W : Finset (Fin N)),
      2 * W.card + P.length = n →
      P ≠ [] →
      P.getLast? = some a₀ →
      P.Nodup →
      P.IsChain (bipartAdj G A' B') →
      P.toFinset ⊆ A' ∪ B' →
      D ⊆ A' ∪ B' →
      W ⊆ A' ∪ B' →
      A' ∪ B' ⊆ P.toFinset ∪ D ∪ W →
      Disjoint D W →
      Disjoint D P.toFinset →
      Disjoint W P.toFinset →
      (∀ d ∈ D, ∀ w ∈ W, ¬ bipartAdj G A' B' d w) →
      (D ∩ A').card ≤ cA →
      (D ∩ B').card ≤ cB →
      let res := dfsStep G A' B' cA cB P D W
      res.1 ≠ [] ∧
      res.1.getLast? = some a₀ ∧
      res.1.Nodup ∧
      res.1.IsChain (bipartAdj G A' B') ∧
      res.1.toFinset ⊆ A' ∪ B' ∧
      res.2.1 ⊆ A' ∪ B' ∧
      res.2.2 ⊆ A' ∪ B' ∧
      A' ∪ B' ⊆ res.1.toFinset ∪ res.2.1 ∪ res.2.2 ∧
      (∀ d ∈ res.2.1, ∀ w ∈ res.2.2, ¬ bipartAdj G A' B' d w) ∧
      (res.2.1 ∩ A').card ≤ cA ∧
      (res.2.1 ∩ B').card ≤ cB ∧
      (cA ≤ (res.2.1 ∩ A').card ∨ cB ≤ (res.2.1 ∩ B').card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P D W hn hPne hPlast hPnodup hPchain hPsub hDsub hWsub hcov
      hDW hDP hWP hnoEdge hDA hDB
    unfold dfsStep
    by_cases hstop : cA ≤ (D ∩ A').card ∨ cB ≤ (D ∩ B').card
    · simp only [dif_pos hstop]
      exact ⟨hPne, hPlast, hPnodup, hPchain, hPsub, hDsub, hWsub, hcov, hnoEdge, hDA, hDB, hstop⟩
    · simp only [dif_neg hstop]
      rcases P with _ | ⟨v, rest⟩
      · exact (hPne rfl).elim
      · by_cases hex : ∃ w ∈ W, bipartAdj G A' B' v w
        · simp only [dif_pos hex]
          set w := hex.choose
          have hwW : w ∈ W := hex.choose_spec.1
          have hvw : bipartAdj G A' B' v w := hex.choose_spec.2
          have hwsub : w ∈ A' ∪ B' := hWsub hwW
          have hwnP : w ∉ (v :: rest).toFinset := Finset.disjoint_left.mp hWP hwW
          have hwnD : w ∉ D := Finset.disjoint_right.mp hDW hwW
          have hlt : 2 * (W.erase w).card + (w :: v :: rest).length < n := by
            have hc := Finset.card_erase_lt_of_mem hwW
            simp only [List.length_cons] at hn ⊢
            omega
          refine ih _ hlt (w :: v :: rest) D (W.erase w) rfl (by simp) ?_ ?_ ?_ ?_ hDsub ?_ ?_ ?_ ?_ ?_ ?_ hDA hDB
          · simpa using hPlast
          · exact List.nodup_cons.mpr ⟨by simpa [List.mem_toFinset] using hwnP, hPnodup⟩
          · exact List.IsChain.cons_cons (bipartAdj_symm hvw) hPchain
          · intro x hx
            rw [List.toFinset_cons, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hwsub
            · exact hPsub hx
          · exact (Finset.erase_subset w W).trans hWsub
          · intro x hx
            rcases Finset.mem_union.mp (hcov hx) with hPD | hW
            · rcases Finset.mem_union.mp hPD with hP | hD
              · rw [List.toFinset_cons, Finset.mem_union, Finset.mem_union, Finset.mem_insert]
                exact Or.inl (Or.inl (Or.inr hP))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hD)
            · by_cases hxw : x = w
              · subst hxw
                rw [List.toFinset_cons, Finset.mem_union, Finset.mem_union, Finset.mem_insert]
                exact Or.inl (Or.inl (Or.inl rfl))
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hW⟩)
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset w W) hDW
          · rw [List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨hwnD, hDP⟩
          · rw [List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨Finset.notMem_erase w W, Finset.disjoint_of_subset_left (Finset.erase_subset w W) hWP⟩
          · intro d hd x hx
            exact hnoEdge d hd x (Finset.mem_of_mem_erase hx)
        · simp only [dif_neg hex]
          have hvP : v ∈ (v :: rest).toFinset := by simp
          have hvsub : v ∈ A' ∪ B' := hPsub hvP
          have hvnD : v ∉ D := Finset.disjoint_right.mp hDP hvP
          have hvnW : v ∉ W := Finset.disjoint_right.mp hWP hvP
          have hvnR : v ∉ rest.toFinset := by
            intro h
            have : v ∈ rest := List.mem_toFinset.mp h
            exact (List.nodup_cons.mp hPnodup).1 this
          have hrest_ne : rest ≠ [] := by
            intro hnil
            subst hnil
            simp only [List.getLast?_singleton, Option.some.injEq] at hPlast
            subst hPlast
            have hsubB : G.neighborFinset v ∩ B' ⊆ D ∩ B' := by
              intro b hb
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb
              have hbAB : b ∈ A' ∪ B' := Finset.mem_union_right _ hb.2
              rcases Finset.mem_union.mp (hcov hbAB) with hPD | hW
              · rcases Finset.mem_union.mp hPD with hP | hD
                · rw [List.mem_toFinset, List.mem_singleton] at hP
                  subst hP
                  exact (Finset.disjoint_left.mp hdisj ha₀ hb.2).elim
                · exact Finset.mem_inter.mpr ⟨hD, hb.2⟩
              · exact (hex ⟨b, hW, Or.inl ⟨ha₀, hb.2⟩, hb.1⟩).elim
            have hle : cB ≤ (D ∩ B').card := hdeg₀.trans (Finset.card_le_card hsubB)
            exact hstop (Or.inr hle)
          have hlt : 2 * W.card + rest.length < n := by
            simp only [List.length_cons] at hn
            omega
          have hDA' : ((insert v D) ∩ A').card ≤ cA := by
            by_cases hvA : v ∈ A'
            · have : insert v D ∩ A' = insert v (D ∩ A') := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hd => Or.inr ⟨hd, h2⟩),
                       fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hvA⟩) (fun ⟨hd, ha⟩ => ⟨Or.inr hd, ha⟩)⟩
              rw [this, Finset.card_insert_of_notMem (fun h => hvnD (Finset.mem_inter.mp h).1)]
              have : (D ∩ A').card < cA := not_le.mp (fun h => hstop (Or.inl h))
              omega
            · have : insert v D ∩ A' = D ∩ A' := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun he => (hvA (he ▸ h2)).elim) id, h2⟩,
                       fun ⟨hd, ha⟩ => ⟨Or.inr hd, ha⟩⟩
              rw [this]
              exact (not_le.mp (fun h => hstop (Or.inl h))).le
          have hDB' : ((insert v D) ∩ B').card ≤ cB := by
            by_cases hvB : v ∈ B'
            · have : insert v D ∩ B' = insert v (D ∩ B') := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hd => Or.inr ⟨hd, h2⟩),
                       fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hvB⟩) (fun ⟨hd, hb⟩ => ⟨Or.inr hd, hb⟩)⟩
              rw [this, Finset.card_insert_of_notMem (fun h => hvnD (Finset.mem_inter.mp h).1)]
              have : (D ∩ B').card < cB := not_le.mp (fun h => hstop (Or.inr h))
              omega
            · have : insert v D ∩ B' = D ∩ B' := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun he => (hvB (he ▸ h2)).elim) id, h2⟩,
                       fun ⟨hd, hb⟩ => ⟨Or.inr hd, hb⟩⟩
              rw [this]
              exact (not_le.mp (fun h => hstop (Or.inr h))).le
          refine ih _ hlt rest (insert v D) W rfl hrest_ne ?_ (List.nodup_cons.mp hPnodup).2
            hPchain.tail ?_ ?_ hWsub ?_ ?_ ?_ ?_ ?_ hDA' hDB'
          · rcases rest with _ | ⟨r, rs⟩
            · exact (hrest_ne rfl).elim
            · simpa using hPlast
          · exact fun x hx => hPsub (by simp [List.mem_toFinset] at hx ⊢; right; exact hx)
          · rw [Finset.insert_subset_iff]
            exact ⟨hvsub, hDsub⟩
          · intro x hx
            rcases Finset.mem_union.mp (hcov hx) with hPD | hW
            · rcases Finset.mem_union.mp hPD with hP | hD
              · simp only [List.toFinset_cons, Finset.mem_insert] at hP
                rcases hP with rfl | hxR
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxR)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hD))
            · exact Finset.mem_union_right _ hW
          · exact Finset.disjoint_insert_left.mpr ⟨hvnW, hDW⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨hvnR, Finset.disjoint_of_subset_right
              (by intro x hx; simp [List.mem_toFinset] at hx ⊢; right; exact hx) hDP⟩
          · exact Finset.disjoint_of_subset_right
              (by intro x hx; simp [List.mem_toFinset] at hx ⊢; right; exact hx) hWP
          · intro d hd w hw hadj
            rcases Finset.mem_insert.mp hd with rfl | hd
            · exact hex ⟨w, hw, hadj⟩
            · exact hnoEdge d hd w hw hadj

private lemma alternating_chain_props {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∀ (Q : List (Fin N)) (A' B' : Finset (Fin N)),
      Disjoint A' B' → Q ≠ [] →
      (∀ h : Q ≠ [], Q.head h ∈ A') →
      Q.IsChain (bipartAdj G A' B') → Q.Nodup →
      (Q.toFinset ∩ A').card ≤ (Q.length + 1) / 2 ∧
      (Q.toFinset ∩ B').card ≤ Q.length / 2 ∧
      (∀ i (hi : i < Q.length), (Even i → Q[i] ∈ A') ∧ (Odd i → Q[i] ∈ B')) := by
  intro Q
  induction Q with
  | nil => intro _ _ _ hne; exact (hne rfl).elim
  | cons a t ih =>
    intro A' B' hdisj _ hhead hchain hnodup
    have haA : a ∈ A' := hhead (by simp)
    have haB : a ∉ B' := Finset.disjoint_left.mp hdisj haA
    rcases t with _ | ⟨b, ts⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [haA]
      · simp [haB]
      · intro i hi
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        exact ⟨fun _ => haA, fun hodd => by simp at hodd⟩
    · have hab : bipartAdj G A' B' a b := List.IsChain.rel_head hchain
      have hbB : b ∈ B' := by
        rcases hab.1 with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb
        · exact (haB ha).elim
      have hchain_t : (b :: ts).IsChain (bipartAdj G B' A') := by
        refine hchain.tail.imp fun {x y} hxy => ?_
        rcases hxy.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨Or.inr ⟨hx, hy⟩, hxy.2⟩
        · exact ⟨Or.inl ⟨hx, hy⟩, hxy.2⟩
      have hrec := ih B' A' hdisj.symm (by simp) (fun _ => hbB) hchain_t (List.nodup_cons.mp hnodup).2
      have hanT : a ∉ (b :: ts).toFinset := by
        simpa [List.mem_toFinset] using (List.nodup_cons.mp hnodup).1
      have hsubA : (a :: b :: ts).toFinset ∩ A' = insert a ((b :: ts).toFinset ∩ A') := by
        ext x; simp [haA]
      have hsubB : (a :: b :: ts).toFinset ∩ B' = (b :: ts).toFinset ∩ B' := by
        ext x; simp [haB]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsubA, Finset.card_insert_of_notMem (fun h => hanT (Finset.mem_inter.mp h).1)]
        have := hrec.2.1
        simp only [List.length_cons] at this ⊢
        omega
      · rw [hsubB]
        have := hrec.1
        simp only [List.length_cons] at this ⊢
        omega
      · intro i hi
        rcases i with _ | i
        · exact ⟨fun _ => haA, fun hodd => by simp at hodd⟩
        · have hi' : i < (b :: ts).length := by simpa using hi
          have hstep := hrec.2.2 i hi'
          refine ⟨fun heven => ?_, fun hodd => ?_⟩
          · rcases Nat.even_or_odd i with h | h
            · exact absurd h (Nat.even_add_one.mp heven)
            · exact hstep.2 h
          · rcases Nat.even_or_odd i with h | h
            · exact hstep.1 h
            · exact absurd h (Nat.odd_add_one.mp hodd)

private lemma dfs_long_path {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A' B' : Finset (Fin N)) (hdisj : Disjoint A' B') {cA cB : ℕ}
    (hcA : 0 < cA) (hcB : 0 < cB)
    (hnoempty : ∀ X ⊆ A', ∀ Y ⊆ B', cA ≤ X.card → cB ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (a₀ : Fin N) (ha₀ : a₀ ∈ A') (hdeg₀ : cB ≤ (G.neighborFinset a₀ ∩ B').card) :
    ∃ Q : List (Fin N),
      Q ≠ [] ∧ Q.head? = some a₀ ∧ Q.Nodup ∧ Q.IsChain (bipartAdj G A' B') ∧
      Q.toFinset ⊆ A' ∪ B' ∧
      2 * (min A'.card B'.card - 2 * max cA cB) + 1 ≤ Q.length ∧
      (∀ i (hi : i < Q.length), (Even i → Q[i] ∈ A') ∧ (Odd i → Q[i] ∈ B')) := by
  have ha₀_sub : a₀ ∈ A' ∪ B' := Finset.mem_union_left _ ha₀
  set W₀ := (A' ∪ B').erase a₀
  have hspec := dfsStep_spec G A' B' hdisj cA cB a₀ ha₀ hdeg₀
    (2 * W₀.card + [a₀].length) [a₀] ∅ W₀ rfl (by simp) (by simp) (by simp) (by simp)
    (by simp [ha₀_sub]) (by simp) (Finset.erase_subset _ _)
    (fun x hx => by
      by_cases h : x = a₀
      · subst h; simp
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h, hx⟩))
    (by simp) (by simp) (by simp [W₀]) (by simp) (by simp) (by simp)
  set res := dfsStep G A' B' cA cB [a₀] ∅ W₀
  set P := res.1
  set D := res.2.1
  set W := res.2.2
  obtain ⟨hPne, hPlast, hPnodup, hPchain, hPsub, hDsub, hWsub, hcov, hnoEdge, hDA, hDB, hstop⟩ := hspec
  set Q := P.reverse
  have hQne : Q ≠ [] := by simpa [Q] using hPne
  have hQhead : Q.head? = some a₀ := by
    rw [List.head?_reverse]
    exact hPlast
  have hQnodup : Q.Nodup := List.nodup_reverse.mpr hPnodup
  have hQchain : Q.IsChain (bipartAdj G A' B') := by
    rw [List.isChain_reverse]
    exact hPchain.imp (fun {_ _} h => bipartAdj_symm h)
  have hQsub : Q.toFinset ⊆ A' ∪ B' := by
    intro x hx
    exact hPsub (by simpa [Q] using hx)
  have hprops := alternating_chain_props G Q A' B' hdisj hQne (fun h => by
    have := List.head?_eq_some_head h
    rw [hQhead] at this
    exact (Option.some.inj this).symm ▸ ha₀) hQchain hQnodup
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  have hlen : 2 * (min A'.card B'.card - 2 * max cA cB) + 1 ≤ Q.length := by
    rcases hstop with hDA_ge | hDB_ge
    · have hWB : (W ∩ B').card < cB := by
        by_contra! hWB_ge
        obtain ⟨x, hx, y, hy, hadj⟩ := hnoempty (D ∩ A') Finset.inter_subset_right
          (W ∩ B') Finset.inter_subset_right hDA_ge hWB_ge
        exact hnoEdge x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
          ⟨Or.inl ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2⟩, hadj⟩
      have hB_cov : B' ⊆ (Q.toFinset ∩ B') ∪ (D ∩ B') ∪ (W ∩ B') := by
        intro b hb
        have hbAB : b ∈ A' ∪ B' := Finset.mem_union_right _ hb
        rcases Finset.mem_union.mp (hcov hbAB) with hPD | hW
        · rcases Finset.mem_union.mp hPD with hP | hD
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨by simpa [Q] using hP, hb⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hD, hb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hW, hb⟩)
      have hB_card : B'.card ≤ (Q.toFinset ∩ B').card + (D ∩ B').card + (W ∩ B').card :=
        (Finset.card_le_card hB_cov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hQB := hprops.2.1
      have hDB' : (D ∩ B').card ≤ cB := hDB
      have hmin := min_le_right A'.card B'.card
      have hmax := le_max_right cA cB
      omega
    · have hWA : (W ∩ A').card < cA := by
        by_contra! hWA_ge
        obtain ⟨x, hx, y, hy, hadj⟩ := hnoempty (W ∩ A') Finset.inter_subset_right
          (D ∩ B') Finset.inter_subset_right hWA_ge hDB_ge
        exact hnoEdge y (Finset.mem_inter.mp hy).1 x (Finset.mem_inter.mp hx).1
          ⟨Or.inr ⟨(Finset.mem_inter.mp hy).2, (Finset.mem_inter.mp hx).2⟩, hadj.symm⟩
      have hA_cov : A' ⊆ (Q.toFinset ∩ A') ∪ (D ∩ A') ∪ (W ∩ A') := by
        intro a ha
        have haAB : a ∈ A' ∪ B' := Finset.mem_union_left _ ha
        rcases Finset.mem_union.mp (hcov haAB) with hPD | hW
        · rcases Finset.mem_union.mp hPD with hP | hD
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨by simpa [Q] using hP, ha⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hD, ha⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hW, ha⟩)
      have hA_card : A'.card ≤ (Q.toFinset ∩ A').card + (D ∩ A').card + (W ∩ A').card :=
        (Finset.card_le_card hA_cov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hQA := hprops.1
      have hDA' : (D ∩ A').card ≤ cA := hDA
      have hmin := min_le_left A'.card B'.card
      have hmax := le_max_left cA cB
      omega
  exact ⟨Q, hQne, hQhead, hQnodup, hQchain, hQsub, hlen, hprops.2.2⟩

/-! ### Extracting disjoint matching edges and building closed walk in R -/

private lemma extract_matching_pairs {t : ℕ} {R : SimpleGraph (Fin t)} (M : R.Subgraph)
    (hM : M.IsMatching) :
    ∀ (k : ℕ) (S : Finset (Fin t)),
      (∀ x ∈ S, x ∈ M.verts) →
      (∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S) →
      2 * k ≤ S.card →
      ∃ edges : List (Fin t × Fin t),
        edges.length = k ∧
        (∀ p ∈ edges, M.Adj p.1 p.2) ∧
        (∀ p ∈ edges, p.1 ∈ S ∧ p.2 ∈ S) ∧
        (edges.flatMap (fun p => [p.1, p.2])).Nodup := by
  intro k
  induction k with
  | zero =>
    intro S _ _ _
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hSverts hSclosed hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huS⟩ := hSne
    obtain ⟨v, hvAdj, hvUniq⟩ := hM (hSverts u huS)
    have hvS : v ∈ S := hSclosed u huS v hvAdj
    have huv : u ≠ v := R.ne_of_adj (M.adj_sub hvAdj)
    set S' := (S.erase u).erase v
    have hS'verts : ∀ x ∈ S', x ∈ M.verts := fun x hx =>
      hSverts x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    have hS'closed : ∀ x ∈ S', ∀ y, M.Adj x y → y ∈ S' := by
      intro x hx y hxy
      have hxS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hxv : x ≠ v := Finset.ne_of_mem_erase hx
      have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hyS := hSclosed x hxS y hxy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hyS⟩⟩
      · intro hyv; subst hyv
        exact hxu (hM.eq_of_adj_right hxy hvAdj)
      · intro hyu; subst hyu
        exact hxv (hvUniq x hxy.symm)
    have hS'card : 2 * k ≤ S'.card := by
      have h1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem huS
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      have h2 : S'.card = (S.erase u).card - 1 := Finset.card_erase_of_mem hv_er
      omega
    obtain ⟨edges, hlen, hadj, hmemS', hnodup⟩ := ih S' hS'verts hS'closed hS'card
    have hnotU : u ∉ edges.flatMap (fun p => [p.1, p.2]) := by
      rw [List.mem_flatMap]
      rintro ⟨q, hq, hzq⟩
      have hqS' := hmemS' q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hzq
      rcases hzq with rfl | rfl
      · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hqS'.1) rfl
      · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hqS'.2) rfl
    have hnotV : v ∉ edges.flatMap (fun p => [p.1, p.2]) := by
      rw [List.mem_flatMap]
      rintro ⟨q, hq, hzq⟩
      have hqS' := hmemS' q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hzq
      rcases hzq with rfl | rfl
      · exact Finset.ne_of_mem_erase hqS'.1 rfl
      · exact Finset.ne_of_mem_erase hqS'.2 rfl
    refine ⟨(u, v) :: edges, by simp [hlen], ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hvAdj
      · exact hadj p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨huS, hvS⟩
      · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmemS' p hp).1),
               Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmemS' p hp).2)⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, hnotV, hnodup⟩
      simp only [List.mem_cons]
      rintro (rfl | h)
      · exact huv rfl
      · exact hnotU h

private lemma walk_boundary_edge {t : ℕ} {R : SimpleGraph (Fin t)}
    {V : Finset (Fin t)} {a b : Fin t} (ha : a ∈ V) (hb : b ∉ V)
    (hwalk : R.Reachable a b) :
    ∃ x y : Fin t, R.Adj x y ∧ x ∈ V ∧ y ∉ V := by
  obtain ⟨w⟩ := hwalk
  induction w with
  | nil => exact (hb ha).elim
  | @cons u v c huv _ ih =>
    by_cases hv : v ∈ V
    · exact ih hv hb
    · exact ⟨u, v, huv, ha, hv⟩

private def spliceAt {α : Type*} [DecidableEq α] (x : α)
    (ins W : List (α × α × Bool)) : List (α × α × Bool) :=
  match W with
  | [] => ins
  | e :: rest => if e.1 = x then ins ++ e :: rest else e :: spliceAt x ins rest

private lemma isChain_append {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain r) (h₂ : l₂.IsChain r)
    (hbd : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, r a b) :
    (l₁ ++ l₂).IsChain r := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · simp only [List.nil_append, List.singleton_append]
      rcases l₂ with _ | ⟨b, bs⟩
      · exact h₁
      · exact List.IsChain.cons_cons (hbd x (by simp) b (by simp)) h₂
    · simp only [List.cons_append]
      exact List.IsChain.cons_cons (List.IsChain.rel_head h₁)
        (ih h₁.tail (fun a ha b hb => hbd a (by simpa using ha) b hb))

private lemma spliceAt_props {α : Type*} [DecidableEq α] (x : α)
    (ins W : List (α × α × Bool))
    (hWne : W ≠ []) (hex : ∃ e ∈ W, e.1 = x)
    (hWchain : W.IsChain (fun a b => a.2.1 = b.1))
    (hins_ne : ins ≠ [])
    (hins_head : (ins.head hins_ne).1 = x)
    (hins_last : (ins.getLast hins_ne).2.1 = x)
    (hins_chain : ins.IsChain (fun a b => a.2.1 = b.1)) :
    let W' := spliceAt x ins W
    W' ≠ [] ∧
    (∀ h' : W' ≠ [], (W'.head h').1 = (W.head hWne).1) ∧
    (∀ h' : W' ≠ [], W'.getLast h' = W.getLast hWne) ∧
    W'.length = W.length + ins.length ∧
    W'.IsChain (fun a b => a.2.1 = b.1) ∧
    (∀ e, e ∈ W' ↔ e ∈ ins ∨ e ∈ W) ∧
    List.Perm (W'.filter (·.2.2)) (ins.filter (·.2.2) ++ W.filter (·.2.2)) := by
  induction W with
  | nil => exact (hWne rfl).elim
  | cons e rest ih =>
    unfold spliceAt
    by_cases he : e.1 = x
    · rw [if_pos he]
      have hne' : ins ++ e :: rest ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
      refine ⟨hne', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h'
        rw [List.head_append_of_ne_nil hins_ne]
        simpa [he] using hins_head
      · intro h'
        exact List.getLast_append_of_ne_nil _ (by simp)
      · simp; omega
      · refine isChain_append hins_chain hWchain ?_
        intro a ha b hb
        have ha' : a = ins.getLast hins_ne := (by
          rw [List.getLast?_eq_some_getLast hins_ne] at ha
          simpa using ha : ins.getLast hins_ne = a).symm
        have hb' : b = e := (by simpa using hb : e = b).symm
        subst ha'; subst hb'
        simpa [he] using hins_last
      · intro z; simp
      · rw [List.filter_append]
    · rw [if_neg he]
      have hex_rest : ∃ e' ∈ rest, e'.1 = x := by
        rcases hex with ⟨e', he', hx'⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact (he hx').elim
        · exact ⟨e', he', hx'⟩
      have hrest_ne : rest ≠ [] := by
        rintro rfl; obtain ⟨e', he', _⟩ := hex_rest; exact (List.not_mem_nil he').elim
      obtain ⟨hne_r, hhead_r, hlast_r, hlen_r, hchain_r, hmem_r, hperm_r⟩ :=
        ih hrest_ne hex_rest hWchain.tail
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; simp
      · intro h'
        rw [List.getLast_cons hne_r, hlast_r hne_r, List.getLast_cons hrest_ne]
      · simp [hlen_r]; omega
      · refine List.IsChain.cons_of_ne_nil hne_r hchain_r ?_
        rw [hhead_r hne_r]
        rcases rest with _ | ⟨r, rs⟩
        · exact (hrest_ne rfl).elim
        · simp only [List.head_cons]
          exact List.isChain_iff_getElem.mp hWchain 0 (by simp)
      · intro z
        simp only [List.mem_cons, hmem_r]
        tauto
      · by_cases hp : e.2.2 = true
        · simp only [List.filter_cons, hp, ↓reduceIte]
          exact (hperm_r.cons e).trans (List.perm_middle.symm)
        · have hp' : e.2.2 = false := Bool.eq_false_iff.mpr hp
          simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte]
          exact hperm_r

private lemma nodup_flatMap_pair_unique {α : Type*} :
    ∀ (L : List (α × α)) (p q : α × α),
      (L.flatMap (fun r => [r.1, r.2])).Nodup →
      p ∈ L → q ∈ L → (q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2) → q = p := by
  intro L
  induction L with
  | nil => intro p q _ hp; exact (List.not_mem_nil hp).elim
  | cons a t ih =>
    intro p q hnodup hp hq heq
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with hpa | hp'
    · rcases List.mem_cons.mp hq with hqa | hq'
      · exact hqa.trans hpa.symm
      · exfalso
        have h1 : q.1 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨q, hq', by simp⟩
        have h2 : q.2 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨q, hq', by simp⟩
        rw [hpa] at heq
        rcases heq with h | h | h | h
        · exact hnodup.1 (List.mem_cons.mpr (Or.inr (h ▸ h1)))
        · exact hnodup.2.1 (h ▸ h1)
        · exact hnodup.1 (List.mem_cons.mpr (Or.inr (h ▸ h2)))
        · exact hnodup.2.1 (h ▸ h2)
    · rcases List.mem_cons.mp hq with hqa | hq'
      · exfalso
        have h1 : p.1 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨p, hp', by simp⟩
        have h2 : p.2 ∈ t.flatMap (fun r => [r.1, r.2]) := List.mem_flatMap.mpr ⟨p, hp', by simp⟩
        rw [hqa] at heq
        rcases heq with h | h | h | h
        · exact hnodup.1 (List.mem_cons.mpr (Or.inr (h.symm ▸ h1)))
        · exact hnodup.1 (List.mem_cons.mpr (Or.inr (h.symm ▸ h2)))
        · exact hnodup.2.1 (h.symm ▸ h1)
        · exact hnodup.2.1 (h.symm ▸ h2)
      · exact ih p q hnodup.2.2 hp' hq' heq

private lemma filter_length_insert_two {α : Type*} [DecidableEq α]
    (L : List (α × α)) (hL : L.Nodup) (V : Finset α) (y y' : α)
    (p : α × α) (hpL : p ∈ L) (hp_eq : (p.1 = y ∧ p.2 = y') ∨ (p.1 = y' ∧ p.2 = y))
    (huniq : ∀ q ∈ L, (q.1 = y ∨ q.1 = y') → q = p)
    (hyV : y ∉ V) (hy'V : y' ∉ V) :
    (L.filter (fun q => decide (q.1 ∈ insert y (insert y' V)))).length =
      (L.filter (fun q => decide (q.1 ∈ V))).length + 1 := by
  induction L with
  | nil => exact (List.not_mem_nil hpL).elim
  | cons a t ih =>
    have hat : a ∉ t := (List.nodup_cons.mp hL).1
    have ht : t.Nodup := (List.nodup_cons.mp hL).2
    rcases List.mem_cons.mp hpL with hpa | hp
    · have hp_old : decide (p.1 ∈ V) = false := by
        rw [decide_eq_false_iff_not]
        rcases hp_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 ▸ hyV
        · exact h1 ▸ hy'V
      have hp_new : decide (p.1 ∈ insert y (insert y' V)) = true := by
        rw [decide_eq_true_eq]
        rcases hp_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 ▸ Finset.mem_insert_self _ _
        · exact h1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcongr : t.filter (fun q => decide (q.1 ∈ insert y (insert y' V))) =
          t.filter (fun q => decide (q.1 ∈ V)) := by
        refine List.filter_congr fun q hqt => ?_
        have hqn : q ≠ p := fun h => hat (hpa ▸ h ▸ hqt)
        have hqnot : ¬ (q.1 = y ∨ q.1 = y') := fun h => hqn (huniq q (List.mem_cons_of_mem _ hqt) h)
        have hiff : q.1 ∈ insert y (insert y' V) ↔ q.1 ∈ V := by simp only [Finset.mem_insert]; tauto
        simp only [hiff]
      rw [← hpa]
      simp only [List.filter_cons, hp_old, hp_new, Bool.false_eq_true, ↓reduceIte, hcongr, List.length_cons]
    · have ha_neq : a ≠ p := fun h => hat (h ▸ hp)
      have ha_not : ¬ (a.1 = y ∨ a.1 = y') := fun h => ha_neq (huniq a List.mem_cons_self h)
      have hiff : a.1 ∈ insert y (insert y' V) ↔ a.1 ∈ V := by simp only [Finset.mem_insert]; tauto
      have hsame : decide (a.1 ∈ insert y (insert y' V)) = decide (a.1 ∈ V) := by simp only [hiff]
      have ih' := ih ht hp (fun q hqt h => huniq q (List.mem_cons_of_mem _ hqt) h)
      simp only [List.filter_cons, hsame]
      cases h : decide (a.1 ∈ V)
      · simp only [Bool.false_eq_true, ↓reduceIte, ih']
      · simp only [↓reduceIte, List.length_cons, ih']

private lemma build_closed_walk {t : ℕ} {R : SimpleGraph (Fin t)}
    (chosen : List (Fin t × Fin t)) (hchosen_ne : chosen ≠ [])
    (hchosen_adj : ∀ p ∈ chosen, R.Adj p.1 p.2)
    (hchosen_nodup : (chosen.flatMap (fun p => [p.1, p.2])).Nodup)
    (hchosen_reach : ∀ p ∈ chosen, ∀ q ∈ chosen, R.Reachable p.1 q.1) :
    ∃ W : List (Fin t × Fin t × Bool),
      W ≠ [] ∧
      (∀ e ∈ W, R.Adj e.1 e.2.1) ∧
      W.IsChain (fun a b => a.2.1 = b.1) ∧
      (∀ h : W ≠ [], (W.getLast h).2.1 = (W.head h).1) ∧
      (∀ h : W ≠ [], (W.getLast h).2.2 = false) ∧
      Even W.length ∧ 2 ≤ W.length ∧ W.length ≤ 2 * t ∧
      chosen.length ≤ W.length / 2 ∧
      (chosen.length = 1 → W.length = 2) ∧
      W.countP (·.2.2) = chosen.length ∧
      ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup := by
  classical
  rcases chosen with _ | ⟨⟨u₁, v₁⟩, rest_ch⟩
  · exact (hchosen_ne rfl).elim
  have h1_mem : (u₁, v₁) ∈ (u₁, v₁) :: rest_ch := List.mem_cons_self
  have h1_adj : R.Adj u₁ v₁ := hchosen_adj _ h1_mem
  have huv1 : u₁ ≠ v₁ := R.ne_of_adj h1_adj
  set W₀ : List (Fin t × Fin t × Bool) := [(u₁, v₁, true), (v₁, u₁, false)]
  set V₀ : Finset (Fin t) := {u₁, v₁}
  have hV₀_card : V₀.card = 2 := Finset.card_pair huv1
  have ht2 : 2 ≤ t := by
    have h1 : V₀.card ≤ t := by simpa using Finset.card_le_univ V₀
    omega
  by_cases hrest : rest_ch = []
  · subst hrest
    refine ⟨W₀, by simp [W₀], ?_, List.IsChain.cons_cons rfl (List.IsChain.singleton _),
      by simp [W₀], by simp [W₀], ⟨1, rfl⟩, by simp [W₀], by simp [W₀]; omega,
      by simp [W₀], fun _ => by simp [W₀], by simp [W₀], by simp [W₀, huv1]⟩
    intro e he
    simp only [W₀, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1_adj
    · exact h1_adj.symm
  set ch := (u₁, v₁) :: rest_ch
  have hch_nodup : ch.Nodup := by
    have : ∀ (L : List (Fin t × Fin t)), (L.flatMap (fun p => [p.1, p.2])).Nodup → L.Nodup := by
      intro L h
      induction L with
      | nil => simp
      | cons a ts ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at h
        refine List.nodup_cons.mpr ⟨fun ha => ?_, ih h.2.2⟩
        exact h.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_self⟩))
    exact this ch hchosen_nodup
  have hstep : ∀ n : ℕ, ∀ (W : List (Fin t × Fin t × Bool)) (V : Finset (Fin t)),
      t - V.card = n →
      W ≠ [] →
      (∀ e ∈ W, R.Adj e.1 e.2.1) →
      W.IsChain (fun a b => a.2.1 = b.1) →
      (∀ h : W ≠ [], (W.getLast h).2.1 = (W.head h).1) →
      (∀ h : W ≠ [], (W.getLast h).2.2 = false) →
      u₁ ∈ V →
      (∀ e ∈ W, e.1 ∈ V ∧ e.2.1 ∈ V) →
      (∀ v ∈ V, ∃ e ∈ W, e.1 = v) →
      W.length = 2 * (V.card - 1) → 2 ≤ V.card →
      (∀ p ∈ ch, (p.1 ∈ V ∧ p.2 ∈ V) ∨ (p.1 ∉ V ∧ p.2 ∉ V)) →
      W.countP (·.2.2) = (ch.filter (fun p => decide (p.1 ∈ V))).length →
      ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup →
      ∃ W' : List (Fin t × Fin t × Bool),
        W' ≠ [] ∧
        (∀ e ∈ W', R.Adj e.1 e.2.1) ∧
        W'.IsChain (fun a b => a.2.1 = b.1) ∧
        (∀ h : W' ≠ [], (W'.getLast h).2.1 = (W'.head h).1) ∧
        (∀ h : W' ≠ [], (W'.getLast h).2.2 = false) ∧
        Even W'.length ∧ 2 ≤ W'.length ∧ W'.length ≤ 2 * t ∧
        ch.length ≤ W'.length / 2 ∧
        (ch.length = 1 → W'.length = 2) ∧
        W'.countP (·.2.2) = ch.length ∧
        ((W'.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W V hn hWne hWadj hWchain hWwrap hWlastf hu1V hWV hVW hWlen hV2 hchInv hWcnt hWnodup
      by_cases hall : ∀ p ∈ ch, p.1 ∈ V ∧ p.2 ∈ V
      · have hfilt : ch.filter (fun p => decide (p.1 ∈ V)) = ch :=
          List.filter_eq_self.mpr fun p hp => decide_eq_true (hall p hp).1
        have hch_sub : ∀ z ∈ ch.flatMap (fun p => [p.1, p.2]), z ∈ V := by
          intro z hz
          rw [List.mem_flatMap] at hz
          obtain ⟨p, hp, hzp⟩ := hz
          rcases List.mem_cons.mp hzp with rfl | hzp
          · exact (hall p hp).1
          · rw [List.mem_singleton] at hzp; subst hzp; exact (hall p hp).2
        have h2ch : 2 * ch.length ≤ V.card := by
          have h1 : (ch.flatMap (fun p => [p.1, p.2])).toFinset ⊆ V := fun z hz =>
            hch_sub z (List.mem_toFinset.mp hz)
          have h2 := Finset.card_le_card h1
          rw [List.toFinset_card_of_nodup hchosen_nodup] at h2
          have h3 : (ch.flatMap (fun p => [p.1, p.2])).length = 2 * ch.length := by
            clear h1 h2 hch_sub hfilt hall
            induction ch with
            | nil => simp
            | cons a ts ihc => simp [ihc]; omega
          omega
        have hVt : V.card ≤ t := by simpa using Finset.card_le_univ V
        refine ⟨W, hWne, hWadj, hWchain, hWwrap, hWlastf, ?_, by omega, by omega, by omega,
          fun hch1 => by exfalso; simp [ch] at hch1; exact hrest hch1, ?_, hWnodup⟩
        · exact ⟨V.card - 1, by omega⟩
        · rw [hWcnt, hfilt]
      · push_neg at hall
        obtain ⟨p, hp_ch, hp_not⟩ := hall
        have hp_out : p.1 ∉ V ∧ p.2 ∉ V := by
          rcases hchInv p hp_ch with h | h
          · exact (hp_not h.1 h.2).elim
          · exact h
        obtain ⟨x, y, hxyAdj, hxV, hyV⟩ :=
          walk_boundary_edge hu1V hp_out.1 (hchosen_reach (u₁, v₁) h1_mem p hp_ch)
        obtain ⟨ex, hexW, hex1⟩ := hVW x hxV
        by_cases hy_ch : ∃ q ∈ ch, q.1 = y ∨ q.2 = y
        · obtain ⟨q, hq_ch, hqy⟩ := hy_ch
          set y' := if q.1 = y then q.2 else q.1
          have hy'_eq : (q.1 = y ∧ q.2 = y') ∨ (q.1 = y' ∧ q.2 = y) := by
            by_cases h : q.1 = y
            · exact Or.inl ⟨h, by simp [y', h]⟩
            · exact Or.inr ⟨by simp [y', h], hqy.resolve_left h⟩
          have hq_adj : R.Adj y y' := by
            rcases hy'_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]; exact hchosen_adj q hq_ch
            · rw [← h1, ← h2]; exact (hchosen_adj q hq_ch).symm
          have hyy' : y ≠ y' := R.ne_of_adj hq_adj
          have hy'V : y' ∉ V := by
            rcases hchInv q hq_ch with h | h
            · exfalso
              rcases hqy with h1 | h1
              · exact hyV (h1 ▸ h.1)
              · exact hyV (h1 ▸ h.2)
            · rcases hy'_eq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2 ▸ h.2
              · exact h1 ▸ h.1
          set ins : List (Fin t × Fin t × Bool) :=
            [(x, y, false), (y, y', true), (y', y, false), (y, x, false)]
          have hins_ne : ins ≠ [] := by simp [ins]
          have hins_chain : ins.IsChain (fun a b => a.2.1 = b.1) := by
            simp only [ins]
            exact List.IsChain.cons_cons rfl (List.IsChain.cons_cons rfl
              (List.IsChain.cons_cons rfl (List.IsChain.singleton _)))
          obtain ⟨hne', hhead', hlast', hlen', hchain', hmem', hperm'⟩ :=
            spliceAt_props x ins W hWne ⟨ex, hexW, hex1⟩ hWchain hins_ne rfl rfl hins_chain
          set W' := spliceAt x ins W
          set V' := insert y (insert y' V)
          have hV'card : V'.card = V.card + 2 := by
            have hy_ins : y ∉ insert y' V := by
              simp [hyy', hyV]
            rw [Finset.card_insert_of_notMem hy_ins, Finset.card_insert_of_notMem hy'V]
          have hVt : V.card ≤ t := by simpa using Finset.card_le_univ V
          have hV't : V'.card ≤ t := by simpa using Finset.card_le_univ V'
          have hlt : t - V'.card < n := by omega
          refine ih _ hlt W' V' rfl hne' ?_ hchain' ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_
          · intro e he
            rcases (hmem' e).mp he with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl | rfl | rfl
              · exact hxyAdj
              · exact hq_adj
              · exact hq_adj.symm
              · exact hxyAdj.symm
            · exact hWadj e he_W
          · intro h'
            rw [hlast' h', hhead' h', hWwrap hWne]
          · intro h'
            rw [hlast' h', hWlastf hWne]
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu1V)
          · intro e he
            rcases (hmem' e).mp he with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl | rfl | rfl
              · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxV),
                       Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_self _ _,
                       Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                       Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_self _ _,
                       Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxV)⟩
            · have := hWV e he_W
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this.1),
                     Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this.2)⟩
          · intro v hv
            simp only [V', Finset.mem_insert] at hv
            rcases hv with hvy | hvy' | hv
            · exact ⟨(y, y', true), (hmem' _).mpr (Or.inl (by simp [ins])), hvy.symm⟩
            · exact ⟨(y', y, false), (hmem' _).mpr (Or.inl (by simp [ins])), hvy'.symm⟩
            · obtain ⟨e, heW, he1⟩ := hVW v hv
              exact ⟨e, (hmem' _).mpr (Or.inr heW), he1⟩
          · rw [hlen', hV'card, hWlen]; simp [ins]; omega
          · intro r hr
            rcases hchInv r hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1),
                            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr2)⟩
            · by_cases hr_eq : r = q
              · subst hr_eq
                rcases hy'_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1 ▸ Finset.mem_insert_self _ _,
                                h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
                · exact Or.inl ⟨h1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                                h2 ▸ Finset.mem_insert_self _ _⟩
              · refine Or.inr ⟨?_, ?_⟩
                · simp only [V', Finset.mem_insert, not_or]
                  refine ⟨fun h => hr_eq (nodup_flatMap_pair_unique ch q r hchosen_nodup hq_ch hr ?_),
                          fun h => hr_eq (nodup_flatMap_pair_unique ch q r hchosen_nodup hq_ch hr ?_), hr1⟩
                  · rcases hy'_eq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl (h.trans h1.symm); exact Or.inr (Or.inl (h.trans h2.symm))]
                  · rcases hy'_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr (Or.inl (h.trans h2.symm)); exact Or.inl (h.trans h1.symm)]
                · simp only [V', Finset.mem_insert, not_or]
                  refine ⟨fun h => hr_eq (nodup_flatMap_pair_unique ch q r hchosen_nodup hq_ch hr ?_),
                          fun h => hr_eq (nodup_flatMap_pair_unique ch q r hchosen_nodup hq_ch hr ?_), hr2⟩
                  · rcases hy'_eq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inr (Or.inr (Or.inl (h.trans h1.symm))); exact Or.inr (Or.inr (Or.inr (h.trans h2.symm)))]
                  · rcases hy'_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr (Or.inr (Or.inr (h.trans h2.symm))); exact Or.inr (Or.inr (Or.inl (h.trans h1.symm)))]
          · rw [List.countP_eq_length_filter] at hWcnt ⊢
            have hperm_len := hperm'.length_eq
            have hins_filt : ins.filter (·.2.2) = [(y, y', true)] := by simp [ins]
            rw [hins_filt, List.length_append] at hperm_len
            simp only [List.length_singleton] at hperm_len
            have huniq_q : ∀ r ∈ ch, (r.1 = y ∨ r.1 = y') → r = q := by
              intro r hr h
              refine nodup_flatMap_pair_unique ch q r hchosen_nodup hq_ch hr ?_
              rcases h with h | h
              · rcases hy'_eq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl (h.trans h1.symm)
                · exact Or.inr (Or.inl (h.trans h2.symm))
              · rcases hy'_eq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Or.inr (Or.inl (h.trans h2.symm))
                · exact Or.inl (h.trans h1.symm)
            rw [hperm_len, hWcnt, filter_length_insert_two ch hch_nodup V y y' q hq_ch hy'_eq huniq_q hyV hy'V]
            omega
          · have hperm_flat : List.Perm ((W'.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1]))
                (y :: y' :: (W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])) := by
              have h1 := hperm'.flatMap (fun e _ => List.Perm.refl [e.1, e.2.1])
              simpa [ins] using h1
            rw [hperm_flat.nodup_iff, List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, hWnodup⟩
            · intro h
              rcases List.mem_cons.mp h with hy0 | h
              · exact hyy' hy0
              · rw [List.mem_flatMap] at h
                rcases h with ⟨e, he, hye⟩
                have heW : e ∈ W := (List.mem_filter.mp he).1
                rcases List.mem_cons.mp hye with hye | hye
                · exact hyV (hye ▸ (hWV e heW).1)
                · rw [List.mem_singleton] at hye
                  exact hyV (hye ▸ (hWV e heW).2)
            · rw [List.mem_flatMap]
              rintro ⟨e, he, hy'e⟩
              have heW : e ∈ W := (List.mem_filter.mp he).1
              rcases List.mem_cons.mp hy'e with hy'e | hy'e
              · exact hy'V (hy'e ▸ (hWV e heW).1)
              · rw [List.mem_singleton] at hy'e
                exact hy'V (hy'e ▸ (hWV e heW).2)
        · push_neg at hy_ch
          set ins : List (Fin t × Fin t × Bool) := [(x, y, false), (y, x, false)]
          have hins_ne : ins ≠ [] := by simp [ins]
          have hins_chain : ins.IsChain (fun a b => a.2.1 = b.1) := by
            simp only [ins]
            exact List.IsChain.cons_cons rfl (List.IsChain.singleton _)
          obtain ⟨hne', hhead', hlast', hlen', hchain', hmem', hperm'⟩ :=
            spliceAt_props x ins W hWne ⟨ex, hexW, hex1⟩ hWchain hins_ne rfl rfl hins_chain
          set W' := spliceAt x ins W
          set V' := insert y V
          have hV'card : V'.card = V.card + 1 := Finset.card_insert_of_notMem hyV
          have hV't : V'.card ≤ t := by simpa using Finset.card_le_univ V'
          have hlt : t - V'.card < n := by omega
          refine ih _ hlt W' V' rfl hne' ?_ hchain' ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_
          · intro e he
            rcases (hmem' e).mp he with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl
              · exact hxyAdj
              · exact hxyAdj.symm
            · exact hWadj e he_W
          · intro h'; rw [hlast' h', hhead' h', hWwrap hWne]
          · intro h'; rw [hlast' h', hWlastf hWne]
          · exact Finset.mem_insert_of_mem hu1V
          · intro e he
            rcases (hmem' e).mp he with he_ins | he_W
            · simp only [ins, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he_ins
              rcases he_ins with rfl | rfl
              · exact ⟨Finset.mem_insert_of_mem hxV, Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hxV⟩
            · have := hWV e he_W
              exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
          · intro v hv
            rcases Finset.mem_insert.mp hv with hvy | hv
            · exact ⟨(y, x, false), (hmem' _).mpr (Or.inl (by simp [ins])), hvy.symm⟩
            · obtain ⟨e, heW, he1⟩ := hVW v hv
              exact ⟨e, (hmem' _).mpr (Or.inr heW), he1⟩
          · rw [hlen', hV'card, hWlen]; simp [ins]; omega
          · intro r hr
            rcases hchInv r hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem hr1, Finset.mem_insert_of_mem hr2⟩
            · exact Or.inr ⟨fun h => by
                  rcases Finset.mem_insert.mp h with h | h
                  · exact (hy_ch r hr).1 h
                  · exact hr1 h,
                fun h => by
                  rcases Finset.mem_insert.mp h with h | h
                  · exact (hy_ch r hr).2 h
                  · exact hr2 h⟩
          · rw [List.countP_eq_length_filter] at hWcnt ⊢
            have hperm_len := hperm'.length_eq
            have hins_filt : ins.filter (·.2.2) = [] := by simp [ins]
            rw [hins_filt, List.nil_append] at hperm_len
            have hcongr : ch.filter (fun r => decide (r.1 ∈ V')) = ch.filter (fun r => decide (r.1 ∈ V)) := by
              refine List.filter_congr fun r hr => ?_
              have hry : r.1 ≠ y := fun h => (hy_ch r hr).1 h
              simp [V', hry]
            rw [hperm_len, hWcnt, hcongr]
          · have hperm_flat : List.Perm ((W'.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1]))
                ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])) := by
              have h1 := hperm'.flatMap (fun e _ => List.Perm.refl [e.1, e.2.1])
              simpa [ins] using h1
            exact hperm_flat.nodup_iff.mpr hWnodup
  have hchInv₀ : ∀ p ∈ ch, (p.1 ∈ V₀ ∧ p.2 ∈ V₀) ∨ (p.1 ∉ V₀ ∧ p.2 ∉ V₀) := by
    intro p hp
    by_cases hp1 : p = (u₁, v₁)
    · subst hp1; exact Or.inl ⟨by simp [V₀], by simp [V₀]⟩
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [V₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p hchosen_nodup h1_mem hp (Or.inl h)),
               fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p hchosen_nodup h1_mem hp (Or.inr (Or.inl h)))⟩
      · simp only [V₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p hchosen_nodup h1_mem hp (Or.inr (Or.inr (Or.inl h)))),
               fun h => hp1 (nodup_flatMap_pair_unique ch (u₁, v₁) p hchosen_nodup h1_mem hp (Or.inr (Or.inr (Or.inr h))))⟩
  have hWcnt₀ : W₀.countP (·.2.2) = (ch.filter (fun p => decide (p.1 ∈ V₀))).length := by
    have hfilt : ch.filter (fun p => decide (p.1 ∈ V₀)) = [(u₁, v₁)] := by
      simp only [ch, List.filter_cons, decide_eq_true (by simp [V₀] : u₁ ∈ V₀),
        ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hne1 : p ≠ (u₁, v₁) := by
        intro h; subst h
        simp only [ch, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hchosen_nodup
        exact hchosen_nodup.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(u₁, v₁), hp, List.mem_cons_self⟩))
      have hp_out : p.1 ∉ V₀ := by
        rcases hchInv₀ p (List.mem_cons_of_mem _ hp) with h | h
        · exfalso
          exact hne1 (nodup_flatMap_pair_unique ch (u₁, v₁) p hchosen_nodup h1_mem (List.mem_cons_of_mem _ hp)
            (Or.inl (by
              rcases Finset.mem_insert.mp h.1 with h1 | h1
              · exact h1
              · rw [Finset.mem_singleton] at h1
                exfalso; exact hne1 (nodup_flatMap_pair_unique ch (u₁, v₁) p hchosen_nodup h1_mem
                  (List.mem_cons_of_mem _ hp) (Or.inr (Or.inl h1))))))
        · exact h.1
      simp [hp_out]
    simp [W₀, hfilt]
  refine hstep (t - V₀.card) W₀ V₀ rfl (by simp [W₀]) ?_ ?_ (by simp [W₀]) (by simp [W₀])
    (by simp [V₀]) ?_ ?_ (by simp [W₀, hV₀_card]) (by omega) hchInv₀ hWcnt₀ ?_
  · intro e he
    simp only [W₀, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1_adj
    · exact h1_adj.symm
  · exact List.IsChain.cons_cons rfl (List.IsChain.singleton _)
  · intro e he
    simp only [W₀, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [V₀]
  · intro v hv
    simp only [V₀, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvu | hvv
    · rw [hvu]; exact ⟨(u₁, v₁, true), by simp [W₀], rfl⟩
    · rw [hvv]; exact ⟨(v₁, u₁, false), by simp [W₀], rfl⟩
  · simp [W₀, huv1]

/-! ### Length assignment and cycle assembly -/

private def assignList {α : Type*} (B : ℕ) (W : List (α × α × Bool)) (D : ℕ) : List ℕ :=
  match W with
  | [] => []
  | e :: rest =>
    if e.2.2 then min B D :: assignList B rest (D - min B D)
    else 0 :: assignList B rest D

private lemma assignList_length {α : Type*} (B : ℕ) :
    ∀ (W : List (α × α × Bool)) (D : ℕ), (assignList B W D).length = W.length := by
  intro W
  induction W with
  | nil => intro D; simp [assignList]
  | cons e rest ih =>
    intro D
    unfold assignList
    by_cases hf : e.2.2 = true <;> simp [hf, ih]

private lemma assignList_props {α : Type*} (B : ℕ) :
    ∀ (W : List (α × α × Bool)) (D : ℕ),
      D ≤ W.countP (·.2.2) * B →
      (assignList B W D).length = W.length ∧
      (assignList B W D).sum = D ∧
      (∀ i (hi : i < W.length), (assignList B W D)[i]'(assignList_length B W D ▸ hi) ≤ B) ∧
      (∀ i (hi : i < W.length), W[i].2.2 = false →
        (assignList B W D)[i]'(assignList_length B W D ▸ hi) = 0) := by
  intro W
  induction W with
  | nil =>
    intro D hD
    simp [assignList] at hD ⊢
    omega
  | cons e rest ih =>
    intro D hD
    by_cases hf : e.2.2 = true
    · have hD' : D - min B D ≤ rest.countP (·.2.2) * B := by
        have hcnt : (e :: rest).countP (·.2.2) = rest.countP (·.2.2) + 1 := by
          simp [List.countP_cons, hf]
        rw [hcnt, Nat.add_one_mul] at hD
        by_cases hBD : B ≤ D
        · rw [min_eq_left hBD]; omega
        · rw [min_eq_right (Nat.le_of_not_le hBD)]; simp
      obtain ⟨hlen, hsum, hleB, hzero⟩ := ih (D - min B D) hD'
      refine ⟨assignList_length B (e :: rest) D, ?_, ?_, ?_⟩
      · simp only [assignList, if_pos hf, List.sum_cons, hsum]; omega
      · intro i hi
        rcases i with _ | i
        · simp only [assignList, if_pos hf, List.getElem_cons_zero]; exact min_le_left B D
        · simp only [assignList, if_pos hf, List.getElem_cons_succ]
          exact hleB i (by simpa using hi)
      · intro i hi hif
        rcases i with _ | i
        · simp [hf] at hif
        · simp only [assignList, if_pos hf, List.getElem_cons_succ]
          exact hzero i (by simpa using hi) (by simpa using hif)
    · have hf' : e.2.2 = false := Bool.eq_false_iff.mpr hf
      have hcnt : (e :: rest).countP (·.2.2) = rest.countP (·.2.2) := by
        simp [List.countP_cons, hf']
      rw [hcnt] at hD
      obtain ⟨hlen, hsum, hleB, hzero⟩ := ih D hD
      refine ⟨assignList_length B (e :: rest) D, ?_, ?_, ?_⟩
      · simp only [assignList, if_neg hf, List.sum_cons, zero_add, hsum]
      · intro i hi
        rcases i with _ | i
        · simp only [assignList, if_neg hf, List.getElem_cons_zero]; omega
        · simp only [assignList, if_neg hf, List.getElem_cons_succ]
          exact hleB i (by simpa using hi)
      · intro i hi hif
        rcases i with _ | i
        · simp only [assignList, if_neg hf, List.getElem_cons_zero]
        · simp only [assignList, if_neg hf, List.getElem_cons_succ]
          exact hzero i (by simpa using hi) (by simpa using hif)

private lemma sum_range_eq_list_sum : ∀ (l : List ℕ) (f : ℕ → ℕ),
    (∀ i (hi : i < l.length), f i = l[i]) →
    ∑ i ∈ Finset.range l.length, f i = l.sum := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro f hf
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    congr 1
    · exact hf 0 (Nat.zero_lt_succ _)
    · exact ih (fun i => f (i + 1)) (fun i hi => by
        rw [hf (i + 1) (Nat.succ_lt_succ hi), List.getElem_cons_succ])

private lemma cycleGraph_of_cycleList {N n : ℕ} (G : SimpleGraph (Fin N)) (hn4 : 4 ≤ n)
    (cyc : List (Fin N)) (hlen : cyc.length = n) (hnodup : cyc.Nodup)
    (hstep : ∀ i (hi : i + 1 < cyc.length), G.Adj cyc[i] cyc[i + 1])
    (hwrap : ∀ h : 0 < cyc.length, G.Adj cyc[cyc.length - 1] cyc[0]) :
    (cycleGraph n).IsContained G := by
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin N := fun i => cyc[i.val]'(hlen ▸ i.isLt)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg (@Fin.val cyc.length)
      (List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨i.val, hlen ▸ i.isLt⟩) (a₂ := ⟨j.val, hlen ▸ j.isLt⟩) hij))
  let hhom : (cycleGraph n) →g G := ⟨f, by
    intro a b hab
    have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
    have step_adj : ∀ x y : Fin n, (y - x).val = 1 → G.Adj (f x) (f y) := by
      intro x y hxy
      have hy_val : y.val = (x.val + 1) % n := by
        rw [Fin.coe_sub] at hxy
        by_cases hle : x.val ≤ y.val
        · have h1 : y.val - x.val = 1 := by
            rw [show (n - x.val + y.val) % n = (n + (y.val - x.val)) % n by congr 1; omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hxy
            exact hxy
          have : x.val + 1 < n := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have h1 : n - x.val + y.val = 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at hxy; exact hxy
          have hx_last : x.val = n - 1 := by omega
          have hy0 : y.val = 0 := by omega
          rw [hx_last, show n - 1 + 1 = n by omega, Nat.mod_self, hy0]
      rcases eq_or_ne (x.val + 1) n with hlast | hlt
      · have hy0 : y.val = 0 := by rw [hy_val, hlast, Nat.mod_self]
        have hxlast : x.val = cyc.length - 1 := by omega
        simpa [f, hxlast, hy0] using hwrap (hlen ▸ hn0)
      · have hlt' : x.val + 1 < cyc.length := by omega
        have hy' : y.val = x.val + 1 := by rw [hy_val, Nat.mod_eq_of_lt (by omega)]
        simpa [f, hy'] using hstep x.val hlt'
    rcases hcases with h | h
    · exact (step_adj b a h).symm
    · exact step_adj a b h⟩
  exact ⟨⟨hhom, fun i j h => hinj h⟩⟩

private lemma assemble_cycle {N n L : ℕ} (G : SimpleGraph (Fin N)) (hn4 : 4 ≤ n) (hL : 0 < L)
    (z : ℕ → Fin N) (segs : ℕ → List (Fin N))
    (hne : ∀ i < L, segs i ≠ [])
    (hhead : ∀ i < L, ∀ h : segs i ≠ [], (segs i).head h = z i)
    (hnodup : ∀ i < L, (segs i).Nodup)
    (hchain : ∀ i < L, (segs i).IsChain G.Adj)
    (hnext : ∀ i < L, ∀ h : segs i ≠ [], G.Adj ((segs i).getLast h) (z ((i + 1) % L)))
    (hdisj : ∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ → Disjoint (segs i₁).toFinset (segs i₂).toFinset)
    (hsum : ∑ i ∈ Finset.range L, (segs i).length = n) :
    (cycleGraph n).IsContained G := by
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      let pref := (List.range k).flatMap segs
      pref ≠ [] ∧
      (∀ h : pref ≠ [], pref.head h = z 0) ∧
      (∀ h : pref ≠ [], ∀ hk : segs (k - 1) ≠ [], pref.getLast h = (segs (k - 1)).getLast hk) ∧
      pref.Nodup ∧
      pref.IsChain G.Adj ∧
      pref.toFinset = (Finset.range k).biUnion (fun i => (segs i).toFinset) ∧
      pref.length = ∑ i ∈ Finset.range k, (segs i).length := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hkeq1 | hkgt1
      · have hk0 : k = 0 := by omega
        subst hk0
        have h0ne : segs 0 ≠ [] := hne 0 hL
        refine ⟨by simpa using h0ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; simpa using hhead 0 hL h0ne
        · intro _ _; simp
        · simpa using hnodup 0 hL
        · simpa using hchain 0 hL
        · simp
        · simp
      · have hk1' : 1 ≤ k := by omega
        obtain ⟨hpne, hphead, hplast, hpnodup, hpchain, hpfin, hplen⟩ := ih hk1' (by omega)
        have hkne : segs k ≠ [] := hne k hkL
        have hk1ne : segs (k - 1) ≠ [] := hne (k - 1) (by omega)
        have heq_cat : (List.range (k + 1)).flatMap segs = (List.range k).flatMap segs ++ segs k := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [heq_cat]
        set pref := (List.range k).flatMap segs
        have hne' : pref ++ segs k ≠ [] := List.append_ne_nil_of_right_ne_nil _ hkne
        have hdisj_k : Disjoint pref.toFinset (segs k).toFinset := by
          rw [hpfin, Finset.disjoint_biUnion_left]
          intro i hi
          exact hdisj i (by rw [Finset.mem_range] at hi; omega) k hkL (by rw [Finset.mem_range] at hi; omega)
        refine ⟨hne', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h'
          rw [List.head_append_of_ne_nil hpne, hphead hpne]
        · intro h' _
          simpa using List.getLast_append_of_ne_nil h' hkne
        · rw [List.nodup_append]
          refine ⟨hpnodup, hnodup k hkL, fun a ha b hb heq => ?_⟩
          subst heq
          exact Finset.disjoint_left.mp hdisj_k (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
        · refine isChain_append hpchain (hchain k hkL) ?_
          intro a ha b hb
          have ha' : a = pref.getLast hpne := (by
            rw [List.getLast?_eq_some_getLast hpne] at ha; simpa using ha : pref.getLast hpne = a).symm
          have hb' : b = (segs k).head hkne := (by
            rw [List.head?_eq_some_head hkne] at hb; simpa using hb : (segs k).head hkne = b).symm
          subst ha'; subst hb'
          rw [hplast hpne hk1ne, hhead k hkL hkne]
          have hmod : (k - 1 + 1) % L = k := by
            rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkL]
          simpa [hmod] using hnext (k - 1) (by omega) hk1ne
        · rw [List.toFinset_append, hpfin, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        · rw [List.length_append, hplen, Finset.sum_range_succ]
  obtain ⟨hcyne, hcyhead, hcylast, hcynodup, hcychain, _, hcylen⟩ := hbuild L hL le_rfl
  set cyc := (List.range L).flatMap segs
  have hL1ne : segs (L - 1) ≠ [] := hne (L - 1) (by omega)
  refine cycleGraph_of_cycleList G hn4 cyc (hcylen.trans hsum) hcynodup ?_ ?_
  · intro i hi
    exact List.isChain_iff_getElem.mp hcychain i hi
  · intro h0
    have hne' : cyc ≠ [] := List.ne_nil_of_length_pos h0
    have hlast_eq : cyc[cyc.length - 1] = cyc.getLast hne' := (List.getLast_eq_getElem hne').symm
    have hhead_eq : cyc[0] = cyc.head hne' := (List.head_eq_getElem hne').symm
    rw [hlast_eq, hhead_eq, hcylast hne' hL1ne, hcyhead hne']
    have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    simpa [hmod] using hnext (L - 1) (by omega) hL1ne

/-! ### Bridge segment for a blown-up matching step -/

private lemma true_indices_disjoint {α : Type*} [DecidableEq α] :
    ∀ (W : List (α × α × Bool)),
      ((W.filter (·.2.2)).flatMap (fun e => [e.1, e.2.1])).Nodup →
      ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < W.length) (hi₂ : i₂ < W.length),
        i₁ < i₂ → W[i₁].2.2 = true → W[i₂].2.2 = true →
        Disjoint ({W[i₁].1, W[i₁].2.1} : Finset α) ({W[i₂].1, W[i₂].2.1} : Finset α) := by
  intro W
  induction W with
  | nil => intro _ i₁ _ hi₁; simp at hi₁
  | cons e rest ih =>
    intro hnodup i₁ i₂ hi₁ hi₂ hlt h1 h2
    have hnodup_rest : ((rest.filter (·.2.2)).flatMap (fun x => [x.1, x.2.1])).Nodup := by
      by_cases he : e.2.2 = true
      · simp only [List.filter_cons, he, ↓reduceIte, List.flatMap_cons, List.cons_append,
          List.nil_append, List.nodup_cons] at hnodup
        exact hnodup.2.2
      · have he' : e.2.2 = false := Bool.eq_false_iff.mpr he
        simp only [List.filter_cons, he', Bool.false_eq_true, ↓reduceIte] at hnodup
        exact hnodup
    rcases i₁ with _ | j₁ <;> rcases i₂ with _ | j₂
    · omega
    · simp only [List.getElem_cons_zero] at h1
      simp only [List.filter_cons, h1, ↓reduceIte, List.flatMap_cons, List.cons_append,
        List.nil_append, List.nodup_cons] at hnodup
      have hj₂ : j₂ < rest.length := by simpa using hi₂
      have hmem : rest[j₂]'hj₂ ∈ rest.filter (·.2.2) :=
        List.mem_filter.mpr ⟨List.getElem_mem hj₂, by simpa using h2⟩
      have hm1 : (rest[j₂]'hj₂).1 ∈ (rest.filter (·.2.2)).flatMap (fun x => [x.1, x.2.1]) :=
        List.mem_flatMap.mpr ⟨rest[j₂]'hj₂, hmem, by simp⟩
      have hm2 : (rest[j₂]'hj₂).2.1 ∈ (rest.filter (·.2.2)).flatMap (fun x => [x.1, x.2.1]) :=
        List.mem_flatMap.mpr ⟨rest[j₂]'hj₂, hmem, by simp⟩
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_insert,
        Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · exact hnodup.1 (List.mem_cons_of_mem _ (heq ▸ hm1))
      · exact hnodup.1 (List.mem_cons_of_mem _ (heq ▸ hm2))
      · exact hnodup.2.1 (heq ▸ hm1)
      · exact hnodup.2.1 (heq ▸ hm2)
    · omega
    · exact ih hnodup_rest j₁ j₂ (by simpa using hi₁) (by simpa using hi₂) (by omega)
        (by simpa using h1) (by simpa using h2)

private lemma bridge_segment {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η) (hd_gt : η < d)
    {U V ResU CapU BodyU BodyV : Finset (Fin N)}
    (hResU : ResU ⊆ U) (hCapU : CapU ⊆ U) (hBodyU : BodyU ⊆ U) (hBodyV : BodyV ⊆ V)
    (hdisjUV : Disjoint U V)
    (hRC : Disjoint ResU CapU) (hRB : Disjoint ResU BodyU) (hCB : Disjoint CapU BodyU)
    (huni : G.IsUniform η U V) (hd : d ≤ (G.edgeDensity U V : ℝ))
    (hUpos : 0 < U.card) (hVpos : 0 < V.card)
    (c : ℕ) (hcU : (U.card : ℝ) * η ≤ (c : ℝ)) (hcV : (V.card : ℝ) * η ≤ (c : ℝ))
    (hcBodyU : (c : ℝ) ≤ (d - η) * (BodyU.card : ℝ))
    (hCapCard : (U.card : ℝ) * η ≤ (CapU.card : ℝ))
    (hBodyUcard : (U.card : ℝ) * η ≤ (BodyU.card : ℝ))
    (hBodyVcard : (V.card : ℝ) * η ≤ (BodyV.card : ℝ))
    {zu zv : Fin N} (hzu : zu ∈ ResU)
    (hzu_deg : (d - η) * (BodyV.card : ℝ) < ((G.neighborFinset zu ∩ BodyV).card : ℝ))
    (hzv_deg : (d - η) * (CapU.card : ℝ) < ((G.neighborFinset zv ∩ CapU).card : ℝ))
    (hSend_big : (U.card : ℝ) * η ≤ (d - η) * (CapU.card : ℝ))
    (hPool_big : 3 * ((max U.card V.card : ℝ) * η + 1) ≤ (d - η) * (BodyV.card : ℝ))
    (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ_len : ℓ ≤ min (BodyV.card - c) BodyU.card - 2 * c) :
    ∃ seg : List (Fin N),
      seg ≠ [] ∧
      seg.length = 2 * ℓ + 1 ∧
      (∀ h : seg ≠ [], seg.head h = zu) ∧
      (∀ h : seg ≠ [], G.Adj (seg.getLast h) zv) ∧
      seg.Nodup ∧
      seg.IsChain G.Adj ∧
      seg.toFinset ⊆ insert zu (BodyU ∪ BodyV ∪ CapU) := by
  set S_end := G.neighborFinset zv ∩ CapU
  have hSend_sub : S_end ⊆ U := Finset.inter_subset_right.trans hCapU
  have hSend_card : (U.card : ℝ) * η ≤ (S_end.card : ℝ) := hSend_big.trans hzv_deg.le
  have huniVU : G.IsUniform η V U := huni.symm
  have hdVU : d ≤ (G.edgeDensity V U : ℝ) := by rwa [SimpleGraph.edgeDensity_comm]
  set B_bad := V.filter (fun y => ((G.neighborFinset y ∩ S_end).card : ℝ) ≤ (d - η) * (S_end.card : ℝ))
  have hB_bad : (B_bad.card : ℝ) < (V.card : ℝ) * η :=
    card_bad_lt G hη huniVU hdVU hVpos hUpos hSend_sub hSend_card
  set Body'V := BodyV \ B_bad
  have hBody'V_sub : Body'V ⊆ V := Finset.sdiff_subset.trans hBodyV
  have hBody'V_card : BodyV.card - c ≤ Body'V.card := by
    have hB_le : B_bad.card ≤ c := by
      have h1 : (B_bad.card : ℝ) < (c : ℝ) := hB_bad.trans_le hcV
      exact_mod_cast h1.le
    have h2 : BodyV.card ≤ Body'V.card + B_bad.card := by
      calc BodyV.card ≤ (Body'V ∪ B_bad).card := Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ B_bad
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
        _ ≤ Body'V.card + B_bad.card := Finset.card_union_le _ _
    omega
  set P := G.neighborFinset zu ∩ Body'V
  have hP_sub : P ⊆ V := Finset.inter_subset_right.trans hBody'V_sub
  have hP_card : ((∅ : Finset (Fin N)).card : ℝ) + 2 * (V.card : ℝ) * η ≤ (P.card : ℝ) := by
    have h1 : (G.neighborFinset zu ∩ BodyV).card ≤ P.card + B_bad.card := by
      calc (G.neighborFinset zu ∩ BodyV).card
          ≤ (P ∪ B_bad).card := Finset.card_le_card (fun x hx => by
              rw [Finset.mem_inter] at hx
              by_cases h : x ∈ B_bad
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, h⟩⟩))
        _ ≤ P.card + B_bad.card := Finset.card_union_le _ _
    have h1r : ((G.neighborFinset zu ∩ BodyV).card : ℝ) ≤ (P.card : ℝ) + (B_bad.card : ℝ) := by
      exact_mod_cast h1
    have hmaxV : (V.card : ℝ) ≤ (max U.card V.card : ℝ) := by exact_mod_cast le_max_right U.card V.card
    simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    nlinarith
  obtain ⟨y₁, hy₁P, _, hy₁_BodyU, _⟩ := exists_good_two G hη hP_sub hVpos huniVU hdVU
    hUpos hBodyU hBodyUcard huniVU hdVU hUpos hBodyU hBodyUcard hP_card
  have hy₁_Body'V : y₁ ∈ Body'V := (Finset.mem_inter.mp hy₁P).2
  have hzy₁ : G.Adj zu y₁ := (G.mem_neighborFinset zu y₁).mp (Finset.mem_inter.mp hy₁P).1
  have hy₁_deg : c ≤ (G.neighborFinset y₁ ∩ BodyU).card := by
    exact_mod_cast (hcBodyU.trans_lt hy₁_BodyU).le
  have hc_pos : 0 < c := by
    have h1 : (0 : ℝ) < (U.card : ℝ) * η := by positivity
    exact_mod_cast h1.trans_le hcU
  have hdisj_BU : Disjoint Body'V BodyU :=
    hdisjUV.symm.mono hBody'V_sub hBodyU
  have hnoempty : ∀ X ⊆ Body'V, ∀ Y ⊆ BodyU, c ≤ X.card → c ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y :=
    no_empty_pair_of_uniform G hd_gt huniVU hdVU hBody'V_sub hBodyU hcV hcU
  obtain ⟨Q, hQne, hQhead, hQnodup, hQchain, hQsub, hQlen, hQalt⟩ :=
    dfs_long_path G Body'V BodyU hdisj_BU hc_pos hc_pos hnoempty y₁ hy₁_Body'V hy₁_deg
  have htake_le : 2 * ℓ - 1 ≤ Q.length := by
    have h1 : min (BodyV.card - c) BodyU.card ≤ min Body'V.card BodyU.card := by omega
    omega
  set Q' := Q.take (2 * ℓ - 1)
  have hQ'len : Q'.length = 2 * ℓ - 1 := List.length_take_of_le htake_le
  have hQ'ne : Q' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQ'head : Q'.head hQ'ne = y₁ := by
    rw [List.head_eq_getElem hQ'ne]
    simp only [Q', List.getElem_take]
    rw [← List.head_eq_getElem hQne, ← Option.some.injEq]
    rw [List.head?_eq_some_head hQne] at hQhead
    exact hQhead
  have hQ'nodup : Q'.Nodup := hQnodup.take
  have hQ'chain : Q'.IsChain G.Adj := by
    have h1 : Q'.IsChain (bipartAdj G Body'V BodyU) := hQchain.take (2 * ℓ - 1)
    exact h1.imp (fun {_ _} h => h.2)
  have hQ'sub : Q'.toFinset ⊆ BodyU ∪ BodyV := by
    intro x hx
    have hxQ : x ∈ Q := List.mem_of_mem_take (List.mem_toFinset.mp hx)
    rcases Finset.mem_union.mp (hQsub (List.mem_toFinset.mpr hxQ)) with hV | hU
    · exact Finset.mem_union_right _ (Finset.sdiff_subset hV)
    · exact Finset.mem_union_left _ hU
  set y_last := Q'.getLast hQ'ne
  have hy_last_eq : y_last = Q[2 * ℓ - 2]'(by omega) := by
    change Q'.getLast hQ'ne = Q[2 * ℓ - 2]'(by omega)
    rw [List.getLast_eq_getElem hQ'ne]
    simp only [Q', hQ'len]
    exact List.getElem_take
  have hy_last_Body'V : y_last ∈ Body'V := by
    rw [hy_last_eq]
    exact (hQalt (2 * ℓ - 2) (by omega)).1 ⟨ℓ - 1, by omega⟩
  have hy_last_bad : y_last ∉ B_bad := (Finset.mem_sdiff.mp hy_last_Body'V).2
  have hy_last_V : y_last ∈ V := hBody'V_sub hy_last_Body'V
  have hy_last_deg : (d - η) * (S_end.card : ℝ) < ((G.neighborFinset y_last ∩ S_end).card : ℝ) := by
    by_contra! hle
    exact hy_last_bad (Finset.mem_filter.mpr ⟨hy_last_V, hle⟩)
  have hy_last_pos : 0 < (G.neighborFinset y_last ∩ S_end).card := by
    have hSpos : (0 : ℝ) < (S_end.card : ℝ) := by
      have : (0 : ℝ) < (U.card : ℝ) * η := by positivity
      exact this.trans_le hSend_card
    have h1 : (0 : ℝ) < (d - η) * (S_end.card : ℝ) := mul_pos (sub_pos.mpr hd_gt) hSpos
    exact_mod_cast h1.trans hy_last_deg
  obtain ⟨x_last, hx_last⟩ := Finset.card_pos.mp hy_last_pos
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx_last
  have hx_last_CapU : x_last ∈ CapU := (Finset.mem_inter.mp hx_last.2).2
  have hx_last_zv : G.Adj x_last zv :=
    ((G.mem_neighborFinset zv x_last).mp (Finset.mem_inter.mp hx_last.2).1).symm
  set seg := zu :: (Q' ++ [x_last])
  have hseg_ne : seg ≠ [] := by simp [seg]
  have hzu_not_BUV : zu ∉ BodyU ∪ BodyV := by
    intro h
    rcases Finset.mem_union.mp h with hU | hV
    · exact Finset.disjoint_left.mp hRB hzu hU
    · exact Finset.disjoint_left.mp hdisjUV (hResU hzu) (hBodyV hV)
  have hx_not_BUV : x_last ∉ BodyU ∪ BodyV := by
    intro h
    rcases Finset.mem_union.mp h with hU | hV
    · exact Finset.disjoint_left.mp hCB hx_last_CapU hU
    · exact Finset.disjoint_left.mp hdisjUV (hCapU hx_last_CapU) (hBodyV hV)
  have hzu_ne_x : zu ≠ x_last := fun h =>
    Finset.disjoint_left.mp hRC hzu (h ▸ hx_last_CapU)
  refine ⟨seg, hseg_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [seg, hQ'len]; omega
  · intro _; simp [seg]
  · intro _
    have h1 : seg.getLast hseg_ne = (Q' ++ [x_last]).getLast (by simp) :=
      List.getLast_cons (by simp)
    rw [h1, List.getLast_append_singleton]
    exact hx_last_zv
  · rw [show seg = zu :: (Q' ++ [x_last]) from rfl, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hzu_not_BUV (hQ'sub (List.mem_toFinset.mpr h)), hzu_ne_x⟩
    · rw [List.nodup_append]
      refine ⟨hQ'nodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb; subst heq
      exact hx_not_BUV (hQ'sub (List.mem_toFinset.mpr ha))
  · refine List.IsChain.cons_of_ne_nil (by simp) ?_ ?_
    · refine isChain_append hQ'chain (List.isChain_singleton _) ?_
      intro a ha b hb
      have ha' : a = y_last := (by
        rw [List.getLast?_eq_some_getLast hQ'ne] at ha; simpa using ha : y_last = a).symm
      have hb' : b = x_last := (by simpa using hb : x_last = b).symm
      subst ha'; subst hb'
      exact hx_last.1
    · rw [List.head_append_of_ne_nil hQ'ne, hQ'head]
      exact hzy₁
  · intro x hx
    simp only [seg, List.toFinset_cons, List.toFinset_append, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | hxQ | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by
        have := hQ'sub hxQ
        rcases Finset.mem_union.mp this with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx_last_CapU)

/-! ### Selecting tour transition vertices along closed walk W -/

set_option maxHeartbeats 800000 in
private lemma embed_tour_vertices {N t : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d η : ℝ} (hη : 0 < η)
    (parts : Fin t → Finset (Fin N)) (R : SimpleGraph (Fin t))
    (hparts_pos : ∀ i : Fin t, 0 < (parts i).card)
    (hR : ∀ u v : Fin t, R.Adj u v → G.IsUniform η (parts u) (parts v) ∧ d ≤ (G.edgeDensity (parts u) (parts v) : ℝ))
    (Res Cap Body : Fin t → Finset (Fin N))
    (hRes_sub : ∀ i, Res i ⊆ parts i) (hCap_sub : ∀ i, Cap i ⊆ parts i) (hBody_sub : ∀ i, Body i ⊆ parts i)
    (hRes_sz : ∀ i j, (parts j).card * η ≤ (Res i).card)
    (hCap_sz : ∀ i j, (parts j).card * η ≤ (Cap i).card)
    (hBody_sz : ∀ i j, (parts j).card * η ≤ (Body i).card)
    (L : ℕ) (w w' : ℕ → Fin t)
    (hw_adj : ∀ i < L, R.Adj (w i) (w' i))
    (hw'_eq : ∀ i, i + 1 < L → w' i = w (i + 1))
    (hw_wrap : w' (L - 1) = w 0)
    (len : ℕ → ℕ)
    (hlen_L : len (L - 1) = 0)
    (hL_ge : 2 ≤ L)
    (hL2_len0 : L = 2 → 0 < len 0)
    (hPool_Res : ∀ i, (L : ℝ) + 2 * ((parts i).card : ℝ) * η ≤ (Res i).card)
    (hPool_Send : ∀ i j, (parts j).card * η ≤ (d - η) * (Res i).card ∧
      (L : ℝ) + 2 * ((parts j).card : ℝ) * η ≤ (d - η) * (Res i).card)
    (hPool_Send2 : ∀ i j, (L : ℝ) + 2 * ((parts j).card : ℝ) * η ≤ (d - η) * ((d - η) * (Res i).card)) :
    ∃ z : ℕ → Fin N,
      (∀ i < L, z i ∈ Res (w i)) ∧
      (∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ → z i₁ ≠ z i₂) ∧
      (∀ i (hi : i + 1 < L),
        if 0 < len i then (d - η) * ((Body (w' i)).card : ℝ) < ((G.neighborFinset (z i) ∩ Body (w' i)).card : ℝ)
        else if i + 1 < L - 1 then (d - η) * ((Res (w' i)).card : ℝ) < ((G.neighborFinset (z i) ∩ Res (w' i)).card : ℝ)
        else (d - η) * ((G.neighborFinset (z 0) ∩ Res (w (L - 1))).card : ℝ) <
          ((G.neighborFinset (z i) ∩ (G.neighborFinset (z 0) ∩ Res (w (L - 1)))).card : ℝ)) ∧
      (∀ i (hi : 0 < i) (hiL : i < L),
        if 0 < len (i - 1) then (d - η) * ((Cap (w (i - 1))).card : ℝ) < ((G.neighborFinset (z i) ∩ Cap (w (i - 1))).card : ℝ)
        else G.Adj (z (i - 1)) (z i)) ∧
      G.Adj (z (L - 1)) (z 0) := by
  classical
  let S_end : Fin N → Finset (Fin N) := fun z0 => G.neighborFinset z0 ∩ Res (w (L - 1))
  let TargetNext : Fin N → (i : ℕ) → i + 1 < L → Finset (Fin N) := fun z0 i _ =>
    if 0 < len i then Body (w' i)
    else if i + 1 < L - 1 then Res (w' i)
    else S_end z0
  have hT_sub : ∀ z0 i (hi : i + 1 < L), TargetNext z0 i hi ⊆ parts (w' i) := by
    intro z0 i hi
    simp only [TargetNext]
    split_ifs with h1 h2
    · exact hBody_sub _
    · exact hRes_sub _
    · have heq : w (L - 1) = w' i := by
        have hL1 : i + 1 = L - 1 := by omega
        rw [← hL1, ← hw'_eq i hi]
      rw [← heq]
      exact Finset.inter_subset_right.trans (hRes_sub _)
  have hbind : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      ∃ z : ℕ → Fin N,
        (∀ i < k, z i ∈ Res (w i)) ∧
        (∀ i₁ < k, ∀ i₂ < k, i₁ ≠ i₂ → z i₁ ≠ z i₂) ∧
        (d - η) * ((Res (w (L - 1))).card : ℝ) < ((G.neighborFinset (z 0) ∩ Res (w (L - 1))).card : ℝ) ∧
        (∀ i (hi : i < k) (hi1 : i + 1 < L),
          (d - η) * ((TargetNext (z 0) i hi1).card : ℝ) <
            ((G.neighborFinset (z i) ∩ TargetNext (z 0) i hi1).card : ℝ)) ∧
        (∀ i (hi : 0 < i) (hik : i < k),
          if 0 < len (i - 1) then
            (d - η) * ((Cap (w (i - 1))).card : ℝ) < ((G.neighborFinset (z i) ∩ Cap (w (i - 1))).card : ℝ)
          else G.Adj (z (i - 1)) (z i)) ∧
        (k = L → G.Adj (z (L - 1)) (z 0)) := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hkeq1 | hkgt1
      · have hk0 : k = 0 := by omega
        subst hk0
        have h0L : 0 + 1 < L := by omega
        let T1 := if 0 < len 0 then Body (w' 0) else Res (w' 0)
        have hT1_sub : T1 ⊆ parts (w' 0) := by
          dsimp [T1]; split_ifs <;> [exact hBody_sub _; exact hRes_sub _]
        have hT1_sz : (parts (w' 0)).card * η ≤ (T1.card : ℝ) := by
          dsimp [T1]; split_ifs <;> [exact hBody_sz _ _; exact hRes_sz _ _]
        have hR01 := hR (w 0) (w' 0) (hw_adj 0 (by omega))
        have hRL0 : R.Adj (w 0) (w (L - 1)) := by
          have := hw_adj (L - 1) (by omega)
          rw [hw_wrap] at this
          exact this.symm
        have hR0L := hR (w 0) (w (L - 1)) hRL0
        have hP0 : ((∅ : Finset (Fin N)).card : ℝ) + 2 * ((parts (w 0)).card : ℝ) * η ≤ (Res (w 0)).card := by
          simp only [Finset.card_empty, Nat.cast_zero, zero_add]
          exact le_trans (by linarith) (hPool_Res (w 0))
        obtain ⟨z0, hz0_Res, _, hz0_T1, hz0_SL⟩ := exists_good_two G hη (hRes_sub (w 0))
          (hparts_pos _) hR01.1 hR01.2 (hparts_pos _) hT1_sub hT1_sz
          hR0L.1 hR0L.2 (hparts_pos _) (hRes_sub _) (hRes_sz _ _) hP0
        refine ⟨fun _ => z0, ?_, ?_, hz0_SL, ?_, ?_, ?_⟩
        · intro i hi; rw [show i = 0 by omega]; exact hz0_Res
        · intro i₁ hi₁ i₂ hi₂ hne; omega
        · intro i hi hi1
          have hi0 : i = 0 := by omega
          subst hi0
          have hT_eq : TargetNext z0 0 hi1 = T1 := by
            dsimp [TargetNext, T1]
            by_cases h0 : 0 < len 0
            · simp [h0]
            · have hLne2 : L ≠ 2 := fun h2 => h0 (hL2_len0 h2)
              have h1L : 0 + 1 < L - 1 := by omega
              simp [h0, h1L]
          simpa [hT_eq] using hz0_T1
        · intro i hi hik; omega
        · intro hL1; omega
      · obtain ⟨z, hz_Res, hz_inj, hz0_SL, hz_next, hz_prev, _⟩ := ih (by omega) (by omega)
        set avoid := (Finset.range k).image z
        have havoid_card : avoid.card ≤ L :=
          (Finset.card_image_le.trans (Finset.card_range k).le).trans (by omega)
        have hSend_sz : (parts (w (L - 1))).card * η ≤ ((S_end (z 0)).card : ℝ) :=
          (hPool_Send (w (L - 1)) (w (L - 1))).1.trans hz0_SL.le
        have hT_sz : ∀ i (hi : i + 1 < L), (parts (w' i)).card * η ≤ ((TargetNext (z 0) i hi).card : ℝ) := by
          intro i hi
          dsimp [TargetNext]
          split_ifs with h1 h2
          · exact hBody_sz _ _
          · exact hRes_sz _ _
          · have heq : w (L - 1) = w' i := by
              have hL1 : i + 1 = L - 1 := by omega
              rw [← hL1, ← hw'_eq i hi]
            rw [← heq]
            exact hSend_sz
        have hk_w : w' (k - 1) = w k := by
          simpa [show k - 1 + 1 = k by omega] using hw'_eq (k - 1) (by omega)
        have hR_prev : R.Adj (w k) (w (k - 1)) := by
          have := hw_adj (k - 1) (by omega)
          rw [hk_w] at this
          exact this.symm
        have hR_prev_p := hR (w k) (w (k - 1)) hR_prev
        have hSend_sub_wk : S_end (z 0) ⊆ parts (w (L - 1)) := Finset.inter_subset_right.trans (hRes_sub _)
        have hpick : ∃ zk : Fin N,
            zk ∈ Res (w k) ∧ zk ∉ avoid ∧
            (if 0 < len (k - 1) then
              (d - η) * ((Cap (w (k - 1))).card : ℝ) < ((G.neighborFinset zk ∩ Cap (w (k - 1))).card : ℝ)
            else G.Adj (z (k - 1)) zk) ∧
            (∀ hk1L : k + 1 < L,
              (d - η) * ((TargetNext (z 0) k hk1L).card : ℝ) <
                ((G.neighborFinset zk ∩ TargetNext (z 0) k hk1L).card : ℝ)) ∧
            (k = L - 1 → G.Adj zk (z 0)) := by
          by_cases hlen_prev : 0 < len (k - 1)
          · by_cases hk1L : k + 1 < L
            · have hR_next := hR (w k) (w' k) (hw_adj k hkL)
              have hP : (avoid.card : ℝ) + 2 * ((parts (w k)).card : ℝ) * η ≤ (Res (w k)).card := by
                have hav : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr havoid_card
                linarith only [hav, hPool_Res (w k)]
              obtain ⟨zk, hzkP, hzk_av, hzk_cap, hzk_next⟩ := exists_good_two G hη (hRes_sub (w k))
                (hparts_pos _) hR_prev_p.1 hR_prev_p.2 (hparts_pos _) (hCap_sub _) (hCap_sz _ _)
                hR_next.1 hR_next.2 (hparts_pos _) (hT_sub (z 0) k hk1L) (hT_sz k hk1L) hP
              refine ⟨zk, hzkP, hzk_av, by simp [hlen_prev, hzk_cap], fun _ => hzk_next, fun h => by omega⟩
            · have hk_eq : k = L - 1 := by omega
              have hP_sub : S_end (z 0) ⊆ parts (w k) := by rw [hk_eq]; exact hSend_sub_wk
              have hP : (avoid.card : ℝ) + 2 * ((parts (w k)).card : ℝ) * η ≤ ((S_end (z 0)).card : ℝ) := by
                have hav : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr havoid_card
                have hps := (hPool_Send (w (L - 1)) (w k)).2
                rw [hk_eq] at hps ⊢
                linarith only [hav, hps, hz0_SL]
              obtain ⟨zk, hzkP, hzk_av, hzk_cap, _⟩ := exists_good_two G hη hP_sub
                (hparts_pos _) hR_prev_p.1 hR_prev_p.2 (hparts_pos _) (hCap_sub _) (hCap_sz _ _)
                hR_prev_p.1 hR_prev_p.2 (hparts_pos _) (hCap_sub _) (hCap_sz _ _) hP
              have hzk_Res : zk ∈ Res (w k) := by rw [hk_eq]; exact (Finset.mem_inter.mp hzkP).2
              have hzk_z0 : G.Adj zk (z 0) :=
                ((G.mem_neighborFinset (z 0) zk).mp (Finset.mem_inter.mp hzkP).1).symm
              exact ⟨zk, hzk_Res, hzk_av, by simp [hlen_prev, hzk_cap], fun h => (hk1L h).elim, fun _ => hzk_z0⟩
          · have hk_prev_lt : k - 1 + 1 < L := by omega
            have hz_prev_deg := hz_next (k - 1) (by omega) hk_prev_lt
            by_cases hk1L : k + 1 < L
            · have hk_lt_L1 : k - 1 + 1 < L - 1 := by omega
              have hT_eq : TargetNext (z 0) (k - 1) hk_prev_lt = Res (w k) := by
                simp only [TargetNext, hlen_prev, ↓reduceIte, hk_lt_L1, hk_w]
              rw [hT_eq] at hz_prev_deg
              set P := G.neighborFinset (z (k - 1)) ∩ Res (w k)
              have hP_sub : P ⊆ parts (w k) := Finset.inter_subset_right.trans (hRes_sub _)
              have hP : (avoid.card : ℝ) + 2 * ((parts (w k)).card : ℝ) * η ≤ (P.card : ℝ) := by
                have hav : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr havoid_card
                have hps := (hPool_Send (w k) (w k)).2
                linarith only [hav, hps, hz_prev_deg]
              have hR_next := hR (w k) (w' k) (hw_adj k hkL)
              obtain ⟨zk, hzkP, hzk_av, hzk_next, _⟩ := exists_good_two G hη hP_sub
                (hparts_pos _) hR_next.1 hR_next.2 (hparts_pos _) (hT_sub (z 0) k hk1L) (hT_sz k hk1L)
                hR_next.1 hR_next.2 (hparts_pos _) (hT_sub (z 0) k hk1L) (hT_sz k hk1L) hP
              have hzk_Res : zk ∈ Res (w k) := (Finset.mem_inter.mp hzkP).2
              have hzk_adj : G.Adj (z (k - 1)) zk := (G.mem_neighborFinset (z (k - 1)) zk).mp (Finset.mem_inter.mp hzkP).1
              exact ⟨zk, hzk_Res, hzk_av, by simp [hlen_prev, hzk_adj], fun _ => hzk_next, fun h => by omega⟩
            · have hk_eq : k = L - 1 := by omega
              have hk_lt_L1 : ¬ (k - 1 + 1 < L - 1) := by omega
              have hT_eq : TargetNext (z 0) (k - 1) hk_prev_lt = S_end (z 0) := by
                simp only [TargetNext, hlen_prev, ↓reduceIte, hk_lt_L1]
              rw [hT_eq] at hz_prev_deg
              set P := G.neighborFinset (z (k - 1)) ∩ S_end (z 0)
              have hP_pos : avoid.card < P.card := by
                have h1 : (avoid.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr havoid_card
                have h2 : (L : ℝ) < (d - η) * ((d - η) * ((Res (w (L - 1))).card : ℝ)) := by
                  have hnn := hPool_Send2 (w (L - 1)) (w k)
                  have hp : (0 : ℝ) < 2 * ((parts (w k)).card : ℝ) * η := by
                    have := hparts_pos (w k)
                    positivity
                  linarith only [hnn, hp]
                have h3 : (d - η) * ((d - η) * ((Res (w (L - 1))).card : ℝ)) <
                    (d - η) * ((S_end (z 0)).card : ℝ) := by
                  have hdn : 0 < d - η := by
                    have hps1 := (hPool_Send (w (L - 1)) (w (L - 1))).1
                    have hpos1 : (0 : ℝ) < (parts (w (L - 1))).card * η := by
                      have := hparts_pos (w (L - 1)); positivity
                    have hpos2 : (0 : ℝ) ≤ (Res (w (L - 1))).card := Nat.cast_nonneg _
                    nlinarith only [hps1, hpos1, hpos2]
                  exact mul_lt_mul_of_pos_left hz0_SL hdn
                exact_mod_cast (h1.trans_lt (h2.trans h3)).trans hz_prev_deg
              have hrem : (P \ avoid).Nonempty := Finset.card_pos.mp (by
                have : P.card ≤ (P \ avoid).card + avoid.card := by
                  calc P.card ≤ ((P \ avoid) ∪ avoid).card := Finset.card_le_card (fun x hx => by
                        by_cases h : x ∈ avoid
                        · exact Finset.mem_union_right _ h
                        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
                    _ ≤ (P \ avoid).card + avoid.card := Finset.card_union_le _ _
                omega)
              obtain ⟨zk, hzk⟩ := hrem
              rw [Finset.mem_sdiff] at hzk
              have hzk_mem := Finset.mem_inter.mp hzk.1
              have hzk_Send := Finset.mem_inter.mp hzk_mem.2
              have hzk_Res : zk ∈ Res (w k) := by rw [hk_eq]; exact hzk_Send.2
              have hzk_adj : G.Adj (z (k - 1)) zk := (G.mem_neighborFinset (z (k - 1)) zk).mp hzk_mem.1
              have hzk_z0 : G.Adj zk (z 0) := ((G.mem_neighborFinset (z 0) zk).mp hzk_Send.1).symm
              exact ⟨zk, hzk_Res, hzk.2, by simp [hlen_prev, hzk_adj], fun h => (hk1L h).elim, fun _ => hzk_z0⟩
        obtain ⟨zk, hzk_Res, hzk_av, hzk_prev, hzk_next, hzk_wrap⟩ := hpick
        let z' : ℕ → Fin N := fun i => if i = k then zk else z i
        have hz'0 : z' 0 = z 0 := if_neg (by omega : (0 : ℕ) ≠ k)
        refine ⟨z', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hik : i = k
          · subst hik; dsimp only [z']; rw [if_pos rfl]; exact hzk_Res
          · dsimp only [z']; rw [if_neg hik]; exact hz_Res i (by omega)
        · intro i₁ hi₁ i₂ hi₂ hne
          by_cases h1 : i₁ = k <;> by_cases h2 : i₂ = k
          · exact (hne (h1.trans h2.symm)).elim
          · subst h1; dsimp only [z']; rw [if_pos rfl, if_neg h2]
            intro heq
            exact hzk_av (Finset.mem_image.mpr ⟨i₂, Finset.mem_range.mpr (by omega), heq.symm⟩)
          · subst h2; dsimp only [z']; rw [if_neg h1, if_pos rfl]
            intro heq
            exact hzk_av (Finset.mem_image.mpr ⟨i₁, Finset.mem_range.mpr (by omega), heq⟩)
          · dsimp only [z']; rw [if_neg h1, if_neg h2]
            exact hz_inj i₁ (by omega) i₂ (by omega) hne
        · rw [hz'0]; exact hz0_SL
        · intro i hi hi1
          rw [hz'0]
          by_cases hik : i = k
          · subst hik
            have hzk1 : z' i = zk := by dsimp [z']; exact if_pos rfl
            rw [hzk1]; exact hzk_next hi1
          · have hzi : z' i = z i := by dsimp [z']; exact if_neg hik
            rw [hzi]; exact hz_next i (by omega) hi1
        · intro i hi hik
          by_cases hkeq : i = k
          · subst hkeq
            have hzk1 : z' i = zk := by dsimp [z']; exact if_pos rfl
            have hzm1 : z' (i - 1) = z (i - 1) := by dsimp [z']; exact if_neg (by omega : i - 1 ≠ i)
            rw [hzk1, hzm1]; exact hzk_prev
          · have him1 : i - 1 ≠ k := by omega
            have hzi : z' i = z i := by dsimp [z']; exact if_neg hkeq
            have hzm : z' (i - 1) = z (i - 1) := by dsimp [z']; exact if_neg him1
            rw [hzi, hzm]; exact hz_prev i hi (by omega)
        · intro hkL1
          have hk_eq : k = L - 1 := by omega
          subst hk_eq
          rw [hz'0]
          simp only [z', if_pos rfl]; exact hzk_wrap rfl
  obtain ⟨z, hz_Res, hz_inj, hz0_SL, hz_next, hz_prev, hz_wrap⟩ := hbind L (by omega) le_rfl
  refine ⟨z, hz_Res, hz_inj, ?_, hz_prev, hz_wrap rfl⟩
  intro i hi
  have h := hz_next i (by omega) hi
  dsimp [TargetNext, S_end] at h
  split_ifs at h ⊢ <;> exact h

end ConnectedMatchingEmbeddingProof

set_option maxHeartbeats 800000 in
theorem connected_matching_cycle_embedding :
  ∀ (d δ : ℝ), 0 < d → 0 < δ → δ < 1 →
    ∃ η > (0 : ℝ), ∀ (t : ℕ), ∃ m₀ : ℕ,
      ∀ (N n m k : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (parts : Fin t → Finset (Fin N)) (R : SimpleGraph (Fin t)) (M : R.Subgraph),
        Even n → 4 ≤ n → 1 ≤ k → m₀ ≤ m → (n : ℝ) ≤ (1 - δ) * (2 * (k : ℝ) * (m : ℝ)) →
        Pairwise (fun i j => Disjoint (parts i) (parts j)) →
        (∀ i : Fin t, m ≤ (parts i).card ∧ (parts i).card ≤ m + 1) →
        (∀ u v : Fin t, R.Adj u v →
          G.IsUniform η (parts u) (parts v) ∧ (d : ℝ) ≤ (G.edgeDensity (parts u) (parts v) : ℝ)) →
        M.IsMatching → 2 * k ≤ M.verts.ncard →
        (∀ u ∈ M.verts, ∀ v ∈ M.verts, R.Reachable u v) →
        (cycleGraph n).IsContained G := by
  intro d δ hd hδ0 hδ1
  let d' : ℝ := min d 1
  have hd' : 0 < d' := lt_min hd zero_lt_one
  have hd'1 : d' ≤ 1 := min_le_right d 1
  have hd'd : d' ≤ d := min_le_left d 1
  let η : ℝ := min (d' / 4) (min (δ / 16) (d' ^ 2 * δ / 256))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_d' : η ≤ d' / 4 := min_le_left _ _
  have hη_δ : η ≤ δ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_sq : η ≤ d' ^ 2 * δ / 256 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, fun t => ?_⟩
  let m₀ : ℕ := Nat.ceil (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) + 32
  refine ⟨m₀, fun N n m k G _ parts R M heven hn4 hk1 hm hm₀ hdisj hparts hR hM hMcard hMreach => ?_⟩
  classical
  have hm32 : 32 ≤ m := le_trans (by omega : 32 ≤ m₀) hm
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hparts_pos : ∀ i : Fin t, 0 < (parts i).card := fun i =>
    lt_of_lt_of_le hm_pos (hparts i).1
  have hS_card : 2 * k ≤ M.verts.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨edges, hedges_len, hedges_adj, _, hedges_nodup⟩ :=
    ConnectedMatchingEmbeddingProof.extract_matching_pairs M hM k M.verts.toFinset
      (fun x hx => Set.mem_toFinset.mp hx)
      (fun x hx y hxy => Set.mem_toFinset.mpr (M.edge_vert hxy.symm))
      hS_card
  have hR_has_edge : ∃ u v : Fin t, R.Adj u v := by
    have hne : edges ≠ [] := by intro h; simp [h] at hedges_len; omega
    obtain ⟨⟨u, v⟩, rest, h⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨u, v, M.adj_sub (hedges_adj (u, v) (by simp [h]))⟩
  have hd1 : d ≤ 1 := by
    obtain ⟨u, v, huv⟩ := hR_has_edge
    have h1 := (hR u v huv).2
    have h2 : (G.edgeDensity (parts u) (parts v) : ℝ) ≤ 1 := by
      exact_mod_cast SimpleGraph.edgeDensity_le_one G (parts u) (parts v)
    linarith
  have hd_gt : η < d := by linarith
  have hd_sub_ge : 3 / 4 * d' ≤ d - η := by linarith
  have hη_d1 : η ≤ d' / 256 := by
    have h1 : d' ^ 2 * δ / 256 ≤ d' * 1 / 256 := by nlinarith
    linarith
  have hη_δd : η ≤ d' * δ / 256 := by
    have h1 : d' ^ 2 * δ / 256 ≤ d' * δ / 256 := by nlinarith
    linarith
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hm_t_den : (t : ℝ) / (1 - δ) ≤ (m : ℝ) := by
    have h1 : (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) ≤ (m₀ : ℝ) := by
      calc _ ≤ (Nat.ceil (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (m₀ : ℝ) := by simp only [m₀, Nat.cast_add, Nat.cast_ofNat]; linarith
    have h2 : (0 : ℝ) ≤ 256 * (t : ℝ) / (d' ^ 2 * δ) := by positivity
    have h3 : (0 : ℝ) ≤ 32 / δ := by positivity
    have h4 : (0 : ℝ) ≤ 32 / (d' * δ) := by positivity
    have h5 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hm_t_sq : 256 * (t : ℝ) / (d' ^ 2 * δ) ≤ (m : ℝ) := by
    have h1 : (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) ≤ (m₀ : ℝ) := by
      calc _ ≤ (Nat.ceil (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (m₀ : ℝ) := by simp only [m₀, Nat.cast_add, Nat.cast_ofNat]; linarith
    have h2 : (0 : ℝ) ≤ (t : ℝ) / (1 - δ) := by positivity
    have h3 : (0 : ℝ) ≤ 32 / δ := by positivity
    have h4 : (0 : ℝ) ≤ 32 / (d' * δ) := by positivity
    have h5 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hm_δ : 32 / δ ≤ (m : ℝ) := by
    have h1 : (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) ≤ (m₀ : ℝ) := by
      calc _ ≤ (Nat.ceil (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (m₀ : ℝ) := by simp only [m₀, Nat.cast_add, Nat.cast_ofNat]; linarith
    have h2 : (0 : ℝ) ≤ 256 * (t : ℝ) / (d' ^ 2 * δ) := by positivity
    have h3 : (0 : ℝ) ≤ (t : ℝ) / (1 - δ) := by positivity
    have h4 : (0 : ℝ) ≤ 32 / (d' * δ) := by positivity
    have h5 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hm_dδ : 32 / (d' * δ) ≤ (m : ℝ) := by
    have h1 : (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) ≤ (m₀ : ℝ) := by
      calc _ ≤ (Nat.ceil (256 * (t : ℝ) / (d' ^ 2 * δ) + (t : ℝ) / (1 - δ) + 32 / δ + 32 / (d' * δ)) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (m₀ : ℝ) := by simp only [m₀, Nat.cast_add, Nat.cast_ofNat]; linarith
    have h2 : (0 : ℝ) ≤ 256 * (t : ℝ) / (d' ^ 2 * δ) := by positivity
    have h3 : (0 : ℝ) ≤ (t : ℝ) / (1 - δ) := by positivity
    have h4 : (0 : ℝ) ≤ 32 / δ := by positivity
    have h5 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hchoose_r : ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ (n : ℝ) ≤ (1 - δ) * (2 * (r : ℝ) * (m : ℝ)) ∧
      (2 ≤ r → (1 - δ) * (2 * ((r - 1 : ℕ) : ℝ) * (m : ℝ)) < (n : ℝ)) := by
    let S : Finset ℕ := (Finset.Icc (1 : ℕ) k).filter (fun j => (n : ℝ) ≤ (1 - δ) * (2 * (j : ℝ) * (m : ℝ)))
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩, hm₀⟩
    have hSne : S.Nonempty := ⟨k, hkS⟩
    let r := S.min' hSne
    have hrS : r ∈ S := Finset.min'_mem S hSne
    have hr_mem := Finset.mem_filter.mp hrS
    have hr_icc := Finset.mem_Icc.mp hr_mem.1
    refine ⟨r, hr_icc.1, hr_icc.2, hr_mem.2, fun hr2 => ?_⟩
    by_contra! hle
    have hr1_mem : r - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
    have := Finset.min'_le S (r - 1) hr1_mem
    omega
  obtain ⟨r, hr1, hrk, hnr, hnr_min⟩ := hchoose_r
  set chosen := edges.take r
  have hchosen_len : chosen.length = r := by rw [List.length_take, hedges_len]; exact min_eq_left hrk
  have hchosen_ne : chosen ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hchosen_adj : ∀ p ∈ chosen, R.Adj p.1 p.2 := fun p hp =>
    M.adj_sub (hedges_adj p (List.mem_of_mem_take hp))
  have hchosen_nodup : (chosen.flatMap (fun p => [p.1, p.2])).Nodup := by
    have h1 : chosen.flatMap (fun p => [p.1, p.2]) <+: edges.flatMap (fun p => [p.1, p.2]) :=
      (List.take_prefix r edges).flatMap (fun p => [p.1, p.2])
    exact hedges_nodup.sublist h1.sublist
  have hchosen_reach : ∀ p ∈ chosen, ∀ q ∈ chosen, R.Reachable p.1 q.1 := fun p hp q hq =>
    hMreach p.1 (M.edge_vert (hedges_adj p (List.mem_of_mem_take hp)))
      q.1 (M.edge_vert (hedges_adj q (List.mem_of_mem_take hq)))
  obtain ⟨W, hWne, hWadj, hWchain, hWwrap, hWlastf, hWeven, hW2, hW2t, hr_le_W2, hW1_eq, hWcnt, hWnodup⟩ :=
    ConnectedMatchingEmbeddingProof.build_closed_walk chosen hchosen_ne hchosen_adj hchosen_nodup hchosen_reach
  rw [hchosen_len] at hr_le_W2 hW1_eq hWcnt
  set L := W.length
  have hL_le_n : L ≤ n := by
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · have : L = 2 := hW1_eq rfl
      omega
    · have hgt := hnr_min hr2
      have h2m : 2 * (1 - δ) * (m : ℝ) < (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
        nlinarith
      have ht_le : (t : ℝ) ≤ (1 - δ) * (m : ℝ) := by linarith [(div_le_iff₀ h1mδ).mp hm_t_den]
      have hLt : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hW2t
      have hLn_real : (L : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast hLn_real.le
  obtain ⟨n_half, hn_half⟩ := heven
  obtain ⟨L_half, hL_half⟩ := hWeven
  set D := n_half - L_half
  have hn_eq : n = L + 2 * D := by omega
  set B := Nat.floor ((1 - δ) * (m : ℝ))
  have hD_le : D ≤ r * B := by
    have hB_gt : (1 - δ) * (m : ℝ) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (D : ℝ) + (r : ℝ) ≤ (n_half : ℝ) := by
      have : L_half ≥ r := by omega
      exact_mod_cast (by omega : D + r ≤ n_half)
    have h2 : (n_half : ℝ) ≤ (1 - δ) * (r : ℝ) * (m : ℝ) := by
      have h2n : (n : ℝ) = 2 * (n_half : ℝ) := by exact_mod_cast (by omega : n = 2 * n_half)
      linarith
    have h3 : (1 - δ) * (r : ℝ) * (m : ℝ) < (r : ℝ) * ((B : ℝ) + 1) := by
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      nlinarith
    have h4 : (D : ℝ) < (r : ℝ) * (B : ℝ) := by linarith
    have h4n : D < r * B := by exact_mod_cast h4
    exact h4n.le
  set lens := ConnectedMatchingEmbeddingProof.assignList B W D
  obtain ⟨hlens_len, hlens_sum, hlens_leB, hlens_zero⟩ := ConnectedMatchingEmbeddingProof.assignList_props B W D (hWcnt ▸ hD_le)
  have hlens_L : lens.length = L := hlens_len
  let len : ℕ → ℕ := fun i => if h : i < L then lens[i]'(hlens_len ▸ h) else 0
  have hlen_L : len (L - 1) = 0 := by
    simp only [len, dif_pos (by omega : L - 1 < L)]
    refine hlens_zero (L - 1) (by omega) ?_
    have h1 := hWlastf hWne
    rwa [List.getLast_eq_getElem hWne] at h1
  have hL2_len0 : L = 2 → 0 < len 0 := by
    intro hL2
    have hlen1_0 : len 1 = 0 := by simpa [hL2] using hlen_L
    have hL_half1 : L_half = 1 := by omega
    have hD_pos : 0 < D := by omega
    have hsum0 : len 0 + len 1 = D := by
      have hsum_rng := ConnectedMatchingEmbeddingProof.sum_range_eq_list_sum lens len (fun i hi => by
        have hiL : i < L := hlens_L ▸ hi
        simp [len, hiL])
      rw [hlens_L, hL2, hlens_sum] at hsum_rng
      simpa [Finset.sum_range_succ] using hsum_rng
    omega
  set q := Nat.ceil (δ / 8 * (m : ℝ))
  have hq_ge : δ / 8 * (m : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_lt : (q : ℝ) < δ / 8 * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2q_le : 2 * q ≤ m := by
    have h1 : (2 * q : ℝ) < δ / 4 * (m : ℝ) + 2 := by linarith only [hq_lt]
    have h2 : δ / 4 * (m : ℝ) + 2 ≤ 1 / 4 * (m : ℝ) + 2 := by nlinarith only [hδ1, hm_real_pos]
    have h3 : (1 / 4 * (m : ℝ) + 2 : ℝ) ≤ (m : ℝ) := by
      have : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
      linarith only [this]
    exact_mod_cast (h1.trans_le (h2.trans h3)).le
  have hsplit_all : ∀ i : Fin t, ∃ Res Cap Body : Finset (Fin N),
      Res ⊆ parts i ∧ Cap ⊆ parts i ∧ Body ⊆ parts i ∧
      Disjoint Res Cap ∧ Disjoint Res Body ∧ Disjoint Cap Body ∧
      Res.card = q ∧ Cap.card = q ∧ Body.card = (parts i).card - 2 * q :=
    fun i => ConnectedMatchingEmbeddingProof.split_cluster (parts i) q (h2q_le.trans (hparts i).1)
  choose Res Cap Body hRes_sub hCap_sub hBody_sub hRC hRB hCB hRes_card hCap_card hBody_card using hsplit_all
  set c := Nat.ceil ((m + 1 : ℝ) * η)
  have hc_ge : (m + 1 : ℝ) * η ≤ (c : ℝ) := Nat.le_ceil _
  have hc_lt : (c : ℝ) < (m + 1 : ℝ) * η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1_2m : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith only [this]
  have hparts_le : ∀ i : Fin t, ((parts i).card : ℝ) ≤ (m : ℝ) + 1 := fun i => by
    exact_mod_cast (hparts i).2
  have hc_parts : ∀ i : Fin t, ((parts i).card : ℝ) * η ≤ (c : ℝ) := fun i =>
    (mul_le_mul_of_nonneg_right (hparts_le i) hη.le).trans hc_ge
  have h_m1η_q : (m + 1 : ℝ) * η ≤ (q : ℝ) := by
    have h1 : (m + 1 : ℝ) * η ≤ 2 * (m : ℝ) * (δ / 16) := mul_le_mul hm1_2m hη_δ hη.le (by positivity)
    linarith only [h1, hq_ge]
  have hRes_sz : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ ((Res i).card : ℝ) := fun i j => by
    rw [hRes_card i]
    exact (mul_le_mul_of_nonneg_right (hparts_le j) hη.le).trans h_m1η_q
  have hCap_sz : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ ((Cap i).card : ℝ) := fun i j => by
    rw [hCap_card i]
    exact (mul_le_mul_of_nonneg_right (hparts_le j) hη.le).trans h_m1η_q
  have hBody_ge : ∀ i : Fin t, (m : ℝ) / 2 ≤ ((Body i).card : ℝ) := fun i => by
    have hb1 : m - 2 * q ≤ (Body i).card := by rw [hBody_card i]; exact Nat.sub_le_sub_right (hparts i).1 _
    have hb2 : (m : ℝ) - 2 * (q : ℝ) ≤ ((Body i).card : ℝ) := by
      have : ((m - 2 * q : ℕ) : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
        rw [Nat.cast_sub h2q_le]; push_cast; rfl
      rw [← this]; exact_mod_cast hb1
    have h2q : 2 * (q : ℝ) ≤ δ / 4 * (m : ℝ) + 2 := by linarith only [hq_lt]
    have h32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
    nlinarith only [hb2, h2q, h32, hδ1, hδ0]
  have hBody_sz : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ ((Body i).card : ℝ) := fun i j => by
    have h1 : ((parts j).card : ℝ) * η ≤ 2 * (m : ℝ) * (δ / 16) :=
      mul_le_mul ((hparts_le j).trans hm1_2m) hη_δ hη.le (by positivity)
    have h2 : 2 * (m : ℝ) * (δ / 16) ≤ (m : ℝ) / 2 := by nlinarith only [hδ1, hm_real_pos]
    exact h1.trans (h2.trans (hBody_ge i))
  have hBody_pool : ∀ i j₁ j₂ : Fin t,
      3 * ((max (parts j₁).card (parts j₂).card : ℝ) * η + 1) ≤ (d - η) * ((Body i).card : ℝ) := by
    intro i j₁ j₂
    have hmax : (max (parts j₁).card (parts j₂).card : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast max_le (hparts j₁).2 (hparts j₂).2
    have h1 : 3 * ((max (parts j₁).card (parts j₂).card : ℝ) * η + 1) ≤ 3 * (2 * (m : ℝ) * (d' / 256) + 1) := by
      have : (max (parts j₁).card (parts j₂).card : ℝ) * η ≤ 2 * (m : ℝ) * (d' / 256) :=
        mul_le_mul (hmax.trans hm1_2m) hη_d1 hη.le (by positivity)
      linarith only [this]
    have h2 : (32 : ℝ) ≤ d' * (m : ℝ) := by
      have hdm := (div_le_iff₀ (by positivity : 0 < d' * δ)).mp hm_dδ
      have hle : d' * δ * (m : ℝ) ≤ d' * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd'.le hδ1.le) hm_real_pos.le
      linarith only [hdm, hle, show (m : ℝ) * (d' * δ) = d' * δ * (m : ℝ) by ring]
    have h3 : 3 * (2 * (m : ℝ) * (d' / 256) + 1) ≤ 3 / 8 * (d' * (m : ℝ)) := by
      have heq : 3 * (2 * (m : ℝ) * (d' / 256) + 1) = 3 / 128 * (d' * (m : ℝ)) + 3 := by ring
      rw [heq]
      linarith only [h2]
    have h4 : 3 / 8 * (d' * (m : ℝ)) ≤ (d - η) * ((Body i).card : ℝ) := by
      have hb := hBody_ge i
      nlinarith only [hb, hd_sub_ge, hd', hm_real_pos]
    exact h1.trans (h3.trans h4)
  have hc_Body : ∀ i : Fin t, (c : ℝ) ≤ (d - η) * ((Body i).card : ℝ) := fun i => by
    have h1 : (c : ℝ) ≤ 3 * ((max (parts i).card (parts i).card : ℝ) * η + 1) := by
      have hm_le : (m : ℝ) ≤ (parts i).card := by exact_mod_cast (hparts i).1
      have h2m : (m + 1 : ℝ) * η ≤ 2 * ((parts i).card : ℝ) * η := by
        nlinarith only [hm1_2m, hm_le, hη]
      simp only [max_self]
      linarith only [hc_lt, h2m]
    exact h1.trans (hBody_pool i i i)
  have hd'2 : d' ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hd'1 hd'.le hd'1
  have hSend_big : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ (d - η) * ((Cap i).card : ℝ) := by
    intro i j
    rw [hCap_card i]
    have h1 : ((parts j).card : ℝ) * η ≤ 2 * (m : ℝ) * (d' * δ / 256) :=
      mul_le_mul ((hparts_le j).trans hm1_2m) hη_δd hη.le (by positivity)
    have h2 : 2 * (m : ℝ) * (d' * δ / 256) ≤ (3 / 4 * d') * (δ / 8 * (m : ℝ)) := by
      have hdm0 : 0 ≤ d' * δ * (m : ℝ) := by positivity
      linarith only [hdm0, show 2 * (m : ℝ) * (d' * δ / 256) = (1 / 128) * (d' * δ * (m : ℝ)) by ring,
        show (3 / 4 * d') * (δ / 8 * (m : ℝ)) = (3 / 32) * (d' * δ * (m : ℝ)) by ring]
    have h3 : (3 / 4 * d') * (δ / 8 * (m : ℝ)) ≤ (d - η) * (q : ℝ) :=
      mul_le_mul hd_sub_ge hq_ge (by positivity) (by linarith only [hd_sub_ge, hd'])
    exact h1.trans (h2.trans h3)
  have hPool_Res : ∀ i : Fin t, (L : ℝ) + 2 * ((parts i).card : ℝ) * η ≤ ((Res i).card : ℝ) := by
    intro i
    rw [hRes_card i]
    have hL2t : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hW2t
    have ht_bnd : 2 * (t : ℝ) ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < d' ^ 2 * δ)).mp hm_t_sq
      linarith only [h1, show (m : ℝ) * (d' ^ 2 * δ) = d' ^ 2 * δ * (m : ℝ) by ring]
    have h2η' : 2 * ((parts i).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 64 := by
      have hle := (hparts_le i).trans hm1_2m
      have h1 := mul_le_mul hle hη_sq hη.le (by positivity)
      linarith only [h1, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have h3' : d' ^ 2 * δ * (m : ℝ) / 128 + d' ^ 2 * δ * (m : ℝ) / 64 ≤ δ / 8 * (m : ℝ) := by
      have hδm0 : 0 ≤ δ * (m : ℝ) := by positivity
      have hsq : d' ^ 2 * (δ * (m : ℝ)) ≤ 1 * (δ * (m : ℝ)) := mul_le_mul_of_nonneg_right hd'2 hδm0
      linarith only [hsq, hδm0, show d' ^ 2 * δ * (m : ℝ) = d' ^ 2 * (δ * (m : ℝ)) by ring]
    linarith only [hL2t, ht_bnd, h2η', h3', hq_ge]
  have hPool_Send : ∀ i j : Fin t, ((parts j).card : ℝ) * η ≤ (d - η) * ((Res i).card : ℝ) ∧
      (L : ℝ) + 2 * ((parts j).card : ℝ) * η ≤ (d - η) * ((Res i).card : ℝ) := by
    intro i j
    rw [hRes_card i]
    have hL2t : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hW2t
    have ht_bnd : 2 * (t : ℝ) ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < d' ^ 2 * δ)).mp hm_t_sq
      linarith only [h1, show (m : ℝ) * (d' ^ 2 * δ) = d' ^ 2 * δ * (m : ℝ) by ring]
    have h2η : 2 * ((parts j).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 64 := by
      have hle := (hparts_le j).trans hm1_2m
      have h1 := mul_le_mul hle hη_sq hη.le (by positivity)
      linarith only [h1, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have h1η : ((parts j).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have hle := (hparts_le j).trans hm1_2m
      have h1 := mul_le_mul hle hη_sq hη.le (by positivity)
      linarith only [h1, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have hRHS : (3 / 4 * d') * (δ / 8 * (m : ℝ)) ≤ (d - η) * (q : ℝ) :=
      mul_le_mul hd_sub_ge hq_ge (by positivity) (by linarith only [hd_sub_ge, hd'])
    have hdm_bnd : d' ^ 2 * δ * (m : ℝ) ≤ d' * δ * (m : ℝ) := by
      have hδm0 : 0 ≤ δ * (m : ℝ) := by positivity
      have hsq : d' ^ 2 ≤ d' := by rw [sq]; exact mul_le_of_le_one_left hd'.le hd'1
      have h1 := mul_le_mul_of_nonneg_right hsq hδm0
      linarith only [h1, show d' ^ 2 * (δ * (m : ℝ)) = d' ^ 2 * δ * (m : ℝ) by ring,
        show d' * (δ * (m : ℝ)) = d' * δ * (m : ℝ) by ring]
    have hdm0 : 0 ≤ d' * δ * (m : ℝ) := by positivity
    have hA : d' ^ 2 * δ * (m : ℝ) / 128 + d' ^ 2 * δ * (m : ℝ) / 64 ≤
        (3 / 4 * d') * (δ / 8 * (m : ℝ)) := by
      linarith only [hdm_bnd, hdm0, show (3 / 4 * d') * (δ / 8 * (m : ℝ)) = 3 / 32 * (d' * δ * (m : ℝ)) by ring]
    have hB : d' ^ 2 * δ * (m : ℝ) / 128 ≤ (3 / 4 * d') * (δ / 8 * (m : ℝ)) := by
      linarith only [hdm_bnd, hdm0, show (3 / 4 * d') * (δ / 8 * (m : ℝ)) = 3 / 32 * (d' * δ * (m : ℝ)) by ring]
    exact ⟨h1η.trans (hB.trans hRHS), by linarith only [hL2t, ht_bnd, h2η, hA, hRHS]⟩
  have hPool_Send2 : ∀ i j : Fin t,
      (L : ℝ) + 2 * ((parts j).card : ℝ) * η ≤ (d - η) * ((d - η) * ((Res i).card : ℝ)) := by
    intro i j
    rw [hRes_card i]
    have hL2t : (L : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hW2t
    have ht_bnd : 2 * (t : ℝ) ≤ d' ^ 2 * δ * (m : ℝ) / 128 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < d' ^ 2 * δ)).mp hm_t_sq
      linarith only [h1, show (m : ℝ) * (d' ^ 2 * δ) = d' ^ 2 * δ * (m : ℝ) by ring]
    have h2η : 2 * ((parts j).card : ℝ) * η ≤ d' ^ 2 * δ * (m : ℝ) / 64 := by
      have hle := (hparts_le j).trans hm1_2m
      have h1 := mul_le_mul hle hη_sq hη.le (by positivity)
      linarith only [h1, show 2 * (m : ℝ) * (d' ^ 2 * δ / 256) = d' ^ 2 * δ * (m : ℝ) / 128 by ring]
    have hRHS : (3 / 4 * d') * ((3 / 4 * d') * (δ / 8 * (m : ℝ))) ≤ (d - η) * ((d - η) * (q : ℝ)) := by
      have hq' : (3 / 4 * d') * (δ / 8 * (m : ℝ)) ≤ (d - η) * (q : ℝ) :=
        mul_le_mul hd_sub_ge hq_ge (by positivity) (by linarith only [hd_sub_ge, hd'])
      exact mul_le_mul hd_sub_ge hq' (by positivity) (by linarith only [hd_sub_ge, hd'])
    have hA : d' ^ 2 * δ * (m : ℝ) / 128 + d' ^ 2 * δ * (m : ℝ) / 64 ≤
        (3 / 4 * d') * ((3 / 4 * d') * (δ / 8 * (m : ℝ))) := by
      have hpos : 0 ≤ d' ^ 2 * δ * (m : ℝ) := by positivity
      linarith only [hpos, show (3 / 4 * d') * ((3 / 4 * d') * (δ / 8 * (m : ℝ))) = 9 / 128 * (d' ^ 2 * δ * (m : ℝ)) by ring]
    linarith only [hL2t, ht_bnd, h2η, hA, hRHS]
  let w : ℕ → Fin t := fun i => if h : i < L then W[i].1 else (W.head hWne).1
  let w' : ℕ → Fin t := fun i => if h : i < L then W[i].2.1 else (W.head hWne).1
  have hw_adj : ∀ i (hi : i < L), R.Adj (w i) (w' i) := fun i hi => by
    simp only [w, w', dif_pos hi]
    exact hWadj W[i] (List.getElem_mem hi)
  have hw'_eq : ∀ i (hi : i + 1 < L), w' i = w (i + 1) := fun i hi => by
    simp only [w', w, dif_pos (by omega : i < L), dif_pos hi]
    exact List.isChain_iff_getElem.mp hWchain i hi
  have hw_wrap : w' (L - 1) = w 0 := by
    simp only [w', w, dif_pos (by omega : L - 1 < L), dif_pos (by omega : 0 < L)]
    have h1 := hWwrap hWne
    rwa [List.getLast_eq_getElem hWne, List.head_eq_getElem hWne] at h1
  obtain ⟨z, hz_Res, hz_inj, hz_next, hz_prev, hz_wrap⟩ :=
    ConnectedMatchingEmbeddingProof.embed_tour_vertices G hη parts R hparts_pos hR Res Cap Body
      hRes_sub hCap_sub hBody_sub hRes_sz hCap_sz hBody_sz
      L w w' hw_adj hw'_eq hw_wrap len hlen_L hW2 hL2_len0 hPool_Res hPool_Send hPool_Send2
  have hℓ_bound : ∀ i (hi : i < L), len i ≤ min ((Body (w' i)).card - c) (Body (w i)).card - 2 * c := by
    intro i hi
    have hleB : len i ≤ B := by
      simp only [len, dif_pos hi]
      exact hlens_leB i hi
    have hB_real : (B : ℝ) ≤ (1 - δ) * (m : ℝ) := Nat.floor_le (by positivity)
    have hc_ub : (c : ℝ) < 2 * (m : ℝ) * (δ / 16) + 1 := by
      have : (m + 1 : ℝ) * η ≤ 2 * (m : ℝ) * (δ / 16) := mul_le_mul hm1_2m hη_δ hη.le (by positivity)
      linarith only [this, hc_lt]
    have hq_ub : (q : ℝ) < δ / 8 * (m : ℝ) + 1 := hq_lt
    have hBU : (m : ℝ) - 2 * (q : ℝ) ≤ ((Body (w i)).card : ℝ) := by
      have hb1 : m - 2 * q ≤ (Body (w i)).card := by
        rw [hBody_card (w i)]; exact Nat.sub_le_sub_right (hparts (w i)).1 _
      have hb2 : ((m - 2 * q : ℕ) : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
        rw [Nat.cast_sub h2q_le]; push_cast; rfl
      rw [← hb2]; exact_mod_cast hb1
    have hBV : (m : ℝ) - 2 * (q : ℝ) ≤ ((Body (w' i)).card : ℝ) := by
      have hb1 : m - 2 * q ≤ (Body (w' i)).card := by
        rw [hBody_card (w' i)]; exact Nat.sub_le_sub_right (hparts (w' i)).1 _
      have hb2 : ((m - 2 * q : ℕ) : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
        rw [Nat.cast_sub h2q_le]; push_cast; rfl
      rw [← hb2]; exact_mod_cast hb1
    have h32 : (32 : ℝ) ≤ δ * (m : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hm_δ
      linarith only [this]
    have h1 : (len i : ℝ) ≤ (1 - δ) * (m : ℝ) := (Nat.cast_le.mpr hleB).trans hB_real
    have h2 : (1 - δ) * (m : ℝ) ≤ ((Body (w' i)).card : ℝ) - 3 * (c : ℝ) := by
      nlinarith only [hBV, hc_ub, hq_ub, h32, hδ0, hδ1, hm_real_pos]
    have h3 : (1 - δ) * (m : ℝ) ≤ ((Body (w i)).card : ℝ) - 3 * (c : ℝ) := by
      nlinarith only [hBU, hc_ub, hq_ub, h32, hδ0, hδ1, hm_real_pos]
    have hn1 : len i ≤ (Body (w' i)).card - 3 * c := by
      have : (len i : ℝ) + 3 * (c : ℝ) ≤ ((Body (w' i)).card : ℝ) := by linarith only [h1, h2]
      have : len i + 3 * c ≤ (Body (w' i)).card := by exact_mod_cast this
      omega
    have hn2 : len i ≤ (Body (w i)).card - 3 * c := by
      have : (len i : ℝ) + 3 * (c : ℝ) ≤ ((Body (w i)).card : ℝ) := by linarith only [h1, h3]
      have : len i + 3 * c ≤ (Body (w i)).card := by exact_mod_cast this
      omega
    omega
  have hseg_exists : ∀ i : ℕ, i < L →
      ∃ seg : List (Fin N),
        seg ≠ [] ∧
        seg.length = 2 * len i + 1 ∧
        (∀ h : seg ≠ [], seg.head h = z i) ∧
        (∀ h : seg ≠ [], G.Adj (seg.getLast h) (z ((i + 1) % L))) ∧
        seg.Nodup ∧
        seg.IsChain G.Adj ∧
        (0 < len i → seg.toFinset ⊆ insert (z i) (Body (w i) ∪ Body (w' i) ∪ Cap (w i))) ∧
        (len i = 0 → seg = [z i]) := by
    intro i hi
    by_cases hli : 0 < len i
    · have hi1 : i + 1 < L := by
        by_contra! hge
        have : i = L - 1 := by omega
        subst this
        omega
      have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hi1
      have hzu_deg := hz_next i hi1
      simp only [hli, ↓reduceIte] at hzu_deg
      have hzv_deg := hz_prev (i + 1) (by omega) hi1
      simp only [show i + 1 - 1 = i by omega, hli, ↓reduceIte] at hzv_deg
      have hR_uv := hR (w i) (w' i) (hw_adj i hi)
      obtain ⟨seg, hne, hlen_s, hhead_s, hlast_s, hnodup_s, hchain_s, hsub_s⟩ :=
        ConnectedMatchingEmbeddingProof.bridge_segment G hη hd_gt (hRes_sub (w i)) (hCap_sub (w i)) (hBody_sub (w i)) (hBody_sub (w' i))
          (hdisj (R.ne_of_adj (hw_adj i hi))) (hRC (w i)) (hRB (w i)) (hCB (w i))
          hR_uv.1 hR_uv.2 (hparts_pos (w i)) (hparts_pos (w' i)) c
          (hc_parts (w i)) (hc_parts (w' i))
          (hc_Body (w i)) (hCap_sz (w i) (w i)) (hBody_sz (w i) (w i)) (hBody_sz (w' i) (w' i))
          (hz_Res i hi) hzu_deg hzv_deg (hSend_big (w i) (w i)) (hBody_pool (w' i) (w i) (w' i))
          (len i) hli (hℓ_bound i hi)
      refine ⟨seg, hne, hlen_s, hhead_s, ?_, hnodup_s, hchain_s, fun _ => hsub_s, fun h => by omega⟩
      rw [hmod]
      exact hlast_s
    · have hli0 : len i = 0 := by omega
      refine ⟨[z i], by simp, by simp [hli0], fun _ => rfl, ?_, List.nodup_singleton _, List.isChain_singleton _, fun h => by omega, fun _ => rfl⟩
      intro _
      simp only [List.getLast_singleton]
      by_cases hi1 : i + 1 < L
      · have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hi1
        rw [hmod]
        have hp := hz_prev (i + 1) (by omega) hi1
        simpa [show i + 1 - 1 = i by omega, hli0] using hp
      · have hieq : i = L - 1 := by omega
        subst hieq
        have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
        rw [hmod]
        exact hz_wrap
  let segs : ℕ → List (Fin N) := fun i =>
    if h : i < L then (hseg_exists i h).choose else []
  have hsegs_spec : ∀ i (hi : i < L),
      segs i ≠ [] ∧
      (segs i).length = 2 * len i + 1 ∧
      (∀ h : segs i ≠ [], (segs i).head h = z i) ∧
      (∀ h : segs i ≠ [], G.Adj ((segs i).getLast h) (z ((i + 1) % L))) ∧
      (segs i).Nodup ∧
      (segs i).IsChain G.Adj ∧
      (0 < len i → (segs i).toFinset ⊆ insert (z i) (Body (w i) ∪ Body (w' i) ∪ Cap (w i))) ∧
      (len i = 0 → segs i = [z i]) := by
    intro i hi
    simp only [segs, dif_pos hi]
    exact (hseg_exists i hi).choose_spec
  have hlen_true : ∀ i (hi : i < L), 0 < len i → W[i].2.2 = true := by
    intro i hi hpos
    by_contra hfalse
    have hf : W[i].2.2 = false := Bool.eq_false_iff.mpr hfalse
    have hz := hlens_zero i hi hf
    simp only [len, dif_pos hi] at hpos
    rw [hz] at hpos
    omega
  have hW_disj_true : ∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ → 0 < len i₁ → 0 < len i₂ →
      Disjoint ({w i₁, w' i₁} : Finset (Fin t)) ({w i₂, w' i₂} : Finset (Fin t)) := by
    intro i₁ hi₁ i₂ hi₂ hne hpos₁ hpos₂
    have ht1 := hlen_true i₁ hi₁ hpos₁
    have ht2 := hlen_true i₂ hi₂ hpos₂
    simp only [w, w', dif_pos hi₁, dif_pos hi₂]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ConnectedMatchingEmbeddingProof.true_indices_disjoint W hWnodup i₁ i₂ hi₁ hi₂ hlt ht1 ht2
    · exact (ConnectedMatchingEmbeddingProof.true_indices_disjoint W hWnodup i₂ i₁ hi₂ hi₁ hlt ht2 ht1).symm
  have hz_not_BBC : ∀ i₁ < L, ∀ i₂ < L,
      z i₁ ∉ Body (w i₂) ∪ Body (w' i₂) ∪ Cap (w i₂) := by
    intro i₁ hi₁ i₂ hi₂ hmem
    have hz1 : z i₁ ∈ Res (w i₁) := hz_Res i₁ hi₁
    have hzR := hRes_sub (w i₁) hz1
    simp only [Finset.mem_union] at hmem
    rcases hmem with (hB1 | hB2) | hC
    · by_cases heq : w i₁ = w i₂
      · rw [heq] at hz1
        exact Finset.disjoint_left.mp (hRB (w i₂)) hz1 hB1
      · exact Finset.disjoint_left.mp (hdisj heq) hzR (hBody_sub _ hB1)
    · by_cases heq : w i₁ = w' i₂
      · rw [heq] at hz1
        exact Finset.disjoint_left.mp (hRB (w' i₂)) hz1 hB2
      · exact Finset.disjoint_left.mp (hdisj heq) hzR (hBody_sub _ hB2)
    · by_cases heq : w i₁ = w i₂
      · rw [heq] at hz1
        exact Finset.disjoint_left.mp (hRC (w i₂)) hz1 hC
      · exact Finset.disjoint_left.mp (hdisj heq) hzR (hCap_sub _ hC)
  have hdisj_segs : ∀ i₁ < L, ∀ i₂ < L, i₁ ≠ i₂ →
      Disjoint (segs i₁).toFinset (segs i₂).toFinset := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    by_cases h1 : 0 < len i₁ <;> by_cases h2 : 0 < len i₂
    · have hs1 := (hsegs_spec i₁ hi₁).2.2.2.2.2.2.1 h1 hx₁
      have hs2 := (hsegs_spec i₂ hi₂).2.2.2.2.2.2.1 h2 hx₂
      rcases Finset.mem_insert.mp hs1 with rfl | hx1' <;>
        rcases Finset.mem_insert.mp hs2 with hzx | hx2'
      · exact hz_inj i₁ hi₁ i₂ hi₂ hne hzx
      · exact hz_not_BBC i₁ hi₁ i₂ hi₂ hx2'
      · exact hz_not_BBC i₂ hi₂ i₁ hi₁ (hzx ▸ hx1')
      · have hd := hW_disj_true i₁ hi₁ i₂ hi₂ hne h1 h2
        have hx_in₁ : ∃ u ∈ ({w i₁, w' i₁} : Finset (Fin t)), x ∈ parts u := by
          simp only [Finset.mem_union] at hx1'
          rcases hx1' with (h | h) | h
          · exact ⟨w i₁, by simp, hBody_sub _ h⟩
          · exact ⟨w' i₁, by simp, hBody_sub _ h⟩
          · exact ⟨w i₁, by simp, hCap_sub _ h⟩
        have hx_in₂ : ∃ v ∈ ({w i₂, w' i₂} : Finset (Fin t)), x ∈ parts v := by
          simp only [Finset.mem_union] at hx2'
          rcases hx2' with (h | h) | h
          · exact ⟨w i₂, by simp, hBody_sub _ h⟩
          · exact ⟨w' i₂, by simp, hBody_sub _ h⟩
          · exact ⟨w i₂, by simp, hCap_sub _ h⟩
        obtain ⟨u, hu, hxu⟩ := hx_in₁
        obtain ⟨v, hv, hxv⟩ := hx_in₂
        have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd hu (h ▸ hv)
        exact Finset.disjoint_left.mp (hdisj huv) hxu hxv
    · have hl2 : len i₂ = 0 := by omega
      have hs1 := (hsegs_spec i₁ hi₁).2.2.2.2.2.2.1 h1 hx₁
      have hs2 := (hsegs_spec i₂ hi₂).2.2.2.2.2.2.2 hl2
      rw [hs2] at hx₂
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hx₂
      subst hx₂
      rcases Finset.mem_insert.mp hs1 with hzx | hx1'
      · exact hz_inj i₂ hi₂ i₁ hi₁ hne.symm hzx
      · exact hz_not_BBC i₂ hi₂ i₁ hi₁ hx1'
    · have hl1 : len i₁ = 0 := by omega
      have hs1 := (hsegs_spec i₁ hi₁).2.2.2.2.2.2.2 hl1
      have hs2 := (hsegs_spec i₂ hi₂).2.2.2.2.2.2.1 h2 hx₂
      rw [hs1] at hx₁
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hx₁
      subst hx₁
      rcases Finset.mem_insert.mp hs2 with hzx | hx2'
      · exact hz_inj i₁ hi₁ i₂ hi₂ hne hzx
      · exact hz_not_BBC i₁ hi₁ i₂ hi₂ hx2'
    · have hl1 : len i₁ = 0 := by omega
      have hl2 : len i₂ = 0 := by omega
      rw [List.mem_toFinset, (hsegs_spec i₁ hi₁).2.2.2.2.2.2.2 hl1, List.mem_singleton] at hx₁
      rw [List.mem_toFinset, (hsegs_spec i₂ hi₂).2.2.2.2.2.2.2 hl2, List.mem_singleton] at hx₂
      exact hz_inj i₁ hi₁ i₂ hi₂ hne (hx₁.symm.trans hx₂)
  have hsum_segs : ∑ i ∈ Finset.range L, (segs i).length = n := by
    have h1 : ∑ i ∈ Finset.range L, (segs i).length = ∑ i ∈ Finset.range L, (2 * len i + 1) :=
      Finset.sum_congr rfl fun i hi => (hsegs_spec i (Finset.mem_range.mp hi)).2.1
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.mul_sum]
    have h2 : ∑ i ∈ Finset.range L, len i = D := by
      have h3 : ∑ i ∈ Finset.range L, len i = lens.sum := by
        rw [← hlens_L]
        exact ConnectedMatchingEmbeddingProof.sum_range_eq_list_sum lens len (fun i hi => by
          have hiL : i < L := hlens_L ▸ hi
          simp [len, hiL])
      exact h3.trans hlens_sum
    omega
  exact ConnectedMatchingEmbeddingProof.assemble_cycle G hn4 (by omega) z segs
    (fun i hi => (hsegs_spec i hi).1)
    (fun i hi => (hsegs_spec i hi).2.2.1)
    (fun i hi => (hsegs_spec i hi).2.2.2.2.1)
    (fun i hi => (hsegs_spec i hi).2.2.2.2.2.1)
    (fun i hi => (hsegs_spec i hi).2.2.2.1)
    hdisj_segs
    hsum_segs

end WholeModule59


/- Source module: ReducedHostExistence.lean -/
section WholeModule60
/-!
Regularity, cycle embedding, and quantitative completion produce the exact
finite data needed by the host extremal transfer. Credit: @fqlx.
The common regularity and embedding source attributions are retained in the
imported modules and in the final flattened submission.
-/

open Finset SimpleGraph

namespace MatchingStability

theorem eventual_reduced_host_dichotomy
    (α μ δ θ d : ℝ) (p : TransferParameters α μ δ θ d) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * M)),
      ∀ [∀ k, DecidableRel (c k).Adj],
      (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c →
      (∃ k, cycleGraph (2 * M) ⊑ c k) ∨
        Nonempty (HostReducedData M c α μ δ θ d) := by
  classical
  have hθ := p.theta_pos
  have hθsmall := p.theta_small
  obtain ⟨η,hη,hembed⟩ := connected_matching_cycle_embedding d (θ / 4) p.d_pos
    (by positivity) (by linarith)
  choose m₀ hm₀ using hembed
  let ε : ℝ := min (η / 2)
    (min ((θ / (8 * 2000001)) ^ 2 / 2) (min (θ / 2) 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : 2 * ε ≤ η := by
    have hh : ε ≤ η / 2 := min_le_left _ _
    linarith
  have hεsquare : 2 * ε ≤ (θ / (8 * 2000001)) ^ 2 := by
    have hh : ε ≤ (θ / (8 * 2000001)) ^ 2 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεθ : 2 * ε ≤ θ := by
    have hh : ε ≤ θ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hεone : ε ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let l := Nat.ceil (8 * (2000001 + 3 : ℝ) / θ)
  obtain ⟨B,hB⟩ := CommonRegularity.indexed_simultaneous_equipartition ε hε hεone l
  let w₀ := max 1 ((range (B + 1)).sup m₀)
  let M₀ := max 2 (max B (max (B * w₀) (Nat.ceil ((B : ℝ) / θ))))
  refine ⟨M₀,?_⟩
  intro M hM c _ hc
  have hMtwo : 2 ≤ M := (le_max_left _ _).trans hM
  have hMB : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMprod : B * w₀ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMceil : Nat.ceil ((B : ℝ) / θ) ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨t,htpos,hlt,htB,parts,hdis,hcover,hparts,hpartsne,bad,_,hbad,hgood⟩ :=
    hB (4 * M) (by omega) c hc
  let w := 4 * M / t
  have htpositive : 0 < t := by omega
  have hlarge : 8 * (2000001 + 3 : ℝ) ≤ θ * t := by
    have hl : 8 * (2000001 + 3 : ℝ) / θ ≤ (l : ℝ) := Nat.le_ceil _
    have hlt' : (l : ℝ) ≤ t := by exact_mod_cast hlt
    have hh := (div_le_iff₀ hθ).mp (hl.trans hlt')
    nlinarith
  have htmargin : 16 ≤ θ * t := by linarith
  have hround : 4 * (t : ℝ) ≤ θ * (4 * M) := by
    have hmc : (B : ℝ) / θ ≤ M :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hMceil)
    have hh := (div_le_iff₀ hθ).mp hmc
    have htB' : (t : ℝ) ≤ B := by exact_mod_cast htB
    nlinarith
  have hw₀ : 1 ≤ w₀ := le_max_left _ _
  have hm₀t : m₀ t ≤ w₀ :=
    (le_sup (f := m₀) (mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hwlarge : w₀ ≤ w := by
    apply (Nat.le_div_iff_mul_le htpositive).mpr
    have hprod : w₀ * t ≤ B * w₀ := by nlinarith
    exact hprod.trans (by omega)
  have hwpos : 1 ≤ w := hw₀.trans hwlarge
  have hwt : w * t ≤ 4 * M := Nat.div_mul_le_self _ _
  let R := ReducedMulticoloring.graph c parts (2 * ε) d
  have hmissing : ∑ u : Fin t,
      (univ.filter (fun v => u ≠ v ∧ ∀ k, ¬ (R k).Adj u v)).card ≤ bad.card :=
    ReducedMulticoloring.missing_sum_le_bad c parts (2 * ε) d p.d_le_third bad hgood
  let D := Nat.ceil (θ * t / (8 * 2000001))
  obtain ⟨hloss,_,hsquare⟩ := reduced_degree_rounding θ ε t bad.card hθ hlarge hεsquare hbad
  change (2000001 * D + 3 : ℝ) ≤ θ * t at hloss
  change bad.card ≤ D * D at hsquare
  let s := t / 4 + Nat.ceil (θ * t)
  have hnum := StabilityNumerics.matching_threshold_embeds (4 * M) t θ hθ
    (by linarith) htmargin (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hround)
  have hs : 1 ≤ s := hnum.1
  have hlength : ((2 * M : ℕ) : ℝ) ≤ (1 - θ / 4) * (2 * (s : ℝ) * (w : ℝ)) := by
    have hh := hnum.2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
    convert hh using 1 <;> ring
  by_cases hcycle : ∃ k, cycleGraph (2 * M) ⊑ c k
  · exact Or.inl hcycle
  have hno (k : Fin 3) : ¬ HasCM (R k) s := by
    rintro ⟨F,hF,hFcard,hFreach⟩
    apply hcycle
    refine ⟨k,hm₀ t (4 * M) (2 * M) w s (c k) parts (R k) F
      ⟨M,by omega⟩ (by omega) hs (hm₀t.trans hwlarge) hlength hdis hparts ?_ hF hFcard hFreach⟩
    intro u v huv
    exact ⟨(huv.2.1 k).mono hεη,huv.2.2⟩
  obtain ⟨m,h,f,C,hh,hm,hmlower,htloss,hhupper,hpres,hCno,hCcover,_⟩ :=
    nearly_complete_core_classification t D θ hθ hθsmall htmargin hloss R hno
      (hmissing.trans hsquare)
  have hmt : 4 * m ≤ t := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hcoreloss : ((t - 4 * m : ℕ) : ℝ) ≤ θ * t := by
    rw [Nat.cast_sub hmt]
    push_cast
    linarith
  have hirreg : (bad.card : ℝ) ≤ θ * (t : ℝ) ^ 2 :=
    hbad.trans (mul_le_mul_of_nonneg_right hεθ (sq_nonneg _))
  have halt := quantitative_finite_stability_of_noCM C (p.regime hh hm hhupper)
    (Fintype.card_fin _) hCcover hCno
  exact Or.inr ⟨{
    t := t
    t_pos := htpos
    w := w
    w_pos := hwpos
    epsilon := ε
    parts := parts
    parts_disjoint := hdis
    parts_cover := hcover
    parts_size := hparts
    parts_nonempty := hpartsne
    weight_bound := hwt
    host_rounding := hround
    irregular := bad
    irregular_card := hirreg
    regular := fun u v huv hbad => (hgood u v huv hbad).1
    m := m
    m_lower := hmlower
    core_embedding := f
    core_colors := C
    core_loss := hcoreloss
    preserves := hpres
    alternatives := halt }⟩

end MatchingStability

end WholeModule60


/- Source module: RegularityDensityTransfer.lean -/
section WholeModule61
/-!
Unweighted density-deficit accounting and its host-graph consequence.
The final lift uses @bmander's `lift_density` from PR #13771, audited in
CommonRegularity.lean with the original Mathlib author notices.
The exceptional-pair accounting is new: @fqlx.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace CommonRegularity

theorem sum_deficit_of_exceptional_set
    {I : Type*} [DecidableEq I] (S bad : Finset I) (f : I → ℝ) (d : ℝ)
    (hbad : bad ⊆ S) (hd : 0 ≤ d)
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (hgood : ∀ i ∈ S, i ∉ bad → 1-2*d ≤ f i) :
    ∑ i ∈ S, (1-f i) ≤ 2*d*S.card+bad.card := by
  have hgoodSum : ∑ i ∈ S\bad, (1-f i) ≤ 2*d*((S\bad).card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ S\bad, (2*d) := sum_le_sum (by
        intro i hi
        have h := hgood i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
        linarith)
      _ = _ := by simp [mul_comm]
  have hbadSum : ∑ i ∈ bad, (1-f i) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ bad, (1 : ℝ) := sum_le_sum (by
        intro i hi
        have h := hf i (hbad hi)
        linarith)
      _ = _ := by simp
  rw [← sum_sdiff hbad]
  calc
    _ ≤ 2*d*((S\bad).card : ℝ)+bad.card := add_le_add hgoodSum hbadSum
    _ ≤ 2*d*S.card+bad.card := by
      gcongr
      exact sdiff_subset

/-- The error is at most `2d` on every good pair and at most one on every
exceptional pair. Both pairs and errors are counted with their orientation. -/
theorem sum_deficit_of_bad_pairs
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (A : Finset I) (B : Finset J) (bad : Finset (I×J))
    (f : I → J → ℝ) (d : ℝ) (hbad : bad ⊆ A×ˢB) (hd : 0 ≤ d)
    (hf : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ f i j)
    (hgood : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ bad → 1-2*d ≤ f i j) :
    ∑ ij ∈ A×ˢB, (1-f ij.1 ij.2) ≤ 2*d*A.card*B.card+bad.card := by
  have h := sum_deficit_of_exceptional_set (A×ˢB) bad (fun ij => f ij.1 ij.2) d
    hbad hd
    (fun ij hij => hf ij.1 (mem_product.mp hij).1 ij.2 (mem_product.mp hij).2)
    (fun ij hij => hgood ij.1 (mem_product.mp hij).1 ij.2 (mem_product.mp hij).2)
  simpa only [card_product,Nat.cast_mul,mul_assoc] using h

theorem lift_density_of_bad_pairs
    {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Finset V)) (bad : Finset (Finset V×Finset V))
    (hA : A ⊆ P.parts) (hB : B ⊆ P.parts)
    (w : ℕ) (hw : ∀ X ∈ P.parts, w ≤ X.card ∧ X.card ≤ 2*w)
    (d α : ℝ) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hbad : bad ⊆ A×ˢB)
    (hgood : ∀ X ∈ A, ∀ Y ∈ B, (X,Y) ∉ bad →
      1-2*d ≤ (G.edgeDensity X Y : ℝ))
    (hbudget : 2*d*A.card*B.card+bad.card ≤ α/4*A.card*B.card) :
    (1-α)*((A.sup id).card : ℝ)*(B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  apply lift_density P G hA hB hw hα
  apply le_trans (sum_deficit_of_bad_pairs A B bad
    (fun X Y => (G.edgeDensity X Y : ℝ)) d hbad hd ?_ hgood) hbudget
  intro X _ Y _
  exact_mod_cast G.edgeDensity_nonneg X Y

/-- A bad-pair proportion `β` and a good-pair density loss `2d` give host
density loss at most `8d+4β`, accounting for unequal cluster sizes. -/
theorem lift_density_of_bad_pair_fraction
    {V : Type*} [DecidableEq V] {T : Finset V} (P : Finpartition T)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Finset V)) (bad : Finset (Finset V×Finset V))
    (hA : A ⊆ P.parts) (hB : B ⊆ P.parts)
    (w : ℕ) (hw : ∀ X ∈ P.parts, w ≤ X.card ∧ X.card ≤ 2*w)
    (d β : ℝ) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hbad : bad ⊆ A×ˢB)
    (hbadSize : (bad.card : ℝ) ≤ β*A.card*B.card)
    (hgood : ∀ X ∈ A, ∀ Y ∈ B, (X,Y) ∉ bad →
      1-2*d ≤ (G.edgeDensity X Y : ℝ)) :
    (1-(8*d+4*β))*((A.sup id).card : ℝ)*(B.sup id).card ≤
      ∑ x ∈ A.sup id, (((B.sup id).filter (G.Adj x)).card : ℝ) := by
  apply lift_density_of_bad_pairs P G A B bad hA hB w hw d (8*d+4*β) hd
    (by positivity) hbad hgood
  calc
    _ ≤ 2*d*A.card*B.card+β*A.card*B.card := add_le_add le_rfl hbadSize
    _ = (8*d+4*β)/4*A.card*B.card := by ring

end CommonRegularity

end WholeModule61


/- Source module: IndexedDensityTransfer.lean -/
section WholeModule62
/-!
Indexed host-density transfer, compatible with IndexedCommonRegularity and
the reduced multicolouring. This transports the checked unweighted deficit
bound to unions of arbitrary indexed cluster classes. New proof: @fqlx.
The underlying factor-four lift is credited in RegularityDensityTransfer.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace CommonRegularity

theorem lift_density_indexed_of_bad_pairs
    {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (parts : I → Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2*w)
    (A B : Finset I) (bad : Finset (I×I))
    (d α : ℝ) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hbad : bad ⊆ A×ˢB)
    (hgood : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ bad →
      1-2*d ≤ (G.edgeDensity (parts i) (parts j) : ℝ))
    (hbudget : 2*d*A.card*B.card+bad.card ≤ α/4*A.card*B.card) :
    (1-α)*((A.biUnion parts).card : ℝ)*(B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter (G.Adj x)).card : ℝ) := by
  classical
  have hinj : Function.Injective parts := by
    intro i j he
    by_contra hij
    obtain ⟨v,hv⟩ := hne i
    apply Finset.disjoint_left.mp (hdisj hij) hv
    rw [←he]
    exact hv
  let P : Finpartition (univ.biUnion parts) := {
    parts := univ.image parts
    supIndep := by
      apply Finset.supIndep_iff_pairwiseDisjoint.mpr
      intro X hX Y hY hXY
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      obtain ⟨j,_,rfl⟩ := mem_image.mp hY
      exact hdisj (fun h => hXY (congrArg parts h))
    sup_parts := by simp only [sup_image,Function.id_comp,sup_eq_biUnion]
    bot_notMem := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact (hne i).ne_empty hi }
  have hA : A.image parts ⊆ P.parts :=
    image_subset_image (subset_univ A)
  have hB : B.image parts ⊆ P.parts :=
    image_subset_image (subset_univ B)
  have hcardA : (A.image parts).card=A.card := card_image_of_injective A hinj
  have hcardB : (B.image parts).card=B.card := card_image_of_injective B hinj
  let badParts := bad.image (fun ij => (parts ij.1,parts ij.2))
  have hbadParts : badParts ⊆ (A.image parts)×ˢ(B.image parts) := by
    intro XY hXY
    obtain ⟨ij,hij,rfl⟩ := mem_image.mp hXY
    have hh := mem_product.mp (hbad hij)
    exact mem_product.mpr ⟨mem_image.mpr ⟨ij.1,hh.1,rfl⟩,
      mem_image.mpr ⟨ij.2,hh.2,rfl⟩⟩
  have hbadCard : badParts.card ≤ bad.card := card_image_le
  have hresult := lift_density_of_bad_pairs P G (A.image parts) (B.image parts) badParts
    hA hB w (by
      intro X hX
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      exact hw i) d α hd hα hbadParts (by
      intro X hX Y hY hnot
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hY
      apply hgood i hi j hj
      exact fun hij => hnot (mem_image.mpr ⟨(i,j),hij,rfl⟩)) (by
      rw [hcardA,hcardB]
      exact (add_le_add le_rfl (Nat.cast_le.mpr hbadCard)).trans hbudget)
  simpa only [sup_image,Function.id_comp,sup_eq_biUnion] using hresult

theorem lift_density_indexed_of_bad_pair_fraction
    {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (parts : I → Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2*w)
    (A B : Finset I) (bad : Finset (I×I))
    (d β : ℝ) (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hbad : bad ⊆ A×ˢB)
    (hbadSize : (bad.card : ℝ) ≤ β*A.card*B.card)
    (hgood : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ bad →
      1-2*d ≤ (G.edgeDensity (parts i) (parts j) : ℝ)) :
    (1-(8*d+4*β))*((A.biUnion parts).card : ℝ)*(B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter (G.Adj x)).card : ℝ) := by
  apply lift_density_indexed_of_bad_pairs G parts hdisj hne w hw A B bad d (8*d+4*β)
    hd (by positivity) hbad hgood
  calc
    _ ≤ 2*d*A.card*B.card+β*A.card*B.card := add_le_add le_rfl hbadSize
    _ = (8*d+4*β)/4*A.card*B.card := by ring

end CommonRegularity

end WholeModule62


/- Source module: ExclusiveDensityTransfer.lean -/
section WholeModule63
/-!
Transport exclusive reduced colors through a vertex embedding and account
for discarded clusters and irregular pairs before lifting to host density.
Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

def TransportedExclusive {J I : Type*} (f : J ↪ I)
    (C : Fin 3 → SimpleGraph J) (k : Fin 3) (u v : I) : Prop :=
  ∃ a b, f a = u ∧ f b = v ∧ Exclusive C k a b

noncomputable instance transportedExclusiveDecidable {J I : Type*} (f : J ↪ I)
    (C : Fin 3 → SimpleGraph J) (k : Fin 3) :
    DecidableRel (TransportedExclusive f C k) := Classical.decRel _

theorem transported_failures_card
    {J I : Type*} [DecidableEq J] [DecidableEq I]
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J) (k : Fin 3) (A B : Finset J) :
    (((A.image f).product (B.image f)).filter
      (fun p => ¬ TransportedExclusive f C k p.1 p.2)).card =
      badExclusiveCount C k A B := by
  classical
  let F : J × J → I × I := fun p => (f p.1,f p.2)
  have hF : Function.Injective F := by
    intro a b hab
    exact Prod.ext (f.injective (congrArg Prod.fst hab))
      (f.injective (congrArg Prod.snd hab))
  have he : ((A.image f).product (B.image f)).filter
      (fun p => ¬ TransportedExclusive f C k p.1 p.2) =
      ((A.product B).filter (fun p => ¬ Exclusive C k p.1 p.2)).image F := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpAB,hpno⟩ := mem_filter.mp hp
      obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
      obtain ⟨a,ha,hfa⟩ := mem_image.mp hpA
      obtain ⟨b,hb,hfb⟩ := mem_image.mp hpB
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩,?_⟩
      · exact fun h => hpno ⟨a,b,hfa,hfb,h⟩
      · exact Prod.ext hfa hfb
    · intro himage
      obtain ⟨q,hq,rfl⟩ := mem_image.mp himage
      obtain ⟨hpAB,hpno⟩ := mem_filter.mp hq
      obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem f hpA,mem_image_of_mem f hpB⟩,?_⟩
      rintro ⟨a,b,ha,hb,hab⟩
      have ha' : a = q.1 := f.injective ha
      have hb' : b = q.2 := f.injective hb
      exact hpno (ha' ▸ hb' ▸ hab)
  rw [he,card_image_of_injective _ hF]
  rfl

theorem failures_extension_card_le
    {I : Type*} [DecidableEq I]
    (R : I → I → Prop) [DecidableRel R]
    (A B U W : Finset I) (e n : ℕ)
    (hA : (A \ U).card ≤ e) (hB : (B \ W).card ≤ e)
    (hAN : A.card ≤ n) (hBN : B.card ≤ n) :
    ((A.product B).filter (fun p => ¬ R p.1 p.2)).card ≤
      ((U.product W).filter (fun p => ¬ R p.1 p.2)).card + 2 * e * n := by
  have hsub : (A.product B).filter (fun p => ¬ R p.1 p.2) ⊆
      ((U.product W).filter (fun p => ¬ R p.1 p.2)) ∪
      ((A \ U).product B ∪ A.product (B \ W)) := by
    intro p hp
    obtain ⟨hpAB,hpR⟩ := mem_filter.mp hp
    obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
    by_cases hpU : p.1 ∈ U
    · by_cases hpW : p.2 ∈ W
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hpU,hpW⟩,hpR⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_product.mpr ⟨hpA,mem_sdiff.mpr ⟨hpB,hpW⟩⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_sdiff.mpr ⟨hpA,hpU⟩,hpB⟩))
  have hnew : ((A \ U).product B ∪ A.product (B \ W)).card ≤ 2 * e * n := by
    calc
      _ ≤ ((A \ U).product B).card + (A.product (B \ W)).card := card_union_le _ _
      _ = (A \ U).card * B.card + A.card * (B \ W).card := by simp
      _ ≤ e * n + n * e := Nat.add_le_add (Nat.mul_le_mul hA hBN) (Nat.mul_le_mul hAN hB)
      _ = 2 * e * n := by ring
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hnew _))

theorem transported_exclusive_host_density
    {V J I : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J)
    (hpres : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (k : Fin 3) {u v : I}
    (hex : TransportedExclusive f C k u v)
    (hreg : ∀ j, (c j).IsUniform η (parts u) (parts v)) :
    1 - 2 * d ≤ ((c k).edgeDensity (parts u) (parts v) : ℝ) := by
  obtain ⟨a,b,rfl,rfl,hex⟩ := hex
  have hab : a ≠ b := (C k).ne_of_adj hex.1
  have hfab : f a ≠ f b := fun h => hab (f.injective h)
  apply ReducedMulticoloring.exclusive_density c hc parts η d k hfab (hne _) (hne _)
    (hdis hfab) hreg
  intro j hj hjadj
  exact hex.2 j hj (hpres j a b hjadj)

theorem extended_host_density
    {V J I : Type*} [DecidableEq V] [DecidableEq J] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (hd : 0 ≤ d)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2 * w)
    (irregular : Finset (I × I))
    (hreg : ∀ u v, u ≠ v → (u,v) ∉ irregular →
      ∀ j, (c j).IsUniform η (parts u) (parts v))
    (f : J ↪ I) (C : Fin 3 → SimpleGraph J)
    (hpres : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (k : Fin 3) (A₀ B₀ : Finset J) (A B : Finset I) (e : ℕ)
    (hA : (A \ A₀.image f).card ≤ e) (hB : (B \ B₀.image f).card ≤ e)
    (α : ℝ) (hα : 0 ≤ α)
    (hbudget : 2 * d * A.card * B.card +
      (badExclusiveCount C k A₀ B₀ : ℝ) + 2 * e * Fintype.card I + irregular.card ≤
        α / 4 * A.card * B.card) :
    (1 - α) * ((A.biUnion parts).card : ℝ) * (B.biUnion parts).card ≤
      ∑ x ∈ A.biUnion parts, (((B.biUnion parts).filter ((c k).Adj x)).card : ℝ) := by
  classical
  let fail := (A.product B).filter (fun p => ¬ TransportedExclusive f C k p.1 p.2)
  let bad := (A.product B).filter (fun p => p ∈ irregular ∨ p ∈ fail)
  have hbadsub : bad ⊆ A.product B := filter_subset _ _
  have hfail : fail.card ≤ badExclusiveCount C k A₀ B₀ + 2 * e * Fintype.card I := by
    have hh := failures_extension_card_le (TransportedExclusive f C k)
      A B (A₀.image f) (B₀.image f) e (Fintype.card I) hA hB (card_le_univ _) (card_le_univ _)
    simpa only [transported_failures_card] using hh
  have hbad : bad.card ≤ irregular.card + fail.card := by
    apply le_trans ?_ (card_union_le irregular fail)
    apply card_le_card
    intro p hp
    exact mem_union.mpr (mem_filter.mp hp).2
  apply CommonRegularity.lift_density_indexed_of_bad_pairs (c k) parts hdis hne w hw
    A B bad d α hd hα hbadsub
  · intro u hu v hv hnot
    have hab : (u,v) ∈ A.product B := mem_product.mpr ⟨hu,hv⟩
    have hnreg : (u,v) ∉ irregular :=
      fun h => hnot (mem_filter.mpr ⟨hab,Or.inl h⟩)
    have hex : TransportedExclusive f C k u v := by
      by_contra h
      have hf : (u,v) ∈ fail := mem_filter.mpr ⟨hab,h⟩
      exact hnot (mem_filter.mpr ⟨hab,Or.inr hf⟩)
    have hneq : u ≠ v := by
      obtain ⟨a,b,ha,hb,hex⟩ := hex
      intro huv
      have hab' := f.injective (ha.trans (huv.trans hb.symm))
      exact (C k).ne_of_adj hex.1 hab'
    exact transported_exclusive_host_density c hc parts η d hdis hne f C hpres k hex
      (hreg u v hneq hnreg)
  · have hfR : (fail.card : ℝ) ≤ badExclusiveCount C k A₀ B₀ + 2 * e * Fintype.card I := by
      exact_mod_cast hfail
    have hbR : (bad.card : ℝ) ≤ irregular.card + (fail.card : ℝ) := by exact_mod_cast hbad
    linarith

end MatchingStability

end WholeModule63


/- Source module: HostBlockLifting.lean -/
section WholeModule64
/-!
Lifting a four-block reduced partition through an injection into an equitable
host partition. Every discarded cluster is assigned to block 0. The formulas
are shared directly with the density-transfer argument. Credit: @fqlx.
-/

open Finset
open scoped BigOperators

namespace MatchingStability

theorem selected_image_union
    {K I : Type*} [DecidableEq K] [DecidableEq I]
    (T : Fin 4 → Finset K) (f : K → I) (A : Finset (Fin 4)) :
    A.biUnion (fun j => (T j).image f) = (A.biUnion T).image f := by
  exact Finset.biUnion_image.symm

theorem image_blocks_disjoint
    {K I : Type*} [Fintype K] [DecidableEq K] [DecidableEq I]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I) :
    ∀ i j, i ≠ j → Disjoint ((T i).image f) ((T j).image f) := by
  intro i j hij
  exact (Finset.disjoint_image f.injective).mpr (hT.1 i j hij)

theorem outside_image_blocks_card
    {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I) :
    (FinitePartitionExtension.outside (fun j => (T j).image f)).card =
      Fintype.card I - Fintype.card K := by
  rw [FinitePartitionExtension.outside,
    card_sdiff_of_subset (subset_univ _),card_univ,
    selected_image_union,hT.2,card_image_of_injective _ f.injective,card_univ]

theorem lifted_cluster_block_card
    {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I) (j : Fin 4) :
    (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).card =
      (T j).card + if j = 0 then Fintype.card I - Fintype.card K else 0 := by
  rw [FinitePartitionExtension.extend_card,
    card_image_of_injective _ f.injective,outside_image_blocks_card T hT f]

theorem union_parts_card
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j))) (A : Finset I) :
    (A.biUnion parts).card = ∑ i ∈ A, (parts i).card := by
  exact card_biUnion (fun i _ j _ hij => hdis hij)

theorem union_parts_card_bounds
    {I V : Type*} [DecidableEq I] [DecidableEq V]
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (A : Finset I) :
    w * A.card ≤ (A.biUnion parts).card ∧
      (A.biUnion parts).card ≤ (w + 1) * A.card := by
  rw [union_parts_card parts hdis]
  constructor
  · calc
      _ = ∑ i ∈ A, w := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ A, (parts i).card := sum_le_sum (fun i _ => (hsize i).1)
  · calc
      _ ≤ ∑ i ∈ A, (w + 1) := sum_le_sum (fun i _ => (hsize i).2)
      _ = _ := by simp [Nat.mul_comm]

theorem lifted_blocks_partition
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ) :
    BlockPartition (fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) := by
  let S := FinitePartitionExtension.extend (fun i => (T i).image f) 0
  have hS : BlockPartition S := extend_is_partition _ 0 (image_blocks_disjoint T hT f)
  constructor
  · intro j k hjk
    apply Finset.disjoint_left.mpr
    intro v hvj hvk
    obtain ⟨a, haj, hva⟩ := mem_biUnion.mp hvj
    obtain ⟨b, hbk, hvb⟩ := mem_biUnion.mp hvk
    have hab : a ≠ b := fun he =>
      Finset.disjoint_left.mp (hS.1 j k hjk) haj (he.symm ▸ hbk)
    exact Finset.disjoint_left.mp (hdis hab) hva hvb
  · apply eq_univ_of_forall
    intro v
    have hv : v ∈ univ.biUnion parts := hcover.symm ▸ mem_univ v
    obtain ⟨a, _, hva⟩ := mem_biUnion.mp hv
    have ha : a ∈ univ.biUnion S := hS.2.symm ▸ mem_univ a
    obtain ⟨j, _, haj⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨a,haj,hva⟩⟩

theorem lifted_block_card_bounds
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (j : Fin 4) :
    let U := (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    w * (T j).card ≤ U.card ∧ U.card ≤
      (w + 1) * ((T j).card + if j = 0 then Fintype.card I - Fintype.card K else 0) := by
  dsimp only
  obtain ⟨hl,hu⟩ := union_parts_card_bounds parts hdis w hsize
    (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j)
  rw [lifted_cluster_block_card T hT f j] at hl hu
  exact ⟨(Nat.mul_le_mul_left w (Nat.le_add_right _ _)).trans hl,hu⟩

theorem lifted_block_uniform_error
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (j : Fin 4) :
    let U := (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    w * (T j).card ≤ U.card ∧ U.card ≤
      w * (T j).card + (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  dsimp only
  obtain ⟨hl,hu⟩ := lifted_block_card_bounds T hT f parts hdis w hsize j
  have hTK : (T j).card ≤ Fintype.card K := card_le_univ _
  have hKI : Fintype.card K ≤ Fintype.card I := Fintype.card_le_of_injective f f.injective
  have hsum : Fintype.card K + (Fintype.card I - Fintype.card K) = Fintype.card I := by omega
  refine ⟨hl,hu.trans ?_⟩
  split_ifs <;> nlinarith

theorem host_card_error
    {K I V : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (f : K ↪ I) (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1) :
    w * Fintype.card K ≤ Fintype.card V ∧ Fintype.card V ≤
      w * Fintype.card K + (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  obtain ⟨hl,hu⟩ := union_parts_card_bounds parts hdis w hsize univ
  rw [hcover,card_univ,card_univ] at hl hu
  have hKI : Fintype.card K ≤ Fintype.card I := Fintype.card_le_of_injective f f.injective
  have hsum : Fintype.card K + (Fintype.card I - Fintype.card K) = Fintype.card I := by omega
  refine ⟨(Nat.mul_le_mul_left w hKI).trans hl,?_⟩
  nlinarith


end MatchingStability

end WholeModule64


/- Source module: LiftedExclusiveDensity.lean -/
section WholeModule65
/-!
The density budget for lifting an exclusive extremal partition from a
completed reduced multicolouring to the host graph. Discarded clusters are
assigned to block 0, exactly as in HostBlockLifting. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability

/-- A uniform real budget for reduced-pair failures, discarded clusters and
irregular pairs. The constant 1000 leaves a substantial margin. -/
theorem lifted_exclusive_density_budget
    (A B A₀ B₀ t e bad α β d μ θ : ℝ)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hAold : A₀ ≤ A) (hBold : B₀ ≤ B)
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hA : μ * t / 5 ≤ A) (hB : μ * t / 5 ≤ B)
    (he : e ≤ θ * t) (hbad : bad ≤ θ * t ^ 2)
    (hβ : β ≤ α / 100) (hd : d ≤ α / 100)
    (hθ : 1000 * θ ≤ α * μ ^ 2) :
    2 * d * A * B + β * A₀ * B₀ + 2 * e * t + bad ≤ α / 4 * A * B := by
  have hAN : 0 ≤ A := hA₀.trans hAold
  have hBN : 0 ≤ B := hB₀.trans hBold
  have hAB : 0 ≤ A * B := mul_nonneg hAN hBN
  have hAB₀ : 0 ≤ A₀ * B₀ := mul_nonneg hA₀ hB₀
  have hprod : A₀ * B₀ ≤ A * B := mul_le_mul hAold hBold hB₀ hAN
  have hd' := mul_le_mul_of_nonneg_right hd hAB
  have hβ' := mul_le_mul_of_nonneg_right hβ hAB₀
  have hprod' := mul_le_mul_of_nonneg_left hprod (show 0 ≤ α / 100 by positivity)
  have hbase : 0 ≤ μ * t / 5 := by positivity
  have hmin := mul_le_mul hA hB hbase hAN
  have hmin' := mul_le_mul_of_nonneg_left hmin hα
  have hθ' := mul_le_mul_of_nonneg_right hθ (sq_nonneg t)
  have he' := mul_le_mul_of_nonneg_right he ht
  have hnonneg := mul_nonneg hα hAB
  nlinarith

theorem selected_image_subset_extended
    {K I : Type*} [DecidableEq K] [Fintype I] [DecidableEq I]
    (T : Fin 4 → Finset K) (f : K ↪ I) (S : Finset (Fin 4)) :
    (S.biUnion T).image f ⊆
      S.biUnion (FinitePartitionExtension.extend (fun j => (T j).image f) 0) := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨j,hj,
    FinitePartitionExtension.subset_extend _ 0 j (mem_image_of_mem f haj)⟩

/-- All prescribed joins inherit host density `1-α` from a sufficiently
accurate exclusive reduced partition. The result uses exactly the lifted
block sets from the partition and size-transfer theorems. -/
theorem lifted_exclusive_densities
    {V K I : Type*} [DecidableEq V] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ k, DecidableRel (c k).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (parts : I → Finset V) (η d : ℝ) (hd : 0 ≤ d)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hne : ∀ i, (parts i).Nonempty)
    (w : ℕ) (hw : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ 2 * w)
    (irregular : Finset (I × I))
    (hreg : ∀ u v, u ≠ v → (u,v) ∉ irregular →
      ∀ j, (c j).IsUniform η (parts u) (parts v))
    (f : K ↪ I) (C : Fin 3 → SimpleGraph K)
    (hpres : ∀ k a b,
      (ReducedMulticoloring.graph c parts η d k).Adj (f a) (f b) → (C k).Adj a b)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset K) (hT : BlockPartition T)
    (L : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hnonempty : ∀ k S U, (k,S,U) ∈ L → S.Nonempty ∧ U.Nonempty)
    (m : ℕ) (α β μ θ : ℝ) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hsource : ExclusiveDensities C σ T β L)
    (hlower : ∀ j, μ * m ≤ ((T j).card : ℝ))
    (htm : (Fintype.card I : ℝ) / 5 ≤ m)
    (hloss : ((Fintype.card I - Fintype.card K : ℕ) : ℝ) ≤ θ * Fintype.card I)
    (hirregular : (irregular.card : ℝ) ≤ θ * (Fintype.card I : ℝ) ^ 2)
    (hβsmall : β ≤ α / 100) (hdsmall : d ≤ α / 100)
    (hθsmall : 1000 * θ ≤ α * μ ^ 2) :
    let U : Fin 4 → Finset V := fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts
    ∀ k S Q, (k,S,Q) ∈ L →
      (1 - α) * ((S.biUnion U).card : ℝ) * (Q.biUnion U).card ≤
        ∑ x ∈ S.biUnion U, (((Q.biUnion U).filter ((c (σ k)).Adj x)).card : ℝ) := by
  classical
  dsimp only
  intro k S Q hL
  let A₀ := S.biUnion T
  let B₀ := Q.biUnion T
  let blocks := FinitePartitionExtension.extend (fun i => (T i).image f) 0
  let A := S.biUnion blocks
  let B := Q.biUnion blocks
  let e := Fintype.card I - Fintype.card K
  have hAimage : A₀.image f ⊆ A := selected_image_subset_extended T f S
  have hBimage : B₀.image f ⊆ B := selected_image_subset_extended T f Q
  have hAoldNat : A₀.card ≤ A.card := by
    simpa only [card_image_of_injective _ f.injective] using card_le_card hAimage
  have hBoldNat : B₀.card ≤ B.card := by
    simpa only [card_image_of_injective _ f.injective] using card_le_card hBimage
  have hAdiff : (A \ A₀.image f).card ≤ e := by
    have hh := card_le_card
      (FinitePartitionExtension.selected_extension_difference_subset (fun i => (T i).image f) 0 S)
    rw [outside_image_blocks_card T hT f,selected_image_union T f S] at hh
    exact hh
  have hBdiff : (B \ B₀.image f).card ≤ e := by
    have hh := card_le_card
      (FinitePartitionExtension.selected_extension_difference_subset (fun i => (T i).image f) 0 Q)
    rw [outside_image_blocks_card T hT f,selected_image_union T f Q] at hh
    exact hh
  have hselectedLower : ∀ Z : Finset (Fin 4), Z.Nonempty →
      μ * m ≤ ((Z.biUnion T).card : ℝ) := by
    intro Z hZ
    obtain ⟨j,hj⟩ := hZ
    exact (hlower j).trans (Nat.cast_le.mpr
      (card_le_card (subset_biUnion_of_mem T hj)))
  have hA₀lower : μ * m ≤ (A₀.card : ℝ) := hselectedLower S (hnonempty k S Q hL).1
  have hB₀lower : μ * m ≤ (B₀.card : ℝ) := hselectedLower Q (hnonempty k S Q hL).2
  have hAold : (A₀.card : ℝ) ≤ A.card := by exact_mod_cast hAoldNat
  have hBold : (B₀.card : ℝ) ≤ B.card := by exact_mod_cast hBoldNat
  have hmul := mul_le_mul_of_nonneg_left htm hμ
  have hAlower : μ * Fintype.card I / 5 ≤ (A.card : ℝ) := by nlinarith
  have hBlower : μ * Fintype.card I / 5 ≤ (B.card : ℝ) := by nlinarith
  have hnum := lifted_exclusive_density_budget
    A.card B.card A₀.card B₀.card (Fintype.card I) e irregular.card α β d μ θ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAold hBold (Nat.cast_nonneg _) hα hμ
    hAlower hBlower hloss hirregular hβsmall hdsmall hθsmall
  have hbudget : 2 * d * A.card * B.card +
      (badExclusiveCount C (σ k) A₀ B₀ : ℝ) + 2 * e * Fintype.card I + irregular.card ≤
      α / 4 * A.card * B.card := by
    have hs := hsource k S Q hL
    change (badExclusiveCount C (σ k) A₀ B₀ : ℝ) ≤ β * A₀.card * B₀.card at hs
    linarith
  have hhost := extended_host_density c hc parts η d hd hdis hne w hw irregular hreg
    f C hpres (σ k) A₀ B₀ A B e hAdiff hBdiff α hα hbudget
  simpa only [A,B,blocks,Finset.biUnion_biUnion] using hhost


end MatchingStability

end WholeModule65


/- Source module: HostBlockSizeTransfer.lean -/
section WholeModule66
/-!
Explicit additive-error budgets transferring reduced block sizes to the host.
The stronger EC3 margins absorb both discarded clusters and the one-vertex
rounding in equitable classes. Credit: @fqlx.
-/

open Finset

namespace MatchingStability

theorem balanced_block_sizes_of_uniform_error
    {K V : Type*} (T : Fin 4 → Finset K) (U : Fin 4 → Finset V)
    (m M w E : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hstage : BalancedBlockSizes T m (α / 2))
    (hlower : ∀ i, w * (T i).card ≤ (U i).card)
    (hscale : M ≤ w * m + E) (hbudget : 2 * (E : ℝ) ≤ α * M) :
    BalancedBlockSizes U M α := by
  intro i
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (hstage i) hw
  have hlow : (w : ℝ) * (T i).card ≤ (U i).card := by exact_mod_cast hlower i
  have hq : (M : ℝ) ≤ (w : ℝ) * m + E := by exact_mod_cast hscale
  have hc : 0 ≤ 1 - α / 2 := by linarith
  have hshift := mul_le_mul_of_nonneg_left hq hc
  have hαE := mul_nonneg hα he
  nlinarith

theorem strong_ec3_block_sizes_of_uniform_error
    {K V : Type*} (T : Fin 4 → Finset K) (U : Fin 4 → Finset V)
    (m M w E : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hstage : StrongEC3BlockSizes T m μ)
    (hbounds : ∀ i, w * (T i).card ≤ (U i).card ∧
      (U i).card ≤ w * (T i).card + E)
    (hscaleLower : w * m ≤ M) (hscaleUpper : M ≤ w * m + E)
    (hbudget : 10 * (E : ℝ) ≤ μ * M) :
    EC3BlockSizes U M μ := by
  let a : Fin 4 → ℝ := fun i => (T i).card
  let b : Fin 4 → ℝ := fun i => (U i).card
  let q : ℝ := (w : ℝ) * m
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hqlo : q ≤ M := by dsimp [q]; exact_mod_cast hscaleLower
  have hqhi : (M : ℝ) ≤ q + E := by dsimp [q]; exact_mod_cast hscaleUpper
  have hB (i : Fin 4) : (w : ℝ) * a i ≤ b i ∧ b i ≤ (w : ℝ) * a i + E := by
    dsimp [a,b]
    constructor
    · exact_mod_cast (hbounds i).1
    · exact_mod_cast (hbounds i).2
  have hsmall : (1 - 7 / 10 * μ) * m ≤ min (a 0) (min (a 1) (a 2)) := hstage.1
  have hD : 2 * μ * m ≤ a 3 := hstage.2.1
  have hgap : max (a 1) (max (a 2) (a 3)) + 2 * μ * m ≤ a 0 := hstage.2.2.1
  have hsum : a 0 + a 3 ≤ (1 + 1 / 5 * μ) * (2 * m) := hstage.2.2.2
  have hsmallBudget : (1 - 4 / 5 * μ) * M ≤ (1 - 7 / 10 * μ) * q := by
    have hc : 0 ≤ 1 - 7 / 10 * μ := by linarith
    have hshift := mul_le_mul_of_nonneg_left hqhi hc
    have hμE := mul_nonneg hμ he
    nlinarith
  have hgapBudget : (E : ℝ) + μ * M ≤ 2 * μ * q := by
    have hshift := mul_le_mul_of_nonneg_left hqhi (by positivity : 0 ≤ 2 * μ)
    have hμE := mul_le_mul_of_nonneg_right hμ₁ he
    nlinarith
  have hsumBudget : (1 + 1 / 5 * μ) * (2 * q) + 2 * E ≤
      (1 + 3 / 10 * μ) * (2 * M) := by
    have hc : 0 ≤ 2 * (1 + 1 / 5 * μ) := by positivity
    have hshift := mul_le_mul_of_nonneg_left hqlo hc
    nlinarith
  have hsmallTransfer (i : Fin 4) (hi : (1 - 7 / 10 * μ) * m ≤ a i) :
      (1 - 4 / 5 * μ) * M ≤ b i := by
    apply hsmallBudget.trans
    calc
      (1 - 7 / 10 * μ) * q = (w : ℝ) * ((1 - 7 / 10 * μ) * m) := by dsimp [q]; ring
      _ ≤ (w : ℝ) * a i := mul_le_mul_of_nonneg_left hi hw
      _ ≤ b i := (hB i).1
  have hgapTransfer (i : Fin 4) (hi : a i + 2 * μ * m ≤ a 0) :
      b i + μ * M ≤ b 0 := by
    have hscaled := mul_le_mul_of_nonneg_left hi hw
    have hiB := (hB i).2
    have hzeroB := (hB 0).1
    dsimp [q] at hgapBudget
    nlinarith
  change (1 - 4 / 5 * μ) * M ≤ min (b 0) (min (b 1) (b 2)) ∧
    μ * M ≤ b 3 ∧ max (b 1) (max (b 2) (b 3)) + μ * M ≤ b 0 ∧
    b 0 + b 3 ≤ (1 + 3 / 10 * μ) * (2 * M)
  refine ⟨?_,?_,?_,?_⟩
  · exact le_min (hsmallTransfer 0 (hsmall.trans (min_le_left _ _)))
      (le_min (hsmallTransfer 1 (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))))
        (hsmallTransfer 2 (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))))
  · have hscaled := mul_le_mul_of_nonneg_left hD hw
    have hthree := (hB 3).1
    dsimp [q] at hgapBudget
    nlinarith
  · have ha1 : a 1 ≤ max (a 1) (max (a 2) (a 3)) := le_max_left _ _
    have ha2 : a 2 ≤ max (a 1) (max (a 2) (a 3)) :=
      (le_max_left (a 2) (a 3)).trans (le_max_right _ _)
    have ha3 : a 3 ≤ max (a 1) (max (a 2) (a 3)) :=
      (le_max_right (a 2) (a 3)).trans (le_max_right _ _)
    have h1 := hgapTransfer 1 (by linarith)
    have h2 := hgapTransfer 2 (by linarith)
    have h3 := hgapTransfer 3 (by linarith)
    have hbmax : max (b 1) (max (b 2) (b 3)) ≤ b 0 - μ * M := by
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  · have hscaled := mul_le_mul_of_nonneg_left hsum hw
    have hzero := (hB 0).2
    have hthree := (hB 3).2
    dsimp [q] at hsumBudget
    nlinarith

theorem lifted_host_quarter_error
    {K I V : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (f : K ↪ I) (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (m M : ℕ) (hK : Fintype.card K = 4 * m) (hV : Fintype.card V = 4 * M) :
    w * m ≤ M ∧ M ≤ w * m +
      (w * (Fintype.card I - Fintype.card K) + Fintype.card I) := by
  obtain ⟨hl,hu⟩ := host_card_error f parts hdis hcover w hsize
  rw [hK,hV] at hl hu
  rw [hK]
  constructor <;> nlinarith

theorem balanced_lifted_block_sizes
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (m M : ℕ) (hK : Fintype.card K = 4 * m) (hV : Fintype.card V = 4 * M)
    (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hstage : BalancedBlockSizes T m (α / 2))
    (hbudget : 2 * ((w * (Fintype.card I - Fintype.card K) + Fintype.card I : ℕ) : ℝ) ≤
      α * (M : ℝ)) :
    BalancedBlockSizes (fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) M α := by
  apply balanced_block_sizes_of_uniform_error T _ m M w
    (w * (Fintype.card I - Fintype.card K) + Fintype.card I) α hα hα₁ hstage
    (fun i => (lifted_block_card_bounds T hT f parts hdis w hsize i).1)
    (lifted_host_quarter_error f parts hdis hcover w hsize m M hK hV).2
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbudget

theorem strong_ec3_lifted_block_sizes
    {K I V : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (T : Fin 4 → Finset K) (hT : BlockPartition T) (f : K ↪ I)
    (parts : I → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcover : univ.biUnion parts = univ)
    (w : ℕ) (hsize : ∀ i, w ≤ (parts i).card ∧ (parts i).card ≤ w + 1)
    (m M : ℕ) (hK : Fintype.card K = 4 * m) (hV : Fintype.card V = 4 * M)
    (μ : ℝ) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hstage : StrongEC3BlockSizes T m μ)
    (hbudget : 10 * ((w * (Fintype.card I - Fintype.card K) + Fintype.card I : ℕ) : ℝ) ≤
      μ * (M : ℝ)) :
    EC3BlockSizes (fun j =>
      (FinitePartitionExtension.extend (fun i => (T i).image f) 0 j).biUnion parts) M μ := by
  obtain ⟨hl,hu⟩ := lifted_host_quarter_error f parts hdis hcover w hsize m M hK hV
  apply strong_ec3_block_sizes_of_uniform_error T _ m M w
    (w * (Fintype.card I - Fintype.card K) + Fintype.card I) μ hμ hμ₁ hstage
    (fun i => lifted_block_uniform_error T hT f parts hdis w hsize i) hl hu
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbudget


end MatchingStability

end WholeModule66


/- Source module: HostBlockErrorBudgets.lean -/
section WholeModule67
/-!
Small arithmetic interfaces for the host lifting error `w * loss + t`.
They separate fractional cluster loss from equitable-part rounding.
Credit: @fqlx.
-/

namespace MatchingStability

theorem cluster_error_budget
    (N t w loss : ℕ) (C θ : ℝ) (hθ : 0 ≤ θ)
    (hwt : w * t ≤ N)
    (hloss : C * loss ≤ θ * t) (hround : C * t ≤ θ * N) :
    C * ((w * loss + t : ℕ) : ℝ) ≤ 2 * θ * N := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hscale := mul_le_mul_of_nonneg_left hloss hw
  have hwt' : (w : ℝ) * t ≤ N := by exact_mod_cast hwt
  have hhost := mul_le_mul_of_nonneg_left hwt' hθ
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith

theorem balanced_cluster_error_budget
    (N M t w loss : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hN : N = 4 * M) (hwt : w * t ≤ N)
    (hloss : 16 * (loss : ℝ) ≤ α * t)
    (hround : 16 * (t : ℝ) ≤ α * N) :
    2 * ((w * loss + t : ℕ) : ℝ) ≤ α * M := by
  have h := cluster_error_budget N t w loss 16 α hα hwt hloss hround
  have hN' : (N : ℝ) = 4 * M := by exact_mod_cast hN
  nlinarith

theorem ec3_cluster_error_budget
    (N M t w loss : ℕ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hN : N = 4 * M) (hwt : w * t ≤ N)
    (hloss : 80 * (loss : ℝ) ≤ μ * t)
    (hround : 80 * (t : ℝ) ≤ μ * N) :
    10 * ((w * loss + t : ℕ) : ℝ) ≤ μ * M := by
  have h := cluster_error_budget N t w loss 80 μ hμ hwt hloss hround
  have hN' : (N : ℝ) = 4 * M := by exact_mod_cast hN
  nlinarith

theorem cluster_error_le_five
    (N M t w loss : ℕ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hN : N = 4 * M) (hwt : w * t ≤ N)
    (hloss : (loss : ℝ) ≤ θ * t)
    (hround : 4 * (t : ℝ) ≤ θ * N) :
    ((w * loss + t : ℕ) : ℝ) ≤ 5 * θ * M := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hscale := mul_le_mul_of_nonneg_left hloss hw
  have hwt' : (w : ℝ) * t ≤ N := by exact_mod_cast hwt
  have hhost := mul_le_mul_of_nonneg_left hwt' hθ
  have hN' : (N : ℝ) = 4 * M := by exact_mod_cast hN
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith


end MatchingStability

end WholeModule67


/- Source module: HostExtremalTransfer.lean -/
section WholeModule68
/-!
Final transfer from the finite reduced alternatives to the three host
extremal configurations. Size and density estimates use the same lifted
block partition, with omitted clusters assigned to block 0. Credit: @fqlx.
-/

open Finset SimpleGraph

namespace MatchingStability
namespace HostReducedData

variable {M : ℕ} {c : Fin 3 → SimpleGraph (Fin (4 * M))}
  [∀ k, DecidableRel (c k).Adj] {α μ δ θ d : ℝ}

theorem transfer_error_budgets (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d) :
    2 * ((D.w * (D.t - 4 * D.m) + D.t : ℕ) : ℝ) ≤ α * M ∧
      10 * ((D.w * (D.t - 4 * D.m) + D.t : ℕ) : ℝ) ≤ μ * M := by
  have hE := cluster_error_le_five (4 * M) M D.t D.w (D.t - 4 * D.m)
    θ p.theta_pos.le rfl D.weight_bound D.core_loss
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using D.host_rounding)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hα := mul_le_mul_of_nonneg_right p.theta_alpha hM
  have hμ := mul_le_mul_of_nonneg_right p.theta_mu hM
  have hθM := mul_nonneg p.theta_pos.le hM
  constructor <;> nlinarith

theorem transfer_balanced (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (hc : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset (Fin (4 * D.m)))
    (hT : BlockPartition T)
    (J : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))
    (hnonempty : ∀ k S Q, (k,S,Q) ∈ J → S.Nonempty ∧ Q.Nonempty)
    (hs : BalancedBlockSizes T D.m (α / 100))
    (hdensity : ExclusiveDensities D.core_colors σ T (α / 100) J) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧
      BalancedBlockSizes U M α ∧ HostDensities c σ U α J := by
  let U : Fin 4 → Finset (Fin (4 * M)) := fun j =>
    (FinitePartitionExtension.extend (fun i => (T i).image D.core_embedding) 0 j).biUnion D.parts
  have hU : BlockPartition U := lifted_blocks_partition T hT D.core_embedding D.parts
    D.parts_disjoint D.parts_cover
  have hstage : BalancedBlockSizes T D.m (α / 2) := by
    intro i
    have hh := hs i
    have hm : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
    have hαm := mul_nonneg p.alpha_pos.le hm
    nlinarith
  have hbudget : 2 * ((D.w * (Fintype.card (Fin D.t) - Fintype.card (Fin (4 * D.m))) +
      Fintype.card (Fin D.t) : ℕ) : ℝ) ≤ α * M := by
    simpa only [Fintype.card_fin] using (D.transfer_error_budgets p).1
  have hsizes : BalancedBlockSizes U M α := balanced_lifted_block_sizes T hT
    D.core_embedding D.parts D.parts_disjoint D.parts_cover D.w D.parts_size D.m M
    (by simp) (by simp) α p.alpha_pos.le p.alpha_small hstage hbudget
  have hsize2 : ∀ i, D.w ≤ (D.parts i).card ∧ (D.parts i).card ≤ 2 * D.w := by
    intro i
    have hh := D.parts_size i
    have hw := D.w_pos
    exact ⟨hh.1,by omega⟩
  have hden : HostDensities c σ U α J := by
    exact lifted_exclusive_densities c hc D.parts (2 * D.epsilon) d p.d_pos.le
      D.parts_disjoint D.parts_nonempty D.w hsize2 D.irregular D.regular
      D.core_embedding D.core_colors D.preserves σ T hT J hnonempty D.m
      α (α / 100) μ θ p.alpha_pos.le p.mu_pos.le hdensity
      (p.balanced_minimum T D.m hs)
      (by simpa only [Fintype.card_fin] using D.m_lower)
      (by simpa only [Fintype.card_fin] using D.core_loss)
      (by simpa only [Fintype.card_fin] using D.irregular_card)
      le_rfl p.d_alpha p.density_alpha
  exact ⟨U,hU,hsizes,hden⟩

theorem transfer_ec3 (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (hc : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) (T : Fin 4 → Finset (Fin (4 * D.m)))
    (hT : BlockPartition T) (hs : StrongEC3BlockSizes T D.m μ)
    (hdensity : ExclusiveDensities D.core_colors σ T (δ / 100) EC1Joins) :
    ∃ U : Fin 4 → Finset (Fin (4 * M)), BlockPartition U ∧
      EC3BlockSizes U M μ ∧ HostDensities c σ U δ EC1Joins := by
  let U : Fin 4 → Finset (Fin (4 * M)) := fun j =>
    (FinitePartitionExtension.extend (fun i => (T i).image D.core_embedding) 0 j).biUnion D.parts
  have hU : BlockPartition U := lifted_blocks_partition T hT D.core_embedding D.parts
    D.parts_disjoint D.parts_cover
  have hbudget : 10 * ((D.w * (Fintype.card (Fin D.t) - Fintype.card (Fin (4 * D.m))) +
      Fintype.card (Fin D.t) : ℕ) : ℝ) ≤ μ * M := by
    simpa only [Fintype.card_fin] using (D.transfer_error_budgets p).2
  have hsizes : EC3BlockSizes U M μ := strong_ec3_lifted_block_sizes T hT
    D.core_embedding D.parts D.parts_disjoint D.parts_cover D.w D.parts_size D.m M
    (by simp) (by simp) μ p.mu_pos.le p.mu_le_one hs hbudget
  have hsize2 : ∀ i, D.w ≤ (D.parts i).card ∧ (D.parts i).card ≤ 2 * D.w := by
    intro i
    have hh := D.parts_size i
    have hw := D.w_pos
    exact ⟨hh.1,by omega⟩
  have hden : HostDensities c σ U δ EC1Joins := by
    exact lifted_exclusive_densities c hc D.parts (2 * D.epsilon) d p.d_pos.le
      D.parts_disjoint D.parts_nonempty D.w hsize2 D.irregular D.regular
      D.core_embedding D.core_colors D.preserves σ T hT EC1Joins EC1Joins_nonempty D.m
      δ (δ / 100) μ θ p.delta_pos.le p.mu_pos.le hdensity
      (p.strong_ec3_minimum T D.m hs)
      (by simpa only [Fintype.card_fin] using D.m_lower)
      (by simpa only [Fintype.card_fin] using D.core_loss)
      (by simpa only [Fintype.card_fin] using D.irregular_card)
      le_rfl p.d_delta p.density_delta
  exact ⟨U,hU,hsizes,hden⟩

theorem to_host_extremal (D : HostReducedData M c α μ δ θ d)
    (p : TransferParameters α μ δ θ d)
    (hc : (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c) :
    HostEC1 M c α ∨ HostEC2 M c α ∨ HostEC3 M c μ δ := by
  rcases D.alternatives with h1 | h2 | h3
  · obtain ⟨σ,T,hT,hs,hd⟩ := h1
    obtain ⟨U,hU,hsize,hdensity⟩ := D.transfer_balanced p hc σ T hT EC1Joins
      EC1Joins_nonempty hs hd
    exact Or.inl ⟨σ,U,hU,hsize,hdensity⟩
  · obtain ⟨σ,T,hT,hs,hd⟩ := h2
    obtain ⟨U,hU,hsize,hdensity⟩ := D.transfer_balanced p hc σ T hT EC2Joins
      EC2Joins_nonempty hs hd
    exact Or.inr (Or.inl ⟨σ,U,hU,hsize,hdensity⟩)
  · obtain ⟨σ,T,hT,hs,hd⟩ := h3
    obtain ⟨U,hU,hsize,hdensity⟩ := D.transfer_ec3 p hc σ T hT hs hd
    exact Or.inr (Or.inr ⟨σ,U,hU,hsize,hdensity⟩)


end HostReducedData
end MatchingStability

end WholeModule68


/- Source module: UpperFromAbsorptions.lean -/
section WholeModule69
/-!
The final quantifier composition: regularity and finite matching stability
produce one of the three host patterns, and the original absorption theorems
eliminate every pattern. This gives the eventual cycle upper bound directly.
Credit: @fqlx.
-/

open SimpleGraph Filter Finset

namespace MatchingStability

theorem eventual_four_multiple_upper_of_absorptions
    (hEC1 : EC1OriginalInterface.OriginalEC1)
    (hEC2 : OriginalEC2) (hEC3 : OriginalEC3) :
    ∃ L : ℕ, ∀ M : ℕ, L ≤ M →
      ∀ c : Fin 3 → SimpleGraph (Fin (4 * M)),
        (⊤ : SimpleGraph (Fin (4 * M))).IsEdgeColouring c →
        ∃ k, cycleGraph (2 * M) ⊑ c k := by
  classical
  obtain ⟨a₁,ha₁,abs₁⟩ := hEC1
  obtain ⟨a₂,ha₂,abs₂⟩ := hEC2
  obtain ⟨μ₀,hμ₀,abs₃⟩ := hEC3
  let α : ℝ := min a₁ (min a₂ 1)
  have hα : 0 < α := lt_min ha₁ (lt_min ha₂ (by norm_num))
  have hα₁ : α ≤ a₁ := min_le_left _ _
  have hα₂ : α ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hαone : α ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let μ : ℝ := min (μ₀ / 2) (α / 200000)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμ₀' : μ ≤ μ₀ := by
    have hh : μ ≤ μ₀ / 2 := min_le_left _ _
    linarith
  have hμsmall : μ ≤ α / 100000 := by
    have hh : μ ≤ α / 200000 := min_le_right _ _
    linarith
  obtain ⟨δ,hδ,abs₃'⟩ := abs₃ μ hμ hμ₀'
  obtain ⟨θ,d,p⟩ := exists_transfer_parameters α μ δ hα hαone hμ hμsmall hδ
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp (abs₁ α hα hα₁)
  obtain ⟨N₂,hN₂⟩ := Filter.eventually_atTop.mp (abs₂ α hα hα₂)
  obtain ⟨N₃,hN₃⟩ := Filter.eventually_atTop.mp abs₃'
  obtain ⟨M₀,hM₀⟩ := eventual_reduced_host_dichotomy α μ δ θ d p
  let L := max M₀ (max N₁ (max N₂ N₃))
  refine ⟨L,?_⟩
  intro M hM c hc
  letI : ∀ k, DecidableRel (c k).Adj := fun _ => Classical.decRel _
  have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans hM
  have hRest : max N₁ (max N₂ N₃) ≤ M := (le_max_right _ _).trans hM
  have hMN₁ : N₁ ≤ M := (le_max_left _ _).trans hRest
  have hMN₂ : N₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hRest)
  have hMN₃ : N₃ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hRest)
  have heven : Even (2 * M) := ⟨M,by omega⟩
  have h₁ := hN₁ (2 * M) (by omega) heven
  have h₂ := hN₂ (2 * M) (by omega) heven
  have h₃ := hN₃ (2 * M) (by omega) heven δ hδ le_rfl
  rw [show 2 * (2 * M) = 4 * M by omega] at h₁ h₂ h₃
  have half_double (x : ℝ) : x * (2 * (M : ℝ)) / 2 = x * M := by ring
  rcases hM₀ M hMM₀ c hc with hcycle | hdata
  · exact hcycle
  · obtain ⟨D⟩ := hdata
    rcases D.to_host_extremal p hc with hFirst | hSecond | hThird
    · obtain ⟨σ,U,hU,hsize,hdensity⟩ := hFirst
      apply absorption_of_block_partition (4 * M) (2 * M) α EC1Joins
        (fun a => ∀ j, (1 - α) * (M : ℝ) ≤ a j) ?_ c hc σ U hU hsize hdensity
      intro c' hc' f hs hd
      apply h₁ c' hc' f ?_ hd
      intro j
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double] using hs j
    · obtain ⟨σ,U,hU,hsize,hdensity⟩ := hSecond
      apply absorption_of_block_partition (4 * M) (2 * M) α EC2Joins
        (fun a => ∀ j, (1 - α) * (M : ℝ) ≤ a j) ?_ c hc σ U hU hsize hdensity
      intro c' hc' f hs hd
      apply h₂ c' hc' f ?_ hd
      intro j
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double] using hs j
    · obtain ⟨σ,U,hU,hsize,hdensity⟩ := hThird
      apply absorption_of_block_partition (4 * M) (2 * M) δ EC1Joins
        (fun a =>
          (1 - 4 / 5 * μ) * (M : ℝ) ≤ min (a 0) (min (a 1) (a 2)) ∧
          μ * M ≤ a 3 ∧
          max (a 1) (max (a 2) (a 3)) + μ * M ≤ a 0 ∧
          a 0 + a 3 ≤ (1 + 3 / 10 * μ) * (2 * M))
        ?_ c hc σ U hU hsize hdensity
      intro c' hc' f hs hd
      apply h₃ c' hc' f ?_ hd
      simpa only [Nat.cast_mul,Nat.cast_ofNat,half_double] using hs

theorem eventual_upper_of_absorptions
    (hEC1 : EC1OriginalInterface.OriginalEC1)
    (hEC2 : OriginalEC2) (hEC3 : OriginalEC3) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
        (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∃ k, cycleGraph n ⊑ c k := by
  obtain ⟨L,hL⟩ := eventual_four_multiple_upper_of_absorptions hEC1 hEC2 hEC3
  filter_upwards [Filter.eventually_ge_atTop (2 * L)] with n hn
  intro heven
  obtain ⟨M,rfl⟩ := heven
  have hlen : M + M = 2 * M := by omega
  rw [hlen,show 2 * (2 * M) = 4 * M by omega]
  exact hL M (by omega)


end MatchingStability

end WholeModule69


/- Source module: OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.lean -/
section WholeModule70
-- Reduction Erdos556.erdos_556.variants.benevides_skokan_large_even.R1 of Erdős Problem 556 — benevides skokan large even
-- Credit: @senamakel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter SimpleGraph
open scoped Fin.NatCast

namespace OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1


theorem rc4_no_cycle (N m : ℕ) (G : SimpleGraph (Fin N)) (P : Fin N → Prop)
    (hP : ∀ u v, P u → P v → u = v) (L : Fin N → ℕ)
    (hL : ∀ u v, G.Adj u v → ¬ P u → ¬ P v → L u = L v)
    (hc : ∀ j, ∃ a b : ℕ, ∀ v : Fin N, ¬ P v → L v = j →
      (a ≤ v.val ∧ v.val < a + m) ∨ (b ≤ v.val ∧ v.val < b + m)) :
    ¬ cycleGraph (2 * m + 2) ⊑ G := by
  classical
  have : NeZero (2 * m + 2) := ⟨by omega⟩
  rintro ⟨f⟩
  have hinj := f.injective
  -- choose the base index
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (2 * m + 2), ∀ i, P (f i) → i = i0 := by
    by_cases hh : ∃ i, P (f i)
    · obtain ⟨i, hi⟩ := hh
      exact ⟨i, fun j hj => hinj (hP _ _ hj hi)⟩
    · push Not at hh
      exact ⟨0, fun j hj => absurd hj (hh j)⟩
  let idx : ℕ → Fin (2 * m + 2) := fun t => i0 + ((t + 1 : ℕ) : Fin (2 * m + 2))
  have hidx_ne : ∀ t, t < 2 * m + 1 → idx t ≠ i0 := by
    intro t ht h
    have h2 : ((t + 1 : ℕ) : Fin (2 * m + 2)) = 0 := by
      have := congrArg (fun x => x - i0) h
      simpa [idx] using this
    have := congrArg Fin.val h2
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have hidx_inj : ∀ a b, a < 2 * m + 1 → b < 2 * m + 1 → idx a = idx b → a = b := by
    intro a b ha hb h
    have h2 : ((a + 1 : ℕ) : Fin (2 * m + 2)) = ((b + 1 : ℕ) : Fin (2 * m + 2)) := by
      simpa [idx] using h
    have := congrArg Fin.val h2
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hnP : ∀ t, t < 2 * m + 1 → ¬ P (f (idx t)) := by
    intro t ht h
    exact hidx_ne t ht (hi0 _ h)
  have hadj : ∀ t, G.Adj (f (idx (t + 1))) (f (idx t)) := by
    intro t
    apply f.toHom.map_adj
    rw [cycleGraph_adj]
    left
    simp only [idx]
    push_cast
    abel
  have hlab : ∀ t, t < 2 * m + 1 → L (f (idx t)) = L (f (idx 0)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      exact hL _ _ (hadj t) (hnP _ ht) (hnP _ (by omega))
  obtain ⟨a, b, hab⟩ := hc (L (f (idx 0)))
  let S : Finset ℕ := Finset.range (2 * m + 1)
  have hmaps : ∀ t ∈ S, (f (idx t)).val ∈ Finset.Ico a (a + m) ∪ Finset.Ico b (b + m) := by
    intro t ht
    have ht' : t < 2 * m + 1 := Finset.mem_range.mp ht
    rcases hab _ (hnP t ht') (hlab t ht') with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr h)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr h)
  have hinjOn : Set.InjOn (fun t => (f (idx t)).val) S := by
    intro x hx y hy hxy
    exact hidx_inj x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
      (hinj (Fin.ext hxy))
  have h1 := Finset.card_le_card_of_injOn _ hmaps hinjOn
  have h2 := Finset.card_union_le (Finset.Ico a (a + m)) (Finset.Ico b (b + m))
  simp [S] at h1 h2
  omega


theorem rc4_key_red : ∀ s t : ℕ, s ≤ 6 → t ≤ 6 → s ≠ 4 → t ≠ 4 →
    (if s = 6 ∨ t = 6 then 2 else if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2) = 0 →
    (fun s : ℕ => if s < 2 then 0 else if s < 4 then 1 else s + 10) s = (fun s : ℕ => if s < 2 then 0 else if s < 4 then 1 else s + 10) t := by
  intro s t hs ht
  interval_cases s <;> interval_cases t <;> decide

theorem rc4_key_green : ∀ s t : ℕ, s ≤ 6 → t ≤ 6 → s ≠ 5 → t ≠ 5 →
    (if s = 6 ∨ t = 6 then 2 else if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2) = 1 →
    (fun s : ℕ => if s = 0 ∨ s = 3 then 0 else if s < 4 then 1 else s + 10) s = (fun s : ℕ => if s = 0 ∨ s = 3 then 0 else if s < 4 then 1 else s + 10) t := by
  intro s t hs ht
  interval_cases s <;> interval_cases t <;> decide

theorem rc4_key_blue : ∀ s t : ℕ, s ≤ 6 → t ≤ 6 → s ≠ 6 → t ≠ 6 →
    (if s = 6 ∨ t = 6 then 2 else if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2) = 2 →
    (fun s : ℕ => if s = 0 ∨ s = 2 then 0 else if s < 4 then 1 else s + 10) s = (fun s : ℕ => if s = 0 ∨ s = 2 then 0 else if s < 4 then 1 else s + 10) t := by
  intro s t hs ht
  interval_cases s <;> interval_cases t <;> decide

theorem rc4_lower (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : N ≤ 4 * m + 3)
    (ty : ℕ → ℕ) (hty : ∀ v, ty v = if v < m then 0 else if v < 2 * m then 1 else
      if v < 3 * m then 2 else if v < 4 * m then 3 else v - 4 * m + 4)
    (κ : ℕ → ℕ → ℕ) (hκ : ∀ s t, κ s t = if s = 6 ∨ t = 6 then 2 else
      if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else
      if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2) :
    ∃ c : Fin 3 → SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c ∧
      ∀ i, ¬ cycleGraph (2 * m + 2) ⊑ c i := by
  have hκs : ∀ s t, κ s t = κ t s := by
    intro s t; rw [hκ, hκ]; split_ifs <;> omega
  have hκ3 : ∀ s t, κ s t < 3 := by
    intro s t; rw [hκ]; split_ifs <;> omega
  have hty6 : ∀ v : Fin N, ty v.val ≤ 6 := by
    intro v; have := v.isLt; rw [hty]; split_ifs <;> omega
  let c : Fin 3 → SimpleGraph (Fin N) := fun i =>
    SimpleGraph.fromRel (fun u v : Fin N => κ (ty u.val) (ty v.val) = i.val)
  have hcadj : ∀ i u v, (c i).Adj u v ↔ u ≠ v ∧ κ (ty u.val) (ty v.val) = i.val := by
    intro i u v
    simp only [c, fromRel_adj]
    rw [hκs (ty v.val)]
    simp
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · ext u v
    simp only [top_adj, iSup_adj, hcadj]
    constructor
    · intro h; exact ⟨⟨_, hκ3 _ _⟩, h, rfl⟩
    · rintro ⟨_, h, _⟩; exact h
  · intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro u v h1 h2
    rw [hcadj] at h1 h2
    exact hij (Fin.ext (h1.2.symm.trans h2.2))
  · have hP : ∀ k : ℕ, 4 ≤ k → k ≤ 6 → ∀ u v : Fin N, ty u.val = k → ty v.val = k → u = v := by
      intro k _ _ u v hu hv
      apply Fin.ext
      rw [hty] at hu hv
      split_ifs at hu hv <;> omega
    have hcl : ∀ (f : ℕ → ℕ) (A0 B0 A1 B1 : ℕ) (k : ℕ), 4 ≤ k → k ≤ 6 →
        (∀ s, s < 4 → f s ≤ 1) → (∀ s, 4 ≤ s → f s = s + 10) →
        (∀ v : Fin N, ty v.val < 4 → f (ty v.val) = 0 →
          (A0 ≤ v.val ∧ v.val < A0 + m) ∨ (B0 ≤ v.val ∧ v.val < B0 + m)) →
        (∀ v : Fin N, ty v.val < 4 → f (ty v.val) = 1 →
          (A1 ≤ v.val ∧ v.val < A1 + m) ∨ (B1 ≤ v.val ∧ v.val < B1 + m)) →
        ∀ j, ∃ a b : ℕ, ∀ v : Fin N, ¬ ty v.val = k → f (ty v.val) = j →
          (a ≤ v.val ∧ v.val < a + m) ∨ (b ≤ v.val ∧ v.val < b + m) := by
      intro f A0 B0 A1 B1 k _ _ hf1 hf2 h0 h1 j
      by_cases hj0 : j = 0
      · refine ⟨A0, B0, fun v _ hv => ?_⟩
        have hlt : ty v.val < 4 := by
          by_contra hc; rw [hf2 _ (by omega)] at hv; omega
        exact h0 v hlt (hv.trans hj0)
      by_cases hj1 : j = 1
      · refine ⟨A1, B1, fun v _ hv => ?_⟩
        have hlt : ty v.val < 4 := by
          by_contra hc; rw [hf2 _ (by omega)] at hv; omega
        exact h1 v hlt (hv.trans hj1)
      refine ⟨4 * m + j - 14, 4 * m + j - 14, fun v _ hv => ?_⟩
      have hge : 4 ≤ ty v.val := by
        by_contra hc; have := hf1 (ty v.val) (by omega); omega
      rw [hf2 _ hge] at hv
      left
      have hv' := hv
      rw [hty] at hv'
      have := v.isLt
      split_ifs at hv' <;> omega
    have hint : ∀ v : Fin N, (ty v.val = 0 → v.val < m) ∧ (ty v.val = 1 → m ≤ v.val ∧ v.val < 2 * m) ∧
        (ty v.val = 2 → 2 * m ≤ v.val ∧ v.val < 3 * m) ∧ (ty v.val = 3 → 3 * m ≤ v.val ∧ v.val < 4 * m) := by
      intro v; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have e := hty v.val <;> split_ifs at e <;> omega
    intro i
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · -- red, hub r
      refine rc4_no_cycle N m (c 0) (fun v => ty v.val = 4) (fun u v hu hv => hP 4 le_rfl
        (by norm_num) u v hu hv)
        (fun v => (fun s => if s < 2 then 0 else if s < 4 then 1 else s + 10) (ty v.val))
        ?_ ?_
      · have key := rc4_key_red
        intro u v h hu hv
        rw [hcadj] at h
        exact key _ _ (hty6 u) (hty6 v) hu hv (by rw [← hκ]; simpa using h.2)
      · refine hcl (fun s => if s < 2 then 0 else if s < 4 then 1 else s + 10) 0 m (2 * m) (3 * m)
          4 le_rfl (by norm_num) ?_ ?_ ?_ ?_
        · intro s hs; split_ifs <;> omega
        · intro s hs; split_ifs <;> omega
        · intro v h4 h; have hv := hint v; try dsimp only at h
          generalize ty v.val = s at h4 h hv; split_ifs at h <;> omega
        · intro v h4 h; have hv := hint v; try dsimp only at h
          generalize ty v.val = s at h4 h hv; split_ifs at h <;> omega
    · -- green, hub g
      refine rc4_no_cycle N m (c 1) (fun v => ty v.val = 5) (fun u v hu hv => hP 5 (by norm_num)
        (by norm_num) u v hu hv)
        (fun v => (fun s => if s = 0 ∨ s = 3 then 0 else if s < 4 then 1 else s + 10) (ty v.val))
        ?_ ?_
      · have key := rc4_key_green
        intro u v h hu hv
        rw [hcadj] at h
        exact key _ _ (hty6 u) (hty6 v) hu hv (by rw [← hκ]; simpa using h.2)
      · refine hcl (fun s => if s = 0 ∨ s = 3 then 0 else if s < 4 then 1 else s + 10) 0 (3 * m) m
          (2 * m) 5 (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
        · intro s hs; split_ifs <;> omega
        · intro s hs; split_ifs <;> omega
        · intro v h4 h; have hv := hint v; try dsimp only at h
          generalize ty v.val = s at h4 h hv; split_ifs at h <;> omega
        · intro v h4 h; have hv := hint v; try dsimp only at h
          generalize ty v.val = s at h4 h hv; split_ifs at h <;> omega
    · -- blue, hub b
      refine rc4_no_cycle N m (c 2) (fun v => ty v.val = 6) (fun u v hu hv => hP 6 (by norm_num)
        le_rfl u v hu hv)
        (fun v => (fun s => if s = 0 ∨ s = 2 then 0 else if s < 4 then 1 else s + 10) (ty v.val))
        ?_ ?_
      · have key := rc4_key_blue
        intro u v h hu hv
        rw [hcadj] at h
        exact key _ _ (hty6 u) (hty6 v) hu hv (by rw [← hκ]; simpa using h.2)
      · refine hcl (fun s => if s = 0 ∨ s = 2 then 0 else if s < 4 then 1 else s + 10) 0 (2 * m) m
          (3 * m) 6 (by norm_num) le_rfl ?_ ?_ ?_ ?_
        · intro s hs; split_ifs <;> omega
        · intro s hs; split_ifs <;> omega
        · intro v h4 h; have hv := hint v; try dsimp only at h
          generalize ty v.val = s at h4 h hv; split_ifs at h <;> omega
        · intro v h4 h; have hv := hint v; try dsimp only at h
          generalize ty v.val = s at h4 h hv; split_ifs at h <;> omega

/-- Benevides–Skokan, Lemma 5 (colourings of type EC1). Blocks `A, B, C, D` are `f⁻¹ 0, …, f⁻¹ 3`
on the `2n` vertices; colours `0, 1, 2` are red, green, blue. There is `α₀ > 0` such that for
every `0 < α ≤ α₀`, for all large even `n`, every 3-colouring of `K_{2n}` with every block of size
`≥ (1 - α)·2n/4` and with red `[A,B]`, `[C,D]`, green `[A,D]`, `[B,C]`, blue `[A,C]`, `[B,D]`
all `(1 - α)`-dense contains a monochromatic `C_n`. -/
def H1 : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

/-- Benevides–Skokan, Lemma 6 (colourings of type EC2): as `H1`, with red `[A,B]`,
green `[A ∪ B, C]` and blue `[A ∪ B, D]` all `(1 - α)`-dense. -/
def H2 : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (1, {0, 1}, {2}), (2, {0, 1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

/-- Benevides–Skokan, Lemma 7 with `c₁ = 4/5`, `c₂ = 3/10` (colourings of type EC3): there is
`μ₀ > 0` such that for every `0 < μ ≤ μ₀` there is `δ₀ > 0` such that, for all large even `n`
and every `0 < δ ≤ δ₀`, every 3-colouring of `K_{2n}` of type `EC3(μ, 4/5, 3/10, δ)`
(`|A|, |B|, |C| ≥ (1 - c₁μ)·2n/4`, `|D| ≥ μ·2n/4`, `|A| ≥ max(|B|, |C|, |D|) + μ·2n/4`,
`|A ∪ D| ≤ (1 + c₂μ)·2n/2`, and the six EC1 pairs `(1 - δ)`-dense) contains a monochromatic `C_n`. -/
def H3 : Prop :=
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ᶠ n : ℕ in atTop, Even n → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (let a : Fin 4 → ℝ := (fun j => Nat.card {v // f v = j});
            (1 - 4 / 5 * μ) * n / 2 ≤ min (a 0) (min (a 1) (a 2)) ∧ μ * n / 2 ≤ a 3 ∧
            max (a 1) (max (a 2) (a 3)) + μ * n / 2 ≤ a 0 ∧ a 0 + a 3 ≤ (1 + 3 / 10 * μ) * n) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - δ) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i

/-- Stability (Benevides–Skokan, Theorem 4 applied to the reduced graph of the regularity
lemma, as in their Section 5): for small `α` and `μ₁` there is `μ < μ₁` such that, for every
`δ > 0` and all large even `n`, every 3-colouring of `K_{2n}` contains a monochromatic `C_n`
or is of type `EC1(α, α)`, `EC2(α, α)` or `EC3(μ, 4/5, 3/10, δ)`. -/
def H4 : Prop :=
  ∃ α₀ μ₀ : ℝ, 0 < α₀ ∧ 0 < μ₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ μ₁ : ℝ, 0 < μ₁ → μ₁ ≤ μ₀ →
    ∃ μ : ℝ, 0 < μ ∧ μ < μ₁ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        (∃ i, cycleGraph n ⊑ c i) ∨
        (∃ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) ∧
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ))) ∨
        (∃ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) ∧
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (1, {0, 1}, {2}), (2, {0, 1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ))) ∨
        (∃ f : Fin (2 * n) → Fin 4,
          (let a : Fin 4 → ℝ := (fun j => Nat.card {v // f v = j});
            (1 - 4 / 5 * μ) * n / 2 ≤ min (a 0) (min (a 1) (a 2)) ∧ μ * n / 2 ≤ a 3 ∧
            max (a 1) (max (a 2) (a 3)) + μ * n / 2 ≤ a 0 ∧ a 0 + a 3 ≤ (1 + 3 / 10 * μ) * n) ∧
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - δ) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)))

theorem main : H1 → H2 → H3 → H4 → (∀ᶠ n : ℕ in Filter.atTop, Even n → SimpleGraph.multicolourRamsey (SimpleGraph.cycleGraph n) 3 = 2 * n) := by
  intro h1 h2 h3 h4
  obtain ⟨a1, ha1, h1⟩ := h1
  obtain ⟨a2, ha2, h2⟩ := h2
  obtain ⟨u3, hu3, h3⟩ := h3
  obtain ⟨a4, u4, ha4, hu4, h4⟩ := h4
  have hα : 0 < min (min a1 a2) a4 := lt_min (lt_min ha1 ha2) ha4
  obtain ⟨μ, hμ, hμ1, h4⟩ := h4 (min (min a1 a2) a4) hα (min_le_right _ _) (min u3 u4)
    (lt_min hu3 hu4) (min_le_right _ _)
  obtain ⟨δ, hδ, h3⟩ := h3 μ hμ (le_trans hμ1.le (min_le_left _ _))
  have e1 := h1 (min (min a1 a2) a4) hα (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := h2 (min (min a1 a2) a4) hα (le_trans (min_le_left _ _) (min_le_right _ _))
  have e4 := h4 δ hδ
  filter_upwards [e1, e2, h3, e4, eventually_ge_atTop 4] with n h1n h2n h3n h4n hn4 hev
  have up : ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
      (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i := by
    intro c hc
    rcases h4n hev c hc with h | ⟨f, hs, hd⟩ | ⟨f, hs, hd⟩ | ⟨f, hs, hd⟩
    · exact h
    · exact h1n hev c hc f hs hd
    · exact h2n hev c hc f hs hd
    · exact h3n hev δ hδ le_rfl c hc f hs hd
  unfold multicolourRamsey
  apply le_antisymm
  · exact Nat.sInf_le up
  · refine le_csInf ⟨2 * n, up⟩ ?_
    intro N hN
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := hev
    obtain ⟨c, hc, hno⟩ := rc4_lower (r - 1) (by omega) N (by omega)
      (fun v => if v < r - 1 then 0 else if v < 2 * (r - 1) then 1 else
        if v < 3 * (r - 1) then 2 else if v < 4 * (r - 1) then 3 else v - 4 * (r - 1) + 4)
      (fun _ => rfl)
      (fun s t => if s = 6 ∨ t = 6 then 2 else
        if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else
        if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2)
      (fun _ _ => rfl)
    obtain ⟨i, hi⟩ := hN c hc
    have hn : n = 2 * (r - 1) + 2 := by omega
    rw [hn] at hi
    exact hno i hi

end OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1

end WholeModule70


/- Source module: EC1Cleaning.lean -/
section WholeModule71
/-!
# Finite cleaning helpers for balanced EC1

The density-to-degree estimate follows the elementary hole-counting argument
used in PR14987 by @tgg6956g2z-bot. The simultaneous four-block cleaning and
two-endpoint deletion lemmas are independent finite statements.
-/

open SimpleGraph Finset

namespace EC1Cleaning

theorem bad_card_le_of_hole_sum {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (d : ℕ)
    (hsum : ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d * d) :
    (X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)).card ≤ d := by
  classical
  let bad := X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)
  have hlow : bad.card * (d + 1) ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card := by
    calc
      bad.card * (d + 1) = ∑ _x ∈ bad, (d + 1) := by simp
      _ ≤ ∑ x ∈ bad, (Y.filter (fun y => ¬ G.Adj x y)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change bad.card ≤ d
  by_contra! h
  have hle : (d + 1) * (d + 1) ≤ d * d :=
    (Nat.mul_le_mul_right (d + 1) h).trans (hlow.trans hsum)
  nlinarith only [hle]

theorem bad_card_le_of_dense {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (d : ℕ) (α : ℝ)
    (hα : α * (X.card : ℝ) * (Y.card : ℝ) ≤ (d : ℝ) * d)
    (hdense : (1 - α) * (X.card : ℝ) * (Y.card : ℝ) ≤
      ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) :
    (X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)).card ≤ d := by
  apply bad_card_le_of_hole_sum
  have hpart : ∀ x ∈ X,
      (Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card = Y.card :=
    fun x _ => Finset.card_filter_add_card_filter_not (G.Adj x)
  have hsum_nat : (∑ x ∈ X, (Y.filter (G.Adj x)).card) +
      (∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card) = X.card * Y.card := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x ∈ X, ((Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card)
          = ∑ _x ∈ X, Y.card := Finset.sum_congr rfl hpart
      _ = X.card * Y.card := by simp
  have hsum_real : (∑ x ∈ X, ((Y.filter (fun y => ¬ G.Adj x y)).card : ℝ)) ≤
      (d : ℝ) * d := by
    have h : ((∑ x ∈ X, (Y.filter (G.Adj x)).card : ℕ) : ℝ) +
        ((∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card : ℕ) : ℝ) =
        (X.card : ℝ) * Y.card := by exact_mod_cast hsum_nat
    push_cast at h
    nlinarith
  exact_mod_cast hsum_real

theorem four_block_degree_cleaning {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (κ : Fin 4 → Fin 4 → Fin 3) (W : Fin 4 → Finset V) (d : ℕ)
    (hbad : ∀ i j, i ≠ j →
      ((W i).filter (fun x => d < ((W j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card)).card ≤ d) :
    ∃ K : Fin 4 → Finset V,
      (∀ i, K i ⊆ W i) ∧
      (∀ i, (W i).card ≤ (K i).card + 3 * d) ∧
      (∀ i j, i ≠ j → ∀ x ∈ K i,
        ((K j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card ≤ d) := by
  classical
  let bad (i j : Fin 4) :=
    (W i).filter (fun x => d < ((W j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card)
  let B (i : Fin 4) := (univ.erase i).biUnion (bad i)
  let K (i : Fin 4) := W i \ B i
  have hKW (i) : K i ⊆ W i := sdiff_subset
  have hBW (i) : B i ⊆ W i := by
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  have hBcard (i : Fin 4) : (B i).card ≤ 3 * d := by
    calc
      (B i).card ≤ ∑ j ∈ univ.erase i, (bad i j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ univ.erase i, d := by
        apply sum_le_sum
        intro j hj
        exact hbad i j (Ne.symm (mem_erase.mp hj).1)
      _ = 3 * d := by simp
  refine ⟨K, hKW, ?_, ?_⟩
  · intro i
    have h := card_sdiff_add_card_eq_card (hBW i)
    change (K i).card + (B i).card = (W i).card at h
    have hb := hBcard i
    omega
  · intro i j hij x hx
    have hmiss : ((W j).filter (fun y => ¬ (c (κ i j)).Adj x y)).card ≤ d := by
      by_contra! h
      apply (mem_sdiff.mp hx).2
      exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩,
        mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩⟩
    exact (card_le_card (filter_subset_filter _ (hKW j))).trans hmiss

/-- If no two cross edges have distinct endpoints on both sides, deleting the
endpoints of one edge removes every cross edge. This deliberately uses two
vertices rather than the sharper one-vertex star conclusion. -/
theorem two_vertex_cover_of_no_disjoint_cross_edges {V : Type*} [DecidableEq V]
    (X Y : Finset V) (R : V → V → Prop)
    (hno : ∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X, ∀ y' ∈ Y,
      R x y → R x' y' → x = x' ∨ y = y') :
    ∃ S : Finset V, S ⊆ X ∪ Y ∧ S.card ≤ 2 ∧
      ∀ x ∈ X \ S, ∀ y ∈ Y \ S, ¬ R x y := by
  classical
  by_cases hedge : ∃ x ∈ X, ∃ y ∈ Y, R x y
  · obtain ⟨a, ha, b, hb, hab⟩ := hedge
    refine ⟨{a, b}, ?_, ?_, ?_⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_union_left _ ha
      · exact mem_union_right _ hb
    · have h := card_insert_le a ({b} : Finset V)
      simpa using h
    · intro x hx y hy hxy
      rcases hno x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 a ha b hb hxy hab with h | h
      · exact (mem_sdiff.mp hx).2 (by simp [h])
      · exact (mem_sdiff.mp hy).2 (by simp [h])
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro x hx y hy hxy
    exact hedge ⟨x, (mem_sdiff.mp hx).1, y, (mem_sdiff.mp hy).1, hxy⟩


end EC1Cleaning

end WholeModule71


/- Source module: FourBlockPathSupport.lean -/
section WholeModule72
/- Reused verbatim from LeftToSolve note55332 by @abduljaleel,
2026-11-27T22:27:57Z, for Erdos556 large even cycle problem. -/

open SimpleGraph

theorem cycle_of_internal_path_and_complete_join {V : Type*} (G : SimpleGraph V)
    {m s : ℕ} (hm : 2 ≤ m) (hs : s < m)
    (p : Fin (m+s) ↪ V) (q : Fin (m-s) ↪ V)
    (hdisj : ∀ i j, p i ≠ q j) (hcross : ∀ i j, G.Adj (p i) (q j))
    (hpath : ∀ i j : Fin (m+s), j.val = i.val + 1 → j.val ≤ 2*s → G.Adj (p i) (p j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let inA (i : Fin (2*m)) : Prop := i.val < 2*s ∨ i.val % 2 = 0
  let ai (i : Fin (2*m)) : Fin (m+s) :=
    ⟨if i.val < 2*s then i.val else s+i.val/2, by
      have := i.isLt
      split <;> omega⟩
  let bi (i : Fin (2*m)) : Fin (m-s) := ⟨i.val/2-s, by have := i.isLt; omega⟩
  let f (i : Fin (2*m)) : V := if inA i then p (ai i) else q (bi i)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : inA a <;> by_cases hb : inA b
    · have he := congrArg Fin.val (p.injective
        (by simpa only [f, if_pos ha, if_pos hb] using hab : p (ai a) = p (ai b)))
      dsimp only [ai] at he
      dsimp only [inA] at ha hb
      apply Fin.ext
      split at he <;> split at he <;> omega
    · exact (hdisj _ _ (by simpa only [f, if_pos ha, if_neg hb] using hab)).elim
    · exact (hdisj _ _ (by simpa only [f, if_neg ha, if_pos hb] using hab.symm)).elim
    · have he := congrArg Fin.val (q.injective
        (by simpa only [f, if_neg ha, if_neg hb] using hab : q (bi a) = q (bi b)))
      dsimp only [inA] at ha hb
      dsimp only [bi] at he
      exact Fin.ext (by omega)
  have step (a b : Fin (2*m)) (hz : (b-a).val = 1) : G.Adj (f a) (f b) := by
    have hsize := a.isLt
    have hbsize := b.isLt
    rw [Fin.val_sub] at hz
    have hab : b.val = a.val+1 ∨ (a.val+1 = 2*m ∧ b.val = 0) := by
      by_cases hle : a.val ≤ b.val
      · rw [show 2*m-a.val+b.val = 2*m+(b.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inr (by omega)
    by_cases ha : inA a <;> by_cases hb : inA b
    · simp only [f, if_pos ha, if_pos hb]
      dsimp only [inA] at ha hb
      apply hpath <;> dsimp only [ai]
      · split <;> split <;> omega
      · split <;> omega
    · simpa only [f, if_pos ha, if_neg hb] using hcross (ai a) (bi b)
    · simpa only [f, if_neg ha, if_pos hb] using (hcross (ai b) (bi a)).symm
    · dsimp only [inA] at ha hb
      omega
  let hom : cycleGraph (2*m) →g G := ⟨f, by
    intro a b hab
    rcases cycleGraph_adj'.mp hab with h | h
    · exact (step b a h).symm
    · exact step a b h⟩
  exact ⟨⟨hom, hinj⟩⟩

namespace FourBlockPaths

open SimpleGraph

/-- Extend a finite embedding while preserving its original initial segment. -/
theorem extend_fin_embedding {A : Type*} [Fintype A] {k l : ℕ}
    (hkl : k ≤ l) (f : Fin k ↪ A) (hsize : l ≤ Fintype.card A) :
    ∃ g : Fin l ↪ A, ∀ i : Fin k, g (Fin.castLE hkl i) = f i := by
  classical
  revert hsize
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _
    exact ⟨f, fun _ => rfl⟩
  | succ n hkn ih =>
    intro hsize
    obtain ⟨g, hg⟩ := ih (by omega)
    have hnot : ¬ Function.Surjective g := by
      intro h
      have hb := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at hb
      omega
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ Set.range g := by
      simpa only [Function.Surjective, Set.mem_range, not_forall, not_exists] using hnot
    refine ⟨Fin.Embedding.snoc g hx, ?_⟩
    intro i
    change Fin.Embedding.snoc g hx (Fin.castLE hkn i).castSucc = f i
    rw [Fin.Embedding.snoc_castSucc, hg]

/-- A path of at least `2*s` edges in `A` combines with a complete join to `B`.
The first `2*s+1` path vertices are retained and the embedding is filled by unused vertices of `A`.
The final splice is the lemma from @abduljaleel's note55332. -/
theorem cycle_of_path_and_complete_join {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) {m s : ℕ}
    (hm : 2 ≤ m) (hs : s < m) (hA : m + s ≤ A.card) (hB : m - s ≤ B.card)
    (hdisj : Disjoint A B) (hcross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {u v : A} (p : (G.induce (A : Set V)).Walk u v)
    (hp : p.IsPath) (hlen : 2 * s ≤ p.length) : cycleGraph (2 * m) ⊑ G := by
  classical
  let path : Fin (2 * s + 1) ↪ A :=
    ⟨fun i => p.getVert i.val, fun i j hij => Fin.ext
      (hp.getVert_injOn (by show i.val ≤ p.length; have := i.isLt; omega)
        (by show j.val ≤ p.length; have := j.isLt; omega) hij)⟩
  have hinit : 2 * s + 1 ≤ m + s := by omega
  obtain ⟨g, hg⟩ := extend_fin_embedding hinit path (by simpa using hA)
  obtain ⟨h⟩ : Nonempty (Fin (m - s) ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hB)
  let p' : Fin (m + s) ↪ V := ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective⟩
  let q' : Fin (m - s) ↪ V := ⟨fun i => (h i).val, Subtype.val_injective.comp h.injective⟩
  have initial (i : Fin (m + s)) (hi : i.val ≤ 2 * s) :
      p' i = (p.getVert i.val).val := by
    have he := congrArg Subtype.val (hg ⟨i.val, by omega⟩)
    exact he
  refine cycle_of_internal_path_and_complete_join G hm hs p' q' ?_ ?_ ?_
  · intro i j he
    apply Finset.disjoint_left.mp hdisj (g i).property
    change p' i ∈ B
    rw [he]
    exact (h j).property
  · intro i j
    exact hcross _ (g i).property _ (h j).property
  · intro i j hij hj
    rw [initial i (by omega), initial j hj, hij]
    exact p.adj_getVert_succ (by omega)

end FourBlockPaths

end WholeModule72


/- Source module: EC1DensePaths.lean -/
section WholeModule73
/-!
# Prescribed-endpoint paths in dense bipartite pairs

These finite path embeddings are intended for the EC1 cleaning argument.
Their vertices lie in the two specified sets, and their exact endpoints and
lengths allow them to be concatenated by the path-unit cycle constructor.
-/

open Finset SimpleGraph

namespace EC1DensePaths

theorem exists_embedding_first_last {V : Type*} [DecidableEq V]
    (X : Finset V) {r : ℕ} (hr : 1 ≤ r) (hX : r + 1 ≤ X.card)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ x : Fin (r + 1) ↪ V,
      (∀ i, x i ∈ X) ∧ x 0 = a ∧ x (Fin.last r) = b := by
  classical
  let e₂ : Fin 2 ↪ X :=
    ⟨fun i => if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨e, he⟩ := FourBlockPaths.extend_fin_embedding
    (show 2 ≤ r + 1 by omega) e₂ (by simpa using hX)
  have he0 : (e 0).val = a := by
    have h := congrArg (fun z : X => z.val) (he (0 : Fin 2))
    change (e ⟨0, by omega⟩).val = a at h
    exact h
  have he1 : (e 1).val = b := by
    have h := congrArg (fun z : X => z.val) (he (1 : Fin 2))
    change (e ⟨1, by omega⟩).val = b at h
    have hone : (1 : Fin (r + 1)) = ⟨1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hone]
    exact h
  let σ := Equiv.swap (1 : Fin (r + 1)) (Fin.last r)
  let x : Fin (r + 1) ↪ V :=
    ⟨fun i => (e (σ i)).val, Subtype.val_injective.comp (e.injective.comp σ.injective)⟩
  have h01 : (0 : Fin (r + 1)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one'] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h0last : (0 : Fin (r + 1)) ≠ Fin.last r := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  refine ⟨x, fun i => (e (σ i)).property, ?_, ?_⟩
  · change (e (Equiv.swap 1 (Fin.last r) 0)).val = a
    rw [Equiv.swap_apply_of_ne_of_ne h01 h0last]
    exact he0
  · change (e (Equiv.swap 1 (Fin.last r) (Fin.last r))).val = b
    rw [Equiv.swap_apply_right]
    exact he1

theorem even_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {r d : ℕ}
    (hr : 1 ≤ r) (hX : r + 1 ≤ X.card) (hY : r + 2 * d ≤ Y.card)
    (hXY : Disjoint X Y)
    (hholes : ∀ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ p : Fin (2 * r + 1) ↪ V,
      p 0 = a ∧ p (Fin.last (2 * r)) = b ∧
      (∀ i : Fin (2 * r), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ X ∪ Y) := by
  classical
  obtain ⟨x, hxX, hxa, hxb⟩ := exists_embedding_first_last X hr hX ha hb hab
  let t (i : Fin r) := Y.filter (fun y => G.Adj (x i.castSucc) y ∧ G.Adj (x i.succ) y)
  have hrow (i : Fin r) : r ≤ (t i).card := by
    let L := Y.filter (fun y => ¬ G.Adj (x i.castSucc) y)
    let R := Y.filter (fun y => ¬ G.Adj (x i.succ) y)
    have hL : L.card ≤ d := hholes _ (hxX _)
    have hR : R.card ≤ d := hholes _ (hxX _)
    have hsub : Y ⊆ t i ∪ (L ∪ R) := by
      intro y hy
      by_cases h1 : G.Adj (x i.castSucc) y
      · by_cases h2 : G.Adj (x i.succ) y
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, h1, h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hy, h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hy, h1⟩))
    have hc := (card_le_card hsub).trans (card_union_le ..)
    have hc' := card_union_le L R
    omega
  have hall : ∀ s : Finset (Fin r), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have hs : s.card ≤ r := by simpa using card_le_univ s
    have ht : (t i).card ≤ (s.biUnion t).card :=
      card_le_card (fun y hy => mem_biUnion.mpr ⟨i, hi, hy⟩)
    exact hs.trans ((hrow i).trans ht)
  obtain ⟨y, hy, hyt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have hyY (i) : y i ∈ Y := (mem_filter.mp (hyt i)).1
  have hxy (i : Fin (r + 1)) (j : Fin r) : x i ≠ y j := by
    intro h
    exact Finset.disjoint_left.mp hXY (hxX i) (h.symm ▸ hyY j)
  let f (i : Fin (2 * r + 1)) : V :=
    if h : i.val % 2 = 0 then
      x ⟨i.val / 2, by have := i.isLt; omega⟩
    else
      y ⟨i.val / 2, by have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split at hij <;> split at hij
    · have h := congrArg Fin.val (x.injective hij)
      change i.val / 2 = j.val / 2 at h
      exact Fin.ext (by omega)
    · exact (hxy _ _ hij).elim
    · exact (hxy _ _ hij.symm).elim
    · have h := congrArg Fin.val (hy hij)
      change i.val / 2 = j.val / 2 at h
      exact Fin.ext (by omega)
  refine ⟨⟨f, hf⟩, ?_, ?_, ?_, ?_⟩
  · change f 0 = a
    simpa [f] using hxa
  · change f (Fin.last (2 * r)) = b
    simp only [f, Fin.val_last, Nat.mul_mod_right, dite_true]
    convert hxb using 1
    congr 1
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  · intro i
    change G.Adj (f i.castSucc) (f i.succ)
    by_cases h0 : i.val % 2 = 0
    · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
      simp only [f, Fin.val_castSucc, Fin.val_succ, dif_pos h0, dif_neg h1]
      have hi : i.val / 2 < r := by have := i.isLt; omega
      have h := (mem_filter.mp (hyt ⟨i.val / 2, hi⟩)).2.1
      convert h using 1 <;> congr 1 <;> apply Fin.ext <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · have h1 : (i.val + 1) % 2 = 0 := by omega
      simp only [f, Fin.val_castSucc, Fin.val_succ, dif_neg h0, dif_pos h1]
      have hi : i.val / 2 < r := by have := i.isLt; omega
      have h := (mem_filter.mp (hyt ⟨i.val / 2, hi⟩)).2.2.symm
      convert h using 1 <;> congr 1 <;> apply Fin.ext <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · intro i
    change f i ∈ X ∪ Y
    dsimp only [f]
    split
    · exact mem_union_left _ (hxX _)
    · exact mem_union_right _ (hyY _)


end EC1DensePaths

end WholeModule73


/- Source module: MatchingSplice.lean -/
section WholeModule74
/-!
Cycle construction for a cyclic sequence of singleton and two-vertex path segments.
New proof for the EC3 matching-absorption step of Erdos556, developed by @fqlx.
-/

open SimpleGraph Finset

namespace MatchingSplice

theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b)
    (x z : Fin b ↪ V) (y : Fin b → V)
    (hy : ∀ i j, i.val < k → j.val < k → y i = y j → i = j)
    (hxy : ∀ i j, j.val < k → x i ≠ y j)
    (hxz : ∀ i j, x i ≠ z j)
    (hyz : ∀ i j, i.val < k → y i ≠ z j)
    (hmatch : ∀ i, i.val < k → G.Adj (x i) (y i))
    (hsingle : ∀ i, k ≤ i.val → G.Adj (x i) (z i))
    (hdouble : ∀ i, i.val < k → G.Adj (y i) (z i))
    (hnext : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  classical
  let ix (a : Fin (2*b+k)) : Fin b :=
    ⟨if a.val < 3*k then a.val / 3 else k + (a.val - 3*k) / 2, by
      have := a.isLt
      split <;> omega⟩
  let isX (a : Fin (2*b+k)) : Prop :=
    (a.val < 3*k ∧ a.val % 3 = 0) ∨
      (3*k ≤ a.val ∧ (a.val - 3*k) % 2 = 0)
  let isY (a : Fin (2*b+k)) : Prop := a.val < 3*k ∧ a.val % 3 = 1
  let f (a : Fin (2*b+k)) : V :=
    if isX a then x (ix a) else if isY a then y (ix a) else z (ix a)
  have xrep (a) (ha : isX a) :
      (a.val = 3 * (ix a).val ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX] at *
    split <;> omega
  have yrep (a) (ha : isY a) :
      a.val = 3 * (ix a).val + 1 ∧ (ix a).val < k := by
    dsimp only [ix, isY] at *
    split <;> omega
  have zrep (a) (ha : ¬ isX a) (ha' : ¬ isY a) :
      (a.val = 3 * (ix a).val + 2 ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k + 1 ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX, isY] at *
    split <;> omega
  have hinj : Function.Injective f := by
    intro a c hac
    by_cases ha : isX a
    · by_cases hc : isX c
      · have he := congrArg Fin.val (x.injective (by simpa only [f, if_pos ha, if_pos hc] using hac))
        have ha' := xrep a ha
        have hc' := xrep c hc
        apply Fin.ext
        omega
      · by_cases hcy : isY c
        · exact (hxy _ _ (yrep c hcy).2 (by simpa only [f, if_pos ha, if_neg hc, if_pos hcy] using hac)).elim
        · exact (hxz _ _ (by simpa only [f, if_pos ha, if_neg hc, if_neg hcy] using hac)).elim
    · by_cases hay : isY a
      · by_cases hc : isX c
        · exact (hxy _ _ (yrep a hay).2 (by simpa only [f, if_neg ha, if_pos hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · have he := congrArg Fin.val (hy (ix a) (ix c) (yrep a hay).2 (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_pos hcy] using hac))
            have ha' := yrep a hay
            have hc' := yrep c hcy
            exact Fin.ext (by omega)
          · exact (hyz _ _ (yrep a hay).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy] using hac)).elim
      · by_cases hc : isX c
        · exact (hxz _ _ (by simpa only [f, if_neg ha, if_neg hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · exact (hyz _ _ (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_pos hcy] using hac.symm)).elim
          · have he := congrArg Fin.val (z.injective
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_neg hcy] using hac))
            have ha' := zrep a ha hay
            have hc' := zrep c hc hcy
            apply Fin.ext
            omega
  have rotval (i : Fin b) : (finRotate b i).val = (i.val+1)%b := by
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b)]
  have step (a c : Fin (2*b+k)) (hstep : (c-a).val = 1) : G.Adj (f a) (f c) := by
    have haLt := a.isLt
    have hcLt := c.isLt
    have hiaLt := (ix a).isLt
    have hicLt := (ix c).isLt
    rw [Fin.val_sub] at hstep
    have hac : c.val = a.val+1 ∨ (a.val+1 = 2*b+k ∧ c.val=0) := by
      by_cases hle : a.val ≤ c.val
      · rw [show 2*b+k-a.val+c.val = (2*b+k)+(c.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inr (by omega)
    by_cases ha : isX a
    · have har := xrep a ha
      have hc : ¬ isX c := by
        intro h
        have hcr := xrep c h
        omega
      by_cases hcy : isY c
      · have hcr := yrep c hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_pos ha, if_neg hc, if_pos hcy, he] using hmatch (ix c) hcr.2
      · have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        have hi : k ≤ (ix c).val := by omega
        simpa only [f, if_pos ha, if_neg hc, if_neg hcy, he] using hsingle (ix c) hi
    · by_cases hay : isY a
      · have har := yrep a hay
        have hc : ¬ isX c := by
          intro h
          have hcr := xrep c h
          omega
        have hcy : ¬ isY c := by
          intro h
          have hcr := yrep c h
          omega
        have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy, ← he] using hdouble (ix a) har.2
      · have har := zrep a ha hay
        have hc : isX c := by
          by_contra hn
          by_cases hyc : isY c
          · have hcr := yrep c hyc
            omega
          · have hcr := zrep c hn hyc
            omega
        have hcr := xrep c hc
        have he : finRotate b (ix a) = ix c := by
          apply Fin.ext
          rw [rotval]
          by_cases hlast : (ix a).val+1=b
          · rw [hlast, Nat.mod_self]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simpa only [f, if_neg ha, if_neg hay, if_pos hc, he] using hnext (ix a)
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a c hac
  rcases cycleGraph_adj'.mp hac with h | h
  · exact (step c a h).symm
  · exact step a c h

end MatchingSplice

end WholeModule74


/- Source module: EC1PathUnits.lean -/
section WholeModule75
/-!
# Disjoint path units for the EC1 part of Erdős 556

New proofs developed by @fqlx.  The cyclic finite-vertex construction generalizes
`MatchingSplice.cycle_of_slots`, replacing its short slots by arbitrary nonempty
paths.  This module uses only pinned Mathlib and separately checked local graph
lemmas; it does not assume an Erdős 556 reduction hypothesis.
-/

open SimpleGraph Finset

namespace EC1PathUnits

/-- Concatenate a cyclic sequence of disjoint, nonempty path units.  Singleton
units are allowed.  The only edges needed between units join each last vertex
to the first vertex of the next unit. -/
theorem cycle_of_path_units {V : Type*} (G : SimpleGraph V)
    {r : ℕ} (L : Fin r → ℕ)
    (v : (i : Fin r) → Fin (L i + 1) → V)
    (hsize : 3 ≤ ∑ i, (L i + 1))
    (hinj : Function.Injective (fun a : (i : Fin r) × Fin (L i + 1) => v a.1 a.2))
    (hpath : ∀ i (j : Fin (L i)),
      G.Adj (v i j.castSucc) (v i j.succ))
    (hjoin : ∀ i,
      G.Adj (v i (Fin.last (L i))) (v (finRotate r i) 0)) :
    cycleGraph (∑ i, (L i + 1)) ⊑ G := by
  classical
  cases r with
  | zero => simp at hsize
  | succ r =>
    let N := ∑ i : Fin (r+1), (L i+1)
    let e : ((i : Fin (r+1)) × Fin (L i+1)) ≃ Fin N := finSigmaFinEquiv
    let f (a : Fin N) : V := v (e.symm a).1 (e.symm a).2
    have ev (i : Fin (r+1)) (j : Fin (L i+1)) :
        (e ⟨i,j⟩).val = (∑ k : Fin i.val, (L (Fin.castLE i.isLt.le k)+1)) + j.val := by
      exact finSigmaFinEquiv_apply (n := fun i => L i+1) ⟨i,j⟩
    have f_e (i : Fin (r+1)) (j : Fin (L i+1)) : f (e ⟨i,j⟩) = v i j := by
      exact congrArg (fun a : (i : Fin (r+1)) × Fin (L i+1) => v a.1 a.2)
        (e.symm_apply_apply ⟨i,j⟩)
    have rot (a : Fin N) : (finRotate N a).val = (a.val+1)%N := by
      rw [finRotate_apply]
      simp [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [N]; omega : 1 < N)]
    have inner (i : Fin (r+1)) (j : Fin (L i)) :
        finRotate N (e ⟨i,j.castSucc⟩) = e ⟨i,j.succ⟩ := by
      apply Fin.ext
      rw [rot, ev, ev]
      have hlt := (e ⟨i,j.succ⟩).isLt
      rw [ev] at hlt
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have boundary (i : Fin (r+1)) :
        finRotate N (e ⟨i,Fin.last (L i)⟩) =
          e ⟨finRotate (r+1) i,0⟩ := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · apply Fin.ext
        rw [rot, ev, finRotate_last, ev]
        simp only [Fin.val_last, Fin.val_zero, Fin.sum_univ_zero, zero_add, add_zero]
        have hN : N = (∑ k : Fin r, (L k.castSucc+1)) + (L (Fin.last r)+1) := by
          exact Fin.sum_univ_castSucc _
        change ((∑ k : Fin r, (L k.castSucc+1)) + L (Fin.last r) + 1) % N = 0
        have hlast : (∑ k : Fin r, (L k.castSucc+1)) + L (Fin.last r) + 1 = N := by omega
        rw [hlast, Nat.mod_self]
      · have hrot : finRotate (r+1) j.castSucc = j.succ := by
          exact finRotate_of_lt j.isLt
        apply Fin.ext
        rw [rot, ev, hrot, ev]
        simp only [Fin.val_last, Fin.val_zero, add_zero]
        have hp : (∑ k : Fin j.succ.val,
            (L (Fin.castLE j.succ.isLt.le k)+1)) =
            (∑ k : Fin j.castSucc.val,
              (L (Fin.castLE j.castSucc.isLt.le k)+1)) + (L j.castSucc+1) := by
          change (∑ k : Fin (j.val+1), (L (Fin.castLE j.succ.isLt.le k)+1)) = _
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hp]
        have hlt := (e ⟨j.succ,0⟩).isLt
        rw [ev] at hlt
        simp only [Fin.val_zero, add_zero, hp] at hlt
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have next (a : Fin N) : G.Adj (f a) (f (finRotate N a)) := by
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [boundary, f_e, f_e]
        exact hjoin i
      · rw [inner, f_e, f_e]
        exact hpath i k
    have hf : Function.Injective f := hinj.comp e.symm.injective
    have step (a c : Fin N) (hstep : (c-a).val=1) : G.Adj (f a) (f c) := by
      have ha := a.isLt
      have hc := c.isLt
      rw [Fin.val_sub] at hstep
      have he : c=finRotate N a := by
        apply Fin.ext
        rw [rot]
        by_cases hle : a.val≤ c.val
        · rw [show N-a.val+c.val=N+(c.val-a.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hstep
          have hlast : a.val+1=N := by omega
          rw [hlast, Nat.mod_self]
          omega
      rw [he]
      exact next a
    refine ⟨⟨⟨f,?_⟩,hf⟩⟩
    intro a c hac
    rcases cycleGraph_adj'.mp hac with h|h
    · exact (step c a h).symm
    · exact step a c h

end EC1PathUnits

end WholeModule75


/- Source module: EC1CrossEdges.lean -/
section WholeModule76
/-!
# Wrong-color cross edges force a cycle in balanced EC1 cores

Two disjoint cross edges connect two prescribed-endpoint paths in disjoint
dense pairs. The generic path-unit theorem supplies the exact cycle embedding.
-/

open Finset SimpleGraph

namespace EC1CrossEdges

theorem cycle_of_two_paths {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k l : ℕ}
    (p : Fin (k + 1) ↪ V) (q : Fin (l + 1) ↪ V)
    (hsize : 3 ≤ k + l + 2)
    (hdisj : ∀ i j, p i ≠ q j)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ))
    (hjoin₀ : G.Adj (p (Fin.last k)) (q 0))
    (hjoin₁ : G.Adj (q (Fin.last l)) (p 0)) :
    cycleGraph (k + l + 2) ⊑ G := by
  let L : Fin 2 → ℕ := ![k, l]
  let v : (i : Fin 2) → Fin (L i + 1) → V :=
    Fin.cases (fun j => p j)
      (fun i => Fin.cases (fun j => q j) (fun j => Fin.elim0 j) i)
  have hcount : (∑ i : Fin 2, (L i + 1)) = k + l + 2 := by
    simp only [Fin.sum_univ_two, L, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hinj : Function.Injective (fun a : (i : Fin 2) × Fin (L i + 1) => v a.1 a.2) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    fin_cases i <;> fin_cases j
    · change p a = p b at h
      have hab := p.injective h
      subst b
      rfl
    · change p a = q b at h
      exact (hdisj a b h).elim
    · change q a = p b at h
      exact (hdisj b a h.symm).elim
    · change q a = q b at h
      have hab := q.injective h
      subst b
      rfl
  have hpath : ∀ i (j : Fin (L i)), G.Adj (v i j.castSucc) (v i j.succ) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  have hjoin : ∀ i, G.Adj (v i (Fin.last (L i))) (v (finRotate 2 i) 0) := by
    intro i
    fin_cases i
    · exact hjoin₀
    · exact hjoin₁
  have hc := EC1PathUnits.cycle_of_path_units G L v (by omega) hinj hpath hjoin
  rw [hcount] at hc
  exact hc

theorem cycle_of_two_cross_edges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) {r s d : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hA : r + 1 ≤ A.card) (hB : r + 2 * d ≤ B.card)
    (hC : s + 1 ≤ C.card) (hD : s + 2 * d ≤ D.card)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hcomponents : Disjoint (A ∪ B) (C ∪ D))
    (hABholes : ∀ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card ≤ d)
    (hCDholes : ∀ c ∈ C, (D.filter (fun z => ¬ G.Adj c z)).card ≤ d)
    {a₁ a₂ c₁ c₂ : V}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hneA : a₁ ≠ a₂) (hneC : c₁ ≠ c₂)
    (he₁ : G.Adj a₁ c₁) (he₂ : G.Adj a₂ c₂) :
    cycleGraph (2 * (r + s + 1)) ⊑ G := by
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ :=
    EC1DensePaths.even_path G A B hr hA hB hAB hABholes ha₁ ha₂ hneA
  obtain ⟨q, hq₀, hq₁, hq, hq_mem⟩ :=
    EC1DensePaths.even_path G C D hs hC hD hCD hCDholes hc₂ hc₁ hneC.symm
  have hdisj : ∀ i j, p i ≠ q j := by
    intro i j h
    exact Finset.disjoint_left.mp hcomponents (hp_mem i) (h.symm ▸ hq_mem j)
  have hj₀ : G.Adj (p (Fin.last (2*r))) (q 0) := by
    rw [hp₁, hq₀]
    exact he₂
  have hj₁ : G.Adj (q (Fin.last (2*s))) (p 0) := by
    rw [hq₁, hp₀]
    exact he₁.symm
  convert cycle_of_two_paths G p q (by omega) hdisj hp hq hj₀ hj₁ using 1 <;> congr 1 <;> omega

theorem no_disjoint_cross_edges_of_no_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) {r s d : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hA : r + 1 ≤ A.card) (hB : r + 2 * d ≤ B.card)
    (hC : s + 1 ≤ C.card) (hD : s + 2 * d ≤ D.card)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hcomponents : Disjoint (A ∪ B) (C ∪ D))
    (hABholes : ∀ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card ≤ d)
    (hCDholes : ∀ c ∈ C, (D.filter (fun z => ¬ G.Adj c z)).card ≤ d)
    (hno : ¬ cycleGraph (2 * (r + s + 1)) ⊑ G) :
    ∀ a₁ ∈ A, ∀ c₁ ∈ C, ∀ a₂ ∈ A, ∀ c₂ ∈ C,
      G.Adj a₁ c₁ → G.Adj a₂ c₂ → a₁ = a₂ ∨ c₁ = c₂ := by
  intro a₁ ha₁ c₁ hc₁ a₂ ha₂ c₂ hc₂ he₁ he₂
  by_contra! h
  exact hno (cycle_of_two_cross_edges G A B C D hr hs hA hB hC hD hAB hCD
    hcomponents hABholes hCDholes ha₁ ha₂ hc₁ hc₂ h.1 h.2 he₁ he₂)


end EC1CrossEdges

end WholeModule76


/- Source module: EC1ExactCores.lean -/
section WholeModule77
open Finset SimpleGraph EC1Pattern

namespace EC1ExactCores

theorem delete_twenty_four {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m d : ℕ)
    (hm : 4 ≤ m)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsize : ∀ i, m / 2 + 2 * d + 2 ≤ (W i).card)
    (hholes : ∀ i j, i ≠ j → ∀ x ∈ W i,
      ((W j).filter (fun y => ¬ (c (pairColour i j)).Adj x y)).card ≤ d)
    (hcolour : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hno : ∀ k, ¬ cycleGraph (2 * m) ⊑ c k) :
    ∃ E : Finset V, E.card ≤ 24 ∧
      (∀ i, (W i).card ≤ (W i \ E).card + 24) ∧
      ∀ i j, i ≠ j → ∀ x ∈ W i \ E, ∀ y ∈ W j \ E,
        (c (pairColour i j)).Adj x y := by
  classical
  let r := m / 2
  let s := m - 1 - r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s, r]; omega
  have hs_le : s ≤ r := by dsimp [s, r]; omega
  have hrs : r + s + 1 = m := by dsimp [s, r]; omega
  have hpair (i j : Fin 4) (k : Fin 3) (hij : i ≠ j)
      (hwrong : k ≠ pairColour i j) :
      ∀ a₁ ∈ W i, ∀ b₁ ∈ W j, ∀ a₂ ∈ W i, ∀ b₂ ∈ W j,
        (c k).Adj a₁ b₁ → (c k).Adj a₂ b₂ → a₁ = a₂ ∨ b₁ = b₂ := by
    obtain ⟨hiD, hBj, hBD⟩ := different_components hij hwrong
    apply EC1CrossEdges.no_disjoint_cross_edges_of_no_cycle
      (c k) (W i) (W (partner k i)) (W j) (W (partner k j)) (d:=d) hr hs
    · have h := hsize i
      dsimp [r] at *
      omega
    · have h := hsize (partner k i)
      dsimp [r] at *
      omega
    · have h := hsize j
      dsimp [r] at *
      omega
    · have h := hsize (partner k j)
      dsimp [r] at *
      omega
    · exact hdis i (partner k i) (partner_ne k i).symm
    · exact hdis j (partner k j) (partner_ne k j).symm
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hdis i j hij, hdis i (partner k j) hiD⟩,
          disjoint_union_right.mpr
            ⟨hdis (partner k i) j hBj, hdis (partner k i) (partner k j) hBD⟩⟩
    · simpa only [partner_colour] using hholes i (partner k i) (partner_ne k i).symm
    · simpa only [partner_colour] using hholes j (partner k j) (partner_ne k j).symm
    · rw [hrs]
      exact hno k
  have hcover (p : WrongPair) :
      ∃ S : Finset V, S ⊆ W p.val.1 ∪ W p.val.2.1 ∧ S.card ≤ 2 ∧
        ∀ x ∈ W p.val.1 \ S, ∀ y ∈ W p.val.2.1 \ S, ¬ (c p.val.2.2).Adj x y := by
    exact EC1Cleaning.two_vertex_cover_of_no_disjoint_cross_edges
      (W p.val.1) (W p.val.2.1) (c p.val.2.2).Adj
      (hpair _ _ _ (ne_of_lt p.property.1) p.property.2)
  choose S hSsub hScard hSfree using hcover
  let E := univ.biUnion S
  have hSE (p : WrongPair) : S p ⊆ E :=
    fun x hx => mem_biUnion.mpr ⟨p, mem_univ _, hx⟩
  have hEcard : E.card ≤ 24 := by
    calc
      E.card ≤ ∑ p : WrongPair, (S p).card := card_biUnion_le
      _ ≤ ∑ _p : WrongPair, 2 := by
        apply sum_le_sum
        intro p _
        exact hScard p
      _ = 24 := by simp [card_wrongPair]
  refine ⟨E, hEcard, ?_, ?_⟩
  · intro i
    have hsub : W i ⊆ (W i \ E) ∪ E := by
      intro x hx
      by_cases hxE : x ∈ E
      · exact mem_union_right _ hxE
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxE⟩)
    have hc := (card_le_card hsub).trans (card_union_le ..)
    omega
  · intro i j hij x hx y hy
    have hxy : x ≠ y := by
      intro he
      exact Finset.disjoint_left.mp (hdis i j hij) (mem_sdiff.mp hx).1
        (he.symm ▸ (mem_sdiff.mp hy).1)
    obtain ⟨k, hk⟩ := hcolour x y hxy
    by_cases hgood : k = pairColour i j
    · simpa only [hgood] using hk
    · by_cases hlt : i < j
      · let p : WrongPair := ⟨(i, j, k), hlt, hgood⟩
        have hx' : x ∈ W i \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (hSE p h)⟩
        have hy' : y ∈ W j \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (hSE p h)⟩
        exact (hSfree p x hx' y hy' hk).elim
      · have hlt' : j < i := by omega
        have hwrong : k ≠ pairColour j i := by
          rw [pairColour_symm j i]
          exact hgood
        let p : WrongPair := ⟨(j, i, k), hlt', hwrong⟩
        have hx' : x ∈ W i \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (hSE p h)⟩
        have hy' : y ∈ W j \ S p :=
          mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (hSE p h)⟩
        exact (hSfree p y hy' x hx' hk.symm).elim


end EC1ExactCores

end WholeModule77


/- Source module: EC1CoreReduction.lean -/
section WholeModule78
open Finset SimpleGraph

namespace EC1CoreReduction

/-- Fixed-constant density cleaning, followed by deletion of the endpoints of
all possible wrong-color cross edges.  The global exceptional set has size
at most `errorBudget m`; the final six prescribed joins are complete. -/
theorem exact_cores {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 1000000000 ≤ m)
    (hV : Fintype.card V = 4*m)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsum : ∑ i, (W i).card = 4*m)
    (α : ℝ) (hα : α ≤ EC1Parameters.alpha0)
    (hlower : ∀ i, (1-α)*(m : ℝ) ≤ (W i).card)
    (hdense : ∀ i j, i ≠ j →
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c (EC1Pattern.pairColour i j)).Adj x)).card : ℝ))
    (hcolour : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hno : ∀ k, ¬ cycleGraph (2*m) ⊑ c k) :
    ∃ K : Fin 4 → Finset V,
      (∀ i, K i ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i, m ≤ (K i).card + EC1Parameters.errorBudget m) ∧
      (∀ i, m/2+8 ≤ (K i).card) ∧
      (univ \ univ.biUnion K).card ≤ EC1Parameters.errorBudget m ∧
      ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j,
        (c (EC1Pattern.pairColour i j)).Adj x y := by
  classical
  let d := EC1Parameters.cleaningThreshold m
  let e := EC1Parameters.errorBudget m
  have hconst := EC1Parameters.fixed_constants m hm
  have hbig : 1000*e ≤ m := hconst.2.1
  have hslack : m/2+2*d+2+e ≤ m := hconst.2.2.2.1
  have he : e = 12*d+24 := rfl
  have hupper : ∀ i, (W i).card ≤ 2*m := by
    intro i
    have hu := EC1Parameters.block_upper_nat hm hα (fun j => (W j).card) hsum hlower i
    change (W i).card ≤ m+3*d at hu
    omega
  have hbad : ∀ i j, i ≠ j →
      ((W i).filter (fun x => d < ((W j).filter
        (fun y => ¬ (c (EC1Pattern.pairColour i j)).Adj x y)).card)).card ≤ d := by
    intro i j hij
    exact EC1Cleaning.bad_card_le_of_dense (c (EC1Pattern.pairColour i j))
      (W i) (W j) d α
      (EC1Parameters.density_budget hm (hupper i) (hupper j) hα) (hdense i j hij)
  obtain ⟨L,hLW,hLcard,hLholes⟩ :=
    EC1Cleaning.four_block_degree_cleaning c EC1Pattern.pairColour W d hbad
  have hLdis : ∀ i j, i ≠ j → Disjoint (L i) (L j) :=
    fun i j hij => (hdis i j hij).mono (hLW i) (hLW j)
  have hLsize : ∀ i, m/2+2*d+2 ≤ (L i).card := by
    intro i
    have hl := hlower i
    have hd := EC1Parameters.alpha_mul_le_threshold m hm α hα
    have hc := hLcard i
    have hcR : ((W i).card : ℝ) ≤ (L i).card+3*(d : ℝ) := by exact_mod_cast hc
    have hlR : (m : ℝ) ≤ (L i).card+4*(d : ℝ) := by nlinarith
    have hlN : m ≤ (L i).card+4*d := by exact_mod_cast hlR
    omega
  obtain ⟨E,hE,hLE,hjoin⟩ := EC1ExactCores.delete_twenty_four c L m d (by omega)
    hLdis hLsize hLholes hcolour hno
  let K : Fin 4 → Finset V := fun i => L i \ E
  have hKL : ∀ i, K i ⊆ L i := fun _ => sdiff_subset
  have hKW : ∀ i, K i ⊆ W i := fun i => (hKL i).trans (hLW i)
  have hKsize : ∀ i, m ≤ (K i).card+e := by
    intro i
    apply EC1Parameters.cleaned_core_size hm hα (hlower i)
    have h1 := hLcard i
    have h2 := hLE i
    change (L i).card ≤ (K i).card+24 at h2
    change (W i).card ≤ (K i).card+3*d+24
    omega
  have hLsum : ∑ i, (W i).card ≤ (∑ i, (L i).card)+12*d := by
    calc
      ∑ i, (W i).card ≤ ∑ i, ((L i).card+3*d) := sum_le_sum (fun i _ => hLcard i)
      _ = (∑ i, (L i).card)+12*d := by rw [sum_add_distrib]; simp; omega
  have hLunion : (univ.biUnion L).card = ∑ i, (L i).card := by
    apply card_biUnion
    intro i hi j hj hij
    exact hLdis i j hij
  have hLoutside : (univ \ univ.biUnion L).card ≤ 12*d := by
    have hc := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion L))
    rw [card_univ,hV,hLunion] at hc
    rw [hsum] at hLsum
    omega
  have hsub : univ \ univ.biUnion K ⊆ (univ \ univ.biUnion L) ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hxL
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxL
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,hxE⟩⟩)
  have hKoutside : (univ \ univ.biUnion K).card ≤ e := by
    have hc := (card_le_card hsub).trans (card_union_le ..)
    omega
  refine ⟨K,hKW,?_,hKsize,?_,hKoutside,hjoin⟩
  · exact fun i j hij => (hdis i j hij).mono (hKW i) (hKW j)
  · intro i
    have h := hKsize i
    omega


end EC1CoreReduction

end WholeModule78


/- Source module: EC1OddPaths.lean -/
section WholeModule79
open Finset SimpleGraph

namespace EC1DensePaths

theorem odd_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {r d : ℕ}
    (hr : 1 ≤ r) (hX : r + 1 ≤ X.card) (hY : r + 2 * d + 1 ≤ Y.card)
    (hXY : Disjoint X Y)
    (hholes : ∀ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    {a b : V} (ha : a ∈ X) (hb : b ∈ Y)
    (hbdeg : 2 ≤ (X.filter (G.Adj b)).card) :
    ∃ p : Fin (2 * r + 2) ↪ V,
      p 0 = a ∧ p (Fin.last (2 * r + 1)) = b ∧
      (∀ i : Fin (2 * r + 1), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ X ∪ Y) := by
  classical
  obtain ⟨w, hw, hwa⟩ := Finset.exists_mem_ne (by omega : 1 < (X.filter (G.Adj b)).card) a
  have hwX : w ∈ X := (mem_filter.mp hw).1
  have hwb : G.Adj w b := (mem_filter.mp hw).2.symm
  have hY' : r + 2 * d ≤ (Y.erase b).card := by
    have hc := card_erase_add_one hb
    omega
  have hholes' : ∀ x ∈ X, ((Y.erase b).filter (fun y => ¬ G.Adj x y)).card ≤ d := by
    intro x hx
    exact (card_le_card (filter_subset_filter _ (erase_subset b Y))).trans (hholes x hx)
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ :=
    even_path G X (Y.erase b) hr hX hY' (hXY.mono_right (erase_subset b Y))
      hholes' ha hwX hwa.symm
  have hbnot : b ∉ Set.range p := by
    rintro ⟨i, hi⟩
    have h := hp_mem i
    rw [hi] at h
    rcases mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hXY h hb
    · exact (mem_erase.mp h).1 rfl
  let p' : Fin (2 * r + 2) ↪ V := Fin.Embedding.snoc p hbnot
  refine ⟨p', ?_, ?_, ?_, ?_⟩
  · change Fin.Embedding.snoc p hbnot (Fin.castSucc (0 : Fin (2 * r + 1))) = a
    rw [Fin.Embedding.snoc_castSucc]
    exact hp₀
  · exact Fin.Embedding.snoc_last
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change G.Adj (p' (Fin.last (2 * r)).castSucc) (p' (Fin.last (2 * r + 1)))
      rw [show p' = Fin.Embedding.snoc p hbnot from rfl,
        Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hp₁]
      exact hwb
    · change G.Adj (p' j.castSucc.castSucc) (p' j.succ.castSucc)
      simpa only [p', Fin.Embedding.snoc_castSucc] using hp j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show p' = Fin.Embedding.snoc p hbnot from rfl, Fin.Embedding.snoc_last]
      exact mem_union_right _ hb
    · rw [show p' = Fin.Embedding.snoc p hbnot from rfl, Fin.Embedding.snoc_castSucc]
      rcases mem_union.mp (hp_mem j) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_of_mem_erase h)


end EC1DensePaths

end WholeModule79


/- Source module: EC1PathHubs.lean -/
section WholeModule80
open SimpleGraph

namespace EC1PathHubs

theorem extend_path_ends {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k + 1) ↪ V) (u v : V)
    (hu : u ∉ Set.range p) (hv : v ∉ Set.range p) (huv : u ≠ v)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hstart : G.Adj u (p 0)) (hend : G.Adj (p (Fin.last k)) v) :
    ∃ p' : Fin (k + 3) ↪ V,
      p' 0 = u ∧ p' (Fin.last (k + 2)) = v ∧
      (∀ i : Fin (k + 2), G.Adj (p' i.castSucc) (p' i.succ)) ∧
      (∀ i, p' i = u ∨ p' i = v ∨ ∃ j, p' i = p j) := by
  let q : Fin (k + 2) ↪ V := Fin.Embedding.cons p hu
  have hvq : v ∉ Set.range q := by
    rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      change u = v at h
      exact huv h
    · intro h
      change p j = v at h
      exact hv ⟨j, h⟩
  have hq : ∀ i : Fin (k + 1), G.Adj (q i.castSucc) (q i.succ) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change G.Adj u (p 0)
      exact hstart
    · change G.Adj (p j.castSucc) (p j.succ)
      exact hp j
  have hqlast : q (Fin.last (k + 1)) = p (Fin.last k) := rfl
  let p' : Fin (k + 3) ↪ V := Fin.Embedding.snoc q hvq
  refine ⟨p', ?_, ?_, ?_, ?_⟩
  · change Fin.Embedding.snoc q hvq (Fin.castSucc (0 : Fin (k + 2))) = u
    rw [Fin.Embedding.snoc_castSucc]
    rfl
  · exact Fin.Embedding.snoc_last
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change G.Adj (p' (Fin.last (k + 1)).castSucc) (p' (Fin.last (k + 2)))
      rw [show p' = Fin.Embedding.snoc q hvq from rfl,
        Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, hqlast]
      exact hend
    · change G.Adj (p' j.castSucc.castSucc) (p' j.succ.castSucc)
      simpa only [p', Fin.Embedding.snoc_castSucc] using hq j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show p' = Fin.Embedding.snoc q hvq from rfl, Fin.Embedding.snoc_last]
      exact Or.inr (Or.inl rfl)
    · rw [show p' = Fin.Embedding.snoc q hvq from rfl, Fin.Embedding.snoc_castSucc]
      refine Fin.cases ?_ (fun z => ?_) j
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨z, rfl⟩)

theorem cycle_of_two_paths_and_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k l : ℕ}
    (p : Fin (k + 1) ↪ V) (q : Fin (l + 1) ↪ V) (u v : V)
    (hdisj : ∀ i j, p i ≠ q j)
    (huP : u ∉ Set.range p) (hvP : v ∉ Set.range p)
    (huQ : u ∉ Set.range q) (hvQ : v ∉ Set.range q) (huv : u ≠ v)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ))
    (hup : G.Adj u (p 0)) (hpv : G.Adj (p (Fin.last k)) v)
    (hvq : G.Adj v (q 0)) (hqu : G.Adj (q (Fin.last l)) u) :
    cycleGraph (k + l + 4) ⊑ G := by
  obtain ⟨p', hp'₀, hp'₁, hp', hp'mem⟩ :=
    extend_path_ends G p u v huP hvP huv hp hup hpv
  have hdisj' : ∀ i j, p' i ≠ q j := by
    intro i j h
    rcases hp'mem i with hi | hi | ⟨z, hi⟩
    · exact huQ ⟨j, h.symm.trans hi⟩
    · exact hvQ ⟨j, h.symm.trans hi⟩
    · exact hdisj z j (hi.symm.trans h)
  have hj₀ : G.Adj (p' (Fin.last (k + 2))) (q 0) := by
    rw [hp'₁]
    exact hvq
  have hj₁ : G.Adj (q (Fin.last l)) (p' 0) := by
    rw [hp'₀]
    exact hqu
  convert EC1CrossEdges.cycle_of_two_paths G p' q (by omega) hdisj' hp' hq hj₀ hj₁ using 1 <;>
    congr 1 <;> omega


end EC1PathHubs

end WholeModule80


/- Source module: EC1SpecialVertices.lean -/
section WholeModule81
open Finset SimpleGraph

namespace EC1SpecialVertices

theorem holes_zero_of_complete {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ 0 := by
  intro x hx
  have h : Y.filter (fun y => ¬ G.Adj x y) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y hy hn
    exact hn (hXY x hx y hy)
  simp only [h, card_empty, le_refl]

theorem cycle_of_same_orientation_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hA : m / 2 + 4 ≤ A.card) (hB : m / 2 + 4 ≤ B.card)
    (hC : m / 2 + 4 ≤ C.card) (hD : m / 2 + 4 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (huv : u ≠ v)
    (hu : u ∉ (A ∪ B) ∪ (C ∪ D)) (hv : v ∉ (A ∪ B) ∪ (C ∪ D))
    (huA : 2 ≤ (A.filter (G.Adj u)).card) (huC : 2 ≤ (C.filter (G.Adj u)).card)
    (hvA : 2 ≤ (A.filter (G.Adj v)).card) (hvC : 2 ≤ (C.filter (G.Adj v)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj u)).card)
  obtain ⟨a₂, ha₂, hneA⟩ := Finset.exists_mem_ne (by omega : 1 < (A.filter (G.Adj v)).card) a₁
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (C.filter (G.Adj u)).card)
  obtain ⟨c₂, hc₂, hneC⟩ := Finset.exists_mem_ne (by omega : 1 < (C.filter (G.Adj v)).card) c₁
  let r := (m - 2) / 2
  let s := m - 2 - r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s, r]; omega
  have hrle : r ≤ m / 2 := by dsimp [r]; omega
  have hsle : s ≤ m / 2 := by dsimp [s, r]; omega
  have hrs : r + s + 2 = m := by dsimp [s, r]; omega
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ := EC1DensePaths.even_path G A B (d:=0)
    hr (by omega) (by omega) hABdis (holes_zero_of_complete G A B hAB)
    (mem_filter.mp ha₁).1 (mem_filter.mp ha₂).1 hneA.symm
  obtain ⟨q, hq₀, hq₁, hq, hq_mem⟩ := EC1DensePaths.even_path G C D (d:=0)
    hs (by omega) (by omega) hCDdis (holes_zero_of_complete G C D hCD)
    (mem_filter.mp hc₂).1 (mem_filter.mp hc₁).1 hneC
  have hpq : ∀ i j, p i ≠ q j := by
    intro i j h
    exact Finset.disjoint_left.mp hdis (hp_mem i) (h.symm ▸ hq_mem j)
  have huP : u ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_left _ (hi ▸ hp_mem i))
  have hvP : v ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_left _ (hi ▸ hp_mem i))
  have huQ : u ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_right _ (hi ▸ hq_mem i))
  have hvQ : v ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_right _ (hi ▸ hq_mem i))
  have hup : G.Adj u (p 0) := by rw [hp₀]; exact (mem_filter.mp ha₁).2
  have hpv : G.Adj (p (Fin.last (2*r))) v := by rw [hp₁]; exact (mem_filter.mp ha₂).2.symm
  have hvq : G.Adj v (q 0) := by rw [hq₀]; exact (mem_filter.mp hc₂).2
  have hqu : G.Adj (q (Fin.last (2*s))) u := by rw [hq₁]; exact (mem_filter.mp hc₁).2.symm
  convert EC1PathHubs.cycle_of_two_paths_and_hubs G p q u v hpq huP hvP huQ hvQ
    huv hp hq hup hpv hvq hqu using 1 <;> congr 1 <;> omega

theorem cycle_of_opposite_orientation_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hA : m / 2 + 4 ≤ A.card) (hB : m / 2 + 4 ≤ B.card)
    (hC : m / 2 + 4 ≤ C.card) (hD : m / 2 + 4 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (huv : u ≠ v)
    (hu : u ∉ (A ∪ B) ∪ (C ∪ D)) (hv : v ∉ (A ∪ B) ∪ (C ∪ D))
    (huA : 1 ≤ (A.filter (G.Adj u)).card) (huC : 1 ≤ (C.filter (G.Adj u)).card)
    (hvB : 1 ≤ (B.filter (G.Adj v)).card) (hvD : 1 ≤ (D.filter (G.Adj v)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp huA
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hvB
  obtain ⟨c, hc⟩ := Finset.card_pos.mp huC
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hvD
  let r := (m - 3) / 2
  let s := m - 3 - r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s, r]; omega
  have hrle : r ≤ m / 2 := by dsimp [r]; omega
  have hsle : s ≤ m / 2 := by dsimp [s, r]; omega
  have hrs : r + s + 3 = m := by dsimp [s, r]; omega
  have hbdeg : 2 ≤ (A.filter (G.Adj b)).card := by
    have hfilter : A.filter (G.Adj b) = A := filter_eq_self.mpr
      (fun a haA => (hAB a haA b (mem_filter.mp hb).1).symm)
    rw [hfilter]
    omega
  have hcdeg : 2 ≤ (D.filter (G.Adj c)).card := by
    have hfilter : D.filter (G.Adj c) = D := filter_eq_self.mpr
      (fun d hdD => hCD c (mem_filter.mp hc).1 d hdD)
    rw [hfilter]
    omega
  have hDC : ∀ d ∈ D, ∀ c ∈ C, G.Adj d c := fun d hd c hc => (hCD c hc d hd).symm
  obtain ⟨p, hp₀, hp₁, hp, hp_mem⟩ := EC1DensePaths.odd_path G A B (d:=0)
    hr (by omega) (by omega) hABdis (holes_zero_of_complete G A B hAB)
    (mem_filter.mp ha).1 (mem_filter.mp hb).1 hbdeg
  obtain ⟨q, hq₀, hq₁, hq, hq_mem⟩ := EC1DensePaths.odd_path G D C (d:=0)
    hs (by omega) (by omega) hCDdis.symm (holes_zero_of_complete G D C hDC)
    (mem_filter.mp hd).1 (mem_filter.mp hc).1 hcdeg
  have hq_mem' (i) : q i ∈ C ∪ D := by simpa only [union_comm D C] using hq_mem i
  have hpq : ∀ i j, p i ≠ q j := by
    intro i j h
    exact Finset.disjoint_left.mp hdis (hp_mem i) (h.symm ▸ hq_mem' j)
  have huP : u ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_left _ (hi ▸ hp_mem i))
  have hvP : v ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_left _ (hi ▸ hp_mem i))
  have huQ : u ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hu (mem_union_right _ (hi ▸ hq_mem' i))
  have hvQ : v ∉ Set.range q := by
    rintro ⟨i, hi⟩
    exact hv (mem_union_right _ (hi ▸ hq_mem' i))
  have hup : G.Adj u (p 0) := by rw [hp₀]; exact (mem_filter.mp ha).2
  have hpv : G.Adj (p (Fin.last (2*r+1))) v := by rw [hp₁]; exact (mem_filter.mp hb).2.symm
  have hvq : G.Adj v (q 0) := by rw [hq₀]; exact (mem_filter.mp hd).2
  have hqu : G.Adj (q (Fin.last (2*s+1))) u := by rw [hq₁]; exact (mem_filter.mp hc).2.symm
  convert EC1PathHubs.cycle_of_two_paths_and_hubs G p q u v hpq huP hvP huQ hvQ
    huv hp hq hup hpv hvq hqu using 1 <;> congr 1 <;> omega


end EC1SpecialVertices

end WholeModule81


/- Source module: EC1HubTypes.lean -/
section WholeModule82
open Finset SimpleGraph

namespace EC1HubTypes

def HubType {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C D : Finset V) (v : V) : Prop :=
  (4 ≤ (A.filter (G.Adj v)).card ∧ 4 ≤ (C.filter (G.Adj v)).card) ∨
  (4 ≤ (B.filter (G.Adj v)).card ∧ 4 ≤ (D.filter (G.Adj v)).card)

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C D : Finset V) (v : V) :
    Decidable (HubType G A B C D v) := by unfold HubType; infer_instance

theorem cycle_of_same_type {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hA : m / 2 + 4 ≤ A.card) (hB : m / 2 + 4 ≤ B.card)
    (hC : m / 2 + 4 ≤ C.card) (hD : m / 2 + 4 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A ∪ B) (C ∪ D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (huv : u ≠ v)
    (hu : u ∉ (A ∪ B) ∪ (C ∪ D)) (hv : v ∉ (A ∪ B) ∪ (C ∪ D))
    (huT : HubType G A B C D u) (hvT : HubType G A B C D v) :
    cycleGraph (2 * m) ⊑ G := by
  rcases huT with ⟨huA,huC⟩ | ⟨huB,huD⟩
  · rcases hvT with ⟨hvA,hvC⟩ | ⟨hvB,hvD⟩
    · exact EC1SpecialVertices.cycle_of_same_orientation_hubs G A B C D m hm
        hA hB hC hD hABdis hCDdis hdis hAB hCD u v huv hu hv
        (by omega) (by omega) (by omega) (by omega)
    · exact EC1SpecialVertices.cycle_of_opposite_orientation_hubs G A B C D m hm
        hA hB hC hD hABdis hCDdis hdis hAB hCD u v huv hu hv
        (by omega) (by omega) (by omega) (by omega)
  · rcases hvT with ⟨hvA,hvC⟩ | ⟨hvB,hvD⟩
    · exact EC1SpecialVertices.cycle_of_opposite_orientation_hubs G A B C D m hm
        hA hB hC hD hABdis hCDdis hdis hAB hCD v u huv.symm hv hu
        (by omega) (by omega) (by omega) (by omega)
    · have hdis' : Disjoint (B ∪ A) (D ∪ C) := by simpa only [union_comm B A, union_comm D C] using hdis
      have hu' : u ∉ (B ∪ A) ∪ (D ∪ C) := by simpa only [union_comm B A, union_comm D C] using hu
      have hv' : v ∉ (B ∪ A) ∪ (D ∪ C) := by simpa only [union_comm B A, union_comm D C] using hv
      exact EC1SpecialVertices.cycle_of_same_orientation_hubs G B A D C m hm
        hB hA hD hC hABdis.symm hCDdis.symm hdis'
        (fun b hb a ha => (hAB a ha b hb).symm)
        (fun d hd c hc => (hCD c hc d hd).symm) u v huv hu' hv'
        (by omega) (by omega) (by omega) (by omega)

/-- The six special types are the two ways of linking the two components of
each prescribed color.  Columns 0--1 and 2--3 are the two component pairs. -/
def typeBlocks (k : Fin 3 × Fin 2) : Fin 4 → Fin 4 :=
  ![![![0,1,2,3], ![0,1,3,2]],
    ![![0,2,1,3], ![0,2,3,1]],
    ![![0,3,1,2], ![0,3,2,1]]] k.1 k.2

theorem typeBlocks_injective (k : Fin 3 × Fin 2) :
    Function.Injective (typeBlocks k) := by
  rcases k with ⟨c,t⟩
  fin_cases c <;> fin_cases t <;> decide

theorem typeBlocks_colour (k : Fin 3 × Fin 2) :
    EC1Pattern.pairColour (typeBlocks k 0) (typeBlocks k 1) = k.1 ∧
    EC1Pattern.pairColour (typeBlocks k 2) (typeBlocks k 3) = k.1 := by
  rcases k with ⟨c,t⟩
  fin_cases c <;> fin_cases t <;> decide

def Special {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (k : Fin 3 × Fin 2) (v : V) : Prop :=
  HubType (c k.1) (W (typeBlocks k 0)) (W (typeBlocks k 1))
    (W (typeBlocks k 2)) (W (typeBlocks k 3)) v

instance {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (k : Fin 3 × Fin 2) (v : V) :
    Decidable (Special c W k v) := by unfold Special; infer_instance

theorem special_unique {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hsize : ∀ i, m / 2 + 4 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2 * m) ⊑ c i)
    (k : Fin 3 × Fin 2) (u v : V)
    (hu : ∀ i, u ∉ W i) (hv : ∀ i, v ∉ W i)
    (huT : Special c W k u) (hvT : Special c W k v) : u = v := by
  by_contra huv
  have hinj := typeBlocks_injective k
  have hd (i j : Fin 4) (hij : i ≠ j) :
      Disjoint (W (typeBlocks k i)) (W (typeBlocks k j)) :=
    hdis _ _ (fun h => hij (hinj h))
  have hdu : Disjoint (W (typeBlocks k 0) ∪ W (typeBlocks k 1))
      (W (typeBlocks k 2) ∪ W (typeBlocks k 3)) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hd 0 2 (by decide), hd 0 3 (by decide)⟩,
      ⟨hd 1 2 (by decide), hd 1 3 (by decide)⟩⟩
  have h01 : ∀ x ∈ W (typeBlocks k 0), ∀ y ∈ W (typeBlocks k 1), (c k.1).Adj x y := by
    intro x hx y hy
    simpa only [(typeBlocks_colour k).1] using
      hjoin _ _ (fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h)) x hx y hy
  have h23 : ∀ x ∈ W (typeBlocks k 2), ∀ y ∈ W (typeBlocks k 3), (c k.1).Adj x y := by
    intro x hx y hy
    simpa only [(typeBlocks_colour k).2] using
      hjoin _ _ (fun h => (by decide : (2 : Fin 4) ≠ 3) (hinj h)) x hx y hy
  apply hno k.1
  exact cycle_of_same_type (c k.1) _ _ _ _ m hm
    (hsize _) (hsize _) (hsize _) (hsize _)
    (hd 0 1 (by decide)) (hd 2 3 (by decide)) hdu h01 h23 u v huv
    (by simp only [mem_union, not_or]; exact ⟨⟨hu _,hu _⟩,hu _,hu _⟩)
    (by simp only [mem_union, not_or]; exact ⟨⟨hv _,hv _⟩,hv _,hv _⟩)
    huT hvT

theorem special_union_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 8 ≤ m)
    (hsize : ∀ i, m / 2 + 4 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2 * m) ⊑ c i) :
    (univ.filter (fun v => (∀ i, v ∉ W i) ∧ ∃ k, Special c W k v)).card ≤ 6 := by
  classical
  let S : (Fin 3 × Fin 2) → Finset V :=
    fun k => univ.filter (fun v => (∀ i, v ∉ W i) ∧ Special c W k v)
  have hS : ∀ k, (S k).card ≤ 1 := by
    intro k
    apply card_le_one.mpr
    intro u hu v hv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    exact special_unique c W m hm hsize hdis hjoin hno k u v hu'.1 hv'.1 hu'.2 hv'.2
  have hsub : univ.filter (fun v => (∀ i, v ∉ W i) ∧ ∃ k, Special c W k v) ⊆
      univ.biUnion S := by
    intro v hv
    obtain ⟨hout,k,hk⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hout,hk⟩⟩
  calc
    _ ≤ (univ.biUnion S).card := card_le_card hsub
    _ ≤ ∑ k, (S k).card := card_biUnion_le
    _ ≤ ∑ _k : Fin 3 × Fin 2, 1 := sum_le_sum (fun k _ => hS k)
    _ = 6 := by simp


end EC1HubTypes

end WholeModule82


/- Source module: EC1TerminalCertificates.lean -/
section WholeModule83
/-!
Finite packing certificates for the five-exception terminal case in the
Benevides–Skokan proof of the large even cycle Ramsey number.

Credit: @fqlx. The case analysis follows Benevides–Skokan, Section 7,
printed pages 18–19. The second green-exclusive edge in their sub-case 2b
is r2–Z (the repeated b2–Y in the prose is a typographical error).

Block labels are X,Y,Z,W = 0,1,2,3. Colours are red,blue,green = 0,1,2.
Exceptional labels are r1,r2,b1,b2 = 0,1,2,3. This module proves only
finite combinatorial certificates; the graph-level packing is separate.
-/

namespace EC1TerminalCertificates

open Finset

def pairColour (a b : Fin 4) : Fin 3 :=
  if a.val / 2 = b.val / 2 then 0 else if a.val % 2 = b.val % 2 then 1 else 2

def deficit (d a : Fin 4) : ℕ := if a = d then 2 else 1

def BalancedCertificate (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) : Prop :=
  ∃ (a b : Fin 4) (S T : Finset (Fin 4)),
    a ≠ b ∧ Disjoint S T ∧ S.card = deficit d a ∧ T.card = deficit d b ∧
    (∀ x ∈ S, L x b (pairColour a b)) ∧
    (∀ x ∈ T, L x a (pairColour a b))

def GreenPathCertificate (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) : Prop :=
  ∃ (a b : Fin 4) (S : Finset (Fin 4)),
    a ≠ b ∧ pairColour a b = 2 ∧ b ≠ d ∧ S.card = deficit d a + 1 ∧
    ∀ x ∈ S, ¬ L x b 0 ∧ ¬ L x b 1

def R1 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 0 ∧ L x 2 0) ∨ (L x 1 0 ∧ L x 3 0)

def R2 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 0 ∧ L x 3 0) ∨ (L x 1 0 ∧ L x 2 0)

def B1 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 1 ∧ L x 1 1) ∨ (L x 2 1 ∧ L x 3 1)

def B2 (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) : Prop :=
  (L x 0 1 ∧ L x 3 1) ∨ (L x 1 1 ∧ L x 2 1)

private theorem balanced_one_one
    {d a b x y : Fin 4} {L : Fin 4 → Fin 4 → Fin 3 → Prop}
    (hab : a ≠ b) (ha : a ≠ d) (hb : b ≠ d) (hxy : x ≠ y)
    (hx : L x b (pairColour a b)) (hy : L y a (pairColour a b)) :
    BalancedCertificate d L := by
  refine ⟨a,b,{x},{y},hab,?_,?_,?_,?_,?_⟩
  · simpa using hxy
  · simp [deficit,ha]
  · simp [deficit,hb]
  · simpa using hx
  · simpa using hy

private theorem balanced_two_one
    {d b x y z : Fin 4} {L : Fin 4 → Fin 4 → Fin 3 → Prop}
    (hdb : d ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : L x b (pairColour d b)) (hy : L y b (pairColour d b))
    (hz : L z d (pairColour d b)) : BalancedCertificate d L := by
  refine ⟨d,b,{x,y},{z},hdb,?_,?_,?_,?_,?_⟩
  · simp [Ne.symm hxz,Ne.symm hyz]
  · simp [deficit,hxy]
  · simp [deficit,Ne.symm hdb]
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hx
    · exact hy
  · simpa using hz

/-- The sixteen final arrangements all admit either a balanced packing or a
green path packing. Only the four forbidden duplicate types used by the proof
are required; no additional graph hypothesis is hidden in this certificate. -/
theorem five_exception_certificate
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (hcover : ∀ x a, L x a 0 ∨ L x a 1 ∨ L x a 2)
    (hr1x : L 0 0 0) (hr1z : L 0 2 0)
    (hr2x : L 1 0 0) (hr2w : L 1 3 0)
    (hb1 : B1 L 2) (hb2 : B2 L 3)
    (hr2not : ¬ R1 L 1) (hr1not : ¬ R2 L 0)
    (hb2not : ¬ B1 L 3) (hb1not : ¬ B2 L 2) :
    BalancedCertificate d L ∨ GreenPathCertificate d L := by
  classical
  by_cases hbal : BalancedCertificate d L
  · exact Or.inl hbal
  right
  have hd2or3 : d = 2 ∨ d = 3 := by
    fin_cases d
    · exact (hbal (balanced_one_one (a:=2) (b:=3) (x:=1) (y:=0)
        (by decide) (by decide) (by decide) (by decide) hr2w hr1z)).elim
    · exact (hbal (balanced_one_one (a:=2) (b:=3) (x:=1) (y:=0)
        (by decide) (by decide) (by decide) (by decide) hr2w hr1z)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hb1 with ⟨hb1x,hb1y⟩ | ⟨hb1z,hb1w⟩
  · rcases hb2 with ⟨hb2x,hb2w⟩ | ⟨hb2y,hb2z⟩
    · -- Case B.
      have hd : d = 3 := by
        rcases hd2or3 with rfl | hd
        · exact (hbal (balanced_one_one (a:=1) (b:=3) (x:=3) (y:=2)
            (by decide) (by decide) (by decide) (by decide) hb2w hb1y)).elim
        · exact hd
      subst d
      have hb2yR : ¬ L 3 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=3) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hb2yB : ¬ L 3 1 1 := fun h => hb2not (Or.inl ⟨hb2x,h⟩)
      have hr2zR : ¬ L 1 2 0 := fun h => hr2not (Or.inl ⟨hr2x,h⟩)
      have hr2zB : ¬ L 1 2 1 := fun h => hbal
        (balanced_one_one (a:=0) (b:=2) (x:=1) (y:=3)
          (by decide) (by decide) (by decide) (by decide) h hb2x)
      have hb2yG : L 3 1 2 := (hcover 3 1).resolve_left hb2yR |>.resolve_left hb2yB
      have hr2zG : L 1 2 2 := (hcover 1 2).resolve_left hr2zR |>.resolve_left hr2zB
      exact (hbal (balanced_one_one (a:=1) (b:=2) (x:=1) (y:=3)
        (by decide) (by decide) (by decide) (by decide) hr2zG hb2yG)).elim
    · -- Case A.
      have hd : d = 2 := by
        rcases hd2or3 with hd | rfl
        · exact hd
        · exact (hbal (balanced_one_one (a:=0) (b:=2) (x:=3) (y:=2)
            (by decide) (by decide) (by decide) (by decide) hb2z hb1x)).elim
      subst d
      have hb1wR : ¬ L 2 3 0 := fun h => hbal
        (balanced_two_one (b:=3) (x:=2) (y:=1) (z:=0)
          (by decide) (by decide) (by decide) (by decide) h hr2w hr1z)
      have hb2wR : ¬ L 3 3 0 := fun h => hbal
        (balanced_two_one (b:=3) (x:=3) (y:=1) (z:=0)
          (by decide) (by decide) (by decide) (by decide) h hr2w hr1z)
      have hb1wB : ¬ L 2 3 1 := fun h => hb1not (Or.inl ⟨hb1x,h⟩)
      have hb2wB : ¬ L 3 3 1 := fun h => hb2not (Or.inr ⟨hb2z,h⟩)
      refine ⟨0,3,{2,3},by decide,by decide,by decide,by decide,?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hb1wR,hb1wB⟩
      · exact ⟨hb2wR,hb2wB⟩
  · rcases hb2 with ⟨hb2x,hb2w⟩ | ⟨hb2y,hb2z⟩
    · -- Case C.
      have hd : d = 2 := by
        rcases hd2or3 with hd | rfl
        · exact hd
        · exact (hbal (balanced_one_one (a:=0) (b:=2) (x:=2) (y:=3)
            (by decide) (by decide) (by decide) (by decide) hb1z hb2x)).elim
      subst d
      have hb1yR : ¬ L 2 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=2) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hb2yR : ¬ L 3 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=3) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hr1yR : ¬ L 0 1 0 := fun h => hr1not (Or.inr ⟨h,hr1z⟩)
      have hb1yB : ¬ L 2 1 1 := fun h => hb1not (Or.inr ⟨h,hb1z⟩)
      have hb2yB : ¬ L 3 1 1 := fun h => hb2not (Or.inl ⟨hb2x,h⟩)
      have hr1yB : ¬ L 0 1 1 := fun h => hbal
        (balanced_one_one (a:=1) (b:=3) (x:=3) (y:=0)
          (by decide) (by decide) (by decide) (by decide) hb2w h)
      refine ⟨2,1,{2,3,0},by decide,by decide,by decide,by decide,?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hb1yR,hb1yB⟩
      · exact ⟨hb2yR,hb2yB⟩
      · exact ⟨hr1yR,hr1yB⟩
    · -- Case D.
      have hd : d = 3 := by
        rcases hd2or3 with rfl | hd
        · exact (hbal (balanced_one_one (a:=1) (b:=3) (x:=2) (y:=3)
            (by decide) (by decide) (by decide) (by decide) hb1w hb2y)).elim
        · exact hd
      subst d
      have hb1yR : ¬ L 2 1 0 := fun h => hbal
        (balanced_one_one (a:=0) (b:=1) (x:=2) (y:=1)
          (by decide) (by decide) (by decide) (by decide) h hr2x)
      have hr1yR : ¬ L 0 1 0 := fun h => hr1not (Or.inr ⟨h,hr1z⟩)
      have hb1yB : ¬ L 2 1 1 := fun h => hb1not (Or.inr ⟨h,hb1z⟩)
      have hr1yB : ¬ L 0 1 1 := fun h => hbal
        (balanced_two_one (b:=1) (x:=0) (y:=3) (z:=2)
          (by decide) (by decide) (by decide) (by decide) h hb2y hb1w)
      refine ⟨2,1,{2,0},by decide,by decide,by decide,by decide,?_⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hb1yR,hb1yB⟩
      · exact ⟨hr1yR,hr1yB⟩

end EC1TerminalCertificates

end WholeModule83


/- Source module: EC1DegreeTypes.lean -/
section WholeModule84
/-!
Assign every nonspecial exceptional vertex to one of the four EC1 blocks.
This is the finite degree-count argument of Benevides–Skokan, Section 7,
printed page 15. Credit: @fqlx.
-/

namespace EC1TerminalCertificates

/-- Four-block degree classification. The degree table has one row per core
block and columns red, blue, green. Absence of the six special types forces
the three prescribed joins for at least one block assignment. -/
theorem regular_vertex_assignment
    (n : Fin 4 → ℕ) (d : Fin 4 → Fin 3 → ℕ)
    (hn : ∀ b, 16 ≤ n b)
    (hsum : ∀ b, d b 0 + d b 1 + d b 2 = n b)
    (hR1 : ¬ ((4≤ d 0 0 ∧ 4≤ d 2 0) ∨ (4≤ d 1 0 ∧ 4≤ d 3 0)))
    (hR2 : ¬ ((4≤ d 0 0 ∧ 4≤ d 3 0) ∨ (4≤ d 1 0 ∧ 4≤ d 2 0)))
    (hB1 : ¬ ((4≤ d 0 1 ∧ 4≤ d 1 1) ∨ (4≤ d 2 1 ∧ 4≤ d 3 1)))
    (hB2 : ¬ ((4≤ d 0 1 ∧ 4≤ d 3 1) ∨ (4≤ d 1 1 ∧ 4≤ d 2 1)))
    (hG1 : ¬ ((4≤ d 0 2 ∧ 4≤ d 1 2) ∨ (4≤ d 2 2 ∧ 4≤ d 3 2)))
    (hG2 : ¬ ((4≤ d 0 2 ∧ 4≤ d 2 2) ∨ (4≤ d 1 2 ∧ 4≤ d 3 2))) :
    ∃ j : Fin 4, ∀ b : Fin 4, b ≠ j → n b ≤ d b (pairColour j b)+12 := by
  have hn0 := hn 0
  have hn1 := hn 1
  have hn2 := hn 2
  have hn3 := hn 3
  have hs0 := hsum 0
  have hs1 := hsum 1
  have hs2 := hsum 2
  have hs3 := hsum 3
  have hred : (d 0 0≤ 3 ∧ d 1 0≤ 3) ∨ (d 2 0≤ 3 ∧ d 3 0≤ 3) := by omega
  have hblue : (d 0 1≤ 3 ∧ d 2 1≤ 3) ∨ (d 1 1≤ 3 ∧ d 3 1≤ 3) := by omega
  rcases hred with ⟨hr0,hr1⟩ | ⟨hr2,hr3⟩
  · rcases hblue with ⟨hb0,hb2⟩ | ⟨hb1,hb3⟩
    · have hg0 : 4≤ d 0 2 := by omega
      have hg1 : d 1 2≤ 3 := by omega
      have hg2 : d 2 2≤ 3 := by omega
      refine ⟨3,?_⟩
      intro b hb
      fin_cases b
      · change n 0 ≤ d 0 2+12
        omega
      · change n 1 ≤ d 1 1+12
        omega
      · change n 2 ≤ d 2 0+12
        omega
      · exact (hb rfl).elim
    · have hg1 : 4≤ d 1 2 := by omega
      have hg0 : d 0 2≤ 3 := by omega
      have hg3 : d 3 2≤ 3 := by omega
      refine ⟨2,?_⟩
      intro b hb
      fin_cases b
      · change n 0 ≤ d 0 1+12
        omega
      · change n 1 ≤ d 1 2+12
        omega
      · exact (hb rfl).elim
      · change n 3 ≤ d 3 0+12
        omega
  · rcases hblue with ⟨hb0,hb2⟩ | ⟨hb1,hb3⟩
    · have hg2 : 4≤ d 2 2 := by omega
      have hg0 : d 0 2≤ 3 := by omega
      have hg3 : d 3 2≤ 3 := by omega
      refine ⟨1,?_⟩
      intro b hb
      fin_cases b
      · change n 0 ≤ d 0 0+12
        omega
      · exact (hb rfl).elim
      · change n 2 ≤ d 2 2+12
        omega
      · change n 3 ≤ d 3 1+12
        omega
    · have hg3 : 4≤ d 3 2 := by omega
      have hg1 : d 1 2≤ 3 := by omega
      have hg2 : d 2 2≤ 3 := by omega
      refine ⟨0,?_⟩
      intro b hb
      fin_cases b
      · exact (hb rfl).elim
      · change n 1 ≤ d 1 0+12
        omega
      · change n 2 ≤ d 2 1+12
        omega
      · change n 3 ≤ d 3 2+12
        omega

end EC1TerminalCertificates

end WholeModule84


/- Source module: EC1RegularPartition.lean -/
section WholeModule85
open Finset SimpleGraph
open scoped BigOperators

namespace EC1RegularPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three colour degrees into a set not containing the vertex add to its size. -/
theorem colour_degree_sum
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V),
      (c i).Adj x y → (c j).Adj x y → i = j)
    (W : Finset V) (v : V) (hv : v ∉ W) :
    (W.filter ((c 0).Adj v)).card + (W.filter ((c 1).Adj v)).card +
      (W.filter ((c 2).Adj v)).card = W.card := by
  have hd (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (W.filter ((c i).Adj v)) (W.filter ((c j).Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro w hi hj
    exact hij (hunique i j v w (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have heq : (W.filter ((c 0).Adj v) ∪ W.filter ((c 1).Adj v)) ∪
      W.filter ((c 2).Adj v) = W := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact (mem_filter.mp hw).1
        · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp hw).1
    · intro hw
      obtain ⟨i, hi⟩ := hcover v w (fun he => hv (he ▸ hw))
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,hi⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,hi⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,hi⟩)
  rw [← card_union_of_disjoint (hd 0 1 (by decide)),
    ← card_union_of_disjoint (disjoint_union_left.mpr
      ⟨hd 0 2 (by decide),hd 1 2 (by decide)⟩), heq]

/-- A vertex outside the cores, and of none of the six special types, can be
assigned to a block with at most twelve missing neighbours in every other core. -/
theorem nonspecial_assignment
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V),
      (c i).Adj x y → (c j).Adj x y → i = j)
    (W : Fin 4 → Finset V) (hsize : ∀ i, 16 ≤ (W i).card)
    (v : V) (hout : ∀ i, v ∉ W i)
    (hn : ∀ k, ¬ EC1HubTypes.Special c W k v) :
    ∃ i : Fin 4, ∀ j : Fin 4, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12 := by
  let d : Fin 4 → Fin 3 → ℕ := fun b k => ((W b).filter ((c k).Adj v)).card
  have hsum : ∀ b, d b 0 + d b 1 + d b 2 = (W b).card :=
    fun b => colour_degree_sum c hcover hunique (W b) v (hout b)
  obtain ⟨i,hi⟩ := EC1TerminalCertificates.regular_vertex_assignment
    (fun b => (W b).card) d hsize hsum
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (0,0))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (0,1))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (1,0))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (1,1))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (2,0))
    (by simpa [d, EC1HubTypes.Special, EC1HubTypes.HubType,
      EC1HubTypes.typeBlocks, and_comm] using hn (2,1))
  refine ⟨i,?_⟩
  intro j hji
  have h := hi j hji
  change (W j).card ≤ ((W j).filter ((c (EC1Pattern.pairColour i j)).Adj v)).card + 12 at h
  have hs := card_filter_add_card_filter_not (s := W j)
    ((c (EC1Pattern.pairColour i j)).Adj v)
  omega

/-- Add each ordinary outside vertex to one core, leaving exactly the special
vertices unassigned. The total number of added vertices does not increase. -/
theorem exists_regular_partition
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V),
      (c i).Adj x y → (c j).Adj x y → i = j)
    (W : Fin 4 → Finset V) (hsize : ∀ i, 16 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    let F := univ.filter (fun v => (∀ i, v ∉ W i) ∧
      ∃ k, EC1HubTypes.Special c W k v)
    ∃ T : Fin 4 → Finset V,
      (∀ i, W i ⊆ T i) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      univ.biUnion T = univ \ F ∧
      (∀ i, ∀ v ∈ T i \ W i, ∀ j, j ≠ i →
        ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12) ∧
      (∑ i, (T i \ W i).card) ≤
        (univ.filter (fun v => ∀ i, v ∉ W i)).card := by
  classical
  dsimp only
  let F := univ.filter (fun v => (∀ i, v ∉ W i) ∧
    ∃ k, EC1HubTypes.Special c W k v)
  let E := univ.filter (fun v => (∀ i, v ∉ W i) ∧
    ∀ k, ¬ EC1HubTypes.Special c W k v)
  have hassign (v : E) : ∃ i : Fin 4, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12 := by
    have hv := (mem_filter.mp v.property).2
    exact nonspecial_assignment c hcover hunique W hsize v hv.1 hv.2
  choose g hg using hassign
  let f : V → Fin 4 := fun v => if hv : v ∈ E then g ⟨v,hv⟩ else 0
  have hf (v : V) (hv : v ∈ E) : ∀ j, j ≠ f v →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour (f v) j)).Adj v w)).card ≤ 12 := by
    simpa only [f, dif_pos hv] using hg ⟨v,hv⟩
  let T : Fin 4 → Finset V := fun i => W i ∪ E.filter (fun v => f v = i)
  have hEout {v : V} (hv : v ∈ E) (i : Fin 4) : v ∉ W i :=
    (mem_filter.mp hv).2.1 i
  have hdiff (i : Fin 4) : T i \ W i = E.filter (fun v => f v = i) := by
    ext v
    simp only [T, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨hv,hn⟩
      exact hv.resolve_left hn
    · intro hv
      exact ⟨Or.inr hv,hEout hv.1 i⟩
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · exact fun _ => subset_union_left
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    rcases mem_union.mp hi with hi | hi
    · rcases mem_union.mp hj with hj | hj
      · exact Finset.disjoint_left.mp (hdis i j hij) hi hj
      · exact hEout (mem_filter.mp hj).1 i hi
    · rcases mem_union.mp hj with hj | hj
      · exact hEout (mem_filter.mp hi).1 j hj
      · exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨i,hi⟩
      intro hF
      have hF' := (mem_filter.mp hF).2
      rcases mem_union.mp hi with hi | hi
      · exact hF'.1 i hi
      · obtain ⟨k,hk⟩ := hF'.2
        exact (mem_filter.mp (mem_filter.mp hi).1).2.2 k hk
    · intro hv
      by_cases hout : ∀ i, v ∉ W i
      · have hn : ∀ k, ¬ EC1HubTypes.Special c W k v := by
          intro k hk
          exact hv (mem_filter.mpr ⟨mem_univ _,hout,k,hk⟩)
        have hE : v ∈ E := mem_filter.mpr ⟨mem_univ _,hout,hn⟩
        exact ⟨f v, mem_union_right _ (mem_filter.mpr ⟨hE,rfl⟩)⟩
      · push_neg at hout
        obtain ⟨i,hi⟩ := hout
        exact ⟨i,mem_union_left _ hi⟩
  · intro i v hv j hji
    rw [hdiff] at hv
    obtain ⟨hvE,hfi⟩ := mem_filter.mp hv
    subst i
    exact hf v hvE j hji
  · simp_rw [hdiff]
    have heq : (∑ i : Fin 4, (E.filter (fun v => f v = i)).card) = E.card := by
      simpa using (sum_card_fiberwise_eq_card_filter E (univ : Finset (Fin 4)) f)
    rw [heq]
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩

end EC1RegularPartition

end WholeModule85


/- Source module: EC1NeighborPairs.lean -/
section WholeModule86
/-!
Disjoint ordered neighbor pairs for exceptional vertices in the EC1 argument.
New proof developed by @fqlx, using Mathlib's proved finite Hall theorem.
-/

open Finset

namespace EC1PathUnits

/-- If the `i`th candidate set has at least `2*(i+1)` elements, one can choose
two elements from each set, with all chosen elements distinct.  No nesting of
the candidate sets is required. -/
theorem choose_ordered_neighbor_pairs {V : Type*} [DecidableEq V]
    {k : ℕ} (A : Fin k → Finset V)
    (hA : ∀ i, 2*(i.val+1) ≤ (A i).card) :
    ∃ p : Fin (2*k) ↪ V, ∀ j,
      p j ∈ A ⟨j.val/2,by have := j.isLt; omega⟩ := by
  classical
  let idx (j : Fin (2*k)) : Fin k := ⟨j.val/2,by have := j.isLt; omega⟩
  let B (j : Fin (2*k)) : Finset V := A (idx j)
  have hall : ∀ s : Finset (Fin (2*k)), s.card ≤ (s.biUnion B).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let j := s.max' hs
    have hj : j ∈ s := s.max'_mem hs
    have hsub : s ⊆ Iic j := by
      intro z hz
      exact mem_Iic.mpr (s.le_max' z hz)
    have hcard : s.card ≤ j.val+1 := by
      simpa only [Fin.card_Iic] using card_le_card hsub
    have hjcard := hA (idx j)
    have hunion : (A (idx j)).card ≤ (s.biUnion B).card := by
      apply card_le_card
      intro x hx
      exact mem_biUnion.mpr ⟨j,hj,hx⟩
    have hsmall : s.card ≤ 2*((idx j).val+1) := by
      dsimp only [idx]
      omega
    exact hsmall.trans (hjcard.trans hunion)
  obtain ⟨p,hp,hpA⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨⟨p,hp⟩,hpA⟩

end EC1PathUnits

end WholeModule86


/- Source module: EC1BilateralPacking.lean -/
section WholeModule87
/-!
# Bilateral exceptional-vertex packing

New proofs developed by @fqlx for the EC1 part of Erdős 556.
The construction alternates disjoint paths whose endpoints lie in the two
complete-join cores.  Ordered neighbor pairs are supplied by the separately
checked Hall lemma in `EC1NeighborPairs`.
-/

open SimpleGraph Finset

namespace EC1PathUnits

/-- Alternate two equally numerous families of disjoint path units. -/
theorem cycle_of_alternating_path_units {V : Type*} (G : SimpleGraph V)
    {b : ℕ} (L R : Fin b → ℕ)
    (x : (i : Fin b) → Fin (L i+1) → V)
    (y : (i : Fin b) → Fin (R i+1) → V)
    (hsize : 3 ≤ (∑ i, (L i+1)) + ∑ i, (R i+1))
    (hx : Function.Injective (fun a : (i : Fin b) × Fin (L i+1) => x a.1 a.2))
    (hy : Function.Injective (fun a : (i : Fin b) × Fin (R i+1) => y a.1 a.2))
    (hdisj : ∀ i j a c, x i a ≠ y j c)
    (hxedge : ∀ i (j : Fin (L i)), G.Adj (x i j.castSucc) (x i j.succ))
    (hyedge : ∀ i (j : Fin (R i)), G.Adj (y i j.castSucc) (y i j.succ))
    (hxy : ∀ i, G.Adj (x i (Fin.last (L i))) (y i 0))
    (hyx : ∀ i, G.Adj (y i (Fin.last (R i))) (x (finRotate b i) 0)) :
    cycleGraph ((∑ i, (L i+1)) + ∑ i, (R i+1)) ⊑ G := by
  classical
  let K (i : Fin b) := L i+R i+1
  let v (i : Fin b) (j : Fin (K i+1)) : V :=
    if h : j.val< L i+1 then x i ⟨j.val,h⟩
    else y i ⟨j.val-(L i+1),by have := j.isLt; dsimp [K] at *; omega⟩
  have vx (i : Fin b) (j : Fin (K i+1)) (h : j.val< L i+1) :
      v i j=x i ⟨j.val,h⟩ := dif_pos h
  have vy (i : Fin b) (j : Fin (K i+1)) (h : L i+1≤ j.val) :
      v i j=y i ⟨j.val-(L i+1),by have := j.isLt; dsimp [K] at *; omega⟩ :=
    dif_neg (by omega)
  have hv : Function.Injective (fun a : (i : Fin b) × Fin (K i+1) => v a.1 a.2) := by
    rintro ⟨i,a⟩ ⟨j,c⟩ hac
    change v i a = v j c at hac
    by_cases ha : a.val< L i+1 <;> by_cases hc : c.val< L j+1
    · rw [vx i a ha, vx j c hc] at hac
      have he := @hx ⟨i,⟨a.val,ha⟩⟩ ⟨j,⟨c.val,hc⟩⟩ hac
      have hi := congrArg Sigma.fst he
      have hj := congrArg (fun z : (i : Fin b) × Fin (L i+1) => z.2.val) he
      cases hi
      congr 1
      exact Fin.ext hj
    · rw [vx i a ha, vy j c (by omega)] at hac
      exact (hdisj _ _ _ _ hac).elim
    · rw [vy i a (by omega), vx j c hc] at hac
      exact (hdisj _ _ _ _ hac.symm).elim
    · rw [vy i a (by omega), vy j c (by omega)] at hac
      have he := @hy
        ⟨i,⟨a.val-(L i+1),by have := a.isLt; dsimp [K] at *; omega⟩⟩
        ⟨j,⟨c.val-(L j+1),by have := c.isLt; dsimp [K] at *; omega⟩⟩ hac
      have hi := congrArg Sigma.fst he
      have hj := congrArg (fun z : (i : Fin b) × Fin (R i+1) => z.2.val) he
      cases hi
      congr 1
      apply Fin.ext
      dsimp only at hj
      omega
  have hedge (i : Fin b) (j : Fin (K i)) :
      G.Adj (v i j.castSucc) (v i j.succ) := by
    have hj := j.isLt
    by_cases h : j.val< L i
    · rw [vx i j.castSucc (by simpa using Nat.lt_succ_of_lt h),
        vx i j.succ (by simpa using Nat.succ_lt_succ h)]
      exact hxedge i ⟨j.val,h⟩
    · by_cases he : j.val=L i
      · rw [vx i j.castSucc (by simp only [Fin.val_castSucc]; omega),
          vy i j.succ (by simp only [Fin.val_succ]; omega)]
        convert hxy i using 1 <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_last, Fin.val_zero]
        · exact he
        · simp only [Fin.val_succ]
          omega
      · rw [vy i j.castSucc (by simp only [Fin.val_castSucc]; omega),
          vy i j.succ (by simp only [Fin.val_succ]; omega)]
        have hrem : j.val-(L i+1)< R i := by dsimp [K] at hj; omega
        convert hyedge i ⟨j.val-(L i+1),hrem⟩ using 1
        congr 1
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
  have hjoin (i : Fin b) :
      G.Adj (v i (Fin.last (K i))) (v (finRotate b i) 0) := by
    rw [vy i (Fin.last (K i)) (by simp only [Fin.val_last]; dsimp [K]; omega),
      vx (finRotate b i) 0 (by simp)]
    convert hyx i using 1 <;> congr 1 <;> apply Fin.ext
    · simp only [Fin.val_last]
      dsimp [K]
      omega
  have hsum : (∑ i, (K i+1))=(∑ i, (L i+1))+∑ i, (R i+1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [K]
    omega
  rw [←hsum]
  exact cycle_of_path_units G K v (by omega) hv hedge hjoin

end EC1PathUnits

end WholeModule87


/- Source module: EC1PackedSlots.lean -/
section WholeModule88
/-!
Explicit disjoint path slots for bilateral exceptional vertices in EC1.
New proof developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1PathUnits


def leftUnitLength {b : ℕ} (t l : ℕ) (i : Fin b) : ℕ :=
  if i.val=0 then 2*t else if i.val≤ l then 2 else 0

def rightUnitLength {b : ℕ} (k : ℕ) (i : Fin b) : ℕ :=
  if i.val< k then 2 else 0

def leftUnitIndex {b : ℕ} (t l : ℕ) (hl : l+1≤ b)
    (a : (i : Fin b) × Fin (leftUnitLength t l i+1)) :
    Fin (b+l+2*t) ⊕ Fin l :=
  if hi : a.1.val=0 then .inl ⟨a.2.val,by
    have := a.2.isLt
    have he : leftUnitLength t l a.1=2*t := by simp [leftUnitLength,hi]
    omega⟩
  else if hi' : a.1.val≤ l then
    if hj : a.2.val=1 then .inr ⟨a.1.val-1,by omega⟩
    else .inl ⟨2*t+2*a.1.val-1+a.2.val/2,by
      have := a.1.isLt
      have hj' := a.2.isLt
      have he : leftUnitLength t l a.1=2 := by simp [leftUnitLength,hi,hi']
      omega⟩
  else .inl ⟨2*t+l+a.1.val,by have := a.1.isLt; omega⟩

def rightUnitIndex {b : ℕ} (k : ℕ) (hk : k≤ b)
    (a : (i : Fin b) × Fin (rightUnitLength k i+1)) :
    Fin (b+k) ⊕ Fin k :=
  if hi : a.1.val< k then
    if hj : a.2.val=1 then .inr ⟨a.1.val,hi⟩
    else .inl ⟨2*a.1.val+a.2.val/2,by
      have hj' := a.2.isLt
      have he : rightUnitLength k a.1=2 := by simp [rightUnitLength,hi]
      omega⟩
  else .inl ⟨a.1.val+k,by have := a.1.isLt; omega⟩

theorem leftUnitIndex_injective {b : ℕ} (t l : ℕ) (hl : l+1≤ b) :
    Function.Injective (leftUnitIndex t l hl) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ he
  have ha := a.isLt
  have hc := c.isLt
  have hvals : i.val=j.val ∧ a.val=c.val := by
    dsimp only [leftUnitIndex] at he
    have ha' : a.val ≤ (if i.val=0 then 2*t else if i.val≤ l then 2 else 0) := by exact Nat.le_of_lt_succ ha
    have hc' : c.val ≤ (if j.val=0 then 2*t else if j.val≤ l then 2 else 0) := by exact Nat.le_of_lt_succ hc
    split at he <;> split at he <;>
      (try split at he) <;> (try split at he) <;> (try split at he) <;> (try split at he) <;>
      simp_all [leftUnitLength] <;> omega
  have hij : i=j := Fin.ext hvals.1
  cases hij
  congr 1
  exact Fin.ext hvals.2

theorem rightUnitIndex_injective {b : ℕ} (k : ℕ) (hk : k≤ b) :
    Function.Injective (rightUnitIndex k hk) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ he
  have ha := a.isLt
  have hc := c.isLt
  have hvals : i.val=j.val ∧ a.val=c.val := by
    dsimp only [rightUnitIndex] at he
    have ha' : a.val ≤ (if i.val< k then 2 else 0) := by exact Nat.le_of_lt_succ ha
    have hc' : c.val ≤ (if j.val< k then 2 else 0) := by exact Nat.le_of_lt_succ hc
    split at he <;> split at he <;>
      (try split at he) <;> (try split at he) <;>
      simp_all [rightUnitLength] <;> omega
  have hij : i=j := Fin.ext hvals.1
  cases hij
  congr 1
  exact Fin.ext hvals.2

theorem sum_leftUnitLength {b : ℕ} (t l : ℕ) (hl : l+1≤ b) :
    (∑ i : Fin b, (leftUnitLength t l i+1))=b+2*t+2*l := by
  classical
  haveI : NeZero b := ⟨by omega⟩
  have hform (i : Fin b) : leftUnitLength t l i =
      (if i.val=0 then 2*t else 0)+(if i.val≠ 0 ∧ i.val≤ l then 2 else 0) := by
    dsimp only [leftUnitLength]
    split <;> split <;> simp_all <;> omega
  have hzero : (univ.filter (fun i : Fin b => i.val=0)).card=1 := by
    have hs : univ.filter (fun i : Fin b => i.val=0)={0} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      simpa only [Fin.val_zero] using (Fin.val_eq_val i 0)
    rw [hs,card_singleton]
  have hpos : (univ.filter (fun i : Fin b => i.val≠ 0 ∧ i.val≤ l)).card=l := by
    have hs : univ.filter (fun i : Fin b => i.val≠ 0 ∧ i.val≤ l)=
        Ioc (0 : Fin b) ⟨l,by omega⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ioc, Fin.lt_def, Fin.le_def, Fin.val_zero]
      omega
    rw [hs,Fin.card_Ioc]
    simp
  simp_rw [hform]
  rw [sum_add_distrib, sum_add_distrib, sum_ite, sum_ite]
  simp only [sum_const, sum_const_zero, add_zero, nsmul_eq_mul, hzero, hpos,
    card_univ, Fintype.card_fin, one_mul, mul_one]
  norm_num
  omega

theorem sum_rightUnitLength {b : ℕ} (k : ℕ) (hk : k≤ b) :
    (∑ i : Fin b, (rightUnitLength k i+1))=b+2*k := by
  classical
  have hc : (univ.filter (fun i : Fin b => i.val< k)).card=k := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hk]
  simp only [rightUnitLength, sum_add_distrib, sum_ite, sum_const, sum_const_zero,
    add_zero, nsmul_eq_mul, hc, card_univ, Fintype.card_fin, mul_one]
  norm_num
  omega

end EC1PathUnits

end WholeModule88


/- Source module: EC1PackedCycle.lean -/
section WholeModule89
/-!
An explicit cycle from a core path and disjoint neighbor pairs on both sides.
New proof developed by @fqlx for the EC1 part of Erdős 556.
-/

open SimpleGraph Finset

namespace EC1PathUnits

/-- The supplied-pair version of bilateral packing.  The first `2*t+1` entries
of `p` form one path.  Each exceptional vertex is supplied two consecutive,
distinct core entries; all remaining core entries become singleton units. -/
theorem cycle_of_bilateral_packed_slots {V : Type*} (G : SimpleGraph V)
    {b t k l : ℕ} (hb : 2≤ b) (hk : k≤ b) (hl : l+1≤ b)
    (p : Fin (b+l+2*t) ↪ V) (q : Fin (b+k) ↪ V)
    (x : Fin k ↪ V) (y : Fin l ↪ V)
    (hpq : ∀ i j, p i≠ q j) (hpx : ∀ i j, p i≠ x j)
    (hpy : ∀ i j, p i≠ y j) (hqx : ∀ i j, q i≠ x j)
    (hqy : ∀ i j, q i≠ y j) (hxy : ∀ i j, x i≠ y j)
    (hcross : ∀ i j, G.Adj (p i) (q j))
    (hpath : ∀ i j, j.val=i.val+1 → j.val≤ 2*t → G.Adj (p i) (p j))
    (hxpair : ∀ (j : Fin k) (i : Fin (b+k)),
      (i.val=2*j.val ∨ i.val=2*j.val+1) → G.Adj (x j) (q i))
    (hypair : ∀ (j : Fin l) (i : Fin (b+l+2*t)),
      (i.val=2*t+2*j.val+1 ∨ i.val=2*t+2*j.val+2) → G.Adj (y j) (p i)) :
    cycleGraph (2*(b+k+l+t)) ⊑ G := by
  classical
  let X (i : Fin b) (j : Fin (leftUnitLength t l i+1)) : V :=
    Sum.elim p y (leftUnitIndex t l hl ⟨i,j⟩)
  let Y (i : Fin b) (j : Fin (rightUnitLength k i+1)) : V :=
    Sum.elim q x (rightUnitIndex k hk ⟨i,j⟩)
  have hX : Function.Injective (fun a : (i : Fin b) × Fin (leftUnitLength t l i+1) => X a.1 a.2) :=
    (p.injective.sumElim y.injective hpy).comp (leftUnitIndex_injective t l hl)
  have hY : Function.Injective (fun a : (i : Fin b) × Fin (rightUnitLength k i+1) => Y a.1 a.2) :=
    (q.injective.sumElim x.injective hqx).comp (rightUnitIndex_injective k hk)
  have hXY (i j : Fin b) (a : Fin (leftUnitLength t l i+1))
      (c : Fin (rightUnitLength k j+1)) : X i a≠ Y j c := by
    dsimp only [X,Y]
    cases leftUnitIndex t l hl ⟨i,a⟩ with
    | inl u =>
      cases rightUnitIndex k hk ⟨j,c⟩ with
      | inl z => exact hpq u z
      | inr z => exact hpx u z
    | inr u =>
      cases rightUnitIndex k hk ⟨j,c⟩ with
      | inl z => exact (hqy z u).symm
      | inr z => exact (hxy z u).symm
  have hXe (i : Fin b) (j : Fin (leftUnitLength t l i)) :
      G.Adj (X i j.castSucc) (X i j.succ) := by
    have hj := j.isLt
    by_cases hi : i.val=0
    · simp only [X,leftUnitIndex,hi,dif_pos,Sum.elim_inl]
      apply hpath
      · simp
      · have hlen : leftUnitLength t l i=2*t := by simp [leftUnitLength,hi]
        change j.val+1≤ 2*t
        omega
    · by_cases hi' : i.val≤ l
      · have hj' : j.val=0 ∨ j.val=1 := by
          have hlen : leftUnitLength t l i=2 := by simp [leftUnitLength,hi,hi']
          omega
        rcases hj' with hj'|hj'
        · simp only [X,leftUnitIndex,hi,hi',dif_neg,dif_pos,Fin.val_castSucc,
            Fin.val_succ,hj',Nat.zero_add,zero_div,zero_add,show (0:ℕ)≠ 1 by omega,
            add_zero,Sum.elim_inl,Sum.elim_inr]
          apply (hypair _ _ ?_).symm
          left
          change 2*t+2*i.val-1+0/2=2*t+2*(i.val-1)+1
          omega
        · simp only [X,leftUnitIndex,hi,hi',dif_neg,dif_pos,Fin.val_castSucc,
            Fin.val_succ,hj',show (2:ℕ)≠ 1 by omega,show (1:ℕ)+1=2 by omega,
            Nat.div_self,Sum.elim_inl,Sum.elim_inr]
          apply hypair
          right
          change 2*t+2*i.val-1+2/2=2*t+2*(i.val-1)+2
          omega
      · have hlen : leftUnitLength t l i=0 := by simp [leftUnitLength,hi,hi']
        omega
  have hYe (i : Fin b) (j : Fin (rightUnitLength k i)) :
      G.Adj (Y i j.castSucc) (Y i j.succ) := by
    have hj := j.isLt
    by_cases hi : i.val< k
    · have hj' : j.val=0 ∨ j.val=1 := by
        have hlen : rightUnitLength k i=2 := by simp [rightUnitLength,hi]
        omega
      rcases hj' with hj'|hj'
      · simp only [Y,rightUnitIndex,hi,dif_pos,Fin.val_castSucc,Fin.val_succ,hj',
          show (0:ℕ)≠ 1 by omega,zero_add,add_zero,zero_div,dif_neg,
          Sum.elim_inl,Sum.elim_inr]
        apply (hxpair _ _ ?_).symm
        exact Or.inl rfl
      · simp only [Y,rightUnitIndex,hi,dif_pos,Fin.val_castSucc,Fin.val_succ,hj',
          show (2:ℕ)≠ 1 by omega,show (1:ℕ)+1=2 by omega,Nat.div_self,dif_neg,
          Sum.elim_inl,Sum.elim_inr]
        apply hxpair
        exact Or.inr rfl
    · have hlen : rightUnitLength k i=0 := by simp [rightUnitLength,hi]
      omega
  have Xend (i : Fin b) (j : Fin (leftUnitLength t l i+1))
      (hj : j.val=0 ∨ j.val=leftUnitLength t l i) : ∃ a, X i j=p a := by
    dsimp only [X,leftUnitIndex]
    split
    · exact ⟨_,rfl⟩
    · rename_i hi
      split
      · rename_i hi'
        split
        · rename_i hj'
          have hlen : leftUnitLength t l i=2 := by simp [leftUnitLength,hi,hi']
          omega
        · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
  have Yend (i : Fin b) (j : Fin (rightUnitLength k i+1))
      (hj : j.val=0 ∨ j.val=rightUnitLength k i) : ∃ a, Y i j=q a := by
    dsimp only [Y,rightUnitIndex]
    split
    · rename_i hi
      split
      · rename_i hj'
        have hlen : rightUnitLength k i=2 := by simp [rightUnitLength,hi]
        omega
      · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  have hjXY (i : Fin b) :
      G.Adj (X i (Fin.last (leftUnitLength t l i))) (Y i 0) := by
    obtain ⟨a,ha⟩ := Xend i (Fin.last _) (Or.inr rfl)
    obtain ⟨c,hc⟩ := Yend i 0 (Or.inl rfl)
    rw [ha,hc]
    exact hcross a c
  have hjYX (i : Fin b) :
      G.Adj (Y i (Fin.last (rightUnitLength k i))) (X (finRotate b i) 0) := by
    obtain ⟨a,ha⟩ := Yend i (Fin.last _) (Or.inr rfl)
    obtain ⟨c,hc⟩ := Xend (finRotate b i) 0 (Or.inl rfl)
    rw [ha,hc]
    exact (hcross c a).symm
  have htotal : (∑ i : Fin b, (leftUnitLength t l i+1))+
      (∑ i : Fin b, (rightUnitLength k i+1))=2*(b+k+l+t) := by
    rw [sum_leftUnitLength t l hl,sum_rightUnitLength k hk]
    omega
  rw [←htotal]
  apply cycle_of_alternating_path_units G (leftUnitLength t l) (rightUnitLength k)
    X Y (by omega) hX hY hXY hXe hYe hjXY hjYX

end EC1PathUnits

end WholeModule89


/- Source module: EC1ExceptionPacking.lean -/
section WholeModule90
/-!
Bilateral packing of exceptional vertices using ordered degree bounds.
New proof developed by @fqlx for Lemmas 16/17 in the EC1 argument for Erdős 556.
The two ordered neighbor selections use Mathlib's proved finite Hall theorem.
-/

open SimpleGraph Finset

namespace EC1PathUnits

/-- Pack exceptional vertices on both sides of a complete join.  The selected
core vertices have capacities `b+l+2*t` and `b+k`; a path of `2*t` edges on the
first side balances the two sizes.  Each exceptional vertex needs only its
ordered number of neighbors, with the second-side neighbors avoiding the path. -/
theorem cycle_of_bilateral_exception_degrees {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {b t k l : ℕ} (hb : 2≤ b) (hk : k≤ b) (hl : l+1≤ b)
    (A B : Finset V) (hA : b+l+2*t≤ A.card) (hB : b+k≤ B.card)
    (x : Fin k ↪ V) (y : Fin l ↪ V) (P : Fin (2*t+1) ↪ V)
    (hAB : Disjoint A B) (hAx : ∀ i, x i∉A) (hAy : ∀ i, y i∉A)
    (hBx : ∀ i, x i∉B) (hBy : ∀ i, y i∉B) (hxy : ∀ i j, x i≠ y j)
    (hPA : ∀ i, P i∈A)
    (hcross : ∀ a∈A, ∀ z∈B, G.Adj a z)
    (hpath : ∀ i : Fin (2*t), G.Adj (P i.castSucc) (P i.succ))
    (hxdeg : ∀ i, 2*(i.val+1)≤(B.filter (fun z => G.Adj (x i) z)).card)
    (hydeg : ∀ i, 2*(i.val+1)≤
      (A.filter (fun a => a∉Set.range P ∧ G.Adj (y i) a)).card) :
    cycleGraph (2*(b+k+l+t)) ⊑ G := by
  classical
  obtain ⟨nx,hnx⟩ := choose_ordered_neighbor_pairs
    (fun i => B.filter (fun z => G.Adj (x i) z)) hxdeg
  obtain ⟨ny,hny⟩ := choose_ordered_neighbor_pairs
    (fun i => A.filter (fun a => a∉Set.range P ∧ G.Adj (y i) a)) hydeg
  let nxB : Fin (2*k) ↪ B :=
    ⟨fun i => ⟨nx i,(mem_filter.mp (hnx i)).1⟩,
      fun i j he => nx.injective (congrArg Subtype.val he)⟩
  let nyA : Fin (2*l) ↪ A :=
    ⟨fun i => ⟨ny i,(mem_filter.mp (hny i)).1⟩,
      fun i j he => ny.injective (congrArg Subtype.val he)⟩
  let PA : Fin (2*t+1) ↪ A :=
    ⟨fun i => ⟨P i,hPA i⟩,fun i j he => P.injective (congrArg Subtype.val he)⟩
  have hPny (i : Fin (2*t+1)) (j : Fin (2*l)) : PA i≠ nyA j := by
    intro he
    have he' : P i=ny j := congrArg Subtype.val he
    exact (mem_filter.mp (hny j)).2.1 ⟨i,he'⟩
  let S : (Fin (2*t+1) ⊕ Fin (2*l)) ↪ A :=
    ⟨Sum.elim PA nyA,PA.injective.sumElim nyA.injective hPny⟩
  let T : Fin (2*t+1+2*l) ↪ A := finSumFinEquiv.symm.toEmbedding.trans S
  have hinitA : 2*t+1+2*l≤ b+l+2*t := by omega
  obtain ⟨pA,hpA⟩ := FourBlockPaths.extend_fin_embedding hinitA T (by simpa using hA)
  have hinitB : 2*k≤ b+k := by omega
  obtain ⟨qB,hqB⟩ := FourBlockPaths.extend_fin_embedding hinitB nxB (by simpa using hB)
  let p : Fin (b+l+2*t) ↪ V :=
    ⟨fun i => (pA i).val,Subtype.val_injective.comp pA.injective⟩
  let q : Fin (b+k) ↪ V :=
    ⟨fun i => (qB i).val,Subtype.val_injective.comp qB.injective⟩
  have hp_mem (i) : p i∈A := (pA i).property
  have hq_mem (i) : q i∈B := (qB i).property
  have p_P (i : Fin (2*t+1)) :
      p ⟨i.val,by have := i.isLt; omega⟩=P i := by
    have he := hpA (Fin.castAdd (2*l) i)
    have hidx : Fin.castLE hinitA (Fin.castAdd (2*l) i)=
        (⟨i.val,by have := i.isLt; omega⟩ : Fin (b+l+2*t)) := Fin.ext rfl
    rw [hidx] at he
    have he' : pA ⟨i.val,by have := i.isLt; omega⟩ = PA i := by
      simpa [T,S] using he
    exact congrArg Subtype.val he'
  have p_ny (i : Fin (2*l)) :
      p ⟨2*t+1+i.val,by have := i.isLt; omega⟩=ny i := by
    have he := hpA (Fin.natAdd (2*t+1) i)
    have hidx : Fin.castLE hinitA (Fin.natAdd (2*t+1) i)=
        (⟨2*t+1+i.val,by have := i.isLt; omega⟩ : Fin (b+l+2*t)) := Fin.ext rfl
    rw [hidx] at he
    have he' : pA ⟨2*t+1+i.val,by have := i.isLt; omega⟩ = nyA i := by
      simpa [T,S] using he
    exact congrArg Subtype.val he'
  have q_nx (i : Fin (2*k)) :
      q ⟨i.val,by have := i.isLt; omega⟩=nx i := by
    exact congrArg Subtype.val (hqB i)
  apply cycle_of_bilateral_packed_slots G hb hk hl p q x y
  · intro i j he
    exact Finset.disjoint_left.mp hAB (hp_mem i) (he.symm ▸ hq_mem j)
  · intro i j he
    exact hAx j (he ▸ hp_mem i)
  · intro i j he
    exact hAy j (he ▸ hp_mem i)
  · intro i j he
    exact hBx j (he ▸ hq_mem i)
  · intro i j he
    exact hBy j (he ▸ hq_mem i)
  · exact hxy
  · intro i j
    exact hcross _ (hp_mem i) _ (hq_mem j)
  · intro i j hij hj
    have hi : i.val< 2*t+1 := by omega
    rw [p_P ⟨i.val,hi⟩,p_P ⟨j.val,by omega⟩]
    convert hpath ⟨i.val,by omega⟩ using 1
    congr 1
    congr 1
    exact Fin.ext hij
  · intro j i hi
    have hi' : i.val< 2*k := by have := j.isLt; omega
    rw [q_nx ⟨i.val,hi'⟩]
    have he : (⟨i.val/2,by omega⟩ : Fin k)=j := by
      apply Fin.ext
      change i.val/2=j.val
      omega
    simpa only [he] using (mem_filter.mp (hnx ⟨i.val,hi'⟩)).2
  · intro j i hi
    have hi' : i.val-(2*t+1)< 2*l := by have := j.isLt; omega
    have hival : 2*t+1+(i.val-(2*t+1))=i.val := by omega
    have he' := p_ny ⟨i.val-(2*t+1),hi'⟩
    have hidx : (⟨2*t+1+(i.val-(2*t+1)),by omega⟩ : Fin (b+l+2*t))=i :=
      Fin.ext hival
    rw [hidx] at he'
    rw [he']
    have he : (⟨(i.val-(2*t+1))/2,by omega⟩ : Fin l)=j := by
      apply Fin.ext
      change (i.val-(2*t+1))/2=j.val
      omega
    simpa only [he] using (mem_filter.mp (hny ⟨i.val-(2*t+1),hi'⟩)).2.2

end EC1PathUnits

end WholeModule90


/- Source module: EC1GraphPacking.lean -/
section WholeModule91
/-!
Graph-level packing interfaces for the finite EC1 terminal certificates.
New proofs developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

/-- Enumerate two disjoint finite sets, putting the first set first. -/
theorem ordered_union_embedding {V : Type*} [DecidableEq V]
    (S E : Finset V) (hSE : Disjoint S E) :
    ∃ f : Fin (S.card+E.card) ↪ V,
      (∀ i, i.val < S.card → f i ∈ S) ∧
      (∀ i, S.card ≤ i.val → f i ∈ E) ∧
      (∀ i, f i ∈ S∪E) := by
  classical
  let s := S.equivFin.symm
  let e := E.equivFin.symm
  let f (i : Fin (S.card+E.card)) : V :=
    if h : i.val < S.card then (s ⟨i.val,h⟩).val
    else (e ⟨i.val-S.card,by have := i.isLt; omega⟩).val
  have hf : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split at he  <;> split at he
    · have hv := congrArg Fin.val (s.injective (Subtype.ext he))
      exact Fin.ext hv
    · exact (Finset.disjoint_left.mp hSE (s _).property (he.symm ▸ (e _).property)).elim
    · exact (Finset.disjoint_left.mp hSE (s _).property (he ▸ (e _).property)).elim
    · have hv := congrArg Fin.val (e.injective (Subtype.ext he))
      apply Fin.ext
      dsimp only at hv
      omega
  refine ⟨⟨f,hf⟩,?_,?_,?_⟩
  · intro i hi
    change f i ∈ S
    dsimp only [f]
    rw [dif_pos hi]
    exact (s _).property
  · intro i hi
    change f i ∈ E
    dsimp only [f]
    rw [dif_neg (by omega)]
    exact (e _).property
  · intro i
    change f i ∈ S∪E
    dsimp only [f]
    split
    · exact mem_union_left _ (s _).property
    · exact mem_union_right _ (e _).property

end EC1GraphPacking

end WholeModule91


/- Source module: EC1PartPacking.lean -/
section WholeModule92
open SimpleGraph Finset

namespace EC1GraphPacking

/-- Removing the vertices of an injected finite path loses at most its number
of vertices from any prescribed neighborhood. -/
theorem card_neighbors_avoiding_path {V : Type*} [DecidableEq V]
    (A : Finset V) {n : ℕ} (P : Fin n ↪ V)
    (R : V → Prop) [DecidablePred R] :
    (A.filter R).card  ≤  (A.filter (fun a => a ∉ Set.range P ∧ R a)).card+n := by
  classical
  let Q := univ.image P
  have hQ : Q.card=n := by simp [Q,card_image_of_injective _ P.injective]
  have hsub : A.filter R  ⊆  (A.filter (fun a => a ∉ Set.range P ∧ R a))∪Q := by
    intro a ha
    by_cases h : a ∈ Set.range P
    · obtain ⟨i,rfl⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,h,(mem_filter.mp ha).2⟩)
  have h := (card_le_card hsub).trans (card_union_le ..)
  rwa [hQ] at h

/-- Put designated weak exceptional vertices before the ordinary exceptional
vertices on both sides, and apply the bilateral packing theorem. -/
theorem cycle_of_ordered_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {b t : ℕ}
    (hb : 2 ≤ b) (hk : S.card+(X\A).card ≤ b) (hl : T.card+(Y\B).card+1 ≤ b)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hA : b+(T.card+(Y\B).card)+2*t ≤ A.card)
    (hB : b+(S.card+(X\A).card) ≤ B.card)
    (P : Fin (2*t+1) ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin (2*t),G.Adj (P i.castSucc) (P i.succ))
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hSdeg : ∀x ∈ S,2*S.card ≤ (B.filter (fun z=> G.Adj x z)).card)
    (hEdeg : ∀x ∈ X\A,2*(S.card+(X\A).card) ≤ (B.filter (fun z=> G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,2*T.card ≤ (A.filter (fun a=> a ∉ Set.range P ∧ G.Adj y a)).card)
    (hFdeg : ∀y ∈ Y\B,2*(T.card+(Y\B).card) ≤ 
      (A.filter (fun a=> a ∉ Set.range P ∧ G.Adj y a)).card) :
    cycleGraph (2*(b+(S.card+(X\A).card)+(T.card+(Y\B).card)+t)) ⊑ G := by
  classical
  have hSX := (disjoint_union_right.mp hS).1
  have hSY := (disjoint_union_right.mp hS).2
  have hTX := (disjoint_union_right.mp hT).1
  have hTY := (disjoint_union_right.mp hT).2
  have hSE : Disjoint S (X\A) := hSX.mono_right sdiff_subset
  have hTF : Disjoint T (Y\B) := hTY.mono_right sdiff_subset
  obtain ⟨x,hxS,hxE,hx⟩ := ordered_union_embedding S (X\A) hSE
  obtain ⟨y,hyT,hyF,hy⟩ := ordered_union_embedding T (Y\B) hTF
  have hfull : Disjoint (X∪S) (Y∪T) := by
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hXY,hTX.symm⟩,
        disjoint_union_right.mpr ⟨hSY,hST⟩⟩
  have hxfull (i) : x i ∈ X∪S := by
    rcases mem_union.mp (hx i) with h|h
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mp h).1
  have hyfull (i) : y i ∈ Y∪T := by
    rcases mem_union.mp (hy i) with h|h
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mp h).1
  apply EC1PathUnits.cycle_of_bilateral_exception_degrees G hb hk hl A B hA hB x y P
  · exact hXY.mono hAX hBY
  · intro i hi
    rcases mem_union.mp (hx i) with h|h
    · exact Finset.disjoint_left.mp hSX h (hAX hi)
    · exact (mem_sdiff.mp h).2 hi
  · intro i hi
    exact Finset.disjoint_left.mp hfull (mem_union_left _ (hAX hi)) (hyfull i)
  · intro i hi
    exact Finset.disjoint_left.mp hfull (hxfull i) (mem_union_left _ (hBY hi))
  · intro i hi
    rcases mem_union.mp (hy i) with h|h
    · exact Finset.disjoint_left.mp hTY h (hBY hi)
    · exact (mem_sdiff.mp h).2 hi
  · intro i j he
    exact Finset.disjoint_left.mp hfull (hxfull i) (he.symm ▸ hyfull j)
  · exact hPA
  · exact hcross
  · exact hpath
  · intro i
    by_cases hi : i.val < S.card
    · exact (by omega : 2*(i.val+1) ≤ 2*S.card).trans (hSdeg _ (hxS i hi))
    · have hdeg := hEdeg _ (hxE i (by omega))
      have := i.isLt
      omega
  · intro i
    by_cases hi : i.val < T.card
    · exact (by omega : 2*(i.val+1) ≤ 2*T.card).trans (hTdeg _ (hyT i hi))
    · have hdeg := hFdeg _ (hyF i (by omega))
      have := i.isLt
      omega

end EC1GraphPacking

end WholeModule92


/- Source module: EC1PathPacking.lean -/
section WholeModule93
/-!
Packing around an arbitrary prescribed internal path in the EC1 main cases.
New proof developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

/-- The main path-packing interface. Small designated sets are placed first;
twelve suitable neighbors for each suffice, while ordinary exceptions use
the much larger nearly-complete neighborhoods of the cores. -/
theorem cycle_of_path_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {m e t : ℕ}
    (hm : 100*(e+6)+1000 ≤ m) (ht : t ≤ 2*e)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e)
    (hScard : S.card ≤ 6) (hTcard : T.card ≤ 6)
    (hXsize : m+t ≤ X.card+S.card) (hYsize : m-t ≤ Y.card+T.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (P : Fin (2*t+1) ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin (2*t),G.Adj (P i.castSucc) (P i.succ))
    (hSdeg : ∀x ∈ S,12 ≤ (B.filter (fun z=> G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,12 ≤ (A.filter (fun a=> a ∉ Set.range P ∧ G.Adj y a)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let k := S.card+(X\A).card
  let l := T.card+(Y\B).card
  let b := m-t-k-l
  have hEX := card_sdiff_add_card_eq_card hAX
  have hFY := card_sdiff_add_card_eq_card hBY
  have hkbound : k ≤ e+6 := by dsimp [k]; omega
  have hlbound : l ≤ e+6 := by dsimp [l]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hl : l+1 ≤ b := by dsimp [b]; omega
  have hAcap : b+l+2*t ≤ A.card := by dsimp [b,k,l] at *; omega
  have hBcap : b+k ≤ B.card := by dsimp [b,k,l] at *; omega
  have hN : b+(S.card+(X\A).card)+(T.card+(Y\B).card)+t=m := by
    dsimp [b,k,l]
    omega
  rw [←hN]
  apply cycle_of_ordered_parts G X Y A B S T hb hk hl hAX hBY hXY hS hT hST
    hAcap hBcap P hPA hpath hcross
  · intro x hx
    have h := hSdeg x hx
    omega
  · intro x hx
    have hbad := hEholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=> G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro y hy
    have h := hTdeg y hy
    omega
  · intro y hy
    have hbad := hFholes y hy
    have hsum := card_filter_add_card_filter_not (s:=A) (fun a=> G.Adj y a)
    have hloss := card_neighbors_avoiding_path A P (fun a=> G.Adj y a)
    dsimp [k,l,b] at *
    omega

/-- A convenient stronger-degree version measured before removing the path.
The path has at most `4*e+1` vertices, so the displayed lower bound leaves
at least twelve neighbors afterwards. -/
theorem cycle_of_path_parts_of_strong_degrees {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {m e t : ℕ}
    (hm : 100*(e+6)+1000 ≤ m) (ht : t ≤ 2*e)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e)
    (hScard : S.card ≤ 6) (hTcard : T.card ≤ 6)
    (hXsize : m+t ≤ X.card+S.card) (hYsize : m-t ≤ Y.card+T.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (P : Fin (2*t+1) ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin (2*t),G.Adj (P i.castSucc) (P i.succ))
    (hSdeg : ∀x ∈ S,10*(e+6)+10 ≤ (B.filter (fun z=> G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,10*(e+6)+10 ≤ (A.filter (fun a=> G.Adj y a)).card) :
    cycleGraph (2*m) ⊑ G := by
  apply cycle_of_path_parts G X Y A B S T hm ht hAX hBY hXY hS hT hST hE hF
    hScard hTcard hXsize hYsize hcross hEholes hFholes P hPA hpath
  · intro x hx
    have h := hSdeg x hx
    omega
  · intro y hy
    have h := hTdeg y hy
    have hloss := card_neighbors_avoiding_path A P (fun a=> G.Adj y a)
    omega

end EC1GraphPacking

end WholeModule93


/- Source module: EGMinimal.lean -/
section WholeModule94
/- Source extraction audit, 2026-11-28.
Copied unchanged from open-math-agents accepted proof
Erdos556.erdos_556.variants.luczak_asymptotic.R1.H2.lean, sections dK,d0,cB,dh.
Original integration credit Hanan Beer; reused plby/lean-proofs commit
8822f7ddef30fadbd92e1c6ab4ed897af356af5e; original notices retained.
-/

section dK
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song, Yury Kudryashov
-/
namespace Erdos556.Function
open Filter _root_.Function
variable {α:Type*} [PartialOrder α] [hα:WellFoundedGT α] {f:α → α}
lemma Monotone.eventuallyConst_atTop {ι:Type*}
    [SemilatticeSup ι] [Nonempty ι] {g:ι → α} (hg:Monotone g) :
    EventuallyConst g atTop:=by
  rw [Filter.eventuallyConst_atTop]
  obtain ⟨x,hx⟩ : ∃ x,g x=_:=hα.wf.min_mem _ (Set.range_nonempty _)
  refine ⟨x,fun z hz ↦ ?_⟩
  have hxz:g x ≤ g z:=hg hz
  have hnlt: ¬g x < g z:=by
    simpa [hx] using hα.wf.not_lt_min (Set.range g) (Set.mem_range_self z)
  exact (eq_of_le_of_not_lt hxz hnlt).symm
lemma rH (hf:id ≤ f) (x:α) :
    EventuallyConst (fun n ↦ f^[n] x) atTop:=
  Monotone.eventuallyConst_atTop (fun _ _ h ↦ monotone_iterate_of_id_le hf h x)
noncomputable def ai {f:ℕ → α} (hf:EventuallyConst f atTop) :=
  (eventuallyConst_atTop.mp hf).choose
noncomputable def rT (hf:id ≤ f) (x:α) : ℕ:=
  ai (rH hf x)
lemma wK (hf:id ≤ f) (x:α) :
    ∀ m ≥ rT hf x,
      f^[m] x =f^[rT hf x] x :=
  (eventuallyConst_atTop.mp (rH hf x)).choose_spec
noncomputable def v3 (hf:id ≤ f) (x:α) :=
  f^[rT hf x] x
lemma t0 (hf:id ≤ f) (x:α) :
    IsFixedPt f (v3 hf x) :=by
  unfold IsFixedPt
  simp only [v3,← iterate_succ_apply']
  apply wK
  simp
lemma tJ (hf:id ≤ f) (x:α) : x ≤ v3 hf x :=by
  simp only [v3]
  conv_lhs=> rw [← iterate_zero_apply f x]
  apply f.monotone_iterate_of_id_le hf
  simp
end Erdos556.Function
end dK
section d0
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song
-/
/-
# Bondy--Chvátal theorem
This is the proved Mathlib development by Shuhao Song from commit
`c83689ab8f` of the `meow-sister/BondyChvatal_PR` branch, vendored here
because the theorem is not part of the Mathlib v4.33.0 module set.
-/
namespace SimpleGraph
open Walk Function Erdos556.Function
open scoped List
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
def rO:=by
  classical
  exact { (u,v) : V × V | G.degree u +G.degree v ≥ (Fintype.card V) ∧ u ≠ v ∧ ¬G.Adj u v}
noncomputable def qg:SimpleGraph V :=by
  classical
  exact if h : (rO G).Nonempty then
    G ⊔ edge h.some.1 h.some.2
  else
    G
omit [DecidableEq V] in
lemma s6:G ≤ qg G :=by
  classical
  unfold qg
  split_ifs with h
  repeat simp
noncomputable def qE:=Erdos556.Function.v3 s6 G
omit [DecidableEq V] in
lemma sa: (qg G \ G).edgeSet.Subsingleton:=by
  classical
  unfold qg
  split_ifs with h
  · simp only [sup_sdiff_left_self,edgeSet_sdiff]
    apply Set.Subsingleton.anti (t:= (edge h.some.1 h.some.2).edgeSet)
    · have:h.some.1 ≠ h.some.2:=h.some_mem.2.1
      simp [edgeSet_edge_of_ne this]
    · apply Set.sdiff_subset
  · simp
omit [DecidableEq V] in
lemma xx {u v :V} (huv: ¬G.Adj u v)
    (huv':G.qg.Adj u v) :
    G.qg.deleteEdges {s(u,v)} = G:=by
  classical
  rw [← edgeSet_inj]
  ext e
  simp only [edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff]
  apply Iff.intro
  · rintro ⟨he₁,he₂⟩
    by_contra he₃
    have mem₁:e ∈ (qg G \ G).edgeSet:=by simpa using ⟨he₁,he₃⟩
    have mem₂:s(u,v) ∈ (qg G \ G).edgeSet:=by simpa using ⟨huv',huv⟩
    exact he₂ <| (sa G) mem₁ mem₂
  · intro he
    apply And.intro (edgeSet_mono (s6 G) he)
    intro he'
    simp only [he',mem_edgeSet] at he
    exact huv he
omit [DecidableEq V] in
lemma uY:
    qg G =G ↔ rO G = ∅ :=by
  classical
  unfold qg
  split_ifs with h
  · have: (G ⊔ edge h.some.1 h.some.2=G) ↔ False:=by
      rw [sup_eq_left,iff_false]
      intro hle
      have hedge: (edge h.some.1 h.some.2).Adj h.some.1 h.some.2:=
        (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h.some_mem.2.1⟩
      exact h.some_mem.2.2 (hle hedge)
    simp only [this,false_iff]
    simpa [← Set.not_nonempty_iff_eq_empty] using h
  · simpa [← Set.not_nonempty_iff_eq_empty] using h
omit [DecidableEq V] in
open Classical in
lemma zF:qg G =G ↔
    ∀ {u} {v},u ≠ v → G.degree u +G.degree v ≥ (Fintype.card V) → G.Adj u v:=by
  classical
  rw [uY]
  constructor
  · intro hempty u v huv hdeg
    by_contra hadj
    have hmem: (u,v) ∈ rO G := ⟨hdeg,huv,hadj⟩
    rw [hempty] at hmem
    exact hmem
  · intro h
    ext ⟨u,v⟩
    constructor
    · intro huv
      exact (huv.2.2 (h huv.2.1 huv.1)).elim
    · intro hfalse
      exact hfalse.elim
omit [DecidableEq V] in
open Classical in
lemma zr {u v :V} (huv: ¬G.Adj u v)
    (huv':G.qg.Adj u v) :
    G.degree u +G.degree v ≥ (Fintype.card V) :=by
  classical
  have ne: (rO G).Nonempty:=by
    by_contra h
    simp only [Set.nonempty_iff_ne_empty,← uY,Decidable.not_not] at h
    rw [h] at huv'
    exact huv huv'
  let w :=ne.some
  have prop₁:G.degree w.1+G.degree w.2 ≥ (Fintype.card V) :=ne.some_mem.1
  have mem₁:s(u,v) ∈ (qg G \ G).edgeSet:=by simpa using ⟨huv',huv⟩
  have mem₂:s(w.1,w.2) ∈ (qg G \ G).edgeSet:=by
    have prop₂:w.1 ≠ w.2:=ne.some_mem.2.1
    have prop₃: ¬G.Adj w.1 w.2:=ne.some_mem.2.2
    have G_eq:G.qg=G ⊔ edge w.1 w.2:=by simp [qg,ne,w]
    simpa [-Prod.mk.eta,G_eq,edge_adj] using And.intro prop₂ prop₃
  have edge_eq:= (sa G mem₁ mem₂).symm
  simp only [Prod.mk.eta,Sym2.eq,Sym2.rel_iff'] at edge_eq
  rcases edge_eq with h | h
  · rw [h] at prop₁
    simpa using prop₁
  · rw [h] at prop₁
    rw [add_comm]
    simpa using prop₁
omit [DecidableEq V] in
lemma rs:G ≤ qE G :=by
  classical
  rw [qE]
  apply Erdos556.Function.tJ
omit [DecidableEq V] in
open Classical in
lemma rK: ∀ {u} {v},u ≠ v →
    G.qE.degree u +G.qE.degree v ≥ (Fintype.card V) →
      G.qE.Adj u v:=by
  classical
  have:qg (qE G) = qE G :=
    t0 s6 G
  rwa [zF] at this
variable {G}
namespace Walk
variable {a:V} {p:G.Walk a a}
omit [Fintype V] in
protected theorem IsHamiltonianCycle.aC [Finite V] (hp:p.IsHamiltonianCycle)
    {H:SimpleGraph V} (h: ∀ e ∈ p.edges,e ∈ H.edgeSet) :
    (p.transfer H h).IsHamiltonianCycle:=by
  classical
  let:=Fintype.ofFinite V
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hp.isCycle.transfer h,by simpa using hp.length_eq⟩
omit [DecidableEq V] [Fintype V] in
private lemma IsCycle.rB (hp:p.IsCycle)
    {d e :G.Dart} (hd:d ∈ p.darts) (he:e ∈ p.darts)
    (hfst:d.fst=e.fst) : d=e:=by
  classical
  obtain ⟨i,hi,rfl⟩ :=List.getElem_of_mem hd
  obtain ⟨j,hj,rfl⟩ :=List.getElem_of_mem he
  have hget:p.getVert i =p.getVert j :=by
    simpa [p.darts_getElem_eq_getVert i hi,p.darts_getElem_eq_getVert j hj] using hfst
  have hi':i ≤ p.length-1:=by
    have hi_len:i < p.length:=by simpa using hi
    omega
  have hj':j ≤ p.length-1:=by
    have hj_len:j < p.length:=by simpa using hj
    omega
  have hij:=hp.getVert_injOn' hi' hj' hget
  subst j
  rfl
omit [DecidableEq V] [Fintype V] in
private lemma IsCycle.zU (hp:p.IsCycle)
    {d e :G.Dart} (hd:d ∈ p.darts) (he:e ∈ p.darts)
    (hsnd:d.snd=e.snd) : d=e:=by
  classical
  obtain ⟨i,hi,rfl⟩ :=List.getElem_of_mem hd
  obtain ⟨j,hj,rfl⟩ :=List.getElem_of_mem he
  have hget:p.getVert (i+1) = p.getVert (j+1) :=by
    simpa [p.darts_getElem_eq_getVert i hi,p.darts_getElem_eq_getVert j hj] using hsnd
  have hi':i < p.length:=by simpa using hi
  have hj':j < p.length:=by simpa using hj
  have hij:=hp.getVert_injOn
    (show 1 ≤ i +1 ∧ i+1 ≤ p.length by omega)
    (show 1 ≤ j +1 ∧ j+1 ≤ p.length by omega) hget
  have:i=j:=Nat.add_right_cancel hij
  subst j
  rfl
omit [DecidableEq V] [Fintype V] in
private lemma uj {u v :V}
    {r:G.Walk u v} (hnodup:r.support.dropLast.Nodup)
    {d e :G.Dart} (hd:d ∈ r.darts) (he:e ∈ r.darts)
    (hfst:d.fst=e.fst) : d=e:=by
  classical
  obtain ⟨i,hi,rfl⟩ :=List.getElem_of_mem hd
  obtain ⟨j,hj,rfl⟩ :=List.getElem_of_mem he
  have hi':i < r.support.dropLast.length:=by simpa using hi
  have hj':j < r.support.dropLast.length:=by simpa using hj
  have hget:r.support.dropLast[i]'hi'=r.support.dropLast[j]'hj':=by
    simpa [r.fst_darts_getElem hi,r.fst_darts_getElem hj] using hfst
  have hij:= (List.Nodup.getElem_inj_iff hnodup).mp hget
  subst j
  rfl
private theorem rV
    (hp:p.length=Fintype.card V) (hV:3 ≤ Fintype.card V)
    (hsupport:p.support.tail.toFinset=Finset.univ) :
    p.IsHamiltonianCycle:=by
  classical
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_,hp⟩
  rw [isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_,by omega⟩
  apply IsPath.mk'
  rw [support_tail_of_not_nil p (by rw [not_nil_iff_lt_length,hp];omega)]
  have hcard:p.support.tail.toFinset.card=p.support.tail.length:=by
    rw [hsupport]
    simp [hp]
  have hmulti: ((p.support.tail:Multiset V).toFinset.card=
      (p.support.tail:Multiset V).card) :=by simpa using hcard
  simpa using Multiset.toFinset_card_eq_card_iff_nodup.mp hmulti
namespace IsHamiltonianCycle
omit [Fintype V]
variable (b:V)
private lemma yk (hp:p.IsHamiltonianCycle) : b ∈ p.support.tail:=by
  classical
  rw [← support_tail_of_not_nil p hp.not_nil]
  exact hp.isHamiltonian_tail.mem_support b
private lemma zj (hp:p.IsHamiltonianCycle) :
    b ∈ p.support.dropLast:=by
  classical
  have hb:b ∈ p.tail.support:=by
    simpa [support_tail_of_not_nil p hp.not_nil] using hp.yk b
  have hb':b ∈ p.dropLast.support:=
    (List.Perm.mem_iff (support_tail_perm_support_dropLast p)).mp hb
  simpa [support_dropLast hp.not_nil] using hb'
noncomputable def zf (hp:p.IsHamiltonianCycle) : G.Dart:=
  Exists.choose <| show ∃ d ∈ p.darts,d.fst=b by
    simpa [← Walk.map_fst_darts] using hp.zj b
noncomputable def qk (hp:p.IsHamiltonianCycle) : V:=
  (hp.zf b).snd
lemma qH (hp:p.IsHamiltonianCycle) :
    ∃ d ∈ p.darts,d.fst=b ∧ d.snd=hp.qk b :=by
  classical
  unfold qk zf
  generalize_proofs hd
  have hspec:=hd.choose_spec
  set d :=hd.choose
  exact ⟨d,hspec.1,hspec.2,rfl⟩
lemma xe (hp:p.IsHamiltonianCycle) : Function.Injective hp.qk:=by
  classical
  intro v₁ v₂ hnext
  obtain ⟨d₁,hd₁,hd₁fst,hd₁snd⟩ :=hp.qH v₁
  obtain ⟨d₂,hd₂,hd₂fst,hd₂snd⟩ :=hp.qH v₂
  have heq:d₁=d₂:=hp.isCycle.zU hd₁ hd₂ <| by
    rw [hd₁snd,hd₂snd]
    exact hnext
  rw [← hd₁fst,← hd₂fst,heq]
lemma uE (hp:p.IsHamiltonianCycle)
    {i:ℕ} (hi:i < p.length) (hi':p.getVert i =b) :
    p.getVert (i+1) = hp.qk b :=by
  classical
  have hiD:i < p.darts.length:=by simpa using hi
  have hdi:p.darts[i] ∈ p.darts:=List.getElem_mem hiD
  obtain ⟨d,hd,hdfst,hdsnd⟩ :=hp.qH b
  have hfst:p.darts[i].fst=d.fst:=by
    rw [p.darts_getElem_eq_getVert i hiD,hdfst]
    exact hi'
  have heq:=hp.isCycle.rB hdi hd hfst
  have hsnd:=congrArg (fun z :G.Dart ↦ z.snd) heq
  rw [p.darts_getElem_eq_getVert i hiD,hdsnd] at hsnd
  exact hsnd
lemma tX (hp:p.IsHamiltonianCycle) (hb:b ∈ p.support) (c:V) :
    ((hp.rotate hb).qk c) = hp.qk c :=by
  classical
  obtain ⟨d₁,hd₁,hd₁fst,hd₁snd⟩ := (hp.rotate hb).qH c
  obtain ⟨d₂,hd₂,hd₂fst,hd₂snd⟩ :=hp.qH c
  have hd₁':d₁ ∈ p.darts:=by
    simpa using (List.IsRotated.mem_iff (rotate_darts p b hb)).mp hd₁
  have heq:d₁=d₂:=hp.isCycle.rB hd₁' hd₂ <| by
    rw [hd₁fst,hd₂fst]
  rw [← hd₁snd,← hd₂snd,heq]
variable {b}
theorem t7 (hp:p.IsHamiltonianCycle) : hp.qk b ≠ b :=by
  classical
  obtain ⟨d,-,hdfst,hdsnd⟩ :=hp.qH b
  intro h
  exact d.adj.ne (hdfst.trans (hdsnd.trans h).symm)
theorem tL (hp:p.IsHamiltonianCycle) :
    hp.qk (hp.qk b) ≠ b:=by
  classical
  have hb:b ∈ p.support:=hp.mem_support b
  let q :=p.rotate b hb
  have hq:q.IsHamiltonianCycle:=hp.rotate hb
  have hlen:3 ≤ q.length:=hq.isCycle.three_le_length
  have hq0:q.getVert 0 =b:=by simp [q]
  have hq1:q.getVert 1 =hq.qk b :=
    hq.uE b (i:=0) (by omega) hq0
  have hq2:q.getVert 2 =hq.qk (hq.qk b) :=
    hq.uE (hq.qk b) (i:=1) (by omega) hq1
  have hrot: ∀ c,hq.qk c =hp.qk c :=by
    intro c
    change (hp.rotate hb).qk c =hp.qk c
    exact IsHamiltonianCycle.tX b hp hb c
  simp only [hrot] at hq1 hq2
  intro h
  have h02:q.getVert 0 =q.getVert 2 :=by rw [hq0,hq2,h]
  have:=hq.isCycle.getVert_injOn'
    (show 0 ≤ q.length-1 by omega)
    (show 2 ≤ q.length-1 by omega) h02
  omega
end IsHamiltonianCycle
end Walk
private theorem zi
    {u u' v v':V} {p:G.Walk u u'}
    (hV: (Fintype.card V) ≥ 3) (hp:p.support ~ Finset.univ.toList)
    (ne:v ≠ u') (vu':G.Adj v u') (v'u:G.Adj v' u)
    (d:G.Dart) (hd:d ∈ p.darts) (hd₁:d.fst=v) (hd₂:d.snd=v') :
    IsHamiltonian G :=by
  classical
  have hv:v ∈ p.support:=by simp [List.Perm.mem_iff hp]
  have not_nil: ¬(p.dropUntil v hv).Nil:=not_nil_of_ne ne
  have snd_eq_v': (p.dropUntil v hv).getVert 1 =v':=by
    have hsupport:p.support.Nodup:=by
      rw [List.Perm.nodup_iff hp]
      apply Finset.nodup_toList
    have hdrop:p.support.dropLast.Nodup:=p.support.dropLast_prefix.nodup hsupport
    have hfirst: (p.dropUntil v hv).firstDart not_nil ∈ p.darts:=
      p.darts_dropUntil_subset_darts hv
        ((p.dropUntil v hv).firstDart_mem_darts not_nil)
    have heq: (p.dropUntil v hv).firstDart not_nil=d:=
      uj hdrop hfirst hd (by simp [hd₁])
    have hsnd:=congrArg (fun z :G.Dart ↦ z.snd) heq
    simpa [hd₂] using hsnd
  let q := (p.takeUntil _ hv)
    |>.append vu'.toWalk
    |>.append (p.dropUntil v hv |>.tail |>.reverse.copy rfl snd_eq_v')
    |>.append v'u.toWalk
  suffices q.IsHamiltonianCycle from fun _ ↦ ⟨u,q,this⟩
  apply rV
  · have hsum: (p.takeUntil v hv).length+ (p.dropUntil v hv).length=p.length:=by
      have hwalk:=congrArg Walk.length (p.take_spec hv)
      simpa only [Walk.length_append] using hwalk
    have:=calc
      p.length+1=p.support.length:=by simp
      _=Finset.univ.toList.length:=by apply List.Perm.length_eq hp
      _= (Fintype.card V) :=by simp
    have:=Walk.length_tail_add_one not_nil
    simp [q,add_assoc]
    omega
  · assumption
  · simp only [tail_support_append,support_cons,support_nil,List.tail_cons,support_copy,
      support_reverse,List.append_assoc,
      List.cons_append,List.toFinset_append,List.toFinset_cons,
      List.toFinset_nil,insert_empty_eq,Finset.union_insert,Finset.eq_univ_iff_forall,
      Finset.mem_insert,Finset.mem_union,List.mem_toFinset,Finset.mem_singleton,
      Finset.notMem_empty,false_or,q]
    intro w
    by_contra hw
    simp only [not_or] at hw
    rcases hw with ⟨hw₁,hw₂,hw₃,hw₄⟩
    have mem_tail:w ∈ p.support.tail:=by
      have mem:w ∈ p.support:=by simp [List.Perm.mem_iff hp]
      rw [← Walk.cons_tail_support] at mem
      simp only [List.mem_cons] at mem
      exact mem.resolve_left hw₄
    have not_mem_drop:w ∉ (p.dropUntil v hv).support.tail:=by
      have tail_not_nil: (p.dropUntil v hv).support.tail ≠ [] :=by
        have hpos:0 < (p.dropUntil v hv).length:=
          not_nil_iff_lt_length.mp not_nil
        apply List.ne_nil_of_length_pos
        rw [List.length_tail,length_support]
        omega
      have: (p.dropUntil v hv).support.tail.getLast tail_not_nil=u':=by
        rw [List.getLast_tail,getLast_support]
      have hw_dropLast:
          w ∉ (p.dropUntil v hv).support.tail.dropLast:=by
        simpa only [List.tail_reverse,List.mem_reverse,
          support_tail_of_not_nil _ not_nil] using hw₃
      intro hwmem
      rw [← List.dropLast_append_getLast tail_not_nil,this,
        List.mem_append,List.mem_singleton] at hwmem
      exact hwmem.elim hw_dropLast hw₁
    have append:p.support.tail=
        (p.takeUntil v hv).support.tail++ (p.dropUntil v hv).support.tail:=by
      rw [← tail_support_append,take_spec]
    simp only [append,List.mem_append] at mem_tail
    rcases mem_tail with h | h
    · exact hw₂ h
    · exact not_mem_drop h
open Classical in
private theorem xN
    {u v :V} {q:G.qg.Walk u u} (hq:q.IsHamiltonianCycle)
    (hV: (Fintype.card V) ≥ 3) (huv:G.degree u +G.degree v ≥ (Fintype.card V))
    (hv:v=hq.qk u) (not_adj: ¬G.Adj u v) :
    ∃ w w' d,G.Adj w v ∧ G.Adj w' u ∧ d ∈ q.darts ∧ d.fst=w' ∧ d.snd=w:=by
  classical
  let X := (hq.qk ·) '' {w | G.Adj u w} \ {u}
  let Y := {w | G.Adj v w} \ {hq.qk v}
  have cardX:G.degree u -1 ≤ X.toFinset.card:=calc
    _= (G.neighborFinset u).card-1:=by simp
    _= (Finset.univ.filter (G.Adj u)).card-1:=by rw [neighborFinset_eq_filter]
    _ ≤ ((Finset.univ.filter (G.Adj u)).image (hq.qk ·)).card-
        ({u} : Finset _).card:=by
      simp [Finset.card_image_of_injective _ hq.xe]
    _ ≤ (((Finset.univ.filter (G.Adj u)).image (hq.qk ·)) \ {u}).card:=by
      apply Finset.le_card_sdiff
    _=_:=by simp [X]
  have cardY:G.degree v -1 ≤ Y.toFinset.card:=calc
    _= (G.neighborFinset v).card-1:=by simp
    _ ≤ (Finset.univ.filter (G.Adj v)).card- ({hq.qk v} : Finset _).card:=by
      simp [neighborFinset_eq_filter]
    _ ≤ (Finset.univ.filter (G.Adj v) \ {hq.qk v}).card:=by
      apply Finset.le_card_sdiff
    _=_:=by simp [Y]
  have card_union: (X ∪ Y).toFinset.card ≤ (Fintype.card V) - 3:=calc
    _ ≤ ({v,hq.qk v,u}ᶜ:Finset _).card:=by
      apply Finset.card_le_card
      rw [Finset.subset_compl_comm]
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton,Set.toFinset_union,
        Set.toFinset_sdiff,Set.toFinset_image,Set.toFinset_ofPred,Set.toFinset_singleton,
        Finset.compl_union,Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff,
        Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,not_and,
        Decidable.not_not,forall_exists_index,and_imp,X,Y] at hw ⊢
      apply And.intro
      · intro w' adj qk
        rcases hw with hw | hw | hw
        · rw [hw,hv] at qk
          rw [hq.xe qk] at adj
          simp at adj
        · rw [hw] at qk
          rw [hq.xe qk] at adj
          exact False.elim (not_adj adj)
        · exact hw
      · intro adj
        rcases hw with hw | hw | hw
        · rw [hw] at adj
          simp at adj
        · exact hw
        · rw [hw] at adj
          exact False.elim (not_adj adj.symm)
    _=_:=by
      suffices ({v,hq.qk v,u} : Finset _).card=3 by rw [Finset.card_compl,this]
      rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem]
      · simp
      · simpa [hv] using hq.tL
      · simpa [hv] using And.intro hq.t7.symm hq.t7
  have non_empty: (X ∩ Y).toFinset.card ≠ 0:=fun h ↦ by
    suffices (Fintype.card V) - 2 ≤ (Fintype.card V) - 3 by omega
    calc
      _ ≤ (G.degree u +G.degree v) - 2:=Nat.sub_le_sub_right huv _
      _ ≤ (G.degree u -1) + (G.degree v -1) :=by omega
      _ ≤ X.toFinset.card+Y.toFinset.card:=add_le_add cardX cardY
      _= (X ∪ Y).toFinset.card+ (X ∩ Y).toFinset.card:=by
        simpa [-Set.toFinset_card] using (Finset.card_union_add_card_inter _ _).symm
      _ ≤ (Fintype.card V) - 3+0:=add_le_add card_union (le_of_eq h)
      _= (Fintype.card V) - 3:=by simp
  obtain ⟨w,hw⟩ :=Finset.card_ne_zero.mp non_empty
  simp only [Set.toFinset_inter,Set.toFinset_sdiff,Set.toFinset_image,
    Set.toFinset_ofPred,Set.toFinset_singleton,Finset.mem_inter,Finset.mem_sdiff,
    Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
    X,Y] at hw
  rcases hw with ⟨⟨⟨w',hw'₁,hw'₂⟩,-⟩,hw₂,-⟩
  obtain ⟨d,hd₁,hd₂⟩ :=hq.qH w'
  rw [hw'₂] at hd₂
  exact ⟨w,w',d,hw₂.symm,hw'₁.symm,hd₁,hd₂⟩
theorem yp (hG:IsHamiltonian (qg G)) :
    IsHamiltonian G :=by
  classical
  by_cases trivial:Fintype.card V =1
  · exact absurd trivial
  · by_contra nonHamiltonian
    obtain ⟨a,p,hp⟩ :=hG trivial
    obtain ⟨d,hd,hd'⟩ : ∃ d ∈ p.darts,¬G.Adj d.fst d.snd:=by
      by_contra h
      simp only [not_exists,not_and,Decidable.not_not] at h
      have edgeSubset (e) (he:e ∈ p.edges) : e ∈ G.edgeSet:=by
        simp only [edges,List.mem_map] at he
        obtain ⟨d,hd,hd'⟩ :=he
        rw [← hd']
        exact h _ hd
      let q :=p.transfer G edgeSubset
      suffices q.IsHamiltonianCycle from nonHamiltonian (fun _ ↦ ⟨a,q,this⟩)
      exact hp.aC edgeSubset
    set u :=d.fst
    set v :=d.snd
    have hu:u ∈ p.support:=Walk.dart_fst_mem_support_of_mem_darts _ hd
    let q :=p.rotate u hu
    have hq:q.IsHamiltonianCycle:=hp.rotate hu
    have hd_q:d ∈ q.darts:=by
      simpa [q] using List.IsRotated.mem_iff (rotate_darts p u hu) |>.mpr hd
    have q_not_nil: ¬q.Nil:=by
      erw [nil_rotate]
      exact hp.1.not_nil
    have next_u_eq_v:q.getVert 1 =v:=by
      have heq:q.firstDart q_not_nil=d:=
        hq.isCycle.rB (q.firstDart_mem_darts q_not_nil) hd_q (by simp [u])
      have hsnd:=congrArg (fun z :G.qg.Dart ↦ z.snd) heq
      simpa [v] using hsnd
    have uv_not_edge:s(u,v) ∉ q.tail.edges:=by
      have:q=cons (q.adj_snd q_not_nil) q.tail:=by
        exact (q.cons_tail_eq q_not_nil).symm
      have:q.edges=s(u,v) ::q.tail.edges:=by
        simp only [this,edges_cons]
        simp [next_u_eq_v]
      intro h
      have nodup:=hq.1.edges_nodup
      rw [this] at nodup
      exact List.not_nodup_cons_of_mem h nodup
    have G_closure_del:G.qg.deleteEdges {s(u,v)} = G:=by
      exact xx _ hd' d.adj
    let q':=q.tail
      |>.toDeleteEdge s(u,v) uv_not_edge
      |>.transfer G (by
        simp (config:= {singlePass:=true}) only [← G_closure_del]
        exact edges_subset_edgeSet _)
      |>.copy next_u_eq_v rfl
    have perm_q':q'.support ~ Finset.univ.toList:=by
      rw [isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one] at hq
      simp only [transfer_transfer,support_copy,support_transfer,
        List.perm_iff_count,q']
      intro a
      rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
      simpa [support_tail_of_not_nil _ q_not_nil] using hq.2 _
    have hV: (Fintype.card V) ≥ 3:=hq.length_eq ▸ hq.isCycle.three_le_length
    have deg_sum:=zr G hd' d.adj
    have next_u:v=hq.qk u :=by
      obtain ⟨d',hd'₁,hd'₂,hd'₃⟩ :=hq.qH u
      have heq:d=d':=
        hq.isCycle.rB hd_q hd'₁ (by simpa [u] using hd'₂.symm)
      change d.snd=hq.qk u
      rw [← hd'₃]
      exact congrArg (fun z :G.qg.Dart ↦ z.snd) heq
    obtain ⟨w,w',d',hw,hw',d'_mem,hd'₁,hd'₂⟩ :=
      xN hq hV deg_sum next_u hd'
    have q'_support:q'.support=q.support.tail:=by
      simp [q',support_tail_of_not_nil _ q_not_nil]
    obtain ⟨i,i_lt,hi⟩ :=List.getElem_of_mem d'_mem
    simp only [length_darts] at i_lt
    have hi_darts:i < q.darts.length:=by simpa using i_lt
    rw [← hi,q.darts_getElem_eq_getVert i hi_darts] at hd'₂
    rw [← hi,q.darts_getElem_eq_getVert i hi_darts] at hd'₁
    change q.getVert i =w' at hd'₁
    change q.getVert (i+1) = w at hd'₂
    have i_nz:i ≠ 0:=by
      rintro rfl
      have huw':u=w':=by simpa using hd'₁
      exact G.loopless.irrefl _ (huw' ▸ hw'.symm)
    have i_min_1:i-1 < q'.darts.length:=by
      have q'_length:q'.length=q.length-1:=by
        simp [transfer_transfer,length_copy,length_transfer,q']
      simp [q'_length]
      omega
    have hd''₁: (q'.darts[i-1]).fst=w':=by
      rw [q'.darts_getElem_eq_getVert (i-1) i_min_1]
      change q'.getVert (i-1) = w'
      rw [show q'.getVert (i-1) = q.tail.getVert (i-1) by
        simp only [Walk.getVert_eq_getD_support,support_copy,support_transfer,q']]
      rw [q.getVert_tail,show i -1+1=i by omega,hd'₁]
    have hd''₂: (q'.darts[i-1]).snd=w:=by
      rw [q'.darts_getElem_eq_getVert (i-1) i_min_1]
      change q'.getVert (i-1+1) = w
      rw [show q'.getVert (i-1+1) = q.tail.getVert (i-1+1) by
        simp only [Walk.getVert_eq_getD_support,support_copy,support_transfer,q']]
      rw [q.getVert_tail,show i -1+1+1=i+1 by omega,hd'₂]
    have w'_ne_u:w' ≠ u:=fun eq ↦ by simp [eq] at hw'
    have Hamiltonian:=
      zi hV perm_q' w'_ne_u hw' hw q'.darts[i-1]
      (List.getElem_mem i_min_1) hd''₁ hd''₂
    exact nonHamiltonian Hamiltonian
private theorem yt {n} (hG: ¬IsHamiltonian G) :
    ¬IsHamiltonian (qg^[n] G) :=by
  classical
  induction n with
  | zero=> simpa
  | succ m ih=>
    rw [add_comm]
    contrapose ih
    simp only [iterate_add_apply,iterate_one] at ih ⊢
    exact yp ih
theorem sI:IsHamiltonian (qE G) ↔ IsHamiltonian G :=by
  classical
  apply Iff.intro <;> intro hG
  · unfold qE Erdos556.Function.v3 at hG
    contrapose hG
    exact yt hG
  · exact IsHamiltonian.mono (rs _) hG
private theorem wg (hV:3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsHamiltonian:=by
  classical
  obtain ⟨r,hr⟩ : ∃ r,Fintype.card V =r+3:=
    ⟨Fintype.card V -3,by omega⟩
  let e :Fin (r+3) ≃ V:=by
    simpa [hr] using (Fintype.equivFin V).symm
  let f :cycleGraph (r+3) →g (⊤ : SimpleGraph V) :=
    ⟨fun x ↦ e x,fun {a b} hab ↦ by
      simp only [top_adj,ne_eq]
      exact e.injective.ne hab.ne⟩
  let p := (cycleGraph.cycle r).map f
  intro _
  refine ⟨f 0,p,?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_,?_⟩
  · exact cycleGraph.isCycle_cycle.map e.injective
  · simp [p,hr]
theorem x3 [DecidableRel G.Adj] (hV: (Fintype.card V) ≥ 3)
    (hG: ∀ u,2*G.degree u ≥ (Fintype.card V)) : G.IsHamiltonian:=by
  classical
  suffices G.qE= (⊤ : SimpleGraph V) from
    sI.mp (this ▸ wg hV)
  rw [eq_top_iff]
  intro u v ne
  simp only [top_adj,ne_eq] at ne
  apply rK G ne
  calc
    (Fintype.card V) ≤ G.degree u +G.degree v :=by
      have:=hG u
      have:=hG v
      omega
    _ ≤ G.qE.degree u +G.qE.degree v :=
      add_le_add (G.degree_le_of_le (v:=u) (rs G))
        (G.degree_le_of_le (v:=v) (rs G))
end SimpleGraph
end d0
section cB
namespace Erdos556
open SimpleGraph
def ed {k n :ℕ} (h:k ≤ n) :
    (pathGraph k).Copy (pathGraph n) where
  toHom:=
    { toFun:=Fin.castLE h
      map_rel':=by
        intro a b hab
        simpa only [pathGraph_adj,Fin.val_castLE] using hab}
  injective':=fun _ _ he=> Fin.ext (congrArg (Fin.val (n:=n)) he)
theorem wH {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {u v :V} (p:G.Walk u v) (hp:p.IsHamiltonian)
    (hcard:3 ≤ Fintype.card V) (hdeg:Fintype.card V ≤ G.degree u +G.degree v) :
    G.IsHamiltonian:=by
  classical
  have hlen:=hp.length_eq
  have hlen₂:2 ≤ p.length:=by omega
  have hne:u ≠ v:=by
    intro h
    have heq:p.getVert 0 =p.getVert p.length:=by simpa using h
    have hi:0=p.length:=hp.isPath.getVert_injOn (by simp) (by simp) heq
    omega
  have hcl:=G.rs
  have hcladj:G.qE.Adj u v:=G.rK hne
    (hdeg.trans (Nat.add_le_add (G.degree_le_of_le (v:=u) hcl)
      (G.degree_le_of_le (v:=v) hcl)))
  have hsub: ∀ e ∈ p.edges,e ∈ G.qE.edgeSet:=
    fun _ he ↦ edgeSet_mono hcl (p.edges_subset_edgeSet he)
  let p':=p.transfer G.qE hsub
  have hp':p'.IsHamiltonian:=by
    apply (hp.isPath.transfer hsub).isHamiltonian_of_mem
    intro x
    rw [Walk.support_transfer]
    exact hp.mem_support x
  let q :=Walk.cons hcladj.symm p'
  have hq:q.IsCycle:=by
    apply (Walk.cons_isCycle_iff p' hcladj.symm).mpr
    refine ⟨hp'.isPath,?_⟩
    intro he
    have h :=hp'.isPath.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    have hp'len:p'.length=p.length:=Walk.length_transfer p hsub
    omega
  have hqham:q.IsHamiltonianCycle:=by
    apply Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    refine ⟨hq,?_⟩
    dsimp only [q,p']
    rw [Walk.length_cons,Walk.length_transfer]
    omega
  exact (SimpleGraph.sI (G:=G)).mp (fun _ ↦ ⟨v,q,hqham⟩)
theorem s7 {V:Type*} [Fintype V]
    [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {u v :V} (p:G.Walk u v) (hp:p.IsPath)
    (hlen:2 ≤ p.length)
    (hdeg:p.length+1 ≤
      (G.induce {x | x ∈ p.support}).degree ⟨u,p.start_mem_support⟩ +
      (G.induce {x | x ∈ p.support}).degree ⟨v,p.end_mem_support⟩) :
    cycleGraph (p.length+1) ⊑ G.induce {x | x ∈ p.support} :=by
  classical
  let S :Set V := {x | x ∈ p.support}
  let p':=p.induce S (fun _ hx ↦ hx)
  have hp':p'.IsPath:=by
    apply (Walk.isPath_map_iff_of_injective (f:= (Embedding.induce (G:=G) S).toHom)
      (p:=p') (Embedding.induce (G:=G) S).injective).mp
    rw [Walk.map_induce]
    exact hp
  have hham:p'.IsHamiltonian:=by
    apply hp'.isHamiltonian_of_mem
    intro x
    rw [Walk.support_induce]
    simpa only [List.mem_attachWith] using (show x.val ∈ p.support from x.property)
  have hcard:Fintype.card S =p.length+1:=by
    have hS:S= (p.support.toFinset:Set V) :=by ext x;simp [S]
    calc
      Fintype.card S =S.ncard:=Nat.card_eq_fintype_card.symm
      _=p.support.toFinset.card:=by rw [hS,Set.ncard_coe_finset]
      _=p.length+1:=by
        rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
  have hG:=wH (G.induce S) p' hham
    (by rw [hcard];omega) (by rw [hcard];exact hdeg)
  obtain ⟨z,q,hq⟩ :=hG (by rw [hcard];omega)
  have hc:cycleGraph (p.length+1) ⊑ G.induce S :=
    (cycleGraph_isContained_iff (by omega)).mpr
      ⟨z,q,hq.isCycle,hq.length_eq.trans hcard⟩
  exact hc
theorem uz {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {u v :V} (p:G.Walk u v) (hp:p.IsPath)
    (hlen:2 ≤ p.length)
    (hdeg:p.length+1 ≤
      (G.induce {x | x ∈ p.support}).degree ⟨u,p.start_mem_support⟩ +
      (G.induce {x | x ∈ p.support}).degree ⟨v,p.end_mem_support⟩) :
    cycleGraph (p.length+1) ⊑ G:=
  (s7 G p hp hlen hdeg).trans
    (Embedding.induce {x | x ∈ p.support}).isContained
theorem vK {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (hconn:G.Connected) {v:V} (q:G.Walk v v) (hq:q.IsCycle)
    (hmax: ∀ {a b :V} (p:G.Walk a b),p.IsPath → p.length < q.length) :
    G.IsHamiltonian:=by
  classical
  have hall: ∀ x,x ∈ q.support:=by
    intro x
    by_contra hx
    obtain ⟨p⟩ :=hconn.preconnected v x
    obtain ⟨d,_,hd,hdout⟩ :=p.exists_boundary_dart {z | z ∈ q.support}
      q.start_mem_support hx
    let r :=q.rotate d.fst hd
    have hr:r.IsCycle:=hq.rotate hd
    have houts:d.snd ∉ r.tail.support:=by
      intro hmem
      have hmem':d.snd ∈ r.support:=by
        rw [← Walk.cons_support_tail hr.not_nil]
        exact List.mem_cons_of_mem _ hmem
      exact hdout ((q.mem_support_rotate_iff d.fst hd).mp hmem')
    have hp':=hr.isPath_tail.concat houts d.adj
    have hlt:=hmax _ hp'
    have heq: (r.tail.concat d.adj).length=q.length:=by
      rw [Walk.length_concat,Walk.length_tail,Walk.length_rotate]
      exact Nat.sub_add_cancel (by have:=hq.three_le_length;omega)
    rw [heq] at hlt
    exact hlt.false
  refine fun _ ↦ ⟨v,q,⟨hq,?_⟩⟩
  apply hq.isPath_tail.isHamiltonian_of_mem
  intro x
  have hx:=hall x
  rw [← Walk.cons_tail_support q] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact q.tail.end_mem_support
  · rwa [Walk.support_tail_of_not_nil q hq.not_nil]
lemma sD {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (S:Set V) [DecidablePred (· ∈ S)]
    (v:V) (hv:v ∈ S) (hwithin: ∀ w,G.Adj v w → w ∈ S) :
    (G.induce S).degree ⟨v,hv⟩ = G.degree v :=by
  classical
  let e : (G.induce S).neighborSet ⟨v,hv⟩ ≃ G.neighborSet v :=
    { toFun:=fun w ↦ ⟨w.val.val,w.property⟩
      invFun:=fun w ↦ ⟨⟨w.val,hwithin w.val w.property⟩,w.property⟩
      left_inv:=fun _ ↦ rfl
      right_inv:=fun _ ↦ rfl}
  rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
  exact Fintype.card_congr e
theorem sV {V:Type*}
    [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (hconn:G.Connected) {u v :V} (p:G.Walk u v) (hp:p.IsPath)
    (hmax: ∀ {a b :V} (q:G.Walk a b),q.IsPath → q.length ≤ p.length)
    (hlen:2 ≤ p.length) (hdeg:p.length+1 ≤ G.degree u +G.degree v) :
    G.IsHamiltonian:=by
  classical
  have hstart: ∀ w,G.Adj u w → w ∈ p.support:=by
    intro w hw
    by_contra hnot
    have hq: (Walk.cons hw.symm p).IsPath:= (Walk.cons_isPath_iff _ _).mpr ⟨hp,hnot⟩
    have h :=hmax _ hq
    simp only [Walk.length_cons] at h
    omega
  have hend: ∀ w,G.Adj v w → w ∈ p.support:=by
    intro w hw
    by_contra hnot
    have h :=hmax _ (hp.concat hnot hw)
    simp only [Walk.length_concat] at h
    omega
  have hcopy:=uz G p hp hlen (by
    rw [sD G {x | x ∈ p.support} u p.start_mem_support hstart,
      sD G {x | x ∈ p.support} v p.end_mem_support hend]
    exact hdeg)
  obtain ⟨x,q,hq,hqlen⟩ := (cycleGraph_isContained_iff (by omega)).mp hcopy
  apply vK G hconn q hq
  intro a b r hr
  rw [hqlen]
  exact Nat.lt_succ_of_le (hmax r hr)
end Erdos556
end cB
section dh
namespace Erdos556
open SimpleGraph
theorem z8 {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (u:V) (hu:2 ≤ G.degree u) :
    ∃ (a b :V) (p:G.Walk a b),p.IsPath ∧ p.length=2:=by
  classical
  have hnb:1 < (G.neighborFinset u).card:=by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ :=Finset.one_lt_card.mp hnb
  have hua:G.Adj u a:= (G.mem_neighborFinset u a).mp ha
  have hub:G.Adj u b:= (G.mem_neighborFinset u b).mp hb
  let p :=Walk.cons hua.symm (Walk.cons hub Walk.nil)
  refine ⟨a,b,p,?_,rfl⟩
  simp [p,Walk.cons_isPath_iff,hua.ne.symm,hub.ne,hab]
theorem ur {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (hconn:G.Connected)
    (d:ℕ) (hd:2 ≤ d) (hdeg: ∀ v,d ≤ G.degree v) :
    ∃ (u v :V) (p:G.Walk u v),p.IsPath ∧
      min (2*d+1) (Fintype.card V) ≤ p.length+1:=by
  classical
  have:Nonempty V :=hconn.nonempty
  obtain ⟨u,v,p,hp,hmax⟩ :=Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u,v,p,hp,?_⟩
  by_contra hlong
  have hshort:p.length+1 < min (2*d+1) (Fintype.card V) :=by omega
  obtain ⟨a,b,q,hq,hqlen⟩ :=z8 G u (hd.trans (hdeg u))
  have hlen:2 ≤ p.length:=by
    have h :=hmax a b q hq
    omega
  have hham:=sV G hconn p hp
    (fun {_ _} q hq=> hmax _ _ q hq) hlen (by
      have hu:=hdeg u
      have hv:=hdeg v
      omega)
  obtain ⟨z,q,hq⟩ :=hham (by omega)
  have h :=hmax _ _ q.tail hq.isCycle.isPath_tail
  rw [Walk.length_tail,hq.length_eq] at h
  omega
theorem wk {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hmax: ∀ {u v} (p:G.Walk u v),p.IsPath → p.length ≤ 1) (v:V) :
    G.degree v ≤ 1 :=by
  classical
  by_contra h
  obtain ⟨a,b,p,hp,hlen⟩ :=z8 G v (by omega)
  have:=hmax p hp
  omega
theorem vW {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hmax: ∀ {u v} (p:G.Walk u v),p.IsPath → p.length ≤ 0) (v:V) :
    G.degree v =0:=by
  classical
  by_contra h
  have hn: (G.neighborFinset v).Nonempty:=by
    rw [← Finset.card_pos,card_neighborFinset_eq_degree]
    omega
  obtain ⟨w,hw⟩ :=hn
  have hadj:G.Adj v w:= (G.mem_neighborFinset v w).mp hw
  have hp: (Walk.cons hadj Walk.nil).IsPath:=by
    simp [Walk.cons_isPath_iff,hadj.ne]
  have:=hmax _ hp
  simp only [Walk.length_cons,Walk.length_nil] at this
  omega
theorem tc {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (C:G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] (v:C) :
    C.toSimpleGraph.degree v =G.degree v.val:=by
  classical
  let e :C.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val:=
    { toFun:=fun w => ⟨w.val.val,w.property⟩
      invFun:=fun w => ⟨⟨w.val,C.mem_supp_of_adj_mem_supp v.property w.property⟩,
        w.property⟩
      left_inv:=fun _ => rfl
      right_inv:=fun _ => rfl}
  rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
  exact Fintype.card_congr e
theorem wP {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ) (hk:2 ≤ k)
    (hmin: ∀ v,k < 2*G.degree v)
    (hmax: ∀ {u v} (p:G.Walk u v),p.IsPath → p.length ≤ k) (v:V) :
    G.degree v ≤ k :=by
  classical
  let C :=G.connectedComponentMk v
  have hd: ∀ w:C,k/2+1 ≤ C.toSimpleGraph.degree w :=by
    intro w
    rw [tc]
    have h :=hmin w.val
    omega
  obtain ⟨a,b,p,hp,hlen⟩ :=ur C.toSimpleGraph
    C.connected_toSimpleGraph (k/2+1) (by omega) hd
  have hp': (p.map C.toSimpleGraph_hom).IsPath:=
    hp.map (by intro x y h;exact Subtype.ext h)
  have hbound:=hmax _ hp'
  rw [Walk.length_map] at hbound
  have hcard:Fintype.card C ≤ k +1:=by omega
  let v':C:= ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
  have hdeg:=C.toSimpleGraph.degree_lt_card_verts v'
  rw [tc] at hdeg
  exact Nat.le_of_lt_succ (hdeg.trans_le hcard)
theorem vi {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ)
    (hdeg: ∀ v,G.degree v ≤ k) :
    2*G.edgeFinset.card ≤ k*Fintype.card V :=by
  classical
  calc
    2*G.edgeFinset.card= ∑ v,G.degree v :=G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v:V,k:=Finset.sum_le_sum fun v _=> hdeg v
    _=k*Fintype.card V :=by simp [Nat.mul_comm]
universe u
private theorem a3 (N:ℕ) :
    ∀ (V:Type u) [Fintype V]
      (G:SimpleGraph V) [DecidableRel G.Adj],Fintype.card V =N →
      ∀ k :ℕ,
      (∀ {a b :V} (p:G.Walk a b),p.IsPath → p.length ≤ k) →
      2*G.edgeFinset.card ≤ k*Fintype.card V :=by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih=>
      intro V _ G _ hcard k hmax
      classical
      by_cases hsmall:k ≤ 1
      · apply vi G k
        intro v
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with rfl | rfl
        · exact (vW G hmax v).le
        · exact wk G hmax v
      · have hk:2 ≤ k:=by omega
        by_cases hlow: ∃ v,2*G.degree v ≤ k
        · obtain ⟨v,hv⟩ :=hlow
          let S :Set V := {v}ᶜ
          let H :=G.induce S
          have hS:Fintype.card S =Fintype.card V -1:=by
            simpa [S] using Set.card_ne_eq v
          have hpos:0 < Fintype.card V :=Fintype.card_pos_iff.mpr ⟨v⟩
          have hlt:Fintype.card S < N :=by omega
          have hmaxH: ∀ {a b :S} (p:H.Walk a b),p.IsPath → p.length ≤ k:=by
            intro a b p hp
            let f := (Embedding.induce (G:=G) S).toHom
            have hp': (p.map f).IsPath:=hp.map (by
              intro x y h
              exact Subtype.ext h)
            simpa only [Walk.length_map] using hmax (p.map f) hp'
          have hrec:=ih (Fintype.card S) hlt S H rfl k hmaxH
          have hedge:H.edgeFinset.card+G.degree v =G.edgeFinset.card:=by
            dsimp [H,S]
            rw [card_edgeFinset_induce_compl_singleton,
              card_edgeFinset_deleteIncidenceSet]
            exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
          have hcardadd:Fintype.card S +1=Fintype.card V :=by omega
          nlinarith
        · apply vi G k
          apply wP G k hk
          · intro v
            by_contra h
            exact hlow ⟨v,by omega⟩
          · exact hmax
theorem ty {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ)
    (hmax: ∀ {a b :V} (p:G.Walk a b),p.IsPath → p.length ≤ k) :
    2*G.edgeFinset.card ≤ k*Fintype.card V :=
  a3 (Fintype.card V) V G rfl k hmax
theorem z6 {V:Type*} [Fintype V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ)
    (he:k*Fintype.card V < 2 *G.edgeFinset.card) :
    ∃ (a b :V) (p:G.Walk a b),p.IsPath ∧ k < p.length:=by
  classical
  by_contra h
  push Not at h
  have hb:=ty G k (fun p hp=> h _ _ p hp)
  omega
end Erdos556
end dh

namespace ErdosGallaiPath

open SimpleGraph

/-- The Erdős–Gallai upper bound in terms of the maximum path length in edges. -/
theorem edge_bound_of_path_length_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hmax : ∀ {a b : V} (p : G.Walk a b), p.IsPath → p.length ≤ k) :
    2 * G.edgeFinset.card ≤ k * Fintype.card V :=
  Erdos556.ty G k hmax

/-- More than `k * |V| / 2` edges force a path with more than `k` edges. -/
theorem exists_long_path_of_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (he : k * Fintype.card V < 2 * G.edgeFinset.card) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ k < p.length :=
  Erdos556.z6 G k he

end ErdosGallaiPath

end WholeModule94


/- Source module: EC1CorePaths.lean -/
section WholeModule95
open Finset SimpleGraph

namespace EC1CorePaths

/-- A convenient unequal-path consequence of Erdős--Gallai.  The numerical
range here is deliberately small compared with the core size; no sharp
three-color path Ramsey theorem is assumed. -/
theorem prescribed_path {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) (A : Finset V) (d : Fin 3 → ℕ)
    (hd : ∀ i, 1 ≤ d i)
    (hsize : 2*(d 0+d 1+d 2) ≤ A.card)
    (hcover : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i, (c i).Adj x y) :
    ∃ i, ∃ p : Fin (2*d i+1) ↪ V,
      (∀ j, p j ∈ A) ∧
      (∀ j : Fin (2*d i), (c i).Adj (p j.castSucc) (p j.succ)) := by
  classical
  by_contra hbad
  let g : Fin 3 → SimpleGraph A := fun i => (c i).induce (A : Set V)
  have hbnd (i : Fin 3) : 2*(g i).edgeFinset.card ≤ (2*d i-1)*A.card := by
    apply (ErdosGallaiPath.edge_bound_of_path_length_le (g i) (2*d i-1) ?_).trans_eq (by simp)
    intro u v w hw
    by_contra hlong
    have hlen : 2*d i ≤ w.length := by omega
    let p : Fin (2*d i+1) ↪ V := ⟨fun j => (w.getVert j.val).val, by
      intro a b hab
      apply Fin.ext
      apply hw.getVert_injOn
      · change a.val ≤ w.length
        have := a.isLt
        omega
      · change b.val ≤ w.length
        have := b.isLt
        omega
      · exact Subtype.ext hab⟩
    apply hbad
    refine ⟨i,p,fun j => (w.getVert j.val).property,?_⟩
    intro j
    exact w.adj_getVert_succ (i := j.val) (by have := j.isLt; omega)
  have hcov : (⊤ : SimpleGraph A).edgeFinset ⊆
      univ.biUnion (fun i : Fin 3 => (g i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset,mem_edgeSet,top_adj] at he
      obtain ⟨i,hi⟩ := hcover x.val x.property y.val y.property
        (fun h => he (Subtype.ext h))
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_edgeFinset.mpr hi⟩
  have hcard : (⊤ : SimpleGraph A).edgeFinset.card ≤ ∑ i : Fin 3, (g i).edgeFinset.card :=
    (card_le_card hcov).trans card_biUnion_le
  have htop : (⊤ : SimpleGraph A).edgeFinset.card = Nat.choose A.card 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V:=A)
  have hchoose : 2*Nat.choose A.card 2 = A.card*(A.card-1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  have hedges : A.card*(A.card-1) ≤
      2*((g 0).edgeFinset.card+(g 1).edgeFinset.card+(g 2).edgeFinset.card) := by
    rw [htop] at hcard
    rw [← hchoose]
    have h := Nat.mul_le_mul_left 2 hcard
    simpa only [Fin.sum_univ_three,add_assoc] using h
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hcoef : (2*d 0-1)+(2*d 1-1)+(2*d 2-1)+2 ≤ A.card := by omega
  have hmul := Nat.mul_le_mul_right A.card hcoef
  have hpred : A.card-1+1=A.card := by omega
  have h0 := hbnd 0
  have h1 := hbnd 1
  have h2 := hbnd 2
  nlinarith

/-- Keep a prescribed initial segment of an embedded path. -/
theorem initial_segment {V : Type*} (G : SimpleGraph V) {a b : ℕ}
    (hab : a ≤ b) (p : Fin (b+1) ↪ V)
    (hp : ∀ i : Fin b, G.Adj (p i.castSucc) (p i.succ)) :
    ∃ q : Fin (a+1) ↪ V,
      (∀ i : Fin a, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i, ∃ j, q i=p j) := by
  let q : Fin (a+1) ↪ V := (Fin.castLEEmb (Nat.add_le_add_right hab 1)).trans p
  refine ⟨q,?_,fun i => ⟨Fin.castLE (Nat.add_le_add_right hab 1) i,rfl⟩⟩
  intro i
  exact hp (Fin.castLE hab i)


end EC1CorePaths

end WholeModule95


/- Source module: EC1PositiveCase.lean -/
section WholeModule96
open Finset SimpleGraph EC1Pattern

namespace EC1PositiveCase

theorem sum_at_partners (a : Fin 4) (s : Fin 4 → ℕ) :
    s a+s (partner 0 a)+s (partner 1 a)+s (partner 2 a) = ∑ j, s j := by
  fin_cases a <;> simp [partner,Fin.sum_univ_four] <;> omega

/-- The EC1 main case in which exactly one enlarged block reaches `m`.
An Erdős--Gallai path handles its partner deficit; if it is too long for the
available excess, a three-color pigeonhole assigns enough special vertices
to one of the three partner blocks. -/
theorem cycle_of_large_part {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFT : ∀ i, Disjoint F (T i))
    (hF : F.card ≤ 6)
    (hcount : (∑ j, (T j).card)+F.card = 4*m)
    (hcore : ∀ j, m ≤ (W j).card+e)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (pairColour i j)).Adj v w)).card ≤ 12)
    (a : Fin 4) (ha : m ≤ (T a).card)
    (hsmall : ∀ i : Fin 3, (T (partner i a)).card < m) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  let d : Fin 3 → ℕ := fun i => m-(T (partner i a)).card
  let excess := (T a).card-m
  have hdpos : ∀ i, 1 ≤ d i := by intro i; have h:=hsmall i; dsimp [d]; omega
  have hdle : ∀ i, d i ≤ e := by
    intro i
    have hc := hcore (partner i a)
    have hs := card_le_card (hWT (partner i a))
    dsimp [d]; omega
  have hdadd : ∀ i, (T (partner i a)).card+d i=m := by
    intro i
    have hs:=hsmall i
    dsimp [d]; omega
  have hexcess : (T a).card=m+excess := by dsimp [excess]; omega
  have hbalance : d 0+d 1+d 2=excess+F.card := by
    have hs := sum_at_partners a (fun j => (T j).card)
    have h0:=hdadd 0
    have h1:=hdadd 1
    have h2:=hdadd 2
    omega
  have hpathsize : 2*(d 0+d 1+d 2) ≤ (W a).card := by
    have hc:=hcore a
    have h0:=hdle 0
    have h1:=hdle 1
    have h2:=hdle 2
    omega
  obtain ⟨i,P,hPA,hP⟩ := EC1CorePaths.prescribed_path c (W a) d hdpos hpathsize
    (fun x _ y _ hxy => hcover x y hxy)
  have hpack (j : Fin 3) (t : ℕ) (ht : t ≤ 2*e)
      (Q : Fin (2*t+1) ↪ V) (hQA : ∀ k, Q k ∈ W a)
      (hQ : ∀ k : Fin (2*t), (c j).Adj (Q k.castSucc) (Q k.succ))
      (S : Finset V) (hSF : S ⊆ F)
      (hX : m+t ≤ (T a).card) (hY : m-t ≤ (T (partner j a)).card+S.card)
      (hdeg : ∀ v ∈ S, 10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card) :
      cycleGraph (2*m) ⊑ c j := by
    apply EC1GraphPacking.cycle_of_path_parts_of_strong_degrees (P := Q) (c j)
      (T a) (T (partner j a)) (W a) (W (partner j a)) ∅ S hm ht
      (hWT a) (hWT (partner j a)) (hTdis a (partner j a) (partner_ne j a).symm)
      (by simp) (disjoint_union_right.mpr
        ⟨(hFT a).mono_left hSF,(hFT (partner j a)).mono_left hSF⟩)
      (by simp) (hextras a) (hextras (partner j a)) (by simp)
      ((card_le_card hSF).trans hF)
      (by simpa using hX) hY
    · simpa only [partner_colour] using hjoin a (partner j a) (partner_ne j a).symm
    · intro x hx
      simpa only [partner_colour] using hholes a x hx (partner j a) (partner_ne j a)
    · intro y hy
      have hc : pairColour (partner j a) a=j := by rw [pairColour_symm,partner_colour]
      simpa only [hc] using hholes (partner j a) y hy a (partner_ne j a).symm
    · exact hQA
    · exact hQ
    · simp
    · exact hdeg
  by_cases hfit : d i ≤ excess
  · refine ⟨i,hpack i (d i) (by have h:=hdle i; omega) P hPA hP ∅ (empty_subset F) ?_ ?_ ?_⟩
    · omega
    · have h:=hdadd i; simp only [card_empty,add_zero]; omega
    · simp
  · have hlarge : excess < d i := by omega
    have hmajor (v : V) (hv : v ∈ F) :
        ∃ j : Fin 3, 10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card := by
      have hvout : v ∉ W a := fun h => Finset.disjoint_left.mp (hFT a) hv (hWT a h)
      have hs := EC1RegularPartition.colour_degree_sum c hcover hunique (W a) v hvout
      have hc:=hcore a
      by_contra! hn
      have h0:=hn 0
      have h1:=hn 1
      have h2:=hn 2
      omega
    have hmajor' (v : V) : ∃ j : Fin 3, v ∈ F →
        10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card := by
      by_cases hv : v ∈ F
      · obtain ⟨j,hj⟩ := hmajor v hv
        exact ⟨j,fun _=> hj⟩
      · exact ⟨0,fun h=>(hv h).elim⟩
    choose colour hcolour using hmajor'
    let S : Fin 3 → Finset V := fun j => F.filter (fun v=> colour v=j)
    have hSF : ∀ j, S j ⊆ F := fun _ => filter_subset _ _
    have hSdeg : ∀ j, ∀ v ∈ S j,
        10*(e+6)+10 ≤ ((W a).filter ((c j).Adj v)).card := by
      intro j v hv
      obtain ⟨hvF,hvj⟩ := mem_filter.mp hv
      simpa only [hvj] using hcolour v hvF
    have hScount : (S 0).card+(S 1).card+(S 2).card=F.card := by
      have h := sum_card_fiberwise_eq_card_filter F (univ : Finset (Fin 3)) colour
      simpa [S,Fin.sum_univ_three,add_assoc] using h
    let q : Fin 3 → ℕ := fun j => if j=i then d j-excess else d j
    have hqsum : q 0+q 1+q 2=F.card := by
      fin_cases i <;> simp [q] at hlarge ⊢ <;> omega
    have hexists : ∃ j, q j ≤ (S j).card := by
      by_contra! hn
      have h0:=hn 0
      have h1:=hn 1
      have h2:=hn 2
      omega
    obtain ⟨j,hj⟩ := hexists
    by_cases hji : j=i
    · subst j
      have hQi : excess ≤ d i := by omega
      obtain ⟨Q,hQ,hQr⟩ := EC1CorePaths.initial_segment (c i)
        (Nat.mul_le_mul_left 2 hQi) P hP
      have hQA : ∀ k, Q k ∈ W a := by
        intro k
        obtain ⟨l,hl⟩:=hQr k
        rw [hl]
        exact hPA l
      refine ⟨i,hpack i excess (by have h:=hdle i; omega) Q hQA hQ (S i) (hSF i)
        (by omega) ?_ (hSdeg i)⟩
      have hd:=hdadd i
      have hj' : d i-excess ≤ (S i).card := by simpa [q] using hj
      omega
    · obtain ⟨Q,_hQ,hQr⟩ := EC1CorePaths.initial_segment (c i) (Nat.zero_le (2*d i)) P hP
      have hQA : ∀ k, Q k ∈ W a := by
        intro k
        obtain ⟨l,hl⟩:=hQr k
        rw [hl]
        exact hPA l
      refine ⟨j,hpack j 0 (by omega) Q hQA (fun k=> Fin.elim0 k) (S j) (hSF j)
        (by simpa using ha) ?_ (hSdeg j)⟩
      have hd:=hdadd j
      have hj' : d j ≤ (S j).card := by simpa [q,hji] using hj
      omega


end EC1PositiveCase

end WholeModule96


/- Source module: EC1InternalPaths.lean -/
section WholeModule97
open Finset SimpleGraph

namespace EC1InternalPaths

theorem prepend_path {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k+1) ↪ V) (a : V) (ha : a ∉ Set.range p)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hstart : G.Adj a (p 0)) :
    ∃ q : Fin (k+2) ↪ V,
      q 0 = a ∧ q (Fin.last (k+1)) = p (Fin.last k) ∧
      (∀ i : Fin (k+1), G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i, q i = a ∨ ∃ j, q i = p j) := by
  let q : Fin (k+2) ↪ V := Fin.Embedding.cons p ha
  refine ⟨q,rfl,rfl,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hstart
    · exact hp j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl rfl
    · exact Or.inr ⟨j,rfl⟩

theorem reverse_path {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (p : Fin (k+1) ↪ V)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) :
    ∃ q : Fin (k+1) ↪ V,
      q 0 = p (Fin.last k) ∧ q (Fin.last k) = p 0 ∧
      (∀ i : Fin k, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i, ∃ j, q i = p j) := by
  let q : Fin (k+1) ↪ V := ⟨fun i => p i.rev, fun _ _ h => Fin.rev_injective (p.injective h)⟩
  refine ⟨q,?_,?_,?_,fun i => ⟨i.rev,rfl⟩⟩
  · change p (0 : Fin (k+1)).rev = p (Fin.last k)
    rw [Fin.rev_zero]
  · change p (Fin.last k).rev = p 0
    rw [Fin.rev_last]
  · intro i
    change G.Adj (p i.castSucc.rev) (p i.succ.rev)
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp i.rev).symm

/-- An internal edge in A changes the parity of an A-to-A path. -/
theorem same_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (hA : r+5 ≤ A.card) (hB : r+2 ≤ B.card)
    (hdis : Disjoint A B) (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (huv : G.Adj u v) (hau : a ≠ u) (hav : a ≠ v)
    (hbu : b ≠ u) (hbv : b ≠ v) (hab : a ≠ b) :
    ∃ p : Fin (2*r+4) ↪ V,
      p 0 = a ∧ p (Fin.last (2*r+3)) = b ∧
      (∀ i : Fin (2*r+3), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ A ∪ B) := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < B.card)
  let A' := A \ {a,u}
  let B' := B.erase z
  have hA' : r+1 ≤ A'.card := by
    have hc := card_le_card_sdiff_add_card (s:=A) (t:={a,u})
    have ht : ({a,u} : Finset V).card ≤ 2 := by exact (card_pair hau).le
    dsimp only [A']; omega
  have hB' : r ≤ B'.card := by
    have hc := card_erase_add_one hz
    dsimp only [B']; omega
  have hsubA : A' ⊆ A := sdiff_subset
  have hsubB : B' ⊆ B := erase_subset _ _
  have hv' : v ∈ A' := by simp [A',hv,hav.symm,huv.ne.symm]
  have hb' : b ∈ A' := by simp [A',hb,hab.symm,hbu]
  have hjoin' : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y :=
    fun x hx y hy => hjoin x (hsubA hx) y (hsubB hy)
  obtain ⟨p,hp0,hp1,hp,hpmem⟩ := EC1DensePaths.even_path G A' B' (d:=0)
    hr hA' (by simpa using hB') (hdis.mono hsubA hsubB)
    (EC1SpecialVertices.holes_zero_of_complete G A' B' hjoin') hv' hb' hbv.symm
  have hout (w : V) (hwA : w ∉ A') (hwB : w ∉ B') : w ∉ Set.range p := by
    rintro ⟨i,hi⟩
    have hm := hi ▸ hpmem i
    exact (mem_union.mp hm).elim hwA hwB
  have huP : u ∉ Set.range p := hout u (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis hu (hsubB h))
  obtain ⟨p₁,hp₁0,hp₁1,hp₁,hp₁mem⟩ := prepend_path G p u huP hp (by simpa [hp0] using huv)
  have hzP : z ∉ Set.range p := hout z
    (fun h => Finset.disjoint_left.mp hdis (hsubA h) hz) (by simp [B'])
  have hzP₁ : z ∉ Set.range p₁ := by
    rintro ⟨i,hi⟩
    rcases hp₁mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis hu ((hi.symm.trans h) ▸ hz)
    · exact hzP ⟨j,h.symm.trans hi⟩
  obtain ⟨p₂,hp₂0,hp₂1,hp₂,hp₂mem⟩ := prepend_path G p₁ z hzP₁ hp₁
    (by rw [hp₁0]; exact (hjoin u hu z hz).symm)
  have haP : a ∉ Set.range p := hout a (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis ha (hsubB h))
  have haP₂ : a ∉ Set.range p₂ := by
    rintro ⟨i,hi⟩
    rcases hp₂mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis ha ((hi.symm.trans h).symm ▸ hz)
    · rcases hp₁mem j with h' | ⟨k,h'⟩
      · exact hau (hi.symm.trans (h.trans h'))
      · exact haP ⟨k,h'.symm.trans (h.symm.trans hi)⟩
  obtain ⟨p₃,hp₃0,hp₃1,hp₃,hp₃mem⟩ := prepend_path G p₂ a haP₂ hp₂
    (by rw [hp₂0]; exact hjoin a ha z hz)
  refine ⟨p₃,hp₃0,?_,hp₃,?_⟩
  · exact hp₃1.trans (hp₂1.trans (hp₁1.trans hp1))
  · intro i
    rcases hp₃mem i with h | ⟨j,h⟩
    · rw [h]; exact mem_union_left _ ha
    · rcases hp₂mem j with h' | ⟨k,h'⟩
      · rw [h,h']; exact mem_union_right _ hz
      · rcases hp₁mem k with h'' | ⟨l,h''⟩
        · rw [h,h',h'']; exact mem_union_left _ hu
        · rw [h,h',h'']; exact mem_union.mpr ((mem_union.mp (hpmem l)).imp (fun h => hsubA h) (fun h => hsubB h))

/-- An internal edge in A changes the parity of a B-to-B path. -/
theorem same_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (hA : r+5 ≤ A.card) (hB : r+5 ≤ B.card)
    (hdis : Disjoint A B) (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ B) (hb : b ∈ B)
    (huv : G.Adj u v) (hab : a ≠ b) :
    ∃ p : Fin (2*r+4) ↪ V,
      p 0 = a ∧ p (Fin.last (2*r+3)) = b ∧
      (∀ i : Fin (2*r+3), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ A ∪ B) := by
  classical
  let A' := A.erase u
  let B' := B.erase a
  have hA' : r+1 ≤ A'.card := by have hc := card_erase_add_one hu; dsimp [A']; omega
  have hB' : r+1 ≤ B'.card := by have hc := card_erase_add_one ha; dsimp [B']; omega
  have hsubA : A' ⊆ A := erase_subset _ _
  have hsubB : B' ⊆ B := erase_subset _ _
  have hv' : v ∈ A' := mem_erase.mpr ⟨huv.ne.symm,hv⟩
  have hb' : b ∈ B' := mem_erase.mpr ⟨hab.symm,hb⟩
  have hjoin' : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y :=
    fun x hx y hy => hjoin x (hsubA hx) y (hsubB hy)
  have hbdeg : 2 ≤ (A'.filter (G.Adj b)).card := by
    rw [filter_eq_self.mpr (fun x hx => (hjoin x (hsubA hx) b hb).symm)]
    omega
  obtain ⟨p,hp0,hp1,hp,hpmem⟩ := EC1DensePaths.odd_path G A' B' (d:=0)
    hr hA' (by simpa using hB') (hdis.mono hsubA hsubB)
    (EC1SpecialVertices.holes_zero_of_complete G A' B' hjoin') hv' hb' hbdeg
  have huP : u ∉ Set.range p := by
    rintro ⟨i,hi⟩
    rcases mem_union.mp (hi ▸ hpmem i) with h | h
    · exact (notMem_erase _ _) h
    · exact Finset.disjoint_left.mp hdis hu (hsubB h)
  obtain ⟨p₁,hp₁0,hp₁1,hp₁,hp₁mem⟩ := prepend_path G p u huP hp (by simpa [hp0] using huv)
  have haP : a ∉ Set.range p := by
    rintro ⟨i,hi⟩
    rcases mem_union.mp (hi ▸ hpmem i) with h | h
    · exact Finset.disjoint_left.mp hdis (hsubA h) ha
    · exact (notMem_erase _ _) h
  have haP₁ : a ∉ Set.range p₁ := by
    rintro ⟨i,hi⟩
    rcases hp₁mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis hu ((hi.symm.trans h) ▸ ha)
    · exact haP ⟨j,h.symm.trans hi⟩
  obtain ⟨p₂,hp₂0,hp₂1,hp₂,hp₂mem⟩ := prepend_path G p₁ a haP₁ hp₁
    (by rw [hp₁0]; exact (hjoin u hu a ha).symm)
  refine ⟨p₂,hp₂0,hp₂1.trans (hp₁1.trans hp1),hp₂,?_⟩
  intro i
  rcases hp₂mem i with h | ⟨j,h⟩
  · rw [h]; exact mem_union_right _ ha
  · rcases hp₁mem j with h' | ⟨k,h'⟩
    · rw [h,h']; exact mem_union_left _ hu
    · rw [h,h']; exact mem_union.mpr ((mem_union.mp (hpmem k)).imp (fun h => hsubA h) (fun h => hsubB h))

/-- An internal edge in A changes the parity of an A-to-B path. -/
theorem opposite {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {r : ℕ} (hr : 1 ≤ r) (hA : r+5 ≤ A.card) (hB : r+5 ≤ B.card)
    (hdis : Disjoint A B) (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) (hb : b ∈ B)
    (huv : G.Adj u v) (hau : a ≠ u) (hav : a ≠ v) :
    ∃ p : Fin (2*r+5) ↪ V,
      p 0 = a ∧ p (Fin.last (2*r+4)) = b ∧
      (∀ i : Fin (2*r+4), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i, p i ∈ A ∪ B) := by
  classical
  obtain ⟨z,hz,hzb⟩ := exists_mem_ne (by omega : 1 < B.card) b
  let A' := A \ {a,u}
  let B' := B.erase z
  have hA' : r+1 ≤ A'.card := by
    have hc := card_le_card_sdiff_add_card (s:=A) (t:={a,u})
    have ht : ({a,u} : Finset V).card ≤ 2 := by exact (card_pair hau).le
    dsimp only [A']; omega
  have hB' : r+1 ≤ B'.card := by have hc := card_erase_add_one hz; dsimp [B']; omega
  have hsubA : A' ⊆ A := sdiff_subset
  have hsubB : B' ⊆ B := erase_subset _ _
  have hv' : v ∈ A' := by simp [A',hv,hav.symm,huv.ne.symm]
  have hb' : b ∈ B' := mem_erase.mpr ⟨hzb.symm,hb⟩
  have hjoin' : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y :=
    fun x hx y hy => hjoin x (hsubA hx) y (hsubB hy)
  have hbdeg : 2 ≤ (A'.filter (G.Adj b)).card := by
    rw [filter_eq_self.mpr (fun x hx => (hjoin x (hsubA hx) b hb).symm)]
    omega
  obtain ⟨p,hp0,hp1,hp,hpmem⟩ := EC1DensePaths.odd_path G A' B' (d:=0)
    hr hA' (by simpa using hB') (hdis.mono hsubA hsubB)
    (EC1SpecialVertices.holes_zero_of_complete G A' B' hjoin') hv' hb' hbdeg
  have hout (w : V) (hwA : w ∉ A') (hwB : w ∉ B') : w ∉ Set.range p := by
    rintro ⟨i,hi⟩
    exact (mem_union.mp (hi ▸ hpmem i)).elim hwA hwB
  have huP : u ∉ Set.range p := hout u (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis hu (hsubB h))
  obtain ⟨p₁,hp₁0,hp₁1,hp₁,hp₁mem⟩ := prepend_path G p u huP hp (by simpa [hp0] using huv)
  have hzP : z ∉ Set.range p := hout z
    (fun h => Finset.disjoint_left.mp hdis (hsubA h) hz) (by simp [B'])
  have hzP₁ : z ∉ Set.range p₁ := by
    rintro ⟨i,hi⟩
    rcases hp₁mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis hu ((hi.symm.trans h) ▸ hz)
    · exact hzP ⟨j,h.symm.trans hi⟩
  obtain ⟨p₂,hp₂0,hp₂1,hp₂,hp₂mem⟩ := prepend_path G p₁ z hzP₁ hp₁
    (by rw [hp₁0]; exact (hjoin u hu z hz).symm)
  have haP : a ∉ Set.range p := hout a (by simp [A'])
    (fun h => Finset.disjoint_left.mp hdis ha (hsubB h))
  have haP₂ : a ∉ Set.range p₂ := by
    rintro ⟨i,hi⟩
    rcases hp₂mem i with h | ⟨j,h⟩
    · exact Finset.disjoint_left.mp hdis ha ((hi.symm.trans h).symm ▸ hz)
    · rcases hp₁mem j with h' | ⟨k,h'⟩
      · exact hau (hi.symm.trans (h.trans h'))
      · exact haP ⟨k,h'.symm.trans (h.symm.trans hi)⟩
  obtain ⟨p₃,hp₃0,hp₃1,hp₃,hp₃mem⟩ := prepend_path G p₂ a haP₂ hp₂
    (by rw [hp₂0]; exact hjoin a ha z hz)
  refine ⟨p₃,hp₃0,hp₃1.trans (hp₂1.trans (hp₁1.trans hp1)),hp₃,?_⟩
  intro i
  rcases hp₃mem i with h | ⟨j,h⟩
  · rw [h]; exact mem_union_left _ ha
  · rcases hp₂mem j with h' | ⟨k,h'⟩
    · rw [h,h']; exact mem_union_right _ hz
    · rcases hp₁mem k with h'' | ⟨l,h''⟩
      · rw [h,h',h'']; exact mem_union_left _ hu
      · rw [h,h',h'']; exact mem_union.mpr ((mem_union.mp (hpmem l)).imp (fun h => hsubA h) (fun h => hsubB h))


end EC1InternalPaths

end WholeModule97


/- Source module: EC1Claim23.lean -/
section WholeModule98
open Finset SimpleGraph

namespace EC1Claim23

theorem two_neighbors_avoiding {V : Type*} [DecidableEq V]
    (S T : Finset V) (u v : V) (hS : 4 ≤ S.card) (hT : 4 ≤ T.card) :
    ∃ a ∈ S, ∃ b ∈ T,
      a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b := by
  have hp : ({u,v} : Finset V).card ≤ 2 := by
    rcases card_pair_eq_one_or_two (a:=u) (b:=v) with h | h <;> omega
  obtain ⟨a,ha,haN⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : ({u,v} : Finset V).card < S.card)
  have ht : (insert a {u,v} : Finset V).card ≤ 3 := by
    have h := card_insert_le a ({u,v} : Finset V)
    omega
  obtain ⟨b,hb,hbN⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : (insert a {u,v} : Finset V).card < T.card)
  have ha' : a ≠ u ∧ a ≠ v := by simpa only [mem_insert,mem_singleton,not_or] using haN
  have hb' : b ≠ a ∧ b ≠ u ∧ b ≠ v := by simpa only [mem_insert,mem_singleton,not_or] using hbN
  exact ⟨a,ha,b,hb,ha'.1,ha'.2,hb'.2.1,hb'.2.2,hb'.1.symm⟩

theorem cycle_of_supported_paths {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S T : Finset V) {k l : ℕ}
    (p : Fin (k+1) ↪ V) (q : Fin (l+1) ↪ V) (x y : V)
    (hdis : Disjoint S T) (hpMem : ∀ i, p i ∈ S) (hqMem : ∀ i, q i ∈ T)
    (hx : x ∉ S ∪ T) (hy : y ∉ S ∪ T) (hxy : x ≠ y)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ))
    (hxp : G.Adj x (p 0)) (hpy : G.Adj (p (Fin.last k)) y)
    (hyq : G.Adj y (q 0)) (hqx : G.Adj (q (Fin.last l)) x) :
    cycleGraph (k+l+4) ⊑ G := by
  apply EC1PathHubs.cycle_of_two_paths_and_hubs G p q x y
  · intro i j h
    exact Finset.disjoint_left.mp hdis (hpMem i) (h.symm ▸ hqMem j)
  · rintro ⟨i,hi⟩; exact hx (mem_union_left _ (hi ▸ hpMem i))
  · rintro ⟨i,hi⟩; exact hy (mem_union_left _ (hi ▸ hpMem i))
  · rintro ⟨i,hi⟩; exact hx (mem_union_right _ (hi ▸ hqMem i))
  · rintro ⟨i,hi⟩; exact hy (mem_union_right _ (hi ▸ hqMem i))
  · exact hxy
  · exact hp
  · exact hq
  · exact hxp
  · exact hpy
  · exact hyq
  · exact hqx

/-- Two different hub types, together with any edge inside the first core,
force the target even cycle. -/
theorem cycle_of_two_types_internal_first {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hA : m/2+8 ≤ A.card) (hB : m/2+8 ≤ B.card)
    (hC : m/2+8 ≤ C.card) (hD : m/2+8 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A∪B) (C∪D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (hxy : x ≠ y)
    (hx : x ∉ (A∪B)∪(C∪D)) (hy : y ∉ (A∪B)∪(C∪D))
    (hxT : EC1HubTypes.HubType G A B C D x)
    (hyT : EC1HubTypes.HubType G A B D C y)
    (u v : V) (hu : u ∈ A) (hv : v ∈ A) (huv : G.Adj u v) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let r := (m-4)/2
  let s := m-4-r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s,r]; omega
  have hrle : r ≤ m/2 := by dsimp [r]; omega
  have hsle : s ≤ m/2 := by dsimp [s,r]; omega
  have hrs : r+s+4=m := by dsimp [s,r]; omega
  have hDC : ∀ d ∈ D, ∀ c ∈ C, G.Adj d c :=
    fun d hd c hc => (hCD c hc d hd).symm
  have hnormal (E F : Finset V) (hE : m/2+8 ≤ E.card)
      (hF : m/2+8 ≤ F.card) (hef : Disjoint E F)
      (hjoin : ∀ a ∈ E, ∀ b ∈ F, G.Adj a b)
      (a b : V) (ha : a ∈ E) (hb : b ∈ F) :
      ∃ p : Fin (2*s+2) ↪ V,
        p 0=a ∧ p (Fin.last (2*s+1))=b ∧
        (∀ i : Fin (2*s+1), G.Adj (p i.castSucc) (p i.succ)) ∧
        (∀ i, p i ∈ E∪F) := by
    have hbdeg : 2 ≤ (E.filter (G.Adj b)).card := by
      rw [filter_eq_self.mpr (fun z hz => (hjoin z hz b hb).symm)]
      omega
    exact EC1DensePaths.odd_path G E F (d:=0) hs (by omega) (by omega) hef
      (EC1SpecialVertices.holes_zero_of_complete G E F hjoin) ha hb hbdeg
  rcases hxT with ⟨hxA,hxC⟩ | ⟨hxB,hxD⟩
  · rcases hyT with ⟨hyA,hyD⟩ | ⟨hyB,hyC⟩
    · obtain ⟨a,ha,b,hb,hau,hav,hbu,hbv,hab⟩ :=
        two_neighbors_avoiding (A.filter (G.Adj x)) (A.filter (G.Adj y)) u v hxA hyA
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (D.filter (G.Adj y)) (C.filter (G.Adj x)) u v hyD hxC
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.same_left G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hau hav hbu hbv hab
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := hnormal D C hD hC hCDdis.symm hDC c d
        (mem_filter.mp hc).1 (mem_filter.mp hd).1
      have hqm' i : q i ∈ C∪D := by simpa only [union_comm D C] using hqm i
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p q x y hdis hpm hqm'
        hx hy hxy hp hq
        (by rw [hp0]; exact (mem_filter.mp ha).2)
        (by rw [hp1]; exact (mem_filter.mp hb).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega
    · obtain ⟨a,ha,b,hb,hau,hav,_,_,_⟩ :=
        two_neighbors_avoiding (A.filter (G.Adj x)) (B.filter (G.Adj y)) u v hxA hyB
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (C.filter (G.Adj y)) (C.filter (G.Adj x)) u v hyC hxC
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.opposite G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hau hav
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := EC1DensePaths.even_path G C D (d:=0) hs
        (by omega) (by omega) hCDdis (EC1SpecialVertices.holes_zero_of_complete G C D hCD)
        (mem_filter.mp hc).1 (mem_filter.mp hd).1 hcd
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p q x y hdis hpm hqm
        hx hy hxy hp hq
        (by rw [hp0]; exact (mem_filter.mp ha).2)
        (by rw [hp1]; exact (mem_filter.mp hb).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega
  · rcases hyT with ⟨hyA,hyD⟩ | ⟨hyB,hyC⟩
    · obtain ⟨a,ha,b,hb,hau,hav,_,_,_⟩ :=
        two_neighbors_avoiding (A.filter (G.Adj y)) (B.filter (G.Adj x)) u v hyA hxB
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (D.filter (G.Adj y)) (D.filter (G.Adj x)) u v hyD hxD
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.opposite G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hau hav
      obtain ⟨p',hp'0,hp'1,hp',hp'm⟩ := EC1InternalPaths.reverse_path G p hp
      have hp'm' i : p' i ∈ A∪B := by obtain ⟨j,hj⟩ := hp'm i; rw [hj]; exact hpm j
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := EC1DensePaths.even_path G D C (d:=0) hs
        (by omega) (by omega) hCDdis.symm (EC1SpecialVertices.holes_zero_of_complete G D C hDC)
        (mem_filter.mp hc).1 (mem_filter.mp hd).1 hcd
      have hqm' i : q i ∈ C∪D := by simpa only [union_comm D C] using hqm i
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p' q x y hdis hp'm' hqm'
        hx hy hxy hp' hq
        (by rw [hp'0,hp1]; exact (mem_filter.mp hb).2)
        (by rw [hp'1,hp0]; exact (mem_filter.mp ha).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega
    · obtain ⟨a,ha,b,hb,_,_,_,_,hab⟩ :=
        two_neighbors_avoiding (B.filter (G.Adj x)) (B.filter (G.Adj y)) u v hxB hyB
      obtain ⟨c,hc,d,hd,_,_,_,_,hcd⟩ :=
        two_neighbors_avoiding (C.filter (G.Adj y)) (D.filter (G.Adj x)) u v hyC hxD
      obtain ⟨p,hp0,hp1,hp,hpm⟩ := EC1InternalPaths.same_right G A B hr
        (by omega) (by omega) hABdis hAB u v a b hu hv (mem_filter.mp ha).1
        (mem_filter.mp hb).1 huv hab
      obtain ⟨q,hq0,hq1,hq,hqm⟩ := hnormal C D hC hD hCDdis hCD c d
        (mem_filter.mp hc).1 (mem_filter.mp hd).1
      have hcyl := cycle_of_supported_paths G (A∪B) (C∪D) p q x y hdis hpm hqm
        hx hy hxy hp hq
        (by rw [hp0]; exact (mem_filter.mp ha).2)
        (by rw [hp1]; exact (mem_filter.mp hb).2.symm)
        (by rw [hq0]; exact (mem_filter.mp hc).2)
        (by rw [hq1]; exact (mem_filter.mp hd).2.symm)
      convert hcyl using 1 <;> congr 1 <;> omega

theorem cycle_of_two_types_internal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C D : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hA : m/2+8 ≤ A.card) (hB : m/2+8 ≤ B.card)
    (hC : m/2+8 ≤ C.card) (hD : m/2+8 ≤ D.card)
    (hABdis : Disjoint A B) (hCDdis : Disjoint C D)
    (hdis : Disjoint (A∪B) (C∪D))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hCD : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (hxy : x ≠ y)
    (hx : x ∉ (A∪B)∪(C∪D)) (hy : y ∉ (A∪B)∪(C∪D))
    (hxT : EC1HubTypes.HubType G A B C D x)
    (hyT : EC1HubTypes.HubType G A B D C y)
    (u v : V)
    (hcore : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨
      (u ∈ C ∧ v ∈ C) ∨ (u ∈ D ∧ v ∈ D))
    (huv : G.Adj u v) : cycleGraph (2*m) ⊑ G := by
  rcases hcore with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact cycle_of_two_types_internal_first G A B C D m hm hA hB hC hD
      hABdis hCDdis hdis hAB hCD x y hxy hx hy hxT hyT u v hu hv huv
  · apply cycle_of_two_types_internal_first G B A D C m hm hB hA hD hC
      hABdis.symm hCDdis.symm
      (by simpa only [union_comm B A,union_comm D C] using hdis)
      (fun b hb a ha => (hAB a ha b hb).symm)
      (fun d hd c hc => (hCD c hc d hd).symm) x y hxy
      (by simpa only [union_comm B A,union_comm D C] using hx)
      (by simpa only [union_comm B A,union_comm D C] using hy)
      (by simpa only [EC1HubTypes.HubType,or_comm] using hxT)
      (by simpa only [EC1HubTypes.HubType,or_comm] using hyT) u v hu hv huv
  · apply cycle_of_two_types_internal_first G C D A B m hm hC hD hA hB
      hCDdis hABdis hdis.symm hCD hAB x y hxy
      (by simpa only [union_comm (C∪D) (A∪B)] using hx)
      (by simpa only [union_comm (C∪D) (A∪B)] using hy)
      (by dsimp [EC1HubTypes.HubType] at *; tauto)
      (by dsimp [EC1HubTypes.HubType] at *; tauto) u v hu hv huv
  · apply cycle_of_two_types_internal_first G D C B A m hm hD hC hB hA
      hCDdis.symm hABdis.symm
      (by simpa only [union_comm B A,union_comm D C] using hdis.symm)
      (fun d hd c hc => (hCD c hc d hd).symm)
      (fun b hb a ha => (hAB a ha b hb).symm) x y hxy
      (by simpa only [union_comm B A,union_comm D C,union_comm (C∪D) (A∪B)] using hx)
      (by simpa only [union_comm B A,union_comm D C,union_comm (C∪D) (A∪B)] using hy)
      (by dsimp [EC1HubTypes.HubType] at *; tauto)
      (by dsimp [EC1HubTypes.HubType] at *; tauto) u v hu hv huv

theorem no_internal_edges_of_two_types {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (i : Fin 3) (x y : V) (hxy : x ≠ y)
    (hx : ∀ j, x ∉ W j) (hy : ∀ j, y ∉ W j)
    (hxT : EC1HubTypes.Special c W (i,0) x)
    (hyT : EC1HubTypes.Special c W (i,1) y) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, ¬ (c i).Adj u v := by
  intro j u hu v hv huv
  let p := EC1HubTypes.typeBlocks (i,0)
  have hinj : Function.Injective p := EC1HubTypes.typeBlocks_injective (i,0)
  have hd (a b : Fin 4) (hab : a ≠ b) : Disjoint (W (p a)) (W (p b)) :=
    hdis _ _ (fun h => hab (hinj h))
  have hdu : Disjoint (W (p 0)∪W (p 1)) (W (p 2)∪W (p 3)) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hd 0 2 (by decide),hd 0 3 (by decide)⟩,
      ⟨hd 1 2 (by decide),hd 1 3 (by decide)⟩⟩
  have h01 : ∀ x ∈ W (p 0), ∀ y ∈ W (p 1), (c i).Adj x y := by
    intro x hx y hy
    simpa only [p,(EC1HubTypes.typeBlocks_colour (i,0)).1] using
      hjoin _ _ (fun h => (by decide : (0 : Fin 4) ≠ 1) (hinj h)) x hx y hy
  have h23 : ∀ x ∈ W (p 2), ∀ y ∈ W (p 3), (c i).Adj x y := by
    intro x hx y hy
    simpa only [p,(EC1HubTypes.typeBlocks_colour (i,0)).2] using
      hjoin _ _ (fun h => (by decide : (2 : Fin 4) ≠ 3) (hinj h)) x hx y hy
  have hxT' : EC1HubTypes.HubType (c i) (W (p 0)) (W (p 1)) (W (p 2)) (W (p 3)) x := hxT
  have hyT' : EC1HubTypes.HubType (c i) (W (p 0)) (W (p 1)) (W (p 3)) (W (p 2)) y := by
    fin_cases i <;> exact hyT
  have hcore : (u ∈ W (p 0) ∧ v ∈ W (p 0)) ∨ (u ∈ W (p 1) ∧ v ∈ W (p 1)) ∨
      (u ∈ W (p 2) ∧ v ∈ W (p 2)) ∨ (u ∈ W (p 3) ∧ v ∈ W (p 3)) := by
    obtain ⟨a,ha⟩ := (Finite.surjective_of_injective hinj) j
    have hu' : u ∈ W (p a) := by rw [ha]; exact hu
    have hv' : v ∈ W (p a) := by rw [ha]; exact hv
    fin_cases a <;> tauto
  apply hno i
  exact cycle_of_two_types_internal (c i) _ _ _ _ m hm
    (hsize _) (hsize _) (hsize _) (hsize _) (hd 0 1 (by decide)) (hd 2 3 (by decide))
    hdu h01 h23 x y hxy
    (by simp only [mem_union,not_or]; exact ⟨⟨hx _,hx _⟩,hx _,hx _⟩)
    (by simp only [mem_union,not_or]; exact ⟨⟨hy _,hy _⟩,hy _,hy _⟩)
    hxT' hyT' u v hcore huv


end EC1Claim23

end WholeModule98


/- Source module: EC1SpecialSets.lean -/
section WholeModule99
open Finset SimpleGraph

namespace EC1SpecialSets

def Star {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (i : Fin 3) : Finset V :=
  F.filter (fun v => ∃ t : Fin 2, EC1HubTypes.Special c W (i,t) v)

theorem star_subset {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (i : Fin 3) : Star c W F i ⊆ F :=
  filter_subset _ _

theorem star_union {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V)
    (hF : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c W k v) :
    F = Star c W F 0 ∪ Star c W F 1 ∪ Star c W F 2 := by
  ext v
  constructor
  · intro hv
    obtain ⟨⟨i,t⟩,hit⟩ := hF v hv
    have hs : v ∈ Star c W F i := mem_filter.mpr ⟨hv,t,hit⟩
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hs)
    · exact mem_union_left _ (mem_union_right _ hs)
    · exact mem_union_right _ hs
  · intro hv
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · exact star_subset c W F 0 hv
      · exact star_subset c W F 1 hv
    · exact star_subset c W F 2 hv

theorem star_eq_pair_union {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (i : Fin 3) :
    Star c W F i = (F.filter (EC1HubTypes.Special c W (i,0))) ∪
      (F.filter (EC1HubTypes.Special c W (i,1))) := by
  ext v
  simp only [Star,mem_filter,mem_union]
  constructor
  · rintro ⟨hv,t,ht⟩
    fin_cases t
    · exact Or.inl ⟨hv,ht⟩
    · exact Or.inr ⟨hv,ht⟩
  · rintro (⟨hv,hvT⟩ | ⟨hv,hvT⟩)
    · exact ⟨hv,0,hvT⟩
    · exact ⟨hv,1,hvT⟩

theorem star_card_le_two {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V)
    (hunique : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y)
    (i : Fin 3) : (Star c W F i).card ≤ 2 := by
  have hcap (t : Fin 2) : (F.filter (EC1HubTypes.Special c W (i,t))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hunique (i,t) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [star_eq_pair_union]
  have hc := card_union_le (F.filter (EC1HubTypes.Special c W (i,0)))
    (F.filter (EC1HubTypes.Special c W (i,1)))
  have h0:=hcap 0
  have h1:=hcap 1
  omega

theorem double_star_witnesses {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V)
    (hunique : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y)
    (i : Fin 3) (hcard : (Star c W F i).card=2) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧
      EC1HubTypes.Special c W (i,0) x ∧ EC1HubTypes.Special c W (i,1) y := by
  let S := F.filter (EC1HubTypes.Special c W (i,0))
  let T := F.filter (EC1HubTypes.Special c W (i,1))
  have hcap (t : Fin 2) : (F.filter (EC1HubTypes.Special c W (i,t))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hunique (i,t) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hS : S.card ≤ 1 := hcap 0
  have hT : T.card ≤ 1 := hcap 1
  have hST : (S∪T).card=2 := by simpa only [star_eq_pair_union] using hcard
  have hsum := card_union_le S T
  have hSone : S.card=1 := by omega
  have hTone : T.card=1 := by omega
  have hdis : Disjoint S T := by
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have h:=card_union_add_card_inter S T
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < T.card)
  refine ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,?_,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  intro hxy
  exact disjoint_left.mp hdis hx (hxy.symm ▸ hy)

theorem no_internal_edges_of_double_star {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (hFout : ∀ v ∈ F, ∀ j, v ∉ W j)
    (i : Fin 3) (hcard : (Star c W F i).card=2) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, ¬ (c i).Adj u v := by
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun i=> by have h:=hsize i; omega) hdis hjoin hno k x y (hFout x hx) (hFout y hy) hxT hyT
  obtain ⟨x,hx,y,hy,hxy,hxT,hyT⟩ := double_star_witnesses c W F huniq i hcard
  exact EC1Claim23.no_internal_edges_of_two_types c W m hm hsize hdis hjoin hno
    i x y hxy (hFout x hx) (hFout y hy) hxT hyT

theorem not_all_stars_double {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (hFout : ∀ v ∈ F, ∀ j, v ∉ W j)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y) :
    ¬ ∀ i, (Star c W F i).card=2 := by
  intro hdouble
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by have h:=hsize 0; omega : 1 < (W 0).card)
  obtain ⟨i,hi⟩ := hcover u v huv
  exact no_internal_edges_of_double_star c W F m hm hsize hdis hjoin hno hFout
    i (hdouble i) 0 u hu v hv hi

theorem clique_of_other_stars_double {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (F : Finset V) (m : ℕ) (hm : 16 ≤ m)
    (hsize : ∀ i, m/2+8 ≤ (W i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i)
    (hFout : ∀ v ∈ F, ∀ j, v ∉ W j)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (k : Fin 3) (hdouble : ∀ i, i ≠ k → (Star c W F i).card=2) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, u ≠ v → (c k).Adj u v := by
  intro j u hu v hv huv
  obtain ⟨i,hi⟩ := hcover u v huv
  by_cases hik : i=k
  · simpa only [hik] using hi
  · exact (no_internal_edges_of_double_star c W F m hm hsize hdis hjoin hno hFout
      i (hdouble i hik) j u hu v hv hi).elim


end EC1SpecialSets

end WholeModule99


/- Source module: EC1BalancedPacking.lean -/
section WholeModule100
/-!
Balanced two-block packing for EC1 terminal certificates.
New proof developed by @fqlx. The weak vertices on the second side number at
most one, so reserving the singleton path loses at most one of four neighbors.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

theorem cycle_of_balanced_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S T : Finset V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y)) (hT : Disjoint T (X∪Y)) (hST : Disjoint S T)
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e)
    (hScard : S.card ≤ 2) (hTcard : T.card ≤ 1)
    (hXsize : m ≤ X.card+S.card) (hYsize : m ≤ Y.card+T.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (hSdeg : ∀x ∈ S,4 ≤ (B.filter (fun z=> G.Adj x z)).card)
    (hTdeg : ∀y ∈ T,4 ≤ (A.filter (fun a=> G.Adj y a)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let k := S.card+(X\A).card
  let l := T.card+(Y\B).card
  let b := m-k-l
  have hEX := card_sdiff_add_card_eq_card hAX
  have hFY := card_sdiff_add_card_eq_card hBY
  have hkbound : k ≤ e+2 := by dsimp [k]; omega
  have hlbound : l ≤ e+1 := by dsimp [l]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hl : l+1 ≤ b := by dsimp [b]; omega
  have hAcap : b+l ≤ A.card := by dsimp [b,k,l] at *; omega
  have hBcap : b+k ≤ B.card := by dsimp [b,k,l] at *; omega
  have hApositive : 0 < A.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hApositive
  let P : Fin (2*0+1) ↪ V := ⟨fun _=> a,fun i j _=> Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
  have hN : b+(S.card+(X\A).card)+(T.card+(Y\B).card)+0=m := by
    dsimp [b,k,l]
    omega
  rw [←hN]
  apply cycle_of_ordered_parts G X Y A B S T hb hk hl hAX hBY hXY hS hT hST
    (by simpa using hAcap) hBcap P (fun _=> ha) (fun i=> i.elim0) hcross
  · intro x hx
    have h := hSdeg x hx
    omega
  · intro x hx
    have hbad := hEholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=> G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro y hy
    have hgood := hTdeg y hy
    have hloss := card_neighbors_avoiding_path A P (fun a=> G.Adj y a)
    omega
  · intro y hy
    have hbad := hFholes y hy
    have hsum := card_filter_add_card_filter_not (s:=A) (fun a=> G.Adj y a)
    have hloss := card_neighbors_avoiding_path A P (fun a=> G.Adj y a)
    dsimp [k,l,b] at *
    omega

end EC1GraphPacking

end WholeModule100


/- Source module: EC1GreenPacking.lean -/
section WholeModule101
/-!
Green terminal-case packing with a prescribed internal three-vertex path.
New proof developed by @fqlx.
-/

open SimpleGraph Finset

namespace EC1GraphPacking

theorem cycle_of_green_parts_with_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S : Finset V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y))
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e) (hScard : S.card ≤ 3)
    (hXsize : m+1 ≤ X.card+S.card) (hYsize : m-1 ≤ Y.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (hSholes : ∀x ∈ S,(B.filter (fun z=>¬G.Adj x z)).card ≤ 6)
    (P : Fin 3 ↪ V) (hPA : ∀i,P i ∈ A)
    (hpath : ∀i : Fin 2,G.Adj (P i.castSucc) (P i.succ)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let k := S.card+(X\A).card
  let l := (Y\B).card
  let b := m-1-k-l
  have hEX := card_sdiff_add_card_eq_card hAX
  have hFY := card_sdiff_add_card_eq_card hBY
  have hkbound : k ≤ e+3 := by dsimp [k]; omega
  have hlbound : l ≤ e := hF
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hl : l+1 ≤ b := by dsimp [b]; omega
  have hAcap : b+l+2 ≤ A.card := by dsimp [b,k,l] at *; omega
  have hBcap : b+k ≤ B.card := by dsimp [b,k,l] at *; omega
  have hN : b+(S.card+(X\A).card)+((∅ : Finset V).card+(Y\B).card)+1=m := by
    simp only [card_empty,zero_add]
    dsimp [b,k,l]
    omega
  rw [←hN]
  apply cycle_of_ordered_parts G X Y A B S ∅ hb hk (by simpa [l] using hl)
    hAX hBY hXY hS (by simp) (by simp) (by simpa [l] using hAcap) hBcap
    P hPA hpath hcross
  · intro x hx
    have hbad := hSholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=> G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro x hx
    have hbad := hEholes x hx
    have hsum := card_filter_add_card_filter_not (s:=B) (fun z=> G.Adj x z)
    dsimp [k,l,b] at *
    omega
  · intro y hy
    simp at hy
  · intro y hy
    have hbad := hFholes y hy
    have hsum := card_filter_add_card_filter_not (s:=A) (fun a=> G.Adj y a)
    have hloss := card_neighbors_avoiding_path A P (fun a=> G.Adj y a)
    simp only [card_empty,zero_add]
    dsimp [k,l,b] at *
    omega

/-- A clique core provides the prescribed internal three-vertex path. -/
theorem cycle_of_green_parts_of_clique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y A B S : Finset V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hXY : Disjoint X Y)
    (hS : Disjoint S (X∪Y))
    (hE : (X\A).card ≤ e) (hF : (Y\B).card ≤ e) (hScard : S.card ≤ 3)
    (hXsize : m+1 ≤ X.card+S.card) (hYsize : m-1 ≤ Y.card)
    (hcross : ∀a ∈ A,∀z ∈ B,G.Adj a z)
    (hEholes : ∀x ∈ X\A,(B.filter (fun z=>¬G.Adj x z)).card ≤ 12)
    (hFholes : ∀y ∈ Y\B,(A.filter (fun a=>¬G.Adj y a)).card ≤ 12)
    (hSholes : ∀x ∈ S,(B.filter (fun z=>¬G.Adj x z)).card ≤ 6)
    (hclique : ∀a ∈ A,∀z ∈ A,a≠ z → G.Adj a z) :
    cycleGraph (2*m) ⊑ G := by
  classical
  have hEX := card_sdiff_add_card_eq_card hAX
  have hA3 : 3 ≤ A.card := by omega
  obtain ⟨p⟩ : Nonempty (Fin 3 ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA3)
  let P : Fin 3 ↪ V := ⟨fun i=>(p i).val,Subtype.val_injective.comp p.injective⟩
  apply cycle_of_green_parts_with_path G X Y A B S hm hAX hBY hXY hS hE hF
    hScard hXsize hYsize hcross hEholes hFholes hSholes P (fun i=>(p i).property)
  intro i
  apply hclique _ (p i.castSucc).property _ (p i.succ).property
  intro he
  have hv := congrArg Fin.val (P.injective he)
  simp only [Fin.val_castSucc,Fin.val_succ] at hv
  omega

end EC1GraphPacking

end WholeModule101


/- Source module: EC1CertificatePacking.lean -/
section WholeModule102
/-!
Graph-level discharge of the finite balanced and green-path certificates.
New proofs developed by @fqlx for the EC1 terminal cases of Erdős 556.
-/

open SimpleGraph Finset EC1TerminalCertificates

namespace EC1CertificatePacking

private theorem pairColour_symm (a b : Fin 4) : pairColour a b=pairColour b a := by
  fin_cases a <;> fin_cases b <;> decide

private theorem deficit_le_two (d a : Fin 4) : deficit d a ≤ 2 := by
  unfold deficit
  split <;> omega

private theorem oriented_balanced_certificate
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (h : BalancedCertificate d L) :
    ∃ (a b : Fin 4) (S T : Finset (Fin 4)),
      a≠ b ∧ b≠ d ∧ Disjoint S T ∧ S.card=deficit d a ∧ T.card=deficit d b ∧
      (∀x ∈ S,L x b (pairColour a b)) ∧ (∀x ∈ T,L x a (pairColour a b)) := by
  obtain ⟨a,b,S,T,hab,hST,hS,hT,hLS,hLT⟩ := h
  by_cases hb : b≠ d
  · exact ⟨a,b,S,T,hab,hb,hST,hS,hT,hLS,hLT⟩
  · have hbd : b=d := by simpa using hb
    refine ⟨b,a,T,S,hab.symm,?_,hST.symm,hT,hS,?_,?_⟩
    · exact fun he=> hab (he.trans hbd.symm)
    · simpa only [pairColour_symm b a] using hLT
    · simpa only [pairColour_symm b a] using hLS

private theorem mapped_disjoint {V : Type*} [DecidableEq V]
    (f : Fin 4 ↪ V) (S : Finset (Fin 4)) (X : Finset V)
    (h : ∀i,f i ∉ X) : Disjoint (S.map f) X := by
  apply Finset.disjoint_left.mpr
  intro v hv hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  exact h i hx

private theorem mapped_pair_disjoint {V : Type*} [DecidableEq V]
    (f : Fin 4 ↪ V) (S T : Finset (Fin 4)) (h : Disjoint S T) :
    Disjoint (S.map f) (T.map f) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,hiv⟩ := mem_map.mp hv
  obtain ⟨j,hj,hjv⟩ := mem_map.mp hw
  have hij : i=j := f.injective (hiv.trans hjv.symm)
  exact Finset.disjoint_left.mp h hi (hij.symm ▸ hj)

/-- A finite balanced certificate gives an actual monochromatic even cycle.
The certificate is oriented so that its second block has deficit one. -/
theorem cycle_of_balanced_certificate {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀i,DecidableRel (c i).Adj]
    (X A : Fin 4 → Finset V) (f : Fin 4 ↪ V)
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : ∀a,A a ⊆ X a) (hXY : Pairwise (fun a b=> Disjoint (X a) (X b)))
    (hf : ∀r a,f r ∉ X a)
    (hE : ∀a,((X a)\(A a)).card ≤ e)
    (hsize : ∀a,m ≤ (X a).card+deficit d a)
    (hcross : ∀a b,a≠ b → ∀u ∈ A a,∀v ∈ A b,(c (pairColour a b)).Adj u v)
    (hholes : ∀a b,a≠ b → ∀x ∈ (X a)\(A a),
      ((A b).filter (fun z=>¬(c (pairColour a b)).Adj x z)).card ≤ 12)
    (hL : ∀r a i,L r a i → 4 ≤ ((A a).filter (fun z=>(c i).Adj (f r) z)).card)
    (hcert : BalancedCertificate d L) :
    ∃i,cycleGraph (2*m) ⊑ c i := by
  classical
  obtain ⟨a,b,S,T,hab,hbd,hST,hScard,hTcard,hLS,hLT⟩ :=
    oriented_balanced_certificate d L hcert
  have houtside (r) : f r ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hf r a h
    · exact hf r b h
  refine ⟨pairColour a b,?_⟩
  apply EC1GraphPacking.cycle_of_balanced_parts (c (pairColour a b))
    (X a) (X b) (A a) (A b) (S.map f) (T.map f) hm (hAX a) (hAX b)
    (hXY hab) (mapped_disjoint f S _ houtside) (mapped_disjoint f T _ houtside)
    (mapped_pair_disjoint f S T hST) (hE a) (hE b)
  · rw [card_map,hScard]
    exact deficit_le_two d a
  · rw [card_map,hTcard]
    simp [deficit,hbd]
  · rw [card_map,hScard]
    exact hsize a
  · rw [card_map,hTcard]
    exact hsize b
  · exact hcross a b hab
  · exact hholes a b hab
  · intro y hy
    simpa only [pairColour_symm b a] using hholes b a hab.symm y hy
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
    exact hL r b _ (hLS r hr)
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hy
    exact hL r a _ (hLT r hr)

/-- If the first two colours have at most three neighbors each, at most six
vertices can fail to be neighbors in the third colour. -/
theorem holes_third_colour {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀i,DecidableRel (c i).Adj]
    (B : Finset V) (v : V)
    (hcover : ∀z ∈ B,(c 0).Adj v z ∨ (c 1).Adj v z ∨ (c 2).Adj v z)
    (h0 : (B.filter (fun z=>(c 0).Adj v z)).card ≤ 3)
    (h1 : (B.filter (fun z=>(c 1).Adj v z)).card ≤ 3) :
    (B.filter (fun z=>¬(c 2).Adj v z)).card ≤ 6 := by
  classical
  have hsub : B.filter (fun z=>¬(c 2).Adj v z) ⊆
      B.filter (fun z=>(c 0).Adj v z) ∪ B.filter (fun z=>(c 1).Adj v z) := by
    intro z hz
    have hzB := (mem_filter.mp hz).1
    rcases hcover z hzB with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hzB,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hzB,h⟩)
    · exact ((mem_filter.mp hz).2 h).elim
  have h := (card_le_card hsub).trans (card_union_le ..)
  omega

/-- Discharge a chosen green-path certificate using a prescribed green P3 in
its first core. The main proof may obtain that P3 from a clique or separately. -/
theorem cycle_of_green_certificate_witness {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀i,DecidableRel (c i).Adj]
    (X A : Fin 4 → Finset V) (f : Fin 4 ↪ V)
    (d a b : Fin 4) (S : Finset (Fin 4))
    (L : Fin 4 → Fin 4 → Fin 3 → Prop) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : ∀a,A a ⊆ X a) (hXY : Pairwise (fun a b=> Disjoint (X a) (X b)))
    (hf : ∀r a,f r ∉ X a)
    (hE : ∀a,((X a)\(A a)).card ≤ e)
    (hsize : ∀a,m ≤ (X a).card+deficit d a)
    (hcross : ∀a b,a≠ b → ∀u ∈ A a,∀v ∈ A b,(c (pairColour a b)).Adj u v)
    (hholes : ∀a b,a≠ b → ∀x ∈ (X a)\(A a),
      ((A b).filter (fun z=>¬(c (pairColour a b)).Adj x z)).card ≤ 12)
    (hL : ∀r a i,L r a i ↔ 4 ≤ ((A a).filter (fun z=>(c i).Adj (f r) z)).card)
    (hcover : ∀r a,∀z ∈ A a,(c 0).Adj (f r) z ∨ (c 1).Adj (f r) z ∨ (c 2).Adj (f r) z)
    (hab : a≠ b) (hgreen : pairColour a b=2) (hbd : b≠ d)
    (hScard : S.card=deficit d a+1)
    (hLS : ∀r ∈ S,¬L r b 0 ∧ ¬L r b 1)
    (P : Fin 3 ↪ V) (hPA : ∀i,P i ∈ A a)
    (hpath : ∀i : Fin 2,(c 2).Adj (P i.castSucc) (P i.succ)) :
    cycleGraph (2*m) ⊑ c 2 := by
  classical
  have houtside (r) : f r ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hf r a h
    · exact hf r b h
  apply EC1GraphPacking.cycle_of_green_parts_with_path (P:=P) (c 2)
    (X a) (X b) (A a) (A b) (S.map f) hm (hAX a) (hAX b) (hXY hab)
    (mapped_disjoint f S _ houtside) (hE a) (hE b)
  · rw [card_map,hScard]
    have := deficit_le_two d a
    omega
  · rw [card_map,hScard]
    have := hsize a
    omega
  · have h := hsize b
    simp only [deficit,if_neg hbd] at h
    omega
  · simpa only [hgreen] using hcross a b hab
  · simpa only [hgreen] using hholes a b hab
  · simpa only [pairColour_symm b a,hgreen] using hholes b a hab.symm
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
    apply holes_third_colour c (A b) (f r) (hcover r b)
    · have h := (hLS r hr).1
      have hnot : ¬4 ≤ ((A b).filter (fun z=>(c 0).Adj (f r) z)).card :=
        fun hh=> h ((hL r b 0).mpr hh)
      omega
    · have h := (hLS r hr).2
      have hnot : ¬4 ≤ ((A b).filter (fun z=>(c 1).Adj (f r) z)).card :=
        fun hh=> h ((hL r b 1).mpr hh)
      omega
  · exact hPA
  · exact hpath

end EC1CertificatePacking

end WholeModule102


/- Source module: EC1FiniteTypes.lean -/
section WholeModule103
/-!
Finite colour-class counting and block normalization for EC1 terminal cases.
Credit: @fqlx. These helpers contain no graph-theoretic assumption beyond
the finite sets and link predicates displayed in their statements.
-/

open Finset

namespace EC1TerminalCertificates

theorem four_covered_has_double {V : Type*} [DecidableEq V]
    (S : Fin 3 → Finset V) (F : Finset V)
    (hF : F = S 0 ∪ S 1 ∪ S 2) (hcard : 4 ≤ F.card)
    (hcap : ∀ i, (S i).card ≤ 2) : ∃ i, (S i).card = 2 := by
  have hsum : F.card ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [hF]
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  by_cases e0 : (S 0).card = 2
  · exact ⟨0,e0⟩
  by_cases e1 : (S 1).card = 2
  · exact ⟨1,e1⟩
  exact ⟨2,by omega⟩

theorem six_covered_all_double {V : Type*} [DecidableEq V]
    (S : Fin 3 → Finset V) (F : Finset V)
    (hF : F = S 0 ∪ S 1 ∪ S 2) (hcard : F.card = 6)
    (hcap : ∀ i, (S i).card ≤ 2) : ∀ i, (S i).card = 2 := by
  have hsum : F.card ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [hF]
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  have e0 : (S 0).card = 2 := by omega
  have e1 : (S 1).card = 2 := by omega
  have e2 : (S 2).card = 2 := by omega
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem five_covered_classification {V : Type*} [DecidableEq V]
    (S : Fin 3 → Finset V) (F : Finset V)
    (hF : F = S 0 ∪ S 1 ∪ S 2) (hcard : F.card = 5)
    (hcap : ∀ i, (S i).card ≤ 2) (hnot : ¬ ∀ i, (S i).card = 2) :
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    ∃ σ : Equiv.Perm (Fin 3),
      (S (σ 0)).card = 2 ∧ (S (σ 1)).card = 2 ∧ (S (σ 2)).card = 1 := by
  have hsum : F.card ≤ (S 0).card + (S 1).card + (S 2).card := by
    rw [hF]
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have h0 := hcap 0
  have h1 := hcap 1
  have h2 := hcap 2
  have hnot' : ¬ ((S 0).card = 2 ∧ (S 1).card = 2 ∧ (S 2).card = 2) := by
    rintro ⟨e0,e1,e2⟩
    apply hnot
    intro i
    fin_cases i <;> assumption
  have htotal : (S 0).card + (S 1).card + (S 2).card = 5 := by omega
  have h01 : Disjoint (S 0) (S 1) := by
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have h := card_union_add_card_inter (S 0) (S 1)
    have h' := card_union_le (S 0 ∪ S 1) (S 2)
    rw [← hF,hcard] at h'
    omega
  have h012 : Disjoint (S 0 ∪ S 1) (S 2) := by
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have h := card_union_add_card_inter (S 0 ∪ S 1) (S 2)
    rw [← hF,hcard,card_union_of_disjoint h01] at h
    omega
  have h02 := (disjoint_union_left.mp h012).1
  have h12 := (disjoint_union_left.mp h012).2
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hij rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hij rfl).elim
  · by_cases e2 : (S 2).card = 1
    · exact ⟨Equiv.refl _,by simpa using (show (S 0).card=2 by omega),
        by simpa using (show (S 1).card=2 by omega),by simpa using e2⟩
    by_cases e1 : (S 1).card = 1
    · refine ⟨Equiv.swap 1 2,?_,?_,?_⟩
      · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
        omega
      · simpa using (show (S 2).card=2 by omega)
      · simpa using e1
    · refine ⟨Equiv.swap 0 2,?_,?_,?_⟩
      · simpa using (show (S 2).card=2 by omega)
      · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
        omega
      · simpa using (show (S 0).card=1 by omega)

def blockShiftFun (t i : Fin 4) : Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] t i

theorem blockShiftFun_involutive : ∀ t i, blockShiftFun t (blockShiftFun t i) = i := by
  decide

def blockShift (t : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := blockShiftFun t
  invFun := blockShiftFun t
  left_inv := blockShiftFun_involutive t
  right_inv := blockShiftFun_involutive t

theorem blockShift_pairColour : ∀ t a b,
    pairColour (blockShift t a) (blockShift t b) = pairColour a b := by
  decide

theorem R1_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    R1 (fun v a c => L v (blockShift t a) c) x ↔ R1 L x := by
  fin_cases t <;> simp [R1,blockShift,blockShiftFun] <;> tauto

theorem R2_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    R2 (fun v a c => L v (blockShift t a) c) x ↔ R2 L x := by
  fin_cases t <;> simp [R2,blockShift,blockShiftFun] <;> tauto

theorem B1_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    B1 (fun v a c => L v (blockShift t a) c) x ↔ B1 L x := by
  fin_cases t <;> simp [B1,blockShift,blockShiftFun] <;> tauto

theorem B2_blockShift (t : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop) (x : Fin 4) :
    B2 (fun v a c => L v (blockShift t a) c) x ↔ B2 L x := by
  fin_cases t <;> simp [B2,blockShift,blockShiftFun] <;> tauto

theorem certificate_transport
    (e : Equiv.Perm (Fin 4)) (he : ∀ a b, pairColour (e a) (e b) = pairColour a b)
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (h : BalancedCertificate (e.symm d) (fun v a c => L v (e a) c) ∨
      GreenPathCertificate (e.symm d) (fun v a c => L v (e a) c)) :
    BalancedCertificate d L ∨ GreenPathCertificate d L := by
  have eqd (a : Fin 4) : e a = d ↔ a = e.symm d := by
    constructor
    · intro h
      simpa using congrArg e.symm h
    · rintro rfl
      exact e.apply_symm_apply d
  have hdef (a : Fin 4) : deficit (e.symm d) a = deficit d (e a) := by
    simp only [deficit,eqd]
  rcases h with ⟨a,b,S,T,hab,hST,hS,hT,hLS,hLT⟩ | ⟨a,b,S,hab,hgreen,hbd,hS,hL⟩
  · left
    refine ⟨e a,e b,S,T,fun h=> hab (e.injective h),hST,?_,?_,?_,?_⟩
    · exact hS.trans (hdef a)
    · exact hT.trans (hdef b)
    · simpa only [he] using hLS
    · simpa only [he] using hLT
  · right
    refine ⟨e a,e b,S,fun h=> hab (e.injective h),?_,?_,?_,hL⟩
    · rw [he]
      exact hgreen
    · exact fun h => hbd ((eqd b).mp h)
    · rw [← hdef]
      exact hS

/-- The graph-level application can use either orientation of each red type;
the Klein-four block normalization is carried out entirely in this theorem. -/
theorem five_exception_certificate_uncanonical
    (d : Fin 4) (L : Fin 4 → Fin 4 → Fin 3 → Prop)
    (hcover : ∀ x a, L x a 0 ∨ L x a 1 ∨ L x a 2)
    (hr1 : R1 L 0) (hr2 : R2 L 1) (hb1 : B1 L 2) (hb2 : B2 L 3)
    (hr2not : ¬ R1 L 1) (hr1not : ¬ R2 L 0)
    (hb2not : ¬ B1 L 3) (hb1not : ¬ B2 L 2) :
    BalancedCertificate d L ∨ GreenPathCertificate d L := by
  have normalized (t : Fin 4)
      (h10 : L 0 (blockShift t 0) 0) (h12 : L 0 (blockShift t 2) 0)
      (h20 : L 1 (blockShift t 0) 0) (h23 : L 1 (blockShift t 3) 0) :
      BalancedCertificate d L ∨ GreenPathCertificate d L := by
    apply certificate_transport (blockShift t) (blockShift_pairColour t) d L
    apply five_exception_certificate
      ((blockShift t).symm d) (fun v a c => L v (blockShift t a) c)
      (fun x a => hcover x (blockShift t a)) h10 h12 h20 h23
    · exact (B1_blockShift t L 2).mpr hb1
    · exact (B2_blockShift t L 3).mpr hb2
    · exact fun h => hr2not ((R1_blockShift t L 1).mp h)
    · exact fun h => hr1not ((R2_blockShift t L 0).mp h)
    · exact fun h => hb2not ((B1_blockShift t L 3).mp h)
    · exact fun h => hb1not ((B2_blockShift t L 2).mp h)
  rcases hr1 with ⟨h10,h12⟩ | ⟨h11,h13⟩
  · rcases hr2 with ⟨h20,h23⟩ | ⟨h21,h22⟩
    · exact normalized 0 h10 h12 h20 h23
    · exact normalized 2 h12 h10 h22 h21
  · rcases hr2 with ⟨h20,h23⟩ | ⟨h21,h22⟩
    · exact normalized 3 h13 h11 h23 h20
    · exact normalized 1 h11 h13 h21 h22

end EC1TerminalCertificates

end WholeModule103


/- Source module: EC1FiveExceptions.lean -/
section WholeModule104
open Finset SimpleGraph

namespace EC1FiveExceptions

/-- The five-exception terminal case after the two doubled colors have been
renamed red and blue. The finite certificate supplies the final packing. -/
theorem cycle_of_normalized_five {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) (d : Fin 4) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFout : ∀ v ∈ F, ∀ j, v ∉ T j)
    (hcore : ∀ j, m/2+8 ≤ (W j).card)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hsize : ∀ j, m ≤ (T j).card+EC1TerminalCertificates.deficit d j)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12)
    (hred : (EC1SpecialSets.Star c W F 0).card=2)
    (hblue : (EC1SpecialSets.Star c W F 1).card=2)
    (hrb : Disjoint (EC1SpecialSets.Star c W F 0) (EC1SpecialSets.Star c W F 1)) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi => hbad ⟨i,hi⟩
  have hWdis : ∀ i j, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hTdis i j hij).mono (hWT i) (hWT j)
  have hFW : ∀ v ∈ F, ∀ j, v ∉ W j := fun v hv j h => hFout v hv j (hWT j h)
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun j=> by have h:=hcore j; omega) hWdis hjoin hno k x y (hFW x hx) (hFW y hy) hxT hyT
  obtain ⟨r₁,hr₁F,r₂,hr₂F,hrr,hr₁,hr₂⟩ :=
    EC1SpecialSets.double_star_witnesses c W F huniq 0 hred
  obtain ⟨b₁,hb₁F,b₂,hb₂F,hbb,hb₁,hb₂⟩ :=
    EC1SpecialSets.double_star_witnesses c W F huniq 1 hblue
  have hr₁S : r₁ ∈ EC1SpecialSets.Star c W F 0 := mem_filter.mpr ⟨hr₁F,0,hr₁⟩
  have hr₂S : r₂ ∈ EC1SpecialSets.Star c W F 0 := mem_filter.mpr ⟨hr₂F,1,hr₂⟩
  have hb₁S : b₁ ∈ EC1SpecialSets.Star c W F 1 := mem_filter.mpr ⟨hb₁F,0,hb₁⟩
  have hb₂S : b₂ ∈ EC1SpecialSets.Star c W F 1 := mem_filter.mpr ⟨hb₂F,1,hb₂⟩
  have hne₀₂ : r₁ ≠ b₁ := fun h => disjoint_left.mp hrb hr₁S (h.symm ▸ hb₁S)
  have hne₀₃ : r₁ ≠ b₂ := fun h => disjoint_left.mp hrb hr₁S (h.symm ▸ hb₂S)
  have hne₁₂ : r₂ ≠ b₁ := fun h => disjoint_left.mp hrb hr₂S (h.symm ▸ hb₁S)
  have hne₁₃ : r₂ ≠ b₂ := fun h => disjoint_left.mp hrb hr₂S (h.symm ▸ hb₂S)
  let val : Fin 4 → V := ![r₁,r₂,b₁,b₂]
  have hinj : Function.Injective val := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hrr hij).elim
    · exact (hne₀₂ hij).elim
    · exact (hne₀₃ hij).elim
    · exact (hrr hij.symm).elim
    · rfl
    · exact (hne₁₂ hij).elim
    · exact (hne₁₃ hij).elim
    · exact (hne₀₂ hij.symm).elim
    · exact (hne₁₂ hij.symm).elim
    · rfl
    · exact (hbb hij).elim
    · exact (hne₀₃ hij.symm).elim
    · exact (hne₁₃ hij.symm).elim
    · exact (hbb hij.symm).elim
    · rfl
  let f : Fin 4 ↪ V := ⟨val,hinj⟩
  let L : Fin 4 → Fin 4 → Fin 3 → Prop :=
    fun r a i => 4 ≤ ((W a).filter ((c i).Adj (f r))).card
  have hfF (r : Fin 4) : f r ∈ F := by fin_cases r <;> assumption
  have hfout : ∀ r a, f r ∉ T a := fun r a => hFout (f r) (hfF r) a
  have hLcover : ∀ r a, L r a 0 ∨ L r a 1 ∨ L r a 2 := by
    intro r a
    have hsum := EC1RegularPartition.colour_degree_sum c hcover hunique
      (W a) (f r) (hFW (f r) (hfF r) a)
    have hsize:=hcore a
    dsimp only [L]
    omega
  have hR1 : EC1TerminalCertificates.R1 L 0 := by
    exact hr₁
  have hR2 : EC1TerminalCertificates.R2 L 1 := by
    exact hr₂
  have hB1 : EC1TerminalCertificates.B1 L 2 := by
    exact hb₁
  have hB2 : EC1TerminalCertificates.B2 L 3 := by
    dsimp [EC1TerminalCertificates.B2,L,f,val]
    dsimp [EC1HubTypes.Special,EC1HubTypes.HubType,EC1HubTypes.typeBlocks] at hb₂
    tauto
  have hnotR1 : ¬ EC1TerminalCertificates.R1 L 1 := by
    intro h
    exact hrr (huniq (0,0) r₁ hr₁F r₂ hr₂F hr₁ h)
  have hnotR2 : ¬ EC1TerminalCertificates.R2 L 0 := by
    intro h
    exact hrr (huniq (0,1) r₁ hr₁F r₂ hr₂F h hr₂)
  have hnotB1 : ¬ EC1TerminalCertificates.B1 L 3 := by
    intro h
    exact hbb (huniq (1,0) b₁ hb₁F b₂ hb₂F hb₁ h)
  have hnotB2 : ¬ EC1TerminalCertificates.B2 L 2 := by
    intro h
    have h' : EC1HubTypes.Special c W (1,1) b₁ := by
      dsimp [EC1TerminalCertificates.B2,L,f,val] at h
      dsimp [EC1HubTypes.Special,EC1HubTypes.HubType,EC1HubTypes.typeBlocks]
      tauto
    exact hbb (huniq (1,1) b₁ hb₁F b₂ hb₂F h' hb₂)
  have hcert := EC1TerminalCertificates.five_exception_certificate_uncanonical
    d L hLcover hR1 hR2 hB1 hB2 hnotR1 hnotR2 hnotB1 hnotB2
  have hclique : ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, u ≠ v → (c 2).Adj u v := by
    apply EC1SpecialSets.clique_of_other_stars_double c W F m (by omega)
      hcore hWdis hjoin hno hFW hcover 2
    intro i hi
    fin_cases i
    · exact hred
    · exact hblue
    · exact (hi rfl).elim
  have hjoin' : ∀ a b, a ≠ b → ∀ u ∈ W a, ∀ v ∈ W b,
      (c (EC1TerminalCertificates.pairColour a b)).Adj u v := hjoin
  have hholes' : ∀ a b, a ≠ b → ∀ x ∈ T a\W a,
      ((W b).filter (fun z => ¬ (c (EC1TerminalCertificates.pairColour a b)).Adj x z)).card ≤ 12 := by
    intro a b hab x hx
    exact hholes a x hx b hab.symm
  rcases hcert with hbal | ⟨a,b,S,hab,hgreen,hbd,hS,hLS⟩
  · exact hbad (EC1CertificatePacking.cycle_of_balanced_certificate c T W f d L
      (by omega) hWT (fun _ _ hij => hTdis _ _ hij) hfout hextras hsize hjoin' hholes'
      (fun _ _ _ h=> h) hbal)
  · obtain ⟨P₀⟩ : Nonempty (Fin 3 ↪ W a) := Function.Embedding.nonempty_of_card_le
      (by simpa using (show 3 ≤ (W a).card by have h:=hcore a; omega))
    let P : Fin 3 ↪ V := ⟨fun i => (P₀ i).val,Subtype.val_injective.comp P₀.injective⟩
    have hPA : ∀ i, P i ∈ W a := fun i => (P₀ i).property
    have hP : ∀ i : Fin 2, (c 2).Adj (P i.castSucc) (P i.succ) := by
      intro i
      apply hclique a _ (hPA _) _ (hPA _)
      intro he
      have h := congrArg Fin.val (P.injective he)
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    apply hno 2
    apply EC1CertificatePacking.cycle_of_green_certificate_witness c T W f d a b S L
      (by omega) hWT (fun _ _ hij=> hTdis _ _ hij) hfout hextras hsize hjoin' hholes'
      (fun _ _ _=> Iff.rfl) ?_ hab hgreen hbd hS hLS P hPA hP
    intro r a z hz
    obtain ⟨i,hi⟩ := hcover (f r) z (fun he=> hFW (f r) (hfF r) a (he.symm ▸ hz))
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)


end EC1FiveExceptions

end WholeModule104


/- Source module: EC1BlockCounts.lean -/
section WholeModule105
namespace EC1TerminalCertificates

/-- Four blocks below size `m` on `4m-f` vertices have one of the three
terminal deficit patterns, provided at most six vertices are excluded. -/
theorem terminal_block_sizes
    (n : Fin 4 → ℕ) (m f : ℕ)
    (hmax : ∀ i, n i < m)
    (hsum : n 0+n 1+n 2+n 3+f=4*m) (hf : f ≤ 6) :
    (f=4 ∧ ∀ i, n i+1=m) ∨
    (f=5 ∧ ∃ d : Fin 4, ∀ i, n i+deficit d i=m) ∨ f=6 := by
  have h0 := hmax 0
  have h1 := hmax 1
  have h2 := hmax 2
  have h3 := hmax 3
  by_cases h6 : f=6
  · exact Or.inr (Or.inr h6)
  by_cases h4 : f=4
  · refine Or.inl ⟨h4,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+1=m; omega
    · change n 2+1=m; omega
    · change n 3+1=m; omega
  have h5 : f=5 := by omega
  refine Or.inr (Or.inl ⟨h5,?_⟩)
  have hd : n 0+2=m ∨ n 1+2=m ∨ n 2+2=m ∨ n 3+2=m := by omega
  rcases hd with hd | hd | hd | hd
  · refine ⟨0,?_⟩
    intro i
    fin_cases i
    · change n 0+2=m; omega
    · change n 1+1=m; omega
    · change n 2+1=m; omega
    · change n 3+1=m; omega
  · refine ⟨1,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+2=m; omega
    · change n 2+1=m; omega
    · change n 3+1=m; omega
  · refine ⟨2,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+1=m; omega
    · change n 2+2=m; omega
    · change n 3+1=m; omega
  · refine ⟨3,?_⟩
    intro i
    fin_cases i
    · change n 0+1=m; omega
    · change n 1+1=m; omega
    · change n 2+1=m; omega
    · change n 3+2=m; omega

/-- Every permutation of the three matching colours of K4 lifts to a
permutation of the four core blocks. -/
theorem colour_permutation_lifts :
    ∀ σ : Equiv.Perm (Fin 3), ∃ π : Equiv.Perm (Fin 4),
      ∀ a b : Fin 4, a ≠ b → pairColour (π a) (π b)=σ (pairColour a b) := by
  decide

end EC1TerminalCertificates

end WholeModule105


/- Source module: EC1SpecialTransport.lean -/
section WholeModule106
open Finset SimpleGraph

namespace EC1HubTypes

/-- A vertex is special in a given colour precisely when it links two cores
which belong to different prescribed components of that colour. -/
theorem exists_special_iff
    {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (i : Fin 3) (v : V) :
    (∃ t : Fin 2, Special c W (i,t) v) ↔
    ∃ a b : Fin 4, a ≠ b ∧ EC1Pattern.pairColour a b ≠ i ∧
      4 ≤ ((W a).filter ((c i).Adj v)).card ∧
      4 ≤ ((W b).filter ((c i).Adj v)).card := by
  fin_cases i <;>
    simp [Fin.exists_fin_succ, Special, HubType, typeBlocks, EC1Pattern.pairColour] <;>
    tauto

/-- Relabeling colours and the four-block pattern transports the union of
the two special types of each colour. -/
theorem exists_special_relabel
    {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V)
    (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 4))
    (hp : ∀ a b : Fin 4, a ≠ b →
      EC1Pattern.pairColour (π a) (π b)=σ (EC1Pattern.pairColour a b))
    (i : Fin 3) (v : V) :
    (∃ t : Fin 2, Special (fun k => c (σ k)) (fun b => W (π b)) (i,t) v) ↔
    (∃ t : Fin 2, Special c W (σ i,t) v) := by
  rw [exists_special_iff, exists_special_iff]
  constructor
  · rintro ⟨a,b,hab,hcol,ha,hb⟩
    refine ⟨π a,π b,π.injective.ne hab,?_,ha,hb⟩
    rw [hp a b hab]
    exact σ.injective.ne hcol
  · rintro ⟨a,b,hab,hcol,ha,hb⟩
    have hab' : π.symm a ≠ π.symm b := π.symm.injective.ne hab
    refine ⟨π.symm a,π.symm b,hab',?_,?_,?_⟩
    · intro hc
      have h := hp (π.symm a) (π.symm b) hab'
      simp only [π.apply_symm_apply,hc] at h
      exact hcol h
    · simpa only [π.apply_symm_apply] using ha
    · simpa only [π.apply_symm_apply] using hb

/-- The complete exceptional set is invariant under pattern-preserving
colour and block relabeling. -/
theorem special_set_relabel
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V)
    (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 4))
    (hp : ∀ a b : Fin 4, a ≠ b →
      EC1Pattern.pairColour (π a) (π b)=σ (EC1Pattern.pairColour a b)) :
    univ.filter (fun v => (∀ i, v ∉ W (π i)) ∧
      ∃ k, Special (fun i => c (σ i)) (fun b => W (π b)) k v) =
    univ.filter (fun v => (∀ i, v ∉ W i) ∧ ∃ k, Special c W k v) := by
  classical
  ext v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hout,⟨i,t⟩,ht⟩
    refine ⟨?_,?_⟩
    · intro j
      simpa only [π.apply_symm_apply] using hout (π.symm j)
    · obtain ⟨u,hu⟩ := (exists_special_relabel c W σ π hp i v).mp ⟨t,ht⟩
      exact ⟨(σ i,u),hu⟩
  · rintro ⟨hout,⟨i,t⟩,ht⟩
    refine ⟨fun j => hout (π j),?_⟩
    have h : ∃ u : Fin 2, Special c W (σ (σ.symm i),u) v := by
      simpa only [σ.apply_symm_apply] using (show ∃ u : Fin 2, Special c W (i,u) v from ⟨t,ht⟩)
    obtain ⟨u,hu⟩ := (exists_special_relabel c W σ π hp (σ.symm i) v).mpr h
    exact ⟨(σ.symm i,u),hu⟩

end EC1HubTypes

end WholeModule106


/- Source module: EC1FourHubs.lean -/
section WholeModule107
/-!
The four-exception terminal step: two distinct hubs of opposite types in one
colour choose a correctly coloured block pair, then singleton exceptional
sets complete the balanced packing. New proofs developed by @fqlx.
-/

open SimpleGraph Finset EC1Pattern

namespace EC1FourHubs

/-- The first of the two special types in a fixed colour. These are exactly
the R1, B1, G1 types in the paper's X,Y,Z,W convention. -/
def TypeOne (c : Fin 3) (H : Fin 4 → Prop) : Prop :=
  if c=0 then (H 0 ∧ H 2) ∨ (H 1 ∧ H 3)
  else (H 0 ∧ H 1) ∨ (H 2 ∧ H 3)

/-- The second special type, namely R2, B2, G2. -/
def TypeTwo (c : Fin 3) (H : Fin 4 → Prop) : Prop :=
  if c=2 then (H 0 ∧ H 2) ∨ (H 1 ∧ H 3)
  else (H 0 ∧ H 3) ∨ (H 1 ∧ H 2)

/-- All twelve colour/orientation cases choose opposite sides of a paired
block join. No graph-theoretic conclusion is assumed in this finite step. -/
theorem pair_of_opposite_types (c : Fin 3) (H K : Fin 4 → Prop)
    (hH : TypeOne c H) (hK : TypeTwo c K) :
    ∃a b : Fin 4,a≠ b ∧ pairColour a b=c ∧ H b ∧ K a := by
  fin_cases c
  · change (H 0 ∧ H 2) ∨ (H 1 ∧ H 3) at hH
    change (K 0 ∧ K 3) ∨ (K 1 ∧ K 2) at hK
    rcases hH with ⟨h0,h2⟩ | ⟨h1,h3⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨3,2,by decide,by decide,h2,k3⟩
      · exact ⟨1,0,by decide,by decide,h0,k1⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨0,1,by decide,by decide,h1,k0⟩
      · exact ⟨2,3,by decide,by decide,h3,k2⟩
  · change (H 0 ∧ H 1) ∨ (H 2 ∧ H 3) at hH
    change (K 0 ∧ K 3) ∨ (K 1 ∧ K 2) at hK
    rcases hH with ⟨h0,h1⟩ | ⟨h2,h3⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨3,1,by decide,by decide,h1,k3⟩
      · exact ⟨2,0,by decide,by decide,h0,k2⟩
    · rcases hK with ⟨k0,k3⟩ | ⟨k1,k2⟩
      · exact ⟨0,2,by decide,by decide,h2,k0⟩
      · exact ⟨1,3,by decide,by decide,h3,k1⟩
  · change (H 0 ∧ H 1) ∨ (H 2 ∧ H 3) at hH
    change (K 0 ∧ K 2) ∨ (K 1 ∧ K 3) at hK
    rcases hH with ⟨h0,h1⟩ | ⟨h2,h3⟩
    · rcases hK with ⟨k0,k2⟩ | ⟨k1,k3⟩
      · exact ⟨2,1,by decide,by decide,h1,k2⟩
      · exact ⟨3,0,by decide,by decide,h0,k3⟩
    · rcases hK with ⟨k0,k2⟩ | ⟨k1,k3⟩
      · exact ⟨0,3,by decide,by decide,h3,k0⟩
      · exact ⟨1,2,by decide,by decide,h2,k1⟩

/-- Graph-level F=4 terminal packing. The conclusion uses just two of the
special vertices; the other two need not be included in the cycle. -/
theorem cycle_of_opposite_type_hubs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 3)
    (X A : Fin 4 → Finset V) (u v : V) {m e : ℕ}
    (hm : 100*e+1000 ≤ m)
    (hAX : ∀a,A a ⊆ X a) (hXY : Pairwise (fun a b=> Disjoint (X a) (X b)))
    (huv : u≠ v) (hu : ∀a,u ∉ X a) (hv : ∀a,v ∉ X a)
    (hE : ∀a,((X a)\(A a)).card ≤ e)
    (hsize : ∀a,m ≤ (X a).card+1)
    (hcross : ∀a b,a≠ b → pairColour a b=c → ∀x ∈ A a,∀y ∈ A b,G.Adj x y)
    (hholes : ∀a b,a≠ b → pairColour a b=c → ∀x ∈ (X a)\(A a),
      ((A b).filter (fun y=>¬G.Adj x y)).card ≤ 12)
    (hU : TypeOne c (fun a=> 4 ≤ ((A a).filter (G.Adj u)).card))
    (hV : TypeTwo c (fun a=> 4 ≤ ((A a).filter (G.Adj v)).card)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨a,b,hab,hcolour,huB,hvA⟩ := pair_of_opposite_types c _ _ hU hV
  have hcolour' : pairColour b a=c := (pairColour_symm b a).trans hcolour
  have huout : u ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hu a h
    · exact hu b h
  have hvout : v ∉ X a∪X b := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hv a h
    · exact hv b h
  apply EC1GraphPacking.cycle_of_balanced_parts G (X a) (X b) (A a) (A b) {u} {v}
    hm (hAX a) (hAX b) (hXY hab)
  · simpa using huout
  · simpa using hvout
  · simp [huv]
  · exact hE a
  · exact hE b
  · simp
  · simp
  · simpa using hsize a
  · simpa using hsize b
  · exact hcross a b hab hcolour
  · exact hholes a b hab hcolour
  · exact hholes b a hab.symm hcolour'
  · intro x hx
    rcases mem_singleton.mp hx with rfl
    exact huB
  · intro y hy
    rcases mem_singleton.mp hy with rfl
    exact hvA

end EC1FourHubs

end WholeModule107


/- Source module: EC1TerminalCase.lean -/
section WholeModule108
open Finset SimpleGraph

namespace EC1TerminalCase

theorem special_type_one {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (i : Fin 3) (x : V)
    (hx : EC1HubTypes.Special c W (i,0) x) :
    EC1FourHubs.TypeOne i (fun a=> 4 ≤ ((W a).filter ((c i).Adj x)).card) := by
  fin_cases i
  · exact hx
  · exact hx
  · rcases hx with ⟨h0,h1⟩ | ⟨h3,h2⟩
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h2,h3⟩

theorem special_type_two {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (i : Fin 3) (x : V)
    (hx : EC1HubTypes.Special c W (i,1) x) :
    EC1FourHubs.TypeTwo i (fun a=> 4 ≤ ((W a).filter ((c i).Adj x)).card) := by
  fin_cases i
  · exact hx
  · rcases hx with ⟨h0,h3⟩ | ⟨h2,h1⟩
    · exact Or.inl ⟨h0,h3⟩
    · exact Or.inr ⟨h1,h2⟩
  · rcases hx with ⟨h0,h2⟩ | ⟨h3,h1⟩
    · exact Or.inl ⟨h0,h2⟩
    · exact Or.inr ⟨h1,h3⟩

/-- The full five-exception case, including arbitrary names for the two
doubled colors and arbitrary location of the deficient block. -/
theorem cycle_of_five {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) (d : Fin 4) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFout : ∀ v ∈ F, ∀ j, v ∉ T j)
    (hFspecial : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c W k v)
    (hFcard : F.card=5)
    (hcore : ∀ j, m/2+8 ≤ (W j).card)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hsize : ∀ j, m ≤ (T j).card+EC1TerminalCertificates.deficit d j)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi=> hbad ⟨i,hi⟩
  have hWdis : ∀ i j, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hTdis i j hij).mono (hWT i) (hWT j)
  have hFW : ∀ v ∈ F, ∀ j, v ∉ W j := fun v hv j h=> hFout v hv j (hWT j h)
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun j=> by have h:=hcore j; omega) hWdis hjoin hno k x y (hFW x hx) (hFW y hy) hxT hyT
  let S := EC1SpecialSets.Star c W F
  have hSunion : F = S 0∪S 1∪S 2 := EC1SpecialSets.star_union c W F hFspecial
  have hScap : ∀ i, (S i).card≤ 2 := EC1SpecialSets.star_card_le_two c W F huniq
  have hnot : ¬ ∀ i, (S i).card=2 := EC1SpecialSets.not_all_stars_double c W F m
    (by omega) hcore hWdis hjoin hno hFW hcover
  obtain ⟨hSdis,σ,hσ0,hσ1,_⟩ := EC1TerminalCertificates.five_covered_classification
    S F hSunion hFcard hScap hnot
  obtain ⟨π,hπ⟩ := EC1TerminalCertificates.colour_permutation_lifts σ
  have hπ' : ∀ a b, a ≠ b →
      EC1Pattern.pairColour (π a) (π b)=σ (EC1Pattern.pairColour a b) := hπ
  let c' := fun i => c (σ i)
  let W' := fun a => W (π a)
  let T' := fun a => T (π a)
  have hStars (i : Fin 3) : EC1SpecialSets.Star c' W' F i=S (σ i) := by
    ext v
    simp only [S,EC1SpecialSets.Star,mem_filter]
    exact and_congr_right (fun _ => EC1HubTypes.exists_special_relabel c W σ π hπ' i v)
  have hcover' : ∀ x y : V, x ≠ y → ∃ k, (c' k).Adj x y := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hcover x y hxy
    exact ⟨σ.symm i,by simpa only [c',σ.apply_symm_apply] using hi⟩
  have hunique' : ∀ (i j : Fin 3) (x y : V),
      (c' i).Adj x y → (c' j).Adj x y → i=j := by
    intro i j x y hi hj
    exact σ.injective (hunique (σ i) (σ j) x y hi hj)
  have hsize' : ∀ a, m ≤ (T' a).card+EC1TerminalCertificates.deficit (π.symm d) a := by
    intro a
    have h:=hsize (π a)
    have heq : π a=d ↔ a=π.symm d := by
      constructor
      · intro h; simpa only [π.symm_apply_apply] using congrArg π.symm h
      · intro h; rw [h,π.apply_symm_apply]
    simpa only [T',EC1TerminalCertificates.deficit,heq] using h
  have hjoin' : ∀ a b, a ≠ b → ∀ x ∈ W' a, ∀ y ∈ W' b,
      (c' (EC1Pattern.pairColour a b)).Adj x y := by
    intro a b hab x hx y hy
    change (c (σ (EC1Pattern.pairColour a b))).Adj x y
    rw [← hπ' a b hab]
    exact hjoin (π a) (π b) (π.injective.ne hab) x hx y hy
  have hholes' : ∀ a, ∀ v ∈ T' a\W' a, ∀ b, b ≠ a →
      ((W' b).filter (fun w => ¬ (c' (EC1Pattern.pairColour a b)).Adj v w)).card ≤ 12 := by
    intro a v hv b hba
    change ((W (π b)).filter (fun w => ¬ (c (σ (EC1Pattern.pairColour a b))).Adj v w)).card ≤ 12
    rw [← hπ' a b hba.symm]
    exact hholes (π a) v hv (π b) (π.injective.ne hba)
  obtain ⟨i,hi⟩ := EC1FiveExceptions.cycle_of_normalized_five c' W' T' F (π.symm d) hm
    hcover' hunique' (fun a=> hWT (π a)) (fun a b hab=> hTdis (π a) (π b) (π.injective.ne hab))
    (fun v hv a=> hFout v hv (π a)) (fun a=> hcore (π a)) (fun a=> hextras (π a))
    hsize' hjoin' hholes'
    (by rw [hStars]; exact hσ0) (by rw [hStars]; exact hσ1)
    (by rw [hStars,hStars]; exact hSdis (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
  exact hbad ⟨σ i,hi⟩


/-- All terminal cases, when every enlarged block has fewer than `m` vertices.
The deficit sum forces exactly four, five or six special vertices. -/
theorem cycle_of_small_parts {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W T : Fin 4 → Finset V) (F : Finset V) {m e : ℕ}
    (hm : 100*(e+6)+1000 ≤ m)
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j)
    (hWT : ∀ j, W j ⊆ T j)
    (hTdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hFout : ∀ v ∈ F, ∀ j, v ∉ T j)
    (hFspecial : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c W k v)
    (hFcard : F.card≤ 6)
    (hcore : ∀ j, m/2+8 ≤ (W j).card)
    (hextras : ∀ j, (T j\W j).card ≤ e)
    (hcount : (∑ j, (T j).card)+F.card=4*m)
    (hsmall : ∀ j, (T j).card< m)
    (hjoin : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j,
      (c (EC1Pattern.pairColour i j)).Adj x y)
    (hholes : ∀ i, ∀ v ∈ T i\W i, ∀ j, j ≠ i →
      ((W j).filter (fun w => ¬ (c (EC1Pattern.pairColour i j)).Adj v w)).card ≤ 12) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi=> hbad ⟨i,hi⟩
  have hWdis : ∀ i j, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hTdis i j hij).mono (hWT i) (hWT j)
  have hFW : ∀ v ∈ F, ∀ j, v ∉ W j := fun v hv j h=> hFout v hv j (hWT j h)
  have huniq : ∀ k, ∀ x ∈ F, ∀ y ∈ F,
      EC1HubTypes.Special c W k x → EC1HubTypes.Special c W k y → x=y := by
    intro k x hx y hy hxT hyT
    exact EC1HubTypes.special_unique c W m (by omega)
      (fun j=> by have h:=hcore j; omega) hWdis hjoin hno k x y (hFW x hx) (hFW y hy) hxT hyT
  let S := EC1SpecialSets.Star c W F
  have hSunion : F=S 0∪S 1∪S 2 := EC1SpecialSets.star_union c W F hFspecial
  have hScap : ∀ i, (S i).card≤ 2 := EC1SpecialSets.star_card_le_two c W F huniq
  have hnot : ¬ ∀ i, (S i).card=2 := EC1SpecialSets.not_all_stars_double c W F m
    (by omega) hcore hWdis hjoin hno hFW hcover
  have hcount' : (T 0).card+(T 1).card+(T 2).card+(T 3).card+F.card=4*m := by
    simpa only [Fin.sum_univ_four,add_assoc] using hcount
  rcases EC1TerminalCertificates.terminal_block_sizes (fun j=>(T j).card) m F.card
    hsmall hcount' hFcard with ⟨hf,hsize⟩ | ⟨hf,d,hsize⟩ | hf
  · obtain ⟨i,hi⟩ := EC1TerminalCertificates.four_covered_has_double S F hSunion
      (by omega) hScap
    obtain ⟨x,hx,y,hy,hxy,hxT,hyT⟩ := EC1SpecialSets.double_star_witnesses c W F huniq i hi
    apply hno i
    apply EC1FourHubs.cycle_of_opposite_type_hubs (c i) i T W x y (by omega)
      hWT (fun _ _ hij=> hTdis _ _ hij) hxy (hFout x hx) (hFout y hy)
      hextras (fun j=>(hsize j).ge)
    · intro a b hab hcol u hu v hv
      simpa only [hcol] using hjoin a b hab u hu v hv
    · intro a b hab hcol v hv
      simpa only [hcol] using hholes a v hv b hab.symm
    · exact special_type_one c W i x hxT
    · exact special_type_two c W i y hyT
  · exact hbad (cycle_of_five c W T F d hm hcover hunique hWT hTdis hFout hFspecial
      hf hcore hextras (fun j=>(hsize j).ge) hjoin hholes)
  · exact hnot (EC1TerminalCertificates.six_covered_all_double S F hSunion hf hScap)


end EC1TerminalCase

end WholeModule108


/- Source module: EC1Absorption.lean -/
section WholeModule109
open Finset SimpleGraph

namespace EC1Absorption

/-- Balanced EC1 absorption with conservative explicit constants. This
assembles the density cleaning, ordinary-vertex assignment, path packing,
and all four/five/six-exception terminal cases. -/
theorem finite_absorption {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (W : Fin 4 → Finset V) (m : ℕ) (hm : 1000000000 ≤ m)
    (hV : Fintype.card V = 4*m)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsum : ∑ i, (W i).card = 4*m)
    (α : ℝ) (hα : α ≤ EC1Parameters.alpha0)
    (hlower : ∀ i, (1-α)*(m : ℝ) ≤ (W i).card)
    (hdense : ∀ i j, i ≠ j →
      (1-α)*((W i).card : ℝ)*(W j).card ≤
        ∑ x ∈ W i, (((W j).filter ((c (EC1Pattern.pairColour i j)).Adj x)).card : ℝ))
    (hcover : ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y)
    (hunique : ∀ (i j : Fin 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i=j) :
    ∃ i, cycleGraph (2*m) ⊑ c i := by
  classical
  by_contra hbad
  have hno : ∀ i, ¬ cycleGraph (2*m) ⊑ c i := fun i hi=> hbad ⟨i,hi⟩
  obtain ⟨K,hKW,hKdis,hKlower,hKsize,hKoutside,hjoin⟩ :=
    EC1CoreReduction.exact_cores c W m hm hV hdis hsum α hα hlower hdense hcover hno
  let e := EC1Parameters.errorBudget m
  let F := univ.filter (fun v => (∀ i, v ∉ K i) ∧ ∃ k, EC1HubTypes.Special c K k v)
  have hmPack : 100*(e+6)+1000 ≤ m := (EC1Parameters.fixed_constants m hm).2.2.2.2
  have hFcard : F.card≤ 6 := EC1HubTypes.special_union_card_le_six c K m (by omega)
    (fun i=> by have h:=hKsize i; omega) hKdis hjoin hno
  obtain ⟨T,hKT,hTdis,hTunion,hholes,hExtras⟩ :=
    EC1RegularPartition.exists_regular_partition c hcover hunique K
      (fun i=> by have h:=hKsize i; omega) hKdis
  have hFT : ∀ i, Disjoint F (T i) := by
    intro i
    apply Finset.disjoint_left.mpr
    intro v hvF hvT
    have hvU : v ∈ univ.biUnion T := mem_biUnion.mpr ⟨i,mem_univ _,hvT⟩
    rw [hTunion] at hvU
    exact (mem_sdiff.mp hvU).2 hvF
  have hFout : ∀ v ∈ F, ∀ j, v ∉ T j :=
    fun v hv j h=> Finset.disjoint_left.mp (hFT j) hv h
  have hFspecial : ∀ v ∈ F, ∃ k, EC1HubTypes.Special c K k v :=
    fun v hv=>(mem_filter.mp hv).2.2
  have hOutsideEq : univ.filter (fun v=>∀ i,v ∉ K i) = univ\univ.biUnion K := by
    ext v
    simp
  have hExtrasSum : (∑ i, (T i\K i).card) ≤ e := by
    rw [hOutsideEq] at hExtras
    exact hExtras.trans hKoutside
  have hExtraEach : ∀ i, (T i\K i).card ≤ e := by
    intro i
    apply le_trans ?_ hExtrasSum
    exact single_le_sum (fun j _=> Nat.zero_le ((T j\K j).card)) (mem_univ i)
  have hTcard : (univ.biUnion T).card = ∑ i, (T i).card := by
    apply card_biUnion
    intro i _ j _ hij
    exact hTdis i j hij
  have hTcount : (∑ i, (T i).card)+F.card=4*m := by
    have hc := card_sdiff_add_card_eq_card (subset_univ F)
    rw [← hTunion,hTcard,card_univ,hV] at hc
    exact hc
  by_cases htwo : ∃ a b, a ≠ b ∧ m ≤ (T a).card ∧ m ≤ (T b).card
  · obtain ⟨a,b,hab,ha,hb⟩ := htwo
    apply hno (EC1Pattern.pairColour a b)
    apply EC1GraphPacking.cycle_of_balanced_parts (c (EC1Pattern.pairColour a b))
      (T a) (T b) (K a) (K b) ∅ ∅ (by omega) (hKT a) (hKT b) (hTdis a b hab)
      (by simp) (by simp) (by simp) (hExtraEach a) (hExtraEach b)
      (by simp) (by simp) (by simpa using ha) (by simpa using hb) (hjoin a b hab)
    · intro x hx
      exact hholes a x hx b hab.symm
    · intro y hy
      simpa only [EC1Pattern.pairColour_symm b a] using hholes b y hy a hab
    · simp
    · simp
  · by_cases hbig : ∃ a, m ≤ (T a).card
    · obtain ⟨a,ha⟩ := hbig
      have hsmall : ∀ i : Fin 3, (T (EC1Pattern.partner i a)).card< m := by
        intro i
        by_contra! h
        exact htwo ⟨a,EC1Pattern.partner i a,(EC1Pattern.partner_ne i a).symm,ha,h⟩
      exact hbad (EC1PositiveCase.cycle_of_large_part c K T F hmPack hcover hunique
        hKT hTdis hFT hFcard hTcount hKlower hExtraEach hjoin hholes a ha hsmall)
    · have hsmall : ∀ a, (T a).card< m := by
        intro a
        by_contra! h
        exact hbig ⟨a,h⟩
      exact hbad (EC1TerminalCase.cycle_of_small_parts c K T F hmPack hcover hunique
        hKT hTdis hFout hFspecial hFcard hKsize hExtraEach hTcount hsmall hjoin hholes)


end EC1Absorption

end WholeModule109


/- Source module: EC1AbsorptionOriginal.lean -/
section WholeModule110
/-!
Named form of the locally reference-accepted R1.H1 proof, for composition.
The absorption development and exact cardinality interface are unchanged.
Credit: @fqlx; the imported modules retain the underlying source notices.
-/

theorem MatchingStability.ec1_original :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H1 := by
  apply EC1OriginalInterface.original_of_finite
  intro V _ _ c _ W m hm hV hdis hsum α hα hlower hdense hcover hunique
  exact EC1Absorption.finite_absorption c W m hm hV hdis hsum α hα hlower hdense hcover hunique

end WholeModule110


/- Source module: EC2AbsorptionOriginal.lean -/
section WholeModule111
/-!
Named extraction of the locally reference-accepted R1.H2 source.
Original source SHA-256: 36e618e6bd09f63ddd87dcca7a84f28b49eea8e5b639e5c4888147bdcf895041.
All original attribution is retained below. A fresh enclosing namespace
isolates its helper declarations when combined with the other absorptions.
The final declaration is renamed to MatchingStability.ec2_original.
-/

namespace MatchingStability.EC2AbsorptionOriginalProof

/-!
EC2 for every sufficiently small density error, in the original R1 interface.

Credit: @fqlx.
The absorption proof is adapted from steveDOTdigital, accepted PR 7465 (R2.H2);
the alternating-representatives helpers come from abduljaleel, PR 6107 (R2).
The new interface proof preserves all quantifiers in R1.H2.
The absorption argument and Hall helpers are adapted from the accepted R2
and R2.H2 contributions. This file supplies the cardinality conversion and
the monotonicity in the density parameter needed by R1.H2.
-/

open Finset SimpleGraph Filter
open scoped Fin.NatCast
namespace EvenCycleEC2

theorem cycle_rotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  haveI : NeZero m := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

theorem cycle_of_alternating_representatives {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) (U : Finset V) (x y : Fin m → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxu : ∀ i, x i ∉ U)
    (hmem : ∀ i, y i ∈ U ∧ G.Adj (x i) (y i) ∧ G.Adj (x (finRotate m i)) (y i)) :
    (cycleGraph (2 * m)).IsContained G := by
  have hxy (i j : Fin m) : x i ≠ y j := fun h => hxu i (by simpa only [h] using (hmem j).1)
  let half (a : Fin (2 * m)) : Fin m := ⟨a.val / 2, by have := a.isLt; omega⟩
  let f (a : Fin (2 * m)) := if a.val % 2 = 0 then x (half a) else y (half a)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · have he := congrArg Fin.val (hx (by simpa [f, ha, hb] using hab : x (half a) = x (half b)))
      dsimp [half] at he
      exact Fin.ext (by omega)
    · exact ((hxy _ _) (by simpa [f, ha, hb] using hab : x (half a) = y (half b))).elim
    · exact ((hxy _ _) (by simpa [f, ha, hb] using hab.symm : x (half b) = y (half a))).elim
    · have he := congrArg Fin.val (hy (by simpa [f, ha, hb] using hab : y (half a) = y (half b)))
      dsimp [half] at he
      exact Fin.ext (by omega)
  have step (a b : Fin (2 * m)) (hz : (b - a).val = 1) : G.Adj (f a) (f b) := by
    have hsize := a.isLt
    have hbsize := b.isLt
    rw [Fin.coe_sub] at hz
    have hab : b.val = a.val + 1 ∨ (a.val + 1 = 2 * m ∧ b.val = 0) := by
      by_cases hle : a.val ≤ b.val
      · rw [show 2 * m - a.val + b.val = 2 * m + (b.val - a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inr (by omega)
    rcases hab with h | ⟨haLast, hbZero⟩
    · by_cases ha : a.val % 2 = 0
      · have hb : b.val % 2 ≠ 0 := by omega
        have he : half a = half b := Fin.ext (by dsimp [half]; omega)
        simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.1
      · have hb : b.val % 2 = 0 := by omega
        have he : finRotate m (half a) = half b := by
          apply Fin.ext
          rw [cycle_rotate_val hm]
          dsimp [half]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.2.symm
    · have ha : a.val % 2 ≠ 0 := by omega
      have he : finRotate m (half a) = half b := by
        apply Fin.ext
        rw [cycle_rotate_val hm]
        dsimp [half]
        simp [show a.val / 2 + 1 = m by omega, hbZero]
      have hb : b.val % 2 = 0 := by omega
      simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.2.symm
  let hom : cycleGraph (2 * m) →g G := ⟨f, by
    intro a b hab
    rcases cycleGraph_adj'.mp hab with h | h
    · exact (step b a h).symm
    · exact step a b h⟩
  exact ⟨⟨hom, hinj⟩⟩

theorem hall_cycle_with_exceptions {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) (U S P : Finset V) (hSU : Disjoint S U)
    (hs : S.card = m)
    (hmin : ∀ a ∈ S, ∀ b ∈ S, 2 * P.card ≤ (U.filter fun z => G.Adj a z ∧ G.Adj b z).card)
    (hgood : ∀ a ∈ S, ∀ b ∈ S, a ∉ P → b ∉ P → m ≤ (U.filter fun z => G.Adj a z ∧ G.Adj b z).card) :
    (cycleGraph (2 * m)).IsContained G := by
  classical
  let e : S ≃ Fin m := Finset.equivFinOfCardEq hs
  let x (i : Fin m) : V := (e.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have hxS (i : Fin m) : x i ∈ S := (e.symm i).property
  let t (i : Fin m) := U.filter fun z => G.Adj (x i) z ∧ G.Adj (x (finRotate m i)) z
  let bad (g : Fin m → V) := Finset.univ.filter fun i => g i ∈ P
  have bad_card (g : Fin m → V) (hg : Function.Injective g) : (bad g).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · exact hg.injOn
  have hHall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have sub (j : Fin m) (hj : j ∈ s) : (t j).card ≤ (s.biUnion t).card :=
      Finset.card_le_card (fun v hv => Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
    by_cases hh : ∃ j ∈ s, x j ∉ P ∧ x (finRotate m j) ∉ P
    · obtain ⟨j, hj, hj₁, hj₂⟩ := hh
      have hs' : s.card ≤ m := by simpa using Finset.card_le_univ s
      exact hs'.trans ((hgood _ (hxS j) _ (hxS (finRotate m j)) hj₁ hj₂).trans (sub j hj))
    · have hsub : s ⊆ bad x ∪ bad (x ∘ finRotate m) := by
        intro j hj
        by_cases hp : x j ∈ P
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        · have hnext : x (finRotate m j) ∈ P := by
            by_contra hn
            exact hh ⟨j, hj, hp, hn⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩)
      have hab := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h₁ := bad_card x hx
      have h₂ := bad_card (x ∘ finRotate m) (hx.comp (finRotate m).injective)
      have hs' : s.card ≤ 2 * P.card := by omega
      exact hs'.trans ((hmin _ (hxS i) _ (hxS (finRotate m i))).trans (sub i hi))
  obtain ⟨y, hy, hyt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  apply cycle_of_alternating_representatives G hm U x y hx hy
  · exact fun i => Finset.disjoint_left.mp hSU (hxS i)
  · exact fun i => Finset.mem_filter.mp (hyt i)

namespace FourBlockAbsorption
 
private def nb {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (G.Adj x)

private def holes {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (fun y => ¬ G.Adj x y)

private def both {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x y : V) := U.filter (fun z => G.Adj x z ∧ G.Adj y z)

private theorem part {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) : (nb G U x).card + (holes G U x).card = U.card :=
  card_filter_add_card_filter_not (G.Adj x)

private theorem common {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (a b : V) :
    (nb G U a).card ≤ (both G U a b).card + (holes G U b).card := by
  have sub : nb G U a ⊆ both G U a b ∪ holes G U b := by
    intro z hz
    obtain ⟨hu,ha⟩ := mem_filter.mp hz
    by_cases hb : G.Adj b z
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,ha,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hb⟩)
  exact (card_le_card sub).trans (card_union_le ..)

private theorem nb_restrict {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R U : Finset V) (h : R ⊆ U) (x : V) :
    (nb G U x).card ≤ (nb G R x).card + (U.card-R.card) := by
  have sub : nb G U x ⊆ nb G R x ∪ (U \ R) := by
    intro z hz
    obtain ⟨hu,ha⟩ := mem_filter.mp hz
    by_cases hr : z ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,ha⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hr⟩)
  simpa [card_sdiff_of_subset h] using (card_le_card sub).trans (card_union_le ..)

private theorem hole_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {R U : Finset V} (h : R ⊆ U) (x : V) : (holes G R x).card ≤ (holes G U x).card :=
  card_le_card (filter_subset_filter _ h)

/-- Order a finite set with its exceptional entries in mutually nonconsecutive
cyclic slots. Extend the injection assigning those entries even positions. -/
private theorem separated_order {V : Type*} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (S P : Finset V) (hP : P ⊆ S) (hs : S.card=m) (hp : 2*P.card ≤ m) :
    ∃ x : Fin m → V, Function.Injective x ∧ (∀ i,x i ∈ S) ∧
      ∀ i, x i ∉ P ∨ x (finRotate m i) ∉ P := by
  classical
  let e := S.equivFinOfCardEq hs
  let b (w : P) : Fin m := e ⟨w.val,hP w.property⟩
  let k := P.equivFin
  let pos (w : P) : Fin m := ⟨2*(k w).val,by have := (k w).isLt; omega⟩
  have hb : Function.Injective b := by
    intro v w eq; exact Subtype.ext (congrArg (fun z : S => z.val) (e.injective eq))
  have hpos : Function.Injective pos := by
    intro v w eq; apply k.injective; apply Fin.ext
    have eq' := congrArg Fin.val eq
    change 2*_ = 2*_ at eq'; omega
  obtain ⟨φ,hφ⟩ := Equiv.Perm.exists_extending_pair b pos hb hpos
  let x (i : Fin m) := (e.symm (φ.symm i)).val
  have ispos (i : Fin m) (hi : x i ∈ P) : i=pos ⟨x i,hi⟩ := by
    rw [←hφ]
    have he : b ⟨x i,hi⟩=φ.symm i := by
      apply e.symm.injective; apply Subtype.ext
      simp [b,x]
    rw [he,φ.apply_symm_apply]
  refine ⟨x,Subtype.val_injective.comp (e.symm.injective.comp φ.symm.injective),
    fun i => (e.symm (φ.symm i)).property,?_⟩
  intro i
  by_contra! outside
  obtain ⟨hi,hj⟩ := outside
  have ei := congrArg Fin.val (ispos i hi)
  have ej := congrArg Fin.val (ispos (finRotate m i) hj)
  rw [cycle_rotate_val hm] at ej
  change i.val=2*(k ⟨x i,hi⟩).val at ei
  change (i.val+1)%m=2*(k ⟨x (finRotate m i),hj⟩).val at ej
  have lt := (k ⟨x i,hi⟩).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at ej
  omega

private theorem hall_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 2 ≤ m) (R : Finset V) (x : Fin m → V) (hx : Function.Injective x)
    (out : ∀ i,x i ∉ R)
    (hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion fun i => both G R (x i) (x (finRotate m i))).card)
    : cycleGraph (2*m) ⊑ G := by
  classical
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  obtain ⟨y,hy,ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact cycle_of_alternating_representatives G hm R x y hx hy out (fun i => mem_filter.mp (ht i))

/-- Fill the gaps by Hall. A gap touching an exceptional center needs only
enough neighbors to cover the at most twice as many exceptional gaps. -/
private theorem absorb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (R S P : Finset V) (sep : Disjoint S R) (hP : P ⊆ S)
    (hs : S.card=m) (hp : 2*P.card ≤ m)
    (one : ∀ a ∈ S, ∀ b ∈ S, a ∉ P ∨ b ∉ P → 2*P.card ≤ (both G R a b).card)
    (two : ∀ a ∈ S, ∀ b ∈ S, a ∉ P → b ∉ P → m ≤ (both G R a b).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨x,hx,hxS,hpos⟩ := separated_order hm S P hP hs hp
  apply hall_cycle G hm R x hx (fun i => Finset.disjoint_left.mp sep (hxS i))
  intro s
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  change s.card ≤ (s.biUnion t).card
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have le (j : Fin m) (hj : j ∈ s) : (t j).card ≤ (s.biUnion t).card :=
    card_le_card (fun z hz => mem_biUnion.mpr ⟨j,hj,hz⟩)
  by_cases good : ∃ j ∈ s,x j ∉ P ∧ x (finRotate m j) ∉ P
  · obtain ⟨j,hj,h₁,h₂⟩ := good
    exact (show s.card ≤ m by simpa using card_le_univ s).trans
      ((two _ (hxS j) _ (hxS _) h₁ h₂).trans (le j hj))
  · let bad (g : Fin m → V) := univ.filter (fun j => g j ∈ P)
    have cardBad (g : Fin m → V) (hg : Function.Injective g) : (bad g).card ≤ P.card :=
      card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) hg.injOn
    have sub : s ⊆ bad x ∪ bad (x ∘ finRotate m) := by
      intro j hj
      by_cases h : x j ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          by by_contra hn; exact good ⟨j,hj,h,hn⟩⟩)
    have hs' := (card_le_card sub).trans (card_union_le ..)
    have left := cardBad x hx
    have right := cardBad _ (hx.comp (finRotate m).injective)
    have low := (one _ (hxS i) _ (hxS _) (hpos i)).trans (le i hi)
    omega

/-- Extend the excellent centers in C to m centers of moderate degree into
U. Fewer than 2d extra centers are needed, including any selected from U. -/
private theorem dense_join {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m d : ℕ} (hd : 0< d) (hm : 1000*d ≤ m)
    (U C : Finset V) (hCU : Disjoint C U) (hu : 2*m ≤ U.card+d)
    (hc : m ≤ C.card+d) (loss : ∑ x ∈ C, (holes G U x).card ≤ d*d)
    (enough : m ≤ (univ.filter fun x => 16*d ≤ (nb G U x).card).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let E := C.filter fun x => (holes G U x).card ≤ d
  let D := univ.filter fun x => 16*d ≤ (nb G U x).card
  have ec : E ⊆ C := filter_subset ..
  have cut : (C \ E).card*d ≤ ∑ x ∈ C, (holes G U x).card := by
    calc (C \ E).card*d = ∑ _x ∈ C \ E,d := by simp
         _ ≤ ∑ x ∈ C \ E,(holes G U x).card := sum_le_sum <| by
           intro x hx
           obtain ⟨hxC,hxE⟩ := mem_sdiff.mp hx
           by_contra! h
           exact hxE (mem_filter.mpr ⟨hxC,h.le⟩)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  have small : (C \ E).card ≤ d := Nat.le_of_mul_le_mul_right (cut.trans loss) hd
  have hec := card_sdiff_add_card_eq_card ec
  have ed : E ⊆ D := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    change (holes G U x).card ≤ d at hh
    exact mem_filter.mpr ⟨mem_univ _,by have := part G U x; omega⟩
  obtain ⟨S₀,h₀,hsize₀⟩ := exists_subset_card_eq (min_le_right m E.card)
  obtain ⟨S,h₀S,hSD,hsize⟩ := exists_subsuperset_card_eq (h₀.trans ed)
    (hsize₀.trans_le (min_le_left ..)) enough
  let P := S \ S₀
  let R := U \ P
  have hP : P ⊆ S := sdiff_subset
  have pc : P.card ≤ 2*d := by
    have h := card_sdiff_add_card_eq_card h₀S
    change P.card+S₀.card=S.card at h
    omega
  have rem : U.card ≤ R.card+P.card := card_le_card_sdiff_add_card
  have sep : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨hu',hp'⟩ := mem_sdiff.mp hr
    by_cases h : x ∈ S₀
    · exact Finset.disjoint_left.mp hCU (ec (h₀ h)) hu'
    · exact hp' (mem_sdiff.mpr ⟨hx,h⟩)
  have minDeg (x) (hx : x ∈ S) : 16*d ≤ (nb G R x).card+P.card := by
    have hs : 16*d ≤ (nb G U x).card := (mem_filter.mp (hSD hx)).2
    have h := nb_restrict G R U sdiff_subset x
    omega
  have maxLoss (x) (hx : x ∈ S) (hp : x ∉ P) : (holes G R x).card ≤ d := by
    have h : x ∈ S₀ := by by_contra he; exact hp (mem_sdiff.mpr ⟨hx,he⟩)
    exact (hole_mono G (show R ⊆ U from sdiff_subset) x).trans ((mem_filter.mp (h₀ h)).2)
  apply absorb G (by omega) R S P sep hP hsize (by omega)
  · intro a ha b hb h
    rcases h with good | good
    · have eq : both G R a b=both G R b a := by ext; simp [both,and_comm]
      rw [eq]
      have := common G R b a
      have := minDeg b hb
      have := maxLoss a ha good
      omega
    · have := common G R a b
      have := minDeg a ha
      have := maxLoss b hb good
      omega
  · intro a ha b hb h₁ h₂
    have := part G R a
    have := common G R a b
    have := maxLoss a ha h₁
    have := maxLoss b hb h₂
    omega

/-- If at least 2m vertices see almost all of U in red, use outside
vertices as centers whenever possible. When too few are outside, use
m inside vertices as connectors and count missing gaps in each column. -/
private theorem red_finish {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m d : ℕ} (hd : 0< d) (hm : 1000*d ≤ m)
    (U Z : Finset V) (hu : 2*m ≤ U.card+d) (hz : 2*m ≤ Z.card)
    (red : ∀ x ∈ Z,(holes G U x).card ≤ 33*d) : cycleGraph (2*m) ⊑ G := by
  classical
  by_cases outside : m ≤ 4*(Z \ U).card
  · obtain ⟨E,he,heC⟩ := exists_subset_card_eq (min_le_right m (Z \ U).card)
    obtain ⟨S,hES,hSZ,hS⟩ := exists_subsuperset_card_eq (he.trans sdiff_subset)
      (heC.trans_le (min_le_left ..)) (by omega : m ≤ Z.card)
    let R := U \ S
    have loss : (U∩S).card ≤ S.card-E.card := by
      rw [←card_sdiff_of_subset hES]
      apply card_le_card
      intro x hx
      obtain ⟨hxU,hxS⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxS,fun hh => (mem_sdiff.mp (he hh)).2 hxU⟩
    have rsize : R.card+(U∩S).card=U.card := card_sdiff_add_card_inter ..
    have minRow (a) (ha:a ∈ S) (b) (hb:b ∈ S) : m ≤ (both G R a b).card := by
      have la := (hole_mono G (show R ⊆ U from sdiff_subset) a).trans (red a (hSZ ha))
      have lb := (hole_mono G (show R ⊆ U from sdiff_subset) b).trans (red b (hSZ hb))
      have := part G R a
      have := common G R a b
      omega
    apply hall_cycle_with_exceptions G (by omega) R S ∅ (Finset.disjoint_left.mpr
      (fun _ hs hr => (mem_sdiff.mp hr).2 hs)) hS
    · simp
    · intro a ha b hb _ _
      exact minRow a ha b hb
  · have inside := card_sdiff_add_card_inter Z U
    have enough : m ≤ (Z∩U).card := by omega
    obtain ⟨T,hT,tc⟩ := exists_subset_card_eq enough
    have tz : T ⊆ Z := hT.trans inter_subset_left
    have tu : T ⊆ U := hT.trans inter_subset_right
    have room := card_sdiff_add_card_eq_card tz
    obtain ⟨S,hS,sc⟩ := exists_subset_card_eq (show m ≤ (Z \ T).card by omega)
    let e := S.equivFinOfCardEq sc
    let x (i : Fin m) : V := (e.symm i).val
    have hx : Function.Injective x := Subtype.val_injective.comp e.symm.injective
    have xZ (i : Fin m) : x i ∈ Z := (mem_sdiff.mp (hS (e.symm i).property)).1
    have xT (i : Fin m) : x i ∉ T := (mem_sdiff.mp (hS (e.symm i).property)).2
    apply hall_cycle G (by omega) T x hx xT
    intro s
    let t (i : Fin m) := both G T (x i) (x (finRotate m i))
    change s.card ≤ (s.biUnion t).card
    by_cases full : T ⊆ s.biUnion t
    · exact (show s.card ≤ m by simpa using card_le_univ s).trans (tc.symm.trans_le (card_le_card full))
    · obtain ⟨y,hy,miss⟩ := Finset.not_subset.mp full
      let B := (Z \ U) ∪ holes G U y
      have bsize := card_union_le (Z \ U) (holes G U y)
      have hred := red y (tz hy)
      have absent (i : Fin m) (h : ¬G.Adj (x i) y) : x i ∈ B := by
        by_cases hu' : x i ∈ U
        · exact mem_union_right _ (mem_filter.mpr ⟨hu',fun z => h z.symm⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨xZ i,hu'⟩)
      let bad (f : Fin m → V) := univ.filter fun i => f i ∈ B
      have badCard (f : Fin m → V) (hf : Function.Injective f) : (bad f).card ≤ B.card :=
        card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) hf.injOn
      have subset : s ⊆ bad x ∪ bad (x ∘ finRotate m) := by
        intro i hi
        by_cases h : G.Adj (x i) y
        · have h' : ¬G.Adj (x (finRotate m i)) y :=
            fun h' => miss (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,h,h'⟩⟩)
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,absent _ h'⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,absent _ h⟩)
      have bound := (card_le_card subset).trans (card_union_le ..)
      have h₁ := badCard x hx
      have h₂ := badCard _ (hx.comp (finRotate m).injective)
      change B.card ≤ _ at bsize
      rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · simp
      have row := common G T (x i) (x (finRotate m i))
      have parts := part G T (x i)
      have h₃ := (hole_mono G tu _).trans (red _ (xZ i))
      have h₄ := (hole_mono G tu _).trans (red _ (xZ (finRotate m i)))
      have bound' : (t i).card ≤ (s.biUnion t).card :=
        card_le_card (fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩)
      change (both G T (x i) (x (finRotate m i))).card ≤ _ at bound'
      omega

end FourBlockAbsorption

open FourBlockAbsorption

theorem ec2_absorption : ∃ α : ℝ, 0 < α ∧ ∀ᶠ m : ℕ in atTop,
  ∀ (c : Fin 3 → SimpleGraph (Fin (4 * m))) [∀ i, DecidableRel (c i).Adj],
    (⊤ : SimpleGraph (Fin (4 * m))).IsEdgeColouring c →
    ∀ (f : Fin (4 * m) → Fin 4) (σ : Equiv.Perm (Fin 3)),
    let W := fun j : Fin 4 => Finset.univ.filter (fun v : Fin (4 * m) => f v = j)
    let U := W 0 ∪ W 1
    let dense := fun (i : Fin 3) (X Y : Finset (Fin (4 * m))) =>
      (1 - α) * (X.card : ℝ) * Y.card ≤ ∑ x ∈ X, ((Y.filter ((c (σ i)).Adj x)).card : ℝ)
    ((∀ j, (1 - α) * (m : ℝ) ≤ (W j).card) ∧
    dense 0 (W 0) (W 1) ∧ dense 1 (W 2) U ∧ dense 2 (W 3) U) →
    ∃ i, cycleGraph (2 * m) ⊑ c i := by
  classical
  let α : ℝ := 1 / 1000000000
  refine ⟨α,by norm_num [α],?_⟩
  filter_upwards [eventually_ge_atTop 1000] with m hlarge
  intro c _ colour f σ W U dense data
  let d := m/1000
  have hd : 0< d := by dsimp [d]; omega
  have hm : 1000*d ≤ m := by dsimp [d]; omega
  have upper : m ≤ 2000*d := by dsimp [d]; omega
  have realUpper : (m:ℝ) ≤ 2000*(d:ℝ) := by exact_mod_cast upper
  have low (j : Fin 4) : (1-α)*(m:ℝ) ≤ (W j).card := data.1 j
  have dis {i j : Fin 4} (h:i≠ j) : Disjoint (W i) (W j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hU : 2*m ≤ U.card+d := by
    have cardU : U.card=(W 0).card+(W 1).card := card_union_of_disjoint (dis (by decide))
    rw [cardU]
    have h0 := low 0
    have h1 := low 1
    dsimp [α] at h0 h1
    exact_mod_cast (show 2*(m:ℝ) ≤ ((W 0).card:ℝ)+((W 1).card:ℝ)+d by linarith)
  let D (i : Fin 3) := univ.filter fun x => 16*d ≤ (nb (c (σ i)) U x).card
  by_contra no
  have few (i : Fin 3) (j : Fin 4) (h0 : j≠ 0) (h1 : j≠ 1)
      (density : (1-α)*((W j).card:ℝ)*U.card ≤ ∑ x ∈ W j,((nb (c (σ i)) U x).card:ℝ)) :
      (D i).card < m := by
    by_contra! plentiful
    let C := W j
    let G := c (σ i)
    have Csize : m ≤ C.card+d := by
      have lower := low j
      dsimp [α] at lower
      exact_mod_cast (show (m:ℝ) ≤ (C.card:ℝ)+d by change (m:ℝ) ≤ ((W j).card:ℝ)+d; linarith)
    have cup : C.card ≤ 4*m := by simpa using card_le_univ C
    have uup : U.card ≤ 4*m := by simpa using card_le_univ U
    have Ccap : (C.card:ℝ) ≤ 8000*(d:ℝ) := by exact_mod_cast (show C.card ≤ 8000*d by omega)
    have Ucap : (U.card:ℝ) ≤ 8000*(d:ℝ) := by exact_mod_cast (show U.card ≤ 8000*d by omega)
    have allPairs : (∑ x ∈ C,(holes G U x).card)+(∑ x ∈ C,(nb G U x).card)=C.card*U.card := by
      rw [←sum_add_distrib]
      calc (∑ x ∈ C,((holes G U x).card+(nb G U x).card)) = ∑ _x ∈ C,U.card :=
             sum_congr rfl (fun x _ => (Nat.add_comm ..).trans (part G U x))
           _ = _ := by simp
    have allReal := congrArg (fun n : ℕ => (n:ℝ)) allPairs
    push_cast at allReal
    change (1-α)*(C.card:ℝ)*U.card ≤ ∑ x ∈ C,((nb G U x).card:ℝ) at density
    have hLoss : (∑ x ∈ C,((holes G U x).card:ℝ)) ≤ α*(C.card:ℝ)*U.card := by
      linarith only [allReal,density]
    have loss : ∑ x ∈ C,(holes G U x).card ≤ d*d := by
      have cap : α*(C.card:ℝ)*U.card ≤ α*(8000*(d:ℝ))*(8000*(d:ℝ)) := by
        gcongr <;> first | exact Ccap | exact Ucap | positivity
      have num : α*(8000*(d:ℝ))*(8000*(d:ℝ)) ≤ (d:ℝ)*d := by dsimp [α]; nlinarith [sq_nonneg (d:ℝ)]
      exact_mod_cast hLoss.trans (cap.trans num)
    have hCU : Disjoint C U := disjoint_union_right.mpr ⟨dis h0,dis h1⟩
    exact no ⟨σ i,dense_join G hd hm U C hCU hU Csize loss plentiful⟩
  have h₁ := few 1 2 (by decide) (by decide) data.2.2.1
  have h₂ := few 2 3 (by decide) (by decide) data.2.2.2
  let Z := univ \ (D 1 ∪ D 2)
  have zsize : 2*m ≤ Z.card := by
    have sum := card_sdiff_add_card_eq_card (subset_univ (D 1 ∪ D 2))
    change Z.card+(D 1 ∪ D 2).card=_ at sum
    rw [card_univ,Fintype.card_fin] at sum
    have := card_union_le (D 1) (D 2)
    omega
  apply no
  refine ⟨σ 0,red_finish (c (σ 0)) hd hm U Z hU zsize ?_⟩
  intro x hx
  have hnot := (mem_sdiff.mp hx).2
  have gsmall : (nb (c (σ 1)) U x).card < 16*d := by
    by_contra! h; exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have bsmall : (nb (c (σ 2)) U x).card < 16*d := by
    by_contra! h; exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have cover : holes (c (σ 0)) U x ⊆ insert x (nb (c (σ 1)) U x ∪ nb (c (σ 2)) U x) := by
    intro y hy
    obtain ⟨hyU,hn⟩ := mem_filter.mp hy
    by_cases he : y=x
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    have edge : (⊤ : SimpleGraph (Fin (4*m))).Adj x y := fun h => he h.symm
    rw [colour.1,SimpleGraph.iSup_adj] at edge
    obtain ⟨i,hi⟩ := edge
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j
    · exact (hn hi).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨hyU,hi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hyU,hi⟩)
  have h := (card_le_card cover).trans (card_insert_le ..)
  have := card_union_le (nb (c (σ 1)) U x) (nb (c (σ 2)) U x)
  omega

end EvenCycleEC2


open Finset

namespace EvenCycleEC2

lemma relation_count {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r] :
    Nat.card {e : V × V // e.1 ∈ X ∧ e.2 ∈ Y ∧ r e.1 e.2} =
      ∑ x ∈ X, (Y.filter (r x)).card := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun x y : V => x ∈ X ∧ y ∈ Y ∧ r x y)), Fintype.card_sigma]
  calc
    _ = ∑ x : V, if x ∈ X then (Y.filter (r x)).card else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ X
      · simp only [if_pos hx, Fintype.card_subtype]
        congr 1
        ext y
        simp [hx]
      · simp [hx]
    _ = _ := by simp

lemma relation_count_symm {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Finset V) (r : V → V → Prop) [DecidableRel r]
    (hr : ∀ x y, r x y → r y x) :
    (∑ x ∈ X, (Y.filter (r x)).card) = ∑ y ∈ Y, (X.filter (r y)).card := by
  rw [← relation_count X Y r, ← relation_count Y X r]
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨(e.val.2, e.val.1), e.property.2.1, e.property.1,
      hr _ _ e.property.2.2⟩
    invFun := fun e => ⟨(e.val.2, e.val.1), e.property.2.1, e.property.1,
      hr _ _ e.property.2.2⟩
    left_inv := fun e => by cases e; rfl
    right_inv := fun e => by cases e; rfl }

end EvenCycleEC2

open EvenCycleEC2

theorem _root_.MatchingStability.ec2_original :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H2 := by
  classical
  obtain ⟨α₀, hα₀, habsorb⟩ := EvenCycleEC2.ec2_absorption
  refine ⟨α₀, hα₀, ?_⟩
  intro α hα hαle
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp habsorb
  filter_upwards [Filter.eventually_ge_atTop (2 * M)] with n hn
  intro heven
  obtain ⟨m, rfl⟩ := heven
  have hlen : m + m = 2 * m := by omega
  rw [hlen, show 2 * (2 * m) = 4 * m by omega]
  intro c hcolour f hsize hdensity
  letI : ∀ i, DecidableRel (c i).Adj := fun i => Classical.decRel _
  let W (j : Fin 4) : Finset (Fin (4 * m)) :=
    Finset.univ.filter (fun v => f v = j)
  let U := W 0 ∪ W 1
  let B (S : Finset (Fin 4)) : Finset (Fin (4 * m)) :=
    Finset.univ.filter (fun v => f v ∈ S)
  have b_single (j : Fin 4) : B {j} = W j := by
    ext v
    simp [B, W]
  have b_pair : B {0, 1} = U := by
    ext v
    simp [B, U, W]
  have count (S : Finset (Fin 4)) :
      Nat.card {v : Fin (4 * m) // f v ∈ S} = (B S).card := by
    simp [B, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have pair_count (k : Fin 3) (S T : Finset (Fin 4)) :
      Nat.card {e : Fin (4 * m) × Fin (4 * m) //
        f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} =
        ∑ x ∈ B S, ((B T).filter ((c k).Adj x)).card := by
    simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using
      EvenCycleEC2.relation_count (B S) (B T) ((c k).Adj)
  have dense (k : Fin 3) (S T : Finset (Fin 4))
      (hmem : (k, S, T) ∈
        ([(0, {0}, {1}), (1, {0, 1}, {2}), (2, {0, 1}, {3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))) :
      (1 - α₀) * ((B S).card : ℝ) * (B T).card ≤
        ∑ x ∈ B S, (((B T).filter ((c k).Adj x)).card : ℝ) := by
    have h := hdensity k S T hmem
    rw [count S, count T, pair_count k S T] at h
    push_cast at h
    apply le_trans ?_ h
    gcongr <;> linarith
  have dense_reverse (k : Fin 3) (S T : Finset (Fin 4))
      (hmem : (k, S, T) ∈
        ([(0, {0}, {1}), (1, {0, 1}, {2}), (2, {0, 1}, {3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))) :
      (1 - α₀) * ((B T).card : ℝ) * (B S).card ≤
        ∑ x ∈ B T, (((B S).filter ((c k).Adj x)).card : ℝ) := by
    calc
      _ = (1 - α₀) * ((B S).card : ℝ) * (B T).card := by ring
      _ ≤ ∑ x ∈ B S, (((B T).filter ((c k).Adj x)).card : ℝ) :=
        dense k S T hmem
      _ = _ := by
        exact_mod_cast EvenCycleEC2.relation_count_symm
          (B S) (B T) ((c k).Adj) (fun _ _ h => h.symm)
  have hm : M ≤ m := by omega
  apply hM m hm c hcolour f (Equiv.refl (Fin 3))
  change (∀ j, (1 - α₀) * (m : ℝ) ≤ (W j).card) ∧
    (1 - α₀) * ((W 0).card : ℝ) * (W 1).card ≤
      ∑ x ∈ W 0, (((W 1).filter ((c 0).Adj x)).card : ℝ) ∧
    (1 - α₀) * ((W 2).card : ℝ) * U.card ≤
      ∑ x ∈ W 2, ((U.filter ((c 1).Adj x)).card : ℝ) ∧
    (1 - α₀) * ((W 3).card : ℝ) * U.card ≤
      ∑ x ∈ W 3, ((U.filter ((c 2).Adj x)).card : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have h := hsize j
    have hc : Nat.card {v : Fin (4 * m) // f v = j} = (W j).card := by
      simp [W, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hnum : (1 - α) * ((2 * m : ℕ) : ℝ) / 2 = (1 - α) * (m : ℝ) := by
      push_cast
      ring
    rw [hc, hnum] at h
    apply le_trans ?_ h
    gcongr <;> linarith
  · simpa only [b_single] using dense 0 {0} {1} (by simp)
  · simpa only [b_single, b_pair] using dense_reverse 1 {0, 1} {2} (by simp)
  · simpa only [b_single, b_pair] using dense_reverse 2 {0, 1} {3} (by simp)

end MatchingStability.EC2AbsorptionOriginalProof

end WholeModule111


/- Source module: EC3AbsorptionOriginal.lean -/
section WholeModule112
/-!
Named extraction of the locally reference-accepted R1.H3 source.
Original source SHA-256: 2a10cce409c894695d5b936f8fdfb7617f9dd2ac842e95ecd8c5df0d76f0114c.
All original attribution is retained below. The identical closure sections
dK/d0 are shared through the checked EGMinimal module. A fresh enclosing namespace
isolates its helper declarations when combined with the other absorptions.
The final declaration is renamed to MatchingStability.ec3_original.
-/

namespace MatchingStability.EC3AbsorptionOriginalProof

/-!
# Unbalanced EC3 absorption: the exact R1.H3 statement

Credit: @fqlx for the three graph lemmas, the H3 correction, and integration.
This reuses the conditional reduction proposed by @tgg6956g2z-bot in PR14987.
Its original H3 omits the necessary hypothesis `12 * Q.card ≤ A.card`.
Here that hypothesis is added and proved at the reduction's call site from
`Q ⊆ M` and the existing bound `12 * M.card ≤ A''.card`.

The dense-join proof reuses accepted R2 helpers by @abduljaleel and accepted
R2.H2 Hall absorption by @steveDOTdigital (PR7465).
The closure development is extracted from the accepted odd-cycle proof by
@hananzlt (PR7761, commit df069abd4765cd0d5ad58f4161be516d73c3c6f5),
which reuses plby/lean-proofs commit8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
The original Shuhao Song and Yury Kudryashov copyright notices are retained.
This proves the EC3 absorption input, not the full large-even-cycle theorem.
-/



/- The identical sections dK/d0 are imported from EGMinimal above. -/


namespace FourBlockPaths

/-- Extend a finite embedding while preserving its original initial segment. -/
theorem extend_fin_embedding {A : Type*} [Fintype A] {k l : ℕ}
    (hkl : k ≤ l) (f : Fin k ↪ A) (hsize : l ≤ Fintype.card A) :
    ∃ g : Fin l ↪ A, ∀ i : Fin k, g (Fin.castLE hkl i) = f i := by
  classical
  revert hsize
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _
    exact ⟨f, fun _ => rfl⟩
  | succ n hkn ih =>
    intro hsize
    obtain ⟨g, hg⟩ := ih (by omega)
    have hnot : ¬ Function.Surjective g := by
      intro h
      have hb := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at hb
      omega
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ Set.range g := by
      simpa only [Function.Surjective, Set.mem_range, not_forall, not_exists] using hnot
    refine ⟨Fin.Embedding.snoc g hx, ?_⟩
    intro i
    change Fin.Embedding.snoc g hx (Fin.castLE hkn i).castSucc = f i
    rw [Fin.Embedding.snoc_castSucc, hg]


end FourBlockPaths


/-
Cycle construction for a cyclic sequence of singleton and two-vertex path segments.
New proof for the EC3 matching-absorption step of Erdos556, developed by @fqlx.
-/

open SimpleGraph Finset

namespace MatchingSplice

theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b)
    (x z : Fin b ↪ V) (y : Fin b → V)
    (hy : ∀ i j, i.val < k → j.val < k → y i = y j → i = j)
    (hxy : ∀ i j, j.val < k → x i ≠ y j)
    (hxz : ∀ i j, x i ≠ z j)
    (hyz : ∀ i j, i.val < k → y i ≠ z j)
    (hmatch : ∀ i, i.val < k → G.Adj (x i) (y i))
    (hsingle : ∀ i, k ≤ i.val → G.Adj (x i) (z i))
    (hdouble : ∀ i, i.val < k → G.Adj (y i) (z i))
    (hnext : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  classical
  let ix (a : Fin (2*b+k)) : Fin b :=
    ⟨if a.val < 3*k then a.val / 3 else k + (a.val - 3*k) / 2, by
      have := a.isLt
      split <;> omega⟩
  let isX (a : Fin (2*b+k)) : Prop :=
    (a.val < 3*k ∧ a.val % 3 = 0) ∨
      (3*k ≤ a.val ∧ (a.val - 3*k) % 2 = 0)
  let isY (a : Fin (2*b+k)) : Prop := a.val < 3*k ∧ a.val % 3 = 1
  let f (a : Fin (2*b+k)) : V :=
    if isX a then x (ix a) else if isY a then y (ix a) else z (ix a)
  have xrep (a) (ha : isX a) :
      (a.val = 3 * (ix a).val ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX] at *
    split <;> omega
  have yrep (a) (ha : isY a) :
      a.val = 3 * (ix a).val + 1 ∧ (ix a).val < k := by
    dsimp only [ix, isY] at *
    split <;> omega
  have zrep (a) (ha : ¬ isX a) (ha' : ¬ isY a) :
      (a.val = 3 * (ix a).val + 2 ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k + 1 ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX, isY] at *
    split <;> omega
  have hinj : Function.Injective f := by
    intro a c hac
    by_cases ha : isX a
    · by_cases hc : isX c
      · have he := congrArg Fin.val (x.injective (by simpa only [f, if_pos ha, if_pos hc] using hac))
        have ha' := xrep a ha
        have hc' := xrep c hc
        apply Fin.ext
        omega
      · by_cases hcy : isY c
        · exact (hxy _ _ (yrep c hcy).2 (by simpa only [f, if_pos ha, if_neg hc, if_pos hcy] using hac)).elim
        · exact (hxz _ _ (by simpa only [f, if_pos ha, if_neg hc, if_neg hcy] using hac)).elim
    · by_cases hay : isY a
      · by_cases hc : isX c
        · exact (hxy _ _ (yrep a hay).2 (by simpa only [f, if_neg ha, if_pos hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · have he := congrArg Fin.val (hy (ix a) (ix c) (yrep a hay).2 (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_pos hcy] using hac))
            have ha' := yrep a hay
            have hc' := yrep c hcy
            exact Fin.ext (by omega)
          · exact (hyz _ _ (yrep a hay).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy] using hac)).elim
      · by_cases hc : isX c
        · exact (hxz _ _ (by simpa only [f, if_neg ha, if_neg hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · exact (hyz _ _ (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_pos hcy] using hac.symm)).elim
          · have he := congrArg Fin.val (z.injective
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_neg hcy] using hac))
            have ha' := zrep a ha hay
            have hc' := zrep c hc hcy
            apply Fin.ext
            omega
  have rotval (i : Fin b) : (finRotate b i).val = (i.val+1)%b := by
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b)]
  have step (a c : Fin (2*b+k)) (hstep : (c-a).val = 1) : G.Adj (f a) (f c) := by
    have haLt := a.isLt
    have hcLt := c.isLt
    have hiaLt := (ix a).isLt
    have hicLt := (ix c).isLt
    rw [Fin.val_sub] at hstep
    have hac : c.val = a.val+1 ∨ (a.val+1 = 2*b+k ∧ c.val=0) := by
      by_cases hle : a.val ≤ c.val
      · rw [show 2*b+k-a.val+c.val = (2*b+k)+(c.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inr (by omega)
    by_cases ha : isX a
    · have har := xrep a ha
      have hc : ¬ isX c := by
        intro h
        have hcr := xrep c h
        omega
      by_cases hcy : isY c
      · have hcr := yrep c hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_pos ha, if_neg hc, if_pos hcy, he] using hmatch (ix c) hcr.2
      · have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        have hi : k ≤ (ix c).val := by omega
        simpa only [f, if_pos ha, if_neg hc, if_neg hcy, he] using hsingle (ix c) hi
    · by_cases hay : isY a
      · have har := yrep a hay
        have hc : ¬ isX c := by
          intro h
          have hcr := xrep c h
          omega
        have hcy : ¬ isY c := by
          intro h
          have hcr := yrep c h
          omega
        have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy, ← he] using hdouble (ix a) har.2
      · have har := zrep a ha hay
        have hc : isX c := by
          by_contra hn
          by_cases hyc : isY c
          · have hcr := yrep c hyc
            omega
          · have hcr := zrep c hn hyc
            omega
        have hcr := xrep c hc
        have he : finRotate b (ix a) = ix c := by
          apply Fin.ext
          rw [rotval]
          by_cases hlast : (ix a).val+1=b
          · rw [hlast, Nat.mod_self]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simpa only [f, if_neg ha, if_neg hay, if_pos hc, he] using hnext (ix a)
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a c hac
  rcases cycleGraph_adj'.mp hac with h | h
  · exact (step c a h).symm
  · exact step a c h

end MatchingSplice


/-
# Dense bipartite cycle with a bounded exceptional set

This independently proves the exact H1 statement proposed in PR14987,
Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1.
It does not prove that reduction's H2 or H3, or the original Ramsey theorem.

Credit: @fqlx for the interface and proof of the final lemma.
The cycle embedding is copied from accepted R2 (credit: @abduljaleel).
The Hall absorption helpers are copied from accepted R2.H2
(credit: @steveDOTdigital), with their mathematics unchanged.
The H1 statement is from PR14987 (credit: @tgg6956g2z-bot).
-/

open Finset SimpleGraph
namespace EC3DenseJoinProof

theorem cycle_rotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  haveI : NeZero m := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

theorem cycle_of_alternating_representatives {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) (U : Finset V) (x y : Fin m → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxu : ∀ i, x i ∉ U)
    (hmem : ∀ i, y i ∈ U ∧ G.Adj (x i) (y i) ∧ G.Adj (x (finRotate m i)) (y i)) :
    (cycleGraph (2 * m)).IsContained G := by
  have hxy (i j : Fin m) : x i ≠ y j := fun h => hxu i (by simpa only [h] using (hmem j).1)
  let half (a : Fin (2 * m)) : Fin m := ⟨a.val / 2, by have := a.isLt; omega⟩
  let f (a : Fin (2 * m)) := if a.val % 2 = 0 then x (half a) else y (half a)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · have he := congrArg Fin.val (hx (by simpa [f, ha, hb] using hab : x (half a) = x (half b)))
      dsimp [half] at he
      exact Fin.ext (by omega)
    · exact ((hxy _ _) (by simpa [f, ha, hb] using hab : x (half a) = y (half b))).elim
    · exact ((hxy _ _) (by simpa [f, ha, hb] using hab.symm : x (half b) = y (half a))).elim
    · have he := congrArg Fin.val (hy (by simpa [f, ha, hb] using hab : y (half a) = y (half b)))
      dsimp [half] at he
      exact Fin.ext (by omega)
  have step (a b : Fin (2 * m)) (hz : (b - a).val = 1) : G.Adj (f a) (f b) := by
    have hsize := a.isLt
    have hbsize := b.isLt
    rw [Fin.coe_sub] at hz
    have hab : b.val = a.val + 1 ∨ (a.val + 1 = 2 * m ∧ b.val = 0) := by
      by_cases hle : a.val ≤ b.val
      · rw [show 2 * m - a.val + b.val = 2 * m + (b.val - a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hz
        exact Or.inr (by omega)
    rcases hab with h | ⟨haLast, hbZero⟩
    · by_cases ha : a.val % 2 = 0
      · have hb : b.val % 2 ≠ 0 := by omega
        have he : half a = half b := Fin.ext (by dsimp [half]; omega)
        simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.1
      · have hb : b.val % 2 = 0 := by omega
        have he : finRotate m (half a) = half b := by
          apply Fin.ext
          rw [cycle_rotate_val hm]
          dsimp [half]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.2.symm
    · have ha : a.val % 2 ≠ 0 := by omega
      have he : finRotate m (half a) = half b := by
        apply Fin.ext
        rw [cycle_rotate_val hm]
        dsimp [half]
        simp [show a.val / 2 + 1 = m by omega, hbZero]
      have hb : b.val % 2 = 0 := by omega
      simpa only [f, ha, hb, if_true, if_false, ← he] using (hmem (half a)).2.2.symm
  let hom : cycleGraph (2 * m) →g G := ⟨f, by
    intro a b hab
    rcases cycleGraph_adj'.mp hab with h | h
    · exact (step b a h).symm
    · exact step a b h⟩
  exact ⟨⟨hom, hinj⟩⟩

private def nb {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (G.Adj x)

private def holes {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) := U.filter (fun y => ¬ G.Adj x y)

private def both {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x y : V) := U.filter (fun z => G.Adj x z ∧ G.Adj y z)

private theorem part {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : V) : (nb G U x).card + (holes G U x).card = U.card :=
  card_filter_add_card_filter_not (G.Adj x)

private theorem common {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (a b : V) :
    (nb G U a).card ≤ (both G U a b).card + (holes G U b).card := by
  have sub : nb G U a ⊆ both G U a b ∪ holes G U b := by
    intro z hz
    obtain ⟨hu,ha⟩ := mem_filter.mp hz
    by_cases hb : G.Adj b z
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,ha,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hb⟩)
  exact (card_le_card sub).trans (card_union_le ..)

private theorem nb_restrict {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R U : Finset V) (h : R ⊆ U) (x : V) :
    (nb G U x).card ≤ (nb G R x).card + (U.card-R.card) := by
  have sub : nb G U x ⊆ nb G R x ∪ (U \ R) := by
    intro z hz
    obtain ⟨hu,ha⟩ := mem_filter.mp hz
    by_cases hr : z ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,ha⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hr⟩)
  simpa [card_sdiff_of_subset h] using (card_le_card sub).trans (card_union_le ..)

private theorem hole_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {R U : Finset V} (h : R ⊆ U) (x : V) : (holes G R x).card ≤ (holes G U x).card :=
  card_le_card (filter_subset_filter _ h)

/-- Order a finite set with its exceptional entries in mutually nonconsecutive
cyclic slots. Extend the injection assigning those entries even positions. -/
private theorem separated_order {V : Type*} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (S P : Finset V) (hP : P ⊆ S) (hs : S.card=m) (hp : 2*P.card ≤ m) :
    ∃ x : Fin m → V, Function.Injective x ∧ (∀ i,x i ∈ S) ∧
      ∀ i, x i ∉ P ∨ x (finRotate m i) ∉ P := by
  classical
  let e := S.equivFinOfCardEq hs
  let b (w : P) : Fin m := e ⟨w.val,hP w.property⟩
  let k := P.equivFin
  let pos (w : P) : Fin m := ⟨2*(k w).val,by have := (k w).isLt; omega⟩
  have hb : Function.Injective b := by
    intro v w eq; exact Subtype.ext (congrArg (fun z : S => z.val) (e.injective eq))
  have hpos : Function.Injective pos := by
    intro v w eq; apply k.injective; apply Fin.ext
    have eq' := congrArg Fin.val eq
    change 2*_ = 2*_ at eq'; omega
  obtain ⟨φ,hφ⟩ := Equiv.Perm.exists_extending_pair b pos hb hpos
  let x (i : Fin m) := (e.symm (φ.symm i)).val
  have ispos (i : Fin m) (hi : x i ∈ P) : i=pos ⟨x i,hi⟩ := by
    rw [←hφ]
    have he : b ⟨x i,hi⟩=φ.symm i := by
      apply e.symm.injective; apply Subtype.ext
      simp [b,x]
    rw [he,φ.apply_symm_apply]
  refine ⟨x,Subtype.val_injective.comp (e.symm.injective.comp φ.symm.injective),
    fun i => (e.symm (φ.symm i)).property,?_⟩
  intro i
  by_contra! outside
  obtain ⟨hi,hj⟩ := outside
  have ei := congrArg Fin.val (ispos i hi)
  have ej := congrArg Fin.val (ispos (finRotate m i) hj)
  rw [cycle_rotate_val hm] at ej
  change i.val=2*(k ⟨x i,hi⟩).val at ei
  change (i.val+1)%m=2*(k ⟨x (finRotate m i),hj⟩).val at ej
  have lt := (k ⟨x i,hi⟩).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at ej
  omega

private theorem hall_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 2 ≤ m) (R : Finset V) (x : Fin m → V) (hx : Function.Injective x)
    (out : ∀ i,x i ∉ R)
    (hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion fun i => both G R (x i) (x (finRotate m i))).card)
    : cycleGraph (2*m) ⊑ G := by
  classical
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  obtain ⟨y,hy,ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact cycle_of_alternating_representatives G hm R x y hx hy out (fun i => mem_filter.mp (ht i))

/-- Fill the gaps by Hall. A gap touching an exceptional center needs only
enough neighbors to cover the at most twice as many exceptional gaps. -/
private theorem absorb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (R S P : Finset V) (sep : Disjoint S R) (hP : P ⊆ S)
    (hs : S.card=m) (hp : 2*P.card ≤ m)
    (one : ∀ a ∈ S, ∀ b ∈ S, a ∉ P ∨ b ∉ P → 2*P.card ≤ (both G R a b).card)
    (two : ∀ a ∈ S, ∀ b ∈ S, a ∉ P → b ∉ P → m ≤ (both G R a b).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  obtain ⟨x,hx,hxS,hpos⟩ := separated_order hm S P hP hs hp
  apply hall_cycle G hm R x hx (fun i => Finset.disjoint_left.mp sep (hxS i))
  intro s
  let t (i : Fin m) := both G R (x i) (x (finRotate m i))
  change s.card ≤ (s.biUnion t).card
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have le (j : Fin m) (hj : j ∈ s) : (t j).card ≤ (s.biUnion t).card :=
    card_le_card (fun z hz => mem_biUnion.mpr ⟨j,hj,hz⟩)
  by_cases good : ∃ j ∈ s,x j ∉ P ∧ x (finRotate m j) ∉ P
  · obtain ⟨j,hj,h₁,h₂⟩ := good
    exact (show s.card ≤ m by simpa using card_le_univ s).trans
      ((two _ (hxS j) _ (hxS _) h₁ h₂).trans (le j hj))
  · let bad (g : Fin m → V) := univ.filter (fun j => g j ∈ P)
    have cardBad (g : Fin m → V) (hg : Function.Injective g) : (bad g).card ≤ P.card :=
      card_le_card_of_injOn g (fun _ h => (mem_filter.mp h).2) hg.injOn
    have sub : s ⊆ bad x ∪ bad (x ∘ finRotate m) := by
      intro j hj
      by_cases h : x j ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          by by_contra hn; exact good ⟨j,hj,h,hn⟩⟩)
    have hs' := (card_le_card sub).trans (card_union_le ..)
    have left := cardBad x hx
    have right := cardBad _ (hx.comp (finRotate m).injective)
    have low := (one _ (hxS i) _ (hxS _) (hpos i)).trans (le i hi)
    omega

/-- The exact single-colour hypothesis H1 of PR14987, unconditionally proved. -/
theorem dense_bipartite_cycle_with_exceptions
    (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A B₀ B : Finset (Fin (4 * m)))
    (hm : 2 ≤ m) (_hd : 1 ≤ d) (_hmd : 100 * d ≤ m)
    (hAB : Disjoint A B) (hB₀B : B₀ ⊆ B)
    (hA : m + 10 * d ≤ A.card) (hB : m ≤ B.card)
    (hB₀ : m ≤ B₀.card + m / 20)
    (hexcellent : ∀ x ∈ B₀, (A.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    (hmoderate : ∀ x ∈ B, A.card ≤ 4 * (A.filter (G.Adj x)).card) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  obtain ⟨S₀, hS₀B₀, hS₀⟩ := exists_subset_card_eq (min_le_right m B₀.card)
  obtain ⟨S, hS₀S, hSB, hS⟩ := exists_subsuperset_card_eq (hS₀B₀.trans hB₀B)
    (hS₀.trans_le (min_le_left ..)) hB
  let P := S \ S₀
  have hPS : P ⊆ S := sdiff_subset
  have hp : P.card ≤ m / 20 := by
    have h := card_sdiff_add_card_eq_card hS₀S
    change P.card + S₀.card = S.card at h
    omega
  have hsep : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxA
    exact Finset.disjoint_left.mp hAB hxA (hSB hxS)
  have good (x) (hx : x ∈ S) (hxp : x ∉ P) : (holes G A x).card ≤ d := by
    have hxS₀ : x ∈ S₀ := by
      by_contra h
      exact hxp (mem_sdiff.mpr ⟨hx, h⟩)
    exact hexcellent x (hS₀B₀ hxS₀)
  have moderate (x) (hx : x ∈ S) : A.card ≤ 4 * (nb G A x).card :=
    hmoderate x (hSB hx)
  apply absorb G hm A S P hsep hPS hS (by omega)
  · intro a ha b hb hab
    rcases hab with hagood | hbgood
    · have hcomm := common G A b a
      have hnb := moderate b hb
      have hholes := good a ha hagood
      have heq : both G A b a = both G A a b := by
        ext z
        simp only [both, mem_filter, and_comm]
      rw [heq] at hcomm
      omega
    · have hcomm := common G A a b
      have hnb := moderate a ha
      have hholes := good b hb hbgood
      omega
  · intro a ha b hb hagood hbgood
    have hpart := part G A a
    have hcomm := common G A a b
    have haholes := good a ha hagood
    have hbholes := good b hb hbgood
    omega

end EC3DenseJoinProof


/-
Matching-spliced dense bipartite cycle, the exact H2 proposed in PR14987.
The matching edges are kept as two-vertex segments. Hall's theorem assigns
the opposite part to the cyclic gaps between all segments.
Credit: @fqlx. The finite-embedding extension helper is from our separately
audited FourBlockPaths work; it depends only on Mathlib.
-/

open SimpleGraph Finset

namespace EC3Matching

theorem matching_spliced_cycle {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAB : Disjoint A B)
    (hb : B.card < m) (hb' : m ≤ B.card + m/20)
    (hsize : 2*m+10*d ≤ A.card+B.card)
    (hBA : ∀ z ∈ B, (A.filter (fun a => ¬ G.Adj z a)).card ≤ d)
    (hAb : ∀ a ∈ A, (B.filter (fun z => ¬ G.Adj a z)).card ≤ d)
    (hM : ∃ u v : Fin (2*(m-B.card)) → V,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧
      (∀ i j, u i ≠ v j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let b := B.card
  let k := 2*(m-b)
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b,k]; omega
  have hbk : b+k ≤ A.card := by dsimp [b,k]; omega
  have hbd : 4*d ≤ b := by dsimp [b]; omega
  have htotal : 2*b+k=2*m := by dsimp [b,k]; omega
  obtain ⟨u,v,hu,hv,huv,hdisj⟩ := hM
  change Fin k → V at u v
  let f (i : Fin (2*k)) : A :=
    if h : i.val < k then ⟨u ⟨i.val,h⟩,(huv _).1⟩
    else ⟨v ⟨i.val-k,by have := i.isLt; omega⟩,(huv _).2.1⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Subtype.val he
    dsimp only [f] at he'
    split at he' <;> split at he'
    · exact Fin.ext (congrArg (fun z : Fin k => z.val) (hu he'))
    · exact (hdisj _ _ he').elim
    · exact (hdisj _ _ he'.symm).elim
    · have h := congrArg (fun z : Fin k => z.val) (hv he')
      change i.val-k=j.val-k at h
      exact Fin.ext (by omega)
  obtain ⟨p,hp⟩ := FourBlockPaths.extend_fin_embedding
    (show 2*k ≤ b+k by omega) (⟨f,hf⟩ : Fin (2*k) ↪ A)
    (by simpa using hbk)
  have p_u (i : Fin k) : (p ⟨i.val,by have := i.isLt; omega⟩).val = u i := by
    have h := congrArg Subtype.val (hp ⟨i.val,by have := i.isLt; omega⟩)
    simpa [f, i.isLt] using h
  have p_v (i : Fin k) : (p ⟨i.val+k,by have := i.isLt; omega⟩).val = v i := by
    have h := congrArg Subtype.val (hp ⟨i.val+k,by have := i.isLt; omega⟩)
    have hlt : ¬ i.val+k < k := by omega
    simpa [f, hlt] using h
  let xi (i : Fin b) : Fin (b+k) :=
    ⟨if i.val < k then i.val else i.val+k, by have := i.isLt; split <;> omega⟩
  let yi (i : Fin b) : Fin (b+k) := ⟨i.val+k, by have := i.isLt; omega⟩
  have hxi : Function.Injective xi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [xi] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  have hyi : Function.Injective yi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [yi] at h
    exact Fin.ext (by omega)
  let x : Fin b ↪ V := ⟨fun i => (p (xi i)).val, Subtype.val_injective.comp (p.injective.comp hxi)⟩
  let y : Fin b ↪ V := ⟨fun i => (p (yi i)).val, Subtype.val_injective.comp (p.injective.comp hyi)⟩
  have hxA (i) : x i ∈ A := (p (xi i)).property
  have hyA (i) : y i ∈ A := (p (yi i)).property
  have hxy : ∀ i j : Fin b, j.val < k → x i ≠ y j := by
    intro i j hj he
    have h := congrArg Fin.val (p.injective (Subtype.ext he))
    dsimp only [xi,yi] at h
    split at h <;> omega
  have same (i : Fin b) (hi : k ≤ i.val) : x i = y i := by
    dsimp only [x,y,Function.Embedding.coeFn_mk]
    congr 2
    apply Fin.ext
    simp only [xi,yi,if_neg (by omega : ¬i.val< k)]
  have hedge (i : Fin b) (hi : i.val < k) : G.Adj (x i) (y i) := by
    have hu' : x i = u ⟨i.val,hi⟩ := by
      dsimp only [x,Function.Embedding.coeFn_mk,xi]
      simpa only [if_pos hi] using p_u ⟨i.val,hi⟩
    have hv' : y i = v ⟨i.val,hi⟩ := p_v ⟨i.val,hi⟩
    rw [hu',hv']
    exact (huv _).2.2
  let t (i : Fin b) : Finset V := B.filter
    (fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate b i)) z)
  have row (i : Fin b) : b ≤ (t i).card + 2*d := by
    let L := B.filter (fun z => ¬G.Adj (y i) z)
    let R := B.filter (fun z => ¬G.Adj (x (finRotate b i)) z)
    have sub : B ⊆ t i ∪ (L ∪ R) := by
      intro z hz
      by_cases h1 : G.Adj (y i) z
      · by_cases h2 : G.Adj (x (finRotate b i)) z
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,h1,h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h1⟩))
    have hL : L.card ≤ d := hAb _ (hyA i)
    have hR : R.card ≤ d := hAb _ (hxA _)
    have h := (card_le_card sub).trans (card_union_le ..)
    have h' := card_union_le L R
    dsimp [b]
    omega
  have column (z : V) (hz : z ∈ B) (w : Fin b ↪ V) (hw : ∀ i,w i ∈ A) :
      (univ.filter (fun i : Fin b => ¬G.Adj (w i) z)).card ≤ d := by
    apply (card_le_card_of_injOn w (t := A.filter (fun a => ¬G.Adj z a)) ?_ w.injective.injOn).trans (hBA z hz)
    intro i hi
    exact mem_filter.mpr ⟨hw i,fun h => (mem_filter.mp hi).2 h.symm⟩
  have hall : ∀ s : Finset (Fin b), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    by_cases hs : s.card ≤ 2*d
    · have hti : (t i).card ≤ (s.biUnion t).card := card_le_card
        (fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩)
      have hrow := row i
      omega
    · have hsub : B ⊆ s.biUnion t := by
        intro z hz
        by_contra hnot
        have h1 := column z hz y hyA
        let w : Fin b ↪ V := ⟨fun j => x (finRotate b j), x.injective.comp (finRotate b).injective⟩
        have h2 := column z hz w (fun j => hxA _)
        let L := univ.filter (fun j : Fin b => ¬G.Adj (y j) z)
        let R := univ.filter (fun j : Fin b => ¬G.Adj (x (finRotate b j)) z)
        have sub : s ⊆ L ∪ R := by
          intro j hj
          by_cases hL : G.Adj (y j) z
          · apply mem_union_right
            apply mem_filter.mpr
            refine ⟨mem_univ _,?_⟩
            intro hR
            exact hnot (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hz,hL,hR⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hL⟩)
        have hc := (card_le_card sub).trans (card_union_le ..)
        change L.card ≤ d at h1
        change R.card ≤ d at h2
        omega
      exact (show s.card ≤ b by simpa using card_le_univ s).trans (card_le_card hsub)
  obtain ⟨z,hz,hzt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let z' : Fin b ↪ V := ⟨z,hz⟩
  have hzB (i) : z' i ∈ B := (mem_filter.mp (hzt i)).1
  have hyz (i) : G.Adj (y i) (z' i) := (mem_filter.mp (hzt i)).2.1
  have hzx (i) : G.Adj (z' i) (x (finRotate b i)) := (mem_filter.mp (hzt i)).2.2.symm
  rw [←htotal]
  apply MatchingSplice.cycle_of_slots G hb2 hk x z' y
  · intro i j _ _ hij
    exact y.injective hij
  · exact hxy
  · intro i j he
    exact Finset.disjoint_left.mp hAB (hxA i) (he ▸ hzB j)
  · intro i j _ he
    exact Finset.disjoint_left.mp hAB (hyA i) (he ▸ hzB j)
  · exact hedge
  · intro i hi
    rw [same i hi]
    exact hyz i
  · intro i _
    exact hyz i
  · exact hzx

end EC3Matching


/-
Credit: @fqlx.
An unconditional Hamiltonicity lemma for the repaired PR14987.H3 configuration.
The missing smallness invariant `12 * Q.card ≤ A.card` is essential: the H3
statement in that PR without it has an explicit counterexample.

The imported closure proof was extracted and kernel-audited from the accepted
Łuczak proof by @hananzlt; its original Bondy--Chvátal development credits
Shuhao Song. This file is a scratch lemma, not a proof of the Ramsey target.
-/

open Finset SimpleGraph
namespace EC3RepairedHamiltonian

theorem hamiltonian_repaired_core {V : Type*} [Fintype V] [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100 * d ≤ m)
    (hcard : Fintype.card V = 2 * m)
    (hcover : ∀ x, x ∈ A ∨ x ∈ Q ∨ x ∈ D)
    (hsum : A.card + Q.card + D.card = 2 * m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀ ⊆ D) (hDsize : D.card ≤ D₀.card + 10 * d)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hAsize : 9 * m ≤ 10 * A.card)
    (hQsize : 12 * Q.card ≤ A.card)
    (hTsize : m + 10 * d ≤ A.card + Q.card)
    (hQdeg : ∀ q ∈ Q, A.card ≤ 3 * (A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬ G.Adj q y)).card ≤ d)
    (hD₀deg : ∀ x ∈ D₀, (Q.filter (fun y => ¬ G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬ G.Adj x y)).card ≤ d)
    (hDdeg : ∀ x ∈ D, A.card ≤ 4 * (A.filter (G.Adj x)).card) :
    G.IsHamiltonian := by
  classical
  let H := G.qE
  have hGH : G ≤ H := SimpleGraph.rs G
  have closed (x y : V) (hne : x ≠ y)
      (hdeg : 2 * m ≤ H.degree x + H.degree y) : H.Adj x y :=
    SimpleGraph.rK G hne (by simpa only [hcard] using hdeg)
  have card_deg (X : Finset V) (x : V)
      (hx : ∀ y ∈ X, H.Adj x y) : X.card ≤ H.degree x := by
    exact card_le_card (show X ⊆ H.neighborFinset x from fun y hy => by
      simpa only [mem_neighborFinset] using hx y hy)
  have clique_deg (X : Finset V)
      (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → H.Adj x y)
      (x : V) (hx : x ∈ X) : X.card ≤ H.degree x + 1 := by
    have h := card_deg (X.erase x) x (by
      intro y hy
      rcases mem_erase.mp hy with ⟨hyx, hyX⟩
      exact hX x hx y hyX hyx.symm)
    have hc := card_erase_of_mem hx
    omega
  have part (X : Finset V) (x : V) :
      (X.filter (G.Adj x)).card + (X.filter (fun y => ¬ G.Adj x y)).card = X.card :=
    card_filter_add_card_filter_not (G.Adj x)
  have hA90 : 90 * d ≤ A.card := by omega
  have hAD₀ : Disjoint A D₀ := hAD.mono_right hD₀D
  have hQD₀ : Disjoint Q D₀ := hQD.mono_right hD₀D
  have hAcli : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y :=
    fun x hx y hy hne => hGH (hclique x hx y hy hne)
  have hAdeg (x : V) (hx : x ∈ A) : A.card ≤ H.degree x + 1 :=
    clique_deg A hAcli x hx
  have initial_union_degree (X Y : Finset V) (hXY : Disjoint X Y) (x : V) :
      (X.filter (G.Adj x)).card + (Y.filter (G.Adj x)).card ≤ H.degree x := by
    have h := card_deg ((X.filter (G.Adj x)) ∪ (Y.filter (G.Adj x))) x (by
      intro y hy
      rcases mem_union.mp hy with hy | hy <;> exact hGH (mem_filter.mp hy).2)
    rw [card_union_of_disjoint (hXY.mono (filter_subset ..) (filter_subset ..))] at h
    exact h
  have hAQedges : ∀ x ∈ A, ∀ q ∈ Q, H.Adj x q := by
    intro x hx q hq
    apply closed x q (fun h => Finset.disjoint_left.mp hAQ hx (h.symm ▸ hq))
    have ha := hAdeg x hx
    have hq1 := (hQdeg q hq).1
    have hq2 := (hQdeg q hq).2
    have hp := part D₀ q
    have hu := initial_union_degree A D₀ hAD₀ q
    omega
  have hQafter (q : V) (hq : q ∈ Q) : A.card + D₀.card ≤ H.degree q + d := by
    have h := card_deg (A ∪ (D₀.filter (G.Adj q))) q (by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (hAQedges x hx q hq).symm
      · exact hGH (mem_filter.mp hx).2)
    rw [card_union_of_disjoint (hAD₀.mono_right (filter_subset ..))] at h
    have hp := part D₀ q
    have hh := (hQdeg q hq).2
    omega
  have hQcli : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxdeg := hQafter x hx
    have hydeg := hQafter y hy
    omega
  let T := A ∪ Q
  have hTcard : T.card = A.card + Q.card := card_union_of_disjoint hAQ
  have hTcli : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hAcli x hx y hy hne
    · exact hAQedges x hx y hy
    · exact (hAQedges y hy x hx).symm
    · exact hQcli x hx y hy hne
  have hTD₀ : Disjoint T D₀ := disjoint_union_left.mpr ⟨hAD₀, hQD₀⟩
  have hD₀initial (x : V) (hx : x ∈ D₀) : T.card ≤ H.degree x + 2 * d := by
    have hu := initial_union_degree A Q hAQ x
    have ha := (hD₀deg x hx).2
    have hq := (hD₀deg x hx).1
    have hpa := part A x
    have hpq := part Q x
    omega
  have hTD₀edges : ∀ x ∈ T, ∀ y ∈ D₀, H.Adj x y := by
    intro x hx y hy
    apply closed x y (fun h => Finset.disjoint_left.mp hTD₀ hx (h.symm ▸ hy))
    have hxd := clique_deg T hTcli x hx
    have hyd := hD₀initial y hy
    omega
  have hD₀after (x : V) (hx : x ∈ D₀) : T.card ≤ H.degree x :=
    card_deg T x (fun y hy => (hTD₀edges y hy x hx).symm)
  have hD₀cli : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxd := hD₀after x hx
    have hyd := hD₀after y hy
    omega
  let C := T ∪ D₀
  let P := D \ D₀
  have hCcard : C.card = A.card + Q.card + D₀.card := by
    change (T ∪ D₀).card = A.card + Q.card + D₀.card
    rw [card_union_of_disjoint hTD₀, hTcard]
  have hPcard : P.card + D₀.card = D.card := card_sdiff_add_card_eq_card hD₀D
  have hPsmall : P.card ≤ 10 * d := by omega
  have hCPsum : C.card + P.card = 2 * m := by omega
  have hCcli : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hTcli x hx y hy hne
    · exact hTD₀edges x hx y hy
    · exact (hTD₀edges y hy x hx).symm
    · exact hD₀cli x hx y hy hne
  have hCPdis : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxP
    rcases mem_sdiff.mp hxP with ⟨hxD, hxnot⟩
    rcases mem_union.mp hxC with hxT | hxD₀
    · rcases mem_union.mp hxT with hxA | hxQ
      · exact Finset.disjoint_left.mp hAD hxA hxD
      · exact Finset.disjoint_left.mp hQD hxQ hxD
    · exact hxnot hxD₀
  have hPCedges : ∀ x ∈ P, ∀ y ∈ C, H.Adj x y := by
    intro x hx y hy
    apply closed x y (fun h => Finset.disjoint_left.mp hCPdis hy (h ▸ hx))
    have hyd := clique_deg C hCcli y hy
    have hxd := hDdeg x (mem_sdiff.mp hx).1
    have hsub := card_deg (A.filter (G.Adj x)) x (by
      intro z hz
      exact hGH (mem_filter.mp hz).2)
    omega
  have hPcli : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y := by
    intro x hx y hy hne
    apply closed x y hne
    have hxd := card_deg C x (fun z hz => hPCedges x hx z hz)
    have hyd := card_deg C y (fun z hz => hPCedges y hy z hz)
    omega
  have hCPcover (x : V) : x ∈ C ∨ x ∈ P := by
    rcases hcover x with hxA | hxQ | hxD
    · exact Or.inl (mem_union_left _ (mem_union_left _ hxA))
    · exact Or.inl (mem_union_left _ (mem_union_right _ hxQ))
    · by_cases hxD₀ : x ∈ D₀
      · exact Or.inl (mem_union_right _ hxD₀)
      · exact Or.inr (mem_sdiff.mpr ⟨hxD, hxD₀⟩)
  have hall : ∀ x y : V, x ≠ y → H.Adj x y := by
    intro x y hne
    rcases hCPcover x with hx | hx <;> rcases hCPcover y with hy | hy
    · exact hCcli x hx y hy hne
    · exact (hPCedges y hy x hx).symm
    · exact hPCedges x hx y hy
    · exact hPcli x hx y hy hne
  apply SimpleGraph.sI.mp
  apply SimpleGraph.x3 (G := H) (by omega)
  intro x
  have h := clique_deg univ (fun u _ v _ hne => hall u v hne) x (mem_univ x)
  rw [card_univ] at h
  omega

end EC3RepairedHamiltonian


/-
# Finite subset selection for repaired EC3 absorption

Keep the complete block A and trim Q and D to obtain exactly 2m vertices.
Choose Q first, then preserve as many of the good D₀ vertices as possible.
The resulting exceptional D vertices still number at most 10d.
-/

open Finset

namespace EC3SubsetSelection

theorem exists_trimmed_blocks {V : Type*} [DecidableEq V]
    (m d : ℕ) (A Q D₀ D : Finset V)
    (hmd : 10 * d ≤ m) (hA : A.card < 2 * m)
    (hD₀D : D₀ ⊆ D)
    (htotal : 2 * m ≤ A.card + Q.card + D.card)
    (hleft : m + 10 * d ≤ A.card + Q.card)
    (hbad : D.card ≤ D₀.card + 10 * d) :
    ∃ Q' D₀' D' : Finset V,
      Q' ⊆ Q ∧ D₀' ⊆ D₀ ∧ D₀' ⊆ D' ∧ D' ⊆ D ∧
      A.card + Q'.card + D'.card = 2 * m ∧
      m + 10 * d ≤ A.card + Q'.card ∧
      D'.card ≤ D₀'.card + 10 * d := by
  obtain ⟨Q', hQ'Q, hQ'card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Q.card (2 * m - A.card))
  let r := 2 * m - A.card - Q'.card
  have hQ'bound : Q'.card ≤ 2 * m - A.card := by
    rw [hQ'card]
    exact Nat.min_le_right _ _
  have hrD : r ≤ D.card := by
    dsimp only [r]
    omega
  obtain ⟨D₀', hD₀'D₀, hD₀'card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left D₀.card r)
  have hD₀'r : D₀'.card ≤ r := by
    rw [hD₀'card]
    exact Nat.min_le_right _ _
  obtain ⟨D', hD₀'D', hD'D, hD'card⟩ :=
    Finset.exists_subsuperset_card_eq (hD₀'D₀.trans hD₀D) hD₀'r hrD
  refine ⟨Q', D₀', D', hQ'Q, hD₀'D₀, hD₀'D', hD'D, ?_, ?_, ?_⟩
  · dsimp only [r] at hD'card
    omega
  · omega
  · have hsize := Finset.card_le_card hD'D
    omega


end EC3SubsetSelection


/-
Finite-set transport and vertex selection for the repaired EC3 clique-absorption
lemma. The exact missing assumption is `12 * Q.card ≤ A.card`.
Credit: @fqlx; the repaired configuration and surrounding EC3 reduction are
based on PR14987 by @tgg6956g2z-bot, with its false original H3 corrected.
-/

open SimpleGraph Finset

namespace EC3RepairedAbsorption

theorem cycle_of_exact_core {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hsum : A.card+Q.card+D.card=2*m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀ ⊆ D) (hDsize : D.card ≤ D₀.card+10*d)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hAsize : 9*m ≤ 10*A.card) (hQsize : 12*Q.card ≤ A.card)
    (hTsize : m+10*d ≤ A.card+Q.card)
    (hQdeg : ∀ q ∈ Q, A.card ≤ 3*(A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬G.Adj q y)).card ≤ d)
    (hD₀deg : ∀ x ∈ D₀, (Q.filter (fun y => ¬G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬G.Adj x y)).card ≤ d)
    (hDdeg : ∀ x ∈ D, A.card ≤ 4*(A.filter (G.Adj x)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let S := A ∪ Q ∪ D
  have hAS : A ⊆ S := fun x hx => mem_union_left _ (mem_union_left _ hx)
  have hQS : Q ⊆ S := fun x hx => mem_union_left _ (mem_union_right _ hx)
  have hDS : D ⊆ S := fun x hx => mem_union_right _ hx
  have hD₀S : D₀ ⊆ S := hD₀D.trans hDS
  have hScard : S.card=2*m := by
    rw [show S.card=(A∪Q).card+D.card from card_union_of_disjoint (disjoint_union_left.mpr ⟨hAD,hQD⟩),
      card_union_of_disjoint hAQ,hsum]
  let lift (X : Finset V) : Finset S := X.subtype (fun x => x∈S)
  have mem_lift (X : Finset V) (x : S) : x∈lift X ↔ x.val∈X := by
    simp only [lift,Finset.mem_subtype]
  have card_lift (X : Finset V) (hX : X⊆S) : (lift X).card=X.card := by
    rw [Finset.card_subtype,filter_eq_self.mpr hX]
  have card_filter (X : Finset V) (hX : X⊆S) (P : V→Prop) [DecidablePred P] :
      ((lift X).filter (fun x : S => P x.val)).card=(X.filter P).card := by
    have he : (lift X).filter (fun x : S => P x.val)=lift (X.filter P) := by
      ext x
      simp only [mem_filter,mem_lift]
    rw [he,card_lift _ ((filter_subset ..).trans hX)]
  have disj_lift {X Y : Finset V} (h : Disjoint X Y) : Disjoint (lift X) (lift Y) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((mem_lift _ _).mp hx) ((mem_lift _ _).mp hy)
  let H := G.induce (S : Set V)
  have hcard : Fintype.card S=2*m := by simpa using hScard
  have hham : H.IsHamiltonian := by
    apply EC3RepairedHamiltonian.hamiltonian_repaired_core m d H
      (lift A) (lift Q) (lift D₀) (lift D) hm hd hmd hcard
    · intro x
      have hx : x.val∈S := x.property
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact Or.inl ((mem_lift _ _).mpr hx)
        · exact Or.inr (Or.inl ((mem_lift _ _).mpr hx))
      · exact Or.inr (Or.inr ((mem_lift _ _).mpr hx))
    · simpa only [card_lift A hAS,card_lift Q hQS,card_lift D hDS] using hsum
    · exact disj_lift hAQ
    · exact disj_lift hAD
    · exact disj_lift hQD
    · intro x hx
      exact (mem_lift _ _).mpr (hD₀D ((mem_lift _ _).mp hx))
    · simpa only [card_lift D hDS,card_lift D₀ hD₀S] using hDsize
    · intro x hx y hy hne
      exact hclique _ ((mem_lift _ _).mp hx) _ ((mem_lift _ _).mp hy)
        (fun he => hne (Subtype.ext he))
    · simpa only [card_lift A hAS] using hAsize
    · simpa only [card_lift A hAS,card_lift Q hQS] using hQsize
    · simpa only [card_lift A hAS,card_lift Q hQS] using hTsize
    · intro q hq
      have h := hQdeg q.val ((mem_lift _ _).mp hq)
      change (lift A).card ≤ 3*((lift A).filter (fun x => G.Adj q.val x.val)).card ∧
        ((lift D₀).filter (fun x => ¬G.Adj q.val x.val)).card ≤ d
      rw [card_lift A hAS,
        card_filter A hAS (fun y => G.Adj q.val y),
        card_filter D₀ hD₀S (fun y => ¬G.Adj q.val y)]
      exact h
    · intro x hx
      have h := hD₀deg x.val ((mem_lift _ _).mp hx)
      change ((lift Q).filter (fun y => ¬G.Adj x.val y.val)).card ≤ d ∧
        ((lift A).filter (fun y => ¬G.Adj x.val y.val)).card ≤ d
      rw [card_filter Q hQS (fun y => ¬G.Adj x.val y),
        card_filter A hAS (fun y => ¬G.Adj x.val y)]
      exact h
    · intro x hx
      have h := hDdeg x.val ((mem_lift _ _).mp hx)
      change (lift A).card ≤ 4*((lift A).filter (fun y => G.Adj x.val y.val)).card
      rw [card_lift A hAS,card_filter A hAS (fun y => G.Adj x.val y)]
      exact h
  obtain ⟨z,p,hp⟩ := hham (by change Fintype.card S ≠ 1; omega)
  have hc : cycleGraph (2*m) ⊑ H :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨z,p,hp.isCycle,hp.length_eq.trans hcard⟩
  exact hc.trans (Embedding.induce (G:=G) (S : Set V)).isContained

theorem repaired_clique_absorption {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q D₀ D : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAQ : Disjoint A Q) (hAD : Disjoint A D) (hQD : Disjoint Q D)
    (hD₀D : D₀⊆D) (hDsize : D.card≤ D₀.card+10*d)
    (hclique : ∀ x∈A,∀ y∈A,x≠ y→G.Adj x y)
    (hAsize : 9*m≤ 10*A.card) (hQsize : 12*Q.card≤ A.card)
    (htotal : 2*m≤ A.card+Q.card+D.card)
    (hTsize : m+10*d≤ A.card+Q.card)
    (hQdeg : ∀q∈Q,A.card≤ 3*(A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y=>¬G.Adj q y)).card≤ d)
    (hD₀deg : ∀x∈D₀,(Q.filter (fun y=>¬G.Adj x y)).card≤ d ∧
      (A.filter (fun y=>¬G.Adj x y)).card≤ d)
    (hDdeg : ∀x∈D,A.card≤ 4*(A.filter (G.Adj x)).card) :
    cycleGraph (2*m) ⊑ G := by
  classical
  by_cases ha : 2*m≤ A.card
  · obtain ⟨e⟩ : Nonempty (Fin (2*m) ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
    let f : cycleGraph (2*m) →g G := ⟨fun i=>(e i).val,by
      intro i j hij
      exact hclique _ (e i).property _ (e j).property
        (fun he=> hij.ne (e.injective (Subtype.ext he)))⟩
    exact ⟨⟨f,Subtype.val_injective.comp e.injective⟩⟩
  · obtain ⟨Q',D₀',D',hQ',hD₀',hD₀D',hD',hsum,hleft,hbad⟩ :=
      EC3SubsetSelection.exists_trimmed_blocks m d A Q D₀ D
        (by omega) (by omega) hD₀D htotal hTsize hDsize
    apply cycle_of_exact_core m d G A Q' D₀' D' hm hd hmd hsum
      (hAQ.mono_right hQ') (hAD.mono_right hD') (hQD.mono hQ' hD')
      hD₀D' hbad hclique hAsize
    · exact (Nat.mul_le_mul_left 12 (card_le_card hQ')).trans hQsize
    · exact hleft
    · intro q hq
      have h := hQdeg q (hQ' hq)
      exact ⟨h.1,(card_le_card (filter_subset_filter _ hD₀')).trans h.2⟩
    · intro x hx
      have h := hD₀deg x (hD₀' hx)
      exact ⟨(card_le_card (filter_subset_filter _ hQ')).trans h.1,h.2⟩
    · intro x hx
      exact hDdeg x (hD' hx)

end EC3RepairedAbsorption


-- Reduction Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1
-- of step Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3
-- Credit: @tgg6956g2z-bot

/-
# Repaired EC3 absorption reduction

We discharge the 3-colour vertex cleaning, pigeonhole classification, maximal red/blue
matching extraction inside `A'`, and all EC3 block-size arithmetic directly in `main`,
reducing `R1.H3` to three standalone single-colour graph lemmas:

* `H1`: Dense bipartite cycle with bounded exceptions (Hall's theorem, as in `R2.H2`).
* `H2`: Greedy matching-spliced dense bipartite cycle.
* `H3`: Green clique + dense bipartite alternating-path absorption.
-/

open Filter SimpleGraph Finset

namespace OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H3_R1

private lemma natCard_eq_filter_card {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    Nat.card {v : Fin N // P v} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma natCard_edges_eq_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : Fin N → Fin 4) (S T : Finset (Fin 4)) :
    Nat.card {e : Fin N × Fin N // f e.1 ∈ S ∧ f e.2 ∈ T ∧ G.Adj e.1 e.2} =
      ∑ x ∈ Finset.univ.filter (fun v : Fin N => f v ∈ S),
        ((Finset.univ.filter (fun v : Fin N => f v ∈ T)).filter (G.Adj x)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let X := Finset.univ.filter (fun v : Fin N => f v ∈ S)
  let Y := Finset.univ.filter (fun v : Fin N => f v ∈ T)
  have hsub : Finset.univ.filter (fun e : Fin N × Fin N => f e.1 ∈ S ∧ f e.2 ∈ T ∧ G.Adj e.1 e.2) =
      (X.sigma (fun x => Y.filter (G.Adj x))).map
        ⟨fun p => (p.1, p.2), fun a b h => by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq h.2)⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_sigma, X, Y]
    constructor
    · rintro ⟨hu, hv, huv⟩; exact ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    · rintro ⟨⟨u', v'⟩, ⟨hu', hv', huv⟩, h⟩
      cases h
      exact ⟨hu', hv', huv⟩
  rw [hsub, Finset.card_map, Finset.card_sigma]

private lemma natCard_edges_eq_sum_swap {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : Fin N → Fin 4) (S T : Finset (Fin 4)) :
    Nat.card {e : Fin N × Fin N // f e.1 ∈ S ∧ f e.2 ∈ T ∧ G.Adj e.1 e.2} =
      ∑ y ∈ Finset.univ.filter (fun v : Fin N => f v ∈ T),
        ((Finset.univ.filter (fun v : Fin N => f v ∈ S)).filter (G.Adj y)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let X := Finset.univ.filter (fun v : Fin N => f v ∈ S)
  let Y := Finset.univ.filter (fun v : Fin N => f v ∈ T)
  have hsub : Finset.univ.filter (fun e : Fin N × Fin N => f e.1 ∈ S ∧ f e.2 ∈ T ∧ G.Adj e.1 e.2) =
      (Y.sigma (fun y => X.filter (G.Adj y))).map
        ⟨fun p => (p.2, p.1), fun a b h => by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.2 (heq_of_eq h.1)⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_sigma, X, Y]
    constructor
    · rintro ⟨hu, hv, huv⟩; exact ⟨⟨v, u⟩, ⟨hv, hu, huv.symm⟩, rfl⟩
    · rintro ⟨⟨v', u'⟩, ⟨hv', hu', hvu⟩, h⟩
      cases h
      exact ⟨hu', hv', hvu.symm⟩
  rw [hsub, Finset.card_map, Finset.card_sigma]

private lemma bad_card_le_of_dense {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X Y : Finset (Fin N)) (d : ℕ) (hd : 0 < d) (δ : ℝ)
    (hδ : δ * (X.card : ℝ) * (Y.card : ℝ) ≤ (d : ℝ) * (d : ℝ))
    (hdense : (1 - δ) * (X.card : ℝ) * (Y.card : ℝ) ≤
      ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)) :
    (X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)).card ≤ d := by
  classical
  let bad := X.filter (fun x => d < (Y.filter (fun y => ¬ G.Adj x y)).card)
  have hpart : ∀ x ∈ X, (Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card = Y.card :=
    fun x _ => Finset.card_filter_add_card_filter_not (G.Adj x)
  have hsum_nat : (∑ x ∈ X, (Y.filter (G.Adj x)).card) +
      (∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card) = X.card * Y.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ x ∈ X, ((Y.filter (G.Adj x)).card + (Y.filter (fun y => ¬ G.Adj x y)).card)
        = ∑ _x ∈ X, Y.card := Finset.sum_congr rfl hpart
      _ = X.card * Y.card := by simp
  have hsum_real : (∑ x ∈ X, ((Y.filter (fun y => ¬ G.Adj x y)).card : ℝ)) ≤
      (d : ℝ) * (d : ℝ) := by
    have h1 : ((∑ x ∈ X, (Y.filter (G.Adj x)).card : ℕ) : ℝ) +
        ((∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card : ℕ) : ℝ) =
        (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hsum_nat
    push_cast at h1
    linarith
  have hmiss_nat : ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card ≤ d * d := by
    exact_mod_cast hsum_real
  have hlow : bad.card * (d + 1) ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card := by
    calc bad.card * (d + 1) = ∑ _x ∈ bad, (d + 1) := by simp
      _ ≤ ∑ x ∈ bad, (Y.filter (fun y => ¬ G.Adj x y)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ X, (Y.filter (fun y => ¬ G.Adj x y)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change bad.card ≤ d
  by_contra! h
  have hle : (d + 1) * (d + 1) ≤ d * d :=
    (Nat.mul_le_mul_right (d + 1) h).trans (hlow.trans hmiss_nat)
  nlinarith only [hle]
 
private lemma exists_maximal_matching {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (K : ℕ) :
    (∃ u v : Fin K → V, Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧ (∀ i j, u i ≠ v j)) ∨
    (∃ M ⊆ A, M.card ≤ 2 * (K - 1) ∧
      ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ G.Adj x y) := by
  classical
  have haux : ∀ k : ℕ, k ≤ K →
      (∃ u v : Fin k → V, Function.Injective u ∧ Function.Injective v ∧
        (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧ (∀ i j, u i ≠ v j)) ∨
      (∃ M ⊆ A, M.card ≤ 2 * (K - 1) ∧ ∀ x ∈ A \ M, ∀ y ∈ A \ M, ¬ G.Adj x y) := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨u, v, hu, hv, huv, hdisj⟩ | hmax
      · let U : Finset V := Finset.univ.image u
        let W : Finset V := Finset.univ.image v
        let M : Finset V := U ∪ W
        have hMA : M ⊆ A := by
          intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact (huv i).1
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact (huv i).2.1
        have hMcard : M.card ≤ 2 * k := by
          change (U ∪ W).card ≤ 2 * k
          have h1 := Finset.card_union_le U W
          have h2 : U.card ≤ k := (Finset.card_image_le).trans (by simp)
          have h3 : W.card ≤ k := (Finset.card_image_le).trans (by simp)
          omega
        by_cases hedge : ∃ x ∈ A \ M, ∃ y ∈ A \ M, G.Adj x y
        · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
          have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
          have hxM : x ∉ M := (Finset.mem_sdiff.mp hx).2
          have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
          have hyM : y ∉ M := (Finset.mem_sdiff.mp hy).2
          have hne : x ≠ y := G.ne_of_adj hxy
          left
          refine ⟨Fin.snoc u x, Fin.snoc v y, ?_, ?_, ?_, ?_⟩
          · intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
            · rfl
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hxM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩))).elim
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hxM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩))).elim
            · simp only [Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hu hab)
          · intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
            · rfl
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hyM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩))).elim
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hyM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩))).elim
            · simp only [Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hv hab)
          · intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simpa [Fin.snoc_last] using ⟨hxA, hyA, hxy⟩
            · simpa [Fin.snoc_castSucc] using huv i'
          · intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
            · simp only [Fin.snoc_last] at hab; exact hne hab
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact hxM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩))
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact hyM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩))
            · simp only [Fin.snoc_castSucc] at hab
              exact hdisj a' b' hab
        · push_neg at hedge
          right
          exact ⟨M, hMA, by omega, hedge⟩
      · exact Or.inr hmax
  exact haux K le_rfl

/-- Single-colour dense bipartite cycle with bounded exceptions. -/
def H1 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A B₀ B : Finset (Fin (4 * m))),
    2 ≤ m → 1 ≤ d → 100 * d ≤ m →
    Disjoint A B → B₀ ⊆ B →
    m + 10 * d ≤ A.card → m ≤ B.card → m ≤ B₀.card + m / 20 →
    (∀ x ∈ B₀, (A.filter (fun y => ¬ G.Adj x y)).card ≤ d) →
    (∀ x ∈ B, A.card ≤ 4 * (A.filter (G.Adj x)).card) →
    cycleGraph (2 * m) ⊑ G

/-- Single-colour matching-spliced dense bipartite cycle. -/
def H2 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A B₀ : Finset (Fin (4 * m))),
    2 ≤ m → 1 ≤ d → 100 * d ≤ m →
    Disjoint A B₀ →
    B₀.card < m → m ≤ B₀.card + m / 20 →
    2 * m + 10 * d ≤ A.card + B₀.card →
    (∀ x ∈ B₀, (A.filter (fun y => ¬ G.Adj x y)).card ≤ d) →
    (∀ x ∈ A, (B₀.filter (fun y => ¬ G.Adj x y)).card ≤ d) →
    (∃ u v : Fin (2 * (m - B₀.card)) → Fin (4 * m),
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧
      (∀ i j, u i ≠ v j)) →
    cycleGraph (2 * m) ⊑ G

/-- Single-colour clique with dense bipartite alternating-path absorption. -/
def H3 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin (4 * m))) [DecidableRel G.Adj]
    (A Q D₀ D : Finset (Fin (4 * m))),
    2 ≤ m → 1 ≤ d → 100 * d ≤ m →
    Disjoint A Q → Disjoint A D → Disjoint Q D → D₀ ⊆ D →
    D.card ≤ D₀.card + 10 * d →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) →
    9 * m ≤ 10 * A.card →
    12 * Q.card ≤ A.card →
    2 * m ≤ A.card + Q.card + D.card →
    m + 10 * d ≤ A.card + Q.card →
    m + 10 * d ≤ A.card + D₀.card →
    (∀ q ∈ Q, A.card ≤ 3 * (A.filter (G.Adj q)).card ∧
      (D₀.filter (fun y => ¬ G.Adj q y)).card ≤ d) →
    (∀ x ∈ D₀, (Q.filter (fun y => ¬ G.Adj x y)).card ≤ d ∧
      (A.filter (fun y => ¬ G.Adj x y)).card ≤ d) →
    (∀ x ∈ D, A.card ≤ 4 * (A.filter (G.Adj x)).card) →
    cycleGraph (2 * m) ⊑ G

section

set_option maxHeartbeats 4000000 in
theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H3 := by
  classical
  intro h1 h2 h3
  refine ⟨1 / 100, by norm_num, fun μ hμ_pos hμ_le => ?_⟩
  let δ₀ : ℝ := μ * μ / 10000000000
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (20000 / μ)
  filter_upwards [eventually_ge_atTop (2 * max M₀ 2000)] with n hn heven
  obtain ⟨m, hm_eq⟩ := heven
  have hn2m : n = 2 * m := by omega
  subst hn2m
  have hm_ge_2000 : 2000 ≤ m := by omega
  have hm_ge_M0 : M₀ ≤ m := by omega
  have hμm_upper : μ * (m : ℝ) ≤ (m : ℝ) / 100 := by
    calc
      μ * (m : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hμ_le (Nat.cast_nonneg m)
      _ = _ := by ring
  have hm_mu : (20000 : ℝ) < μ * (m : ℝ) := by
    have h1' : (20000 : ℝ) / μ < (m : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast hm_ge_M0)
    simpa only [mul_comm (m : ℝ) μ] using (div_lt_iff₀ hμ_pos).mp h1'
  rw [show 2 * (2 * m) = 4 * m by omega]
  intro δ hδ_pos hδ_le c hc f hsizes hdense
  letI : ∀ i, DecidableRel (c i).Adj := fun i => Classical.decRel _
  let W : Fin 4 → Finset (Fin (4 * m)) := fun j => Finset.univ.filter (fun v => f v = j)
  have hdisW : ∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hx hy => hij ?_
    exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
  have hsumW : (W 0).card + (W 1).card + (W 2).card + (W 3).card = 4 * m := by
    have huniv : Finset.univ = W 0 ∪ W 1 ∪ W 2 ∪ W 3 := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, W]
      generalize f v = j
      fin_cases j <;> decide
    have h01 : Disjoint (W 0) (W 1) := hdisW 0 1 (by decide)
    have h01_2 : Disjoint (W 0 ∪ W 1) (W 2) :=
      Finset.disjoint_union_left.mpr ⟨hdisW 0 2 (by decide), hdisW 1 2 (by decide)⟩
    have h012_3 : Disjoint (W 0 ∪ W 1 ∪ W 2) (W 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hdisW 0 3 (by decide), hdisW 1 3 (by decide)⟩, hdisW 2 3 (by decide)⟩
    have hc4 : (Finset.univ : Finset (Fin (4 * m))).card = 4 * m := by simp
    rw [huniv, Finset.card_union_of_disjoint h012_3, Finset.card_union_of_disjoint h01_2,
      Finset.card_union_of_disjoint h01] at hc4
    exact hc4
  have ha_eq (j : Fin 4) : (Nat.card {v : Fin (4 * m) // f v = j} : ℝ) = ((W j).card : ℝ) := by
    rw [natCard_eq_filter_card]
  have hW_sing (j : Fin 4) : Finset.univ.filter (fun v : Fin (4 * m) => f v ∈ ({j} : Finset (Fin 4))) = W j := by
    ext v; simp [W]
  rcases hsizes with ⟨hmin012, ha3_low, hdom, ha03_up⟩
  simp only [ha_eq, Nat.cast_mul, Nat.cast_ofNat] at hmin012 ha3_low hdom ha03_up
  have h2m_div : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have ha0_low : (1 - 4 / 5 * μ) * (m : ℝ) ≤ (W 0).card := by
    have := le_trans hmin012 (min_le_left _ _); linarith [h2m_div]
  have ha1_low : (1 - 4 / 5 * μ) * (m : ℝ) ≤ (W 1).card := by
    have := le_trans hmin012 (le_trans (min_le_right _ _) (min_le_left _ _)); linarith [h2m_div]
  have ha2_low : (1 - 4 / 5 * μ) * (m : ℝ) ≤ (W 2).card := by
    have := le_trans hmin012 (le_trans (min_le_right _ _) (min_le_right _ _)); linarith [h2m_div]
  have ha3_low' : μ * (m : ℝ) ≤ (W 3).card := by linarith [h2m_div]
  have ha0_ge1 : ((W 1).card : ℝ) + μ * (m : ℝ) ≤ (W 0).card := by
    have := le_max_left ((W 1).card : ℝ) (max ((W 2).card : ℝ) ((W 3).card : ℝ)); linarith [h2m_div]
  have ha0_ge2 : ((W 2).card : ℝ) + μ * (m : ℝ) ≤ (W 0).card := by
    have := le_trans (le_max_left ((W 2).card : ℝ) ((W 3).card : ℝ)) (le_max_right ((W 1).card : ℝ) _); linarith [h2m_div]
  have ha0_ge3 : ((W 3).card : ℝ) + μ * (m : ℝ) ≤ (W 0).card := by
    have := le_trans (le_max_right ((W 2).card : ℝ) ((W 3).card : ℝ)) (le_max_right ((W 1).card : ℝ) _); linarith [h2m_div]
  have ha03_up' : ((W 0).card : ℝ) + ((W 3).card : ℝ) ≤ (2 + 3 / 5 * μ) * (m : ℝ) := by
    have : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    linarith
  have ha12_low : (2 - 3 / 5 * μ) * (m : ℝ) ≤ ((W 1).card : ℝ) + ((W 2).card : ℝ) := by
    have hsumR : ((W 0).card : ℝ) + ((W 1).card : ℝ) + ((W 2).card : ℝ) + ((W 3).card : ℝ) = 4 * (m : ℝ) := by
      exact_mod_cast hsumW
    linarith
  let d : ℕ := Nat.floor (μ * (m : ℝ) / 1000)
  have hd_pos : 1 ≤ d := by
    have : (1 : ℝ) ≤ μ * (m : ℝ) / 1000 := by linarith
    apply Nat.le_floor
    exact_mod_cast this
  have hd_upper : (d : ℝ) ≤ μ * (m : ℝ) / 1000 := Nat.floor_le (by positivity)
  have hd_lower : μ * (m : ℝ) / 2000 ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (μ * (m : ℝ) / 1000)
    linarith
  have h100d : 100 * d ≤ m := by
    have : (100 * d : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hpair_dense (k : Fin 3) (i j : Fin 4)
      (hmem : (k, ({i} : Finset (Fin 4)), ({j} : Finset (Fin 4))) ∈
        ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] :
          List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)))) :
      (1 - δ) * ((W i).card : ℝ) * ((W j).card : ℝ) ≤
        ∑ x ∈ W i, (((W j).filter ((c k).Adj x)).card : ℝ) ∧
      (1 - δ) * ((W j).card : ℝ) * ((W i).card : ℝ) ≤
        ∑ y ∈ W j, (((W i).filter ((c k).Adj y)).card : ℝ) := by
    have h0 := hdense k {i} {j} hmem
    have h1 := h0
    rw [natCard_eq_filter_card, natCard_eq_filter_card, natCard_edges_eq_sum, hW_sing i, hW_sing j] at h0
    rw [natCard_eq_filter_card, natCard_eq_filter_card, natCard_edges_eq_sum_swap, hW_sing i, hW_sing j] at h1
    push_cast at h0 h1
    exact ⟨h0, by linarith⟩
  have hδ_cap (X Y : Finset (Fin (4 * m))) : δ * (X.card : ℝ) * (Y.card : ℝ) ≤ (d : ℝ) * (d : ℝ) := by
    have hX : (X.card : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ X : X.card ≤ 4 * m)
    have hY : (Y.card : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ Y : Y.card ≤ 4 * m)
    have h1 : δ * (X.card : ℝ) * (Y.card : ℝ) ≤ δ₀ * (4 * (m : ℝ)) * (4 * (m : ℝ)) := by
      gcongr
    have h2 : δ₀ * (4 * (m : ℝ)) * (4 * (m : ℝ)) ≤ (μ * (m : ℝ) / 2000) * (μ * (m : ℝ) / 2000) := by
      dsimp only [δ₀]; linarith only [sq_nonneg (μ * (m : ℝ))]
    have h3 : (μ * (m : ℝ) / 2000) * (μ * (m : ℝ) / 2000) ≤ (d : ℝ) * (d : ℝ) :=
      mul_self_le_mul_self (by positivity) hd_lower
    exact h1.trans (h2.trans h3)
  have hd01 := hpair_dense 0 0 1 (by simp)
  have hd13 := hpair_dense 1 0 3 (by simp)
  have hd22 := hpair_dense 2 0 2 (by simp)
  let A_bad1 := (W 0).filter (fun x => d < ((W 1).filter (fun y => ¬ (c 0).Adj x y)).card)
  let A_bad2 := (W 0).filter (fun x => d < ((W 2).filter (fun y => ¬ (c 2).Adj x y)).card)
  let A_bad3 := (W 0).filter (fun x => d < ((W 3).filter (fun y => ¬ (c 1).Adj x y)).card)
  have hAb1 : A_bad1.card ≤ d := bad_card_le_of_dense (c 0) (W 0) (W 1) d hd_pos δ (hδ_cap _ _) hd01.1
  have hAb2 : A_bad2.card ≤ d := bad_card_le_of_dense (c 2) (W 0) (W 2) d hd_pos δ (hδ_cap _ _) hd22.1
  have hAb3 : A_bad3.card ≤ d := bad_card_le_of_dense (c 1) (W 0) (W 3) d hd_pos δ (hδ_cap _ _) hd13.1
  let A' := (W 0) \ (A_bad1 ∪ A_bad2 ∪ A_bad3)
  have hA'_sub : A' ⊆ W 0 := Finset.sdiff_subset
  have hA'_card : (W 0).card ≤ A'.card + 3 * d := by
    have h1 := Finset.card_sdiff_add_card_inter (W 0) (A_bad1 ∪ A_bad2 ∪ A_bad3)
    change A'.card + _ = _ at h1
    have h2 : ((W 0) ∩ (A_bad1 ∪ A_bad2 ∪ A_bad3)).card ≤ (A_bad1 ∪ A_bad2 ∪ A_bad3).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 := (Finset.card_union_le (A_bad1 ∪ A_bad2) A_bad3).trans
      (Nat.add_le_add_right (Finset.card_union_le A_bad1 A_bad2) _)
    omega
  let B₀ := (W 1).filter (fun x => ((W 0).filter (fun y => ¬ (c 0).Adj x y)).card ≤ d)
  let C₀ := (W 2).filter (fun x => ((W 0).filter (fun y => ¬ (c 2).Adj x y)).card ≤ d)
  let D₀ := (W 3).filter (fun x => ((W 0).filter (fun y => ¬ (c 1).Adj x y)).card ≤ d)
  have hB0_card : (W 1).card ≤ B₀.card + d := by
    have hbad := bad_card_le_of_dense (c 0) (W 1) (W 0) d hd_pos δ (hδ_cap _ _) hd01.2
    have hsum := Finset.card_filter_add_card_filter_not (s := W 1)
      (fun x => ((W 0).filter (fun y => ¬ (c 0).Adj x y)).card ≤ d)
    change B₀.card + _ = _ at hsum
    have hnot : ((W 1).filter (fun x => ¬ ((W 0).filter (fun y => ¬ (c 0).Adj x y)).card ≤ d)).card ≤ d := by
      simpa only [not_le] using hbad
    omega
  have hC0_card : (W 2).card ≤ C₀.card + d := by
    have hbad := bad_card_le_of_dense (c 2) (W 2) (W 0) d hd_pos δ (hδ_cap _ _) hd22.2
    have hsum := Finset.card_filter_add_card_filter_not (s := W 2)
      (fun x => ((W 0).filter (fun y => ¬ (c 2).Adj x y)).card ≤ d)
    change C₀.card + _ = _ at hsum
    have hnot : ((W 2).filter (fun x => ¬ ((W 0).filter (fun y => ¬ (c 2).Adj x y)).card ≤ d)).card ≤ d := by
      simpa only [not_le] using hbad
    omega
  have hD0_card : (W 3).card ≤ D₀.card + d := by
    have hbad := bad_card_le_of_dense (c 1) (W 3) (W 0) d hd_pos δ (hδ_cap _ _) hd13.2
    have hsum := Finset.card_filter_add_card_filter_not (s := W 3)
      (fun x => ((W 0).filter (fun y => ¬ (c 1).Adj x y)).card ≤ d)
    change D₀.card + _ = _ at hsum
    have hnot : ((W 3).filter (fun x => ¬ ((W 0).filter (fun y => ¬ (c 1).Adj x y)).card ≤ d)).card ≤ d := by
      simpa only [not_le] using hbad
    omega
  have hA'_ge_m : m + 100 * d ≤ A'.card := by
    have hR : (m : ℝ) + 100 * (d : ℝ) ≤ (A'.card : ℝ) := by
      have : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
      linarith
    exact_mod_cast hR
  let outA := Finset.univ \ A'
  let Ball := outA.filter (fun x => A'.card ≤ 3 * (A'.filter ((c 0).Adj x)).card)
  let Call := outA.filter (fun x => A'.card ≤ 3 * (A'.filter ((c 2).Adj x)).card)
  let Dall := outA.filter (fun x => A'.card ≤ 3 * (A'.filter ((c 1).Adj x)).card)
  have hB0_sub_Ball : B₀ ⊆ Ball := by
    intro x hx
    have hx1 : x ∈ W 1 := (Finset.mem_filter.mp hx).1
    have hxmiss : (A'.filter (fun y => ¬ (c 0).Adj x y)).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    have hpart := Finset.card_filter_add_card_filter_not (s := A') ((c 0).Adj x)
    have hxout : x ∈ outA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hxA => Finset.disjoint_left.mp (hdisW 0 1 (by decide)) (hA'_sub hxA) hx1⟩
    exact Finset.mem_filter.mpr ⟨hxout, by omega⟩
  have hC0_sub_Call : C₀ ⊆ Call := by
    intro x hx
    have hx2 : x ∈ W 2 := (Finset.mem_filter.mp hx).1
    have hxmiss : (A'.filter (fun y => ¬ (c 2).Adj x y)).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    have hpart := Finset.card_filter_add_card_filter_not (s := A') ((c 2).Adj x)
    have hxout : x ∈ outA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hxA => Finset.disjoint_left.mp (hdisW 0 2 (by decide)) (hA'_sub hxA) hx2⟩
    exact Finset.mem_filter.mpr ⟨hxout, by omega⟩
  have hD0_sub_Dall : D₀ ⊆ Dall := by
    intro x hx
    have hx3 : x ∈ W 3 := (Finset.mem_filter.mp hx).1
    have hxmiss : (A'.filter (fun y => ¬ (c 1).Adj x y)).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    have hpart := Finset.card_filter_add_card_filter_not (s := A') ((c 1).Adj x)
    have hxout : x ∈ outA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hxA => Finset.disjoint_left.mp (hdisW 0 3 (by decide)) (hA'_sub hxA) hx3⟩
    exact Finset.mem_filter.mpr ⟨hxout, by omega⟩
  have hB0_m20 : m ≤ B₀.card + m / 20 := by
    have hR : (m : ℝ) ≤ (B₀.card : ℝ) + (m : ℝ) / 25 := by
      have : ((W 1).card : ℝ) ≤ (B₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hB0_card
      linarith
    have hN : 25 * m ≤ 25 * B₀.card + m := by exact_mod_cast (by linarith : 25 * (m : ℝ) ≤ 25 * (B₀.card : ℝ) + (m : ℝ))
    omega
  have hC0_m20 : m ≤ C₀.card + m / 20 := by
    have hR : (m : ℝ) ≤ (C₀.card : ℝ) + (m : ℝ) / 25 := by
      have : ((W 2).card : ℝ) ≤ (C₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hC0_card
      linarith
    have hN : 25 * m ≤ 25 * C₀.card + m := by exact_mod_cast (by linarith : 25 * (m : ℝ) ≤ 25 * (C₀.card : ℝ) + (m : ℝ))
    omega
  by_cases hBall : m ≤ Ball.card
  · refine ⟨0, h1 m d (c 0) A' B₀ Ball (by omega) hd_pos h100d
      (Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)) hB0_sub_Ball
      (by omega) hBall hB0_m20 ?_ ?_⟩
    · intro x hx
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    · intro x hx
      have := (Finset.mem_filter.mp hx).2; omega
  by_cases hCall : m ≤ Call.card
  · refine ⟨2, h1 m d (c 2) A' C₀ Call (by omega) hd_pos h100d
      (Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)) hC0_sub_Call
      (by omega) hCall hC0_m20 ?_ ?_⟩
    · intro x hx
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    · intro x hx
      have := (Finset.mem_filter.mp hx).2; omega
  push_neg at hBall hCall
  have hB0_lt : B₀.card < m := lt_of_le_of_lt (Finset.card_le_card hB0_sub_Ball) hBall
  have hC0_lt : C₀.card < m := lt_of_le_of_lt (Finset.card_le_card hC0_sub_Call) hCall
  have hW1_le : (W 1).card ≤ m + d := by omega
  have hW2_le : (W 2).card ≤ m + d := by omega
  have ha0_ge_high : (1 + 7 / 10 * μ) * (m : ℝ) ≤ (W 0).card := by
    have : (1 - 3 / 10 * μ) * (m : ℝ) ≤ max ((W 1).card : ℝ) ((W 2).card : ℝ) := by
      rcases le_total ((W 1).card : ℝ) ((W 2).card : ℝ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    rcases le_total ((W 1).card : ℝ) ((W 2).card : ℝ) with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith
  have hA'B0_sum : 2 * m + 10 * d ≤ A'.card + B₀.card := by
    have hR : 2 * (m : ℝ) + 10 * (d : ℝ) ≤ (A'.card : ℝ) + (B₀.card : ℝ) := by
      have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
      have h2' : ((W 1).card : ℝ) ≤ (B₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hB0_card
      have h3' : ((W 2).card : ℝ) ≤ (m : ℝ) + (d : ℝ) := by exact_mod_cast hW2_le
      linarith
    exact_mod_cast hR
  have hA'C0_sum : 2 * m + 10 * d ≤ A'.card + C₀.card := by
    have hR : 2 * (m : ℝ) + 10 * (d : ℝ) ≤ (A'.card : ℝ) + (C₀.card : ℝ) := by
      have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
      have h2' : ((W 2).card : ℝ) ≤ (C₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hC0_card
      have h3' : ((W 1).card : ℝ) ≤ (m : ℝ) + (d : ℝ) := by exact_mod_cast hW1_le
      linarith
    exact_mod_cast hR
  rcases exists_maximal_matching (c 0) A' (2 * (m - B₀.card)) with hm0 | ⟨M₀, hM0_sub, hM0_card, hM0_max⟩
  · refine ⟨0, h2 m d (c 0) A' B₀ (by omega) hd_pos h100d
      (Finset.disjoint_left.mpr fun x hxA hxB =>
        Finset.disjoint_left.mp (hdisW 0 1 (by decide)) (hA'_sub hxA) (Finset.mem_filter.mp hxB).1)
      hB0_lt hB0_m20 hA'B0_sum ?_ ?_ hm0⟩
    · intro x hx
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    · intro x hx
      have hx_not : x ∉ A_bad1 := fun h => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hx0 : x ∈ W 0 := hA'_sub hx
      have hle : ((W 1).filter (fun y => ¬ (c 0).Adj x y)).card ≤ d := by
        by_contra hlt; push_neg at hlt
        exact hx_not (Finset.mem_filter.mpr ⟨hx0, hlt⟩)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans hle
  rcases exists_maximal_matching (c 2) A' (2 * (m - C₀.card)) with hm2 | ⟨M₂, hM2_sub, hM2_card, hM2_max⟩
  · refine ⟨2, h2 m d (c 2) A' C₀ (by omega) hd_pos h100d
      (Finset.disjoint_left.mpr fun x hxA hxC =>
        Finset.disjoint_left.mp (hdisW 0 2 (by decide)) (hA'_sub hxA) (Finset.mem_filter.mp hxC).1)
      hC0_lt hC0_m20 hA'C0_sum ?_ ?_ hm2⟩
    · intro x hx
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hx).2
    · intro x hx
      have hx_not : x ∉ A_bad2 := fun h => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hx0 : x ∈ W 0 := hA'_sub hx
      have hle : ((W 2).filter (fun y => ¬ (c 2).Adj x y)).card ≤ d := by
        by_contra hlt; push_neg at hlt
        exact hx_not (Finset.mem_filter.mpr ⟨hx0, hlt⟩)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans hle
  let M := M₀ ∪ M₂
  let A'' := A' \ M
  have hM_sub : M ⊆ A' := Finset.union_subset hM0_sub hM2_sub
  have hrBC : ((m - B₀.card : ℕ) : ℝ) + ((m - C₀.card : ℕ) : ℝ) ≤
      3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hB0_lt), Nat.cast_sub (le_of_lt hC0_lt)]
    have hB : ((W 1).card : ℝ) ≤ (B₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hB0_card
    have hC : ((W 2).card : ℝ) ≤ (C₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hC0_card
    linarith only [hB, hC, ha12_low]
  have hBDeficit : ((m - B₀.card : ℕ) : ℝ) ≤ 3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := by
    linarith only [hrBC, Nat.cast_nonneg (α := ℝ) (m - C₀.card)]
  have hCDeficit : ((m - C₀.card : ℕ) : ℝ) ≤ 3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := by
    linarith only [hrBC, Nat.cast_nonneg (α := ℝ) (m - B₀.card)]
  have hM_card : (M.card : ℝ) ≤ 12 / 5 * μ * (m : ℝ) + 8 * (d : ℝ) := by
    have h1' : M.card ≤ 4 * (m - B₀.card) + 4 * (m - C₀.card) := by
      have hUnion : M.card ≤ M₀.card + M₂.card := Finset.card_union_le M₀ M₂
      omega
    have h2' : (M.card : ℝ) ≤ 4 * ((m - B₀.card : ℕ) : ℝ) + 4 * ((m - C₀.card : ℕ) : ℝ) := by
      exact_mod_cast h1'
    linarith only [h2', hrBC]
  have hA''_card_add : A''.card + M.card = A'.card := Finset.card_sdiff_add_card_eq_card hM_sub
  have hA''_90 : 9 * m ≤ 10 * A''.card := by
    have hR : 9 * (m : ℝ) ≤ 10 * (A''.card : ℝ) := by
      have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
      have h2' : (A''.card : ℝ) + (M.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hA''_card_add
      linarith
    exact_mod_cast hR
  let X₀ := M.filter (fun x => A''.card ≤ 3 * (A''.filter ((c 0).Adj x)).card)
  let X₂ := M.filter (fun x => A''.card ≤ 3 * (A''.filter ((c 2).Adj x)).card)
  let Q := M \ (X₀ ∪ X₂)
  by_cases hBX0 : m ≤ Ball.card + X₀.card
  · obtain ⟨X₀', hX0'_sub, hX0'_card⟩ := Finset.exists_subset_card_eq (show m - Ball.card ≤ X₀.card by omega)
    have hX0'_A' : X₀' ⊆ A' := hX0'_sub.trans ((Finset.filter_subset _ _).trans hM_sub)
    have hX0'_disj_A'' : Disjoint X₀' A'' :=
      Finset.disjoint_left.mpr fun x hx hA'' => (Finset.mem_sdiff.mp hA'').2
        (Finset.mem_filter.mp (hX0'_sub hx)).1
    have hdisj_BX : Disjoint Ball X₀' :=
      Finset.disjoint_left.mpr fun x hxB hxX => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2 (hX0'_A' hxX)
    have hArem_card : m + 10 * d ≤ (A' \ X₀').card := by
      have hsub := Finset.card_sdiff_add_card_eq_card hX0'_A'
      have hR : (m : ℝ) + 10 * (d : ℝ) ≤ ((A' \ X₀').card : ℝ) := by
        have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
        have h2' : ((A' \ X₀').card : ℝ) + (X₀'.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hsub
        have h3' : (X₀'.card : ℝ) ≤ ((m - B₀.card : ℕ) : ℝ) := by
          have : B₀.card ≤ Ball.card := Finset.card_le_card hB0_sub_Ball
          exact_mod_cast (show X₀'.card ≤ m - B₀.card by omega)
        have h4' : ((m - B₀.card : ℕ) : ℝ) ≤ 3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := hBDeficit
        linarith
      exact_mod_cast hR
    refine ⟨0, h1 m d (c 0) (A' \ X₀') B₀ (Ball ∪ X₀') (by omega) hd_pos h100d
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff.mono Finset.sdiff_subset (Finset.filter_subset _ _),
        Finset.sdiff_disjoint⟩)
      (hB0_sub_Ball.trans Finset.subset_union_left) hArem_card
      (by rw [Finset.card_union_of_disjoint hdisj_BX]; omega) hB0_m20 ?_ ?_⟩
    · intro x hx
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset.trans hA'_sub))).trans
        (Finset.mem_filter.mp hx).2
    · intro x hx
      rcases Finset.mem_union.mp hx with hxB | hxX
      · have hdeg := (Finset.mem_filter.mp hxB).2
        have hdiff : (A'.filter ((c 0).Adj x)).card ≤ ((A' \ X₀').filter ((c 0).Adj x)).card + X₀'.card := by
          have hsub : A'.filter ((c 0).Adj x) ⊆ (A' \ X₀').filter ((c 0).Adj x) ∪ X₀' := by
            intro y hy
            by_cases hyX : y ∈ X₀'
            · exact Finset.mem_union_right _ hyX
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, hyX⟩, (Finset.mem_filter.mp hy).2⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hsubA := Finset.card_sdiff_add_card_eq_card hX0'_A'
        have hX0'_small : 12 * X₀'.card ≤ A'.card := by
          have hR : 12 * (X₀'.card : ℝ) ≤ (A'.card : ℝ) := by
            have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
            have h2' : (X₀'.card : ℝ) ≤ ((m - B₀.card : ℕ) : ℝ) := by
              have : B₀.card ≤ Ball.card := Finset.card_le_card hB0_sub_Ball
              exact_mod_cast (show X₀'.card ≤ m - B₀.card by omega)
            have h3' : ((m - B₀.card : ℕ) : ℝ) ≤ 3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := hBDeficit
            linarith
          exact_mod_cast hR
        omega
      · have hdeg := (Finset.mem_filter.mp (hX0'_sub hxX)).2
        have hA''_sub : A'' ⊆ A' \ X₀' := Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset, hX0'_disj_A''.symm⟩
        have hmono : (A''.filter ((c 0).Adj x)).card ≤ ((A' \ X₀').filter ((c 0).Adj x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hA''_sub)
        have hA'le : 3 * (A' \ X₀').card ≤ 4 * A''.card := by
          have hR : 3 * ((A' \ X₀').card : ℝ) ≤ 4 * (A''.card : ℝ) := by
            have h1' : (A' \ X₀').card ≤ A'.card := Finset.card_le_card Finset.sdiff_subset
            have h2' : (A''.card : ℝ) + (M.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hA''_card_add
            have h3' : ((A' \ X₀').card : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast h1'
            have h4' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
            linarith
          exact_mod_cast hR
        omega
  by_cases hCX2 : m ≤ Call.card + X₂.card
  · obtain ⟨X₂', hX2'_sub, hX2'_card⟩ := Finset.exists_subset_card_eq (show m - Call.card ≤ X₂.card by omega)
    have hX2'_A' : X₂' ⊆ A' := hX2'_sub.trans ((Finset.filter_subset _ _).trans hM_sub)
    have hX2'_disj_A'' : Disjoint X₂' A'' :=
      Finset.disjoint_left.mpr fun x hx hA'' => (Finset.mem_sdiff.mp hA'').2
        (Finset.mem_filter.mp (hX2'_sub hx)).1
    have hdisj_CX : Disjoint Call X₂' :=
      Finset.disjoint_left.mpr fun x hxC hxX => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxC).1).2 (hX2'_A' hxX)
    have hArem_card : m + 10 * d ≤ (A' \ X₂').card := by
      have hsub := Finset.card_sdiff_add_card_eq_card hX2'_A'
      have hR : (m : ℝ) + 10 * (d : ℝ) ≤ ((A' \ X₂').card : ℝ) := by
        have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
        have h2' : ((A' \ X₂').card : ℝ) + (X₂'.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hsub
        have h3' : (X₂'.card : ℝ) ≤ ((m - C₀.card : ℕ) : ℝ) := by
          have : C₀.card ≤ Call.card := Finset.card_le_card hC0_sub_Call
          exact_mod_cast (show X₂'.card ≤ m - C₀.card by omega)
        have h4' : ((m - C₀.card : ℕ) : ℝ) ≤ 3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := hCDeficit
        linarith
      exact_mod_cast hR
    refine ⟨2, h1 m d (c 2) (A' \ X₂') C₀ (Call ∪ X₂') (by omega) hd_pos h100d
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff.mono Finset.sdiff_subset (Finset.filter_subset _ _),
        Finset.sdiff_disjoint⟩)
      (hC0_sub_Call.trans Finset.subset_union_left) hArem_card
      (by rw [Finset.card_union_of_disjoint hdisj_CX]; omega) hC0_m20 ?_ ?_⟩
    · intro x hx
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset.trans hA'_sub))).trans
        (Finset.mem_filter.mp hx).2
    · intro x hx
      rcases Finset.mem_union.mp hx with hxC | hxX
      · have hdeg := (Finset.mem_filter.mp hxC).2
        have hdiff : (A'.filter ((c 2).Adj x)).card ≤ ((A' \ X₂').filter ((c 2).Adj x)).card + X₂'.card := by
          have hsub : A'.filter ((c 2).Adj x) ⊆ (A' \ X₂').filter ((c 2).Adj x) ∪ X₂' := by
            intro y hy
            by_cases hyX : y ∈ X₂'
            · exact Finset.mem_union_right _ hyX
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, hyX⟩, (Finset.mem_filter.mp hy).2⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hsubA := Finset.card_sdiff_add_card_eq_card hX2'_A'
        have hX2'_small : 12 * X₂'.card ≤ A'.card := by
          have hR : 12 * (X₂'.card : ℝ) ≤ (A'.card : ℝ) := by
            have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
            have h2' : (X₂'.card : ℝ) ≤ ((m - C₀.card : ℕ) : ℝ) := by
              have : C₀.card ≤ Call.card := Finset.card_le_card hC0_sub_Call
              exact_mod_cast (show X₂'.card ≤ m - C₀.card by omega)
            have h3' : ((m - C₀.card : ℕ) : ℝ) ≤ 3 / 5 * μ * (m : ℝ) + 2 * (d : ℝ) := hCDeficit
            linarith
          exact_mod_cast hR
        omega
      · have hdeg := (Finset.mem_filter.mp (hX2'_sub hxX)).2
        have hA''_sub : A'' ⊆ A' \ X₂' := Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset, hX2'_disj_A''.symm⟩
        have hmono : (A''.filter ((c 2).Adj x)).card ≤ ((A' \ X₂').filter ((c 2).Adj x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hA''_sub)
        have hA'le : 3 * (A' \ X₂').card ≤ 4 * A''.card := by
          have hR : 3 * ((A' \ X₂').card : ℝ) ≤ 4 * (A''.card : ℝ) := by
            have h1' : (A' \ X₂').card ≤ A'.card := Finset.card_le_card Finset.sdiff_subset
            have h2' : (A''.card : ℝ) + (M.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hA''_card_add
            have h3' : ((A' \ X₂').card : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast h1'
            have h4' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
            linarith
          exact_mod_cast hR
        omega
  push_neg at hBX0 hCX2
  have houtA_cover : outA ⊆ Ball ∪ Call ∪ Dall := by
    intro x hx
    have hxA : x ∉ A' := (Finset.mem_sdiff.mp hx).2
    have hcov : A' ⊆ A'.filter ((c 0).Adj x) ∪ A'.filter ((c 2).Adj x) ∪ A'.filter ((c 1).Adj x) := by
      intro y hy
      have hne : x ≠ y := fun h => hxA (h ▸ hy)
      have hedge : (⊤ : SimpleGraph (Fin (4 * m))).Adj x y := hne
      rw [hc.1, SimpleGraph.iSup_adj] at hedge
      obtain ⟨k, hk⟩ := hedge
      fin_cases k
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hk⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hk⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hk⟩))
    have hsum := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    by_cases h0 : A'.card ≤ 3 * (A'.filter ((c 0).Adj x)).card
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩))
    by_cases h2 : A'.card ≤ 3 * (A'.filter ((c 2).Adj x)).card
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  have h4m_sum : A'.card + outA.card = 4 * m := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A')
    change outA.card + A'.card = _ at this
    simpa only [Nat.add_comm A'.card outA.card, Finset.card_univ, Fintype.card_fin] using this
  have hQ_card : A'.card ≤ A''.card + Q.card + X₀.card + X₂.card := by
    have h1' := Finset.card_sdiff_add_card_eq_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : X₀ ∪ X₂ ⊆ M)
    change Q.card + _ = _ at h1'
    have h2' := Finset.card_union_le X₀ X₂
    omega
  have htotal_green : 2 * m ≤ A''.card + Q.card + Dall.card := by
    have h1' := (Finset.card_le_card houtA_cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hAQ_ge : m + 10 * d ≤ A''.card + Q.card := by
    have hR : (m : ℝ) + 10 * (d : ℝ) ≤ (A''.card : ℝ) + (Q.card : ℝ) := by
      have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
      have h2' : (A'.card : ℝ) ≤ (A''.card : ℝ) + (Q.card : ℝ) + (X₀.card : ℝ) + (X₂.card : ℝ) := by
        exact_mod_cast hQ_card
      have h3' : (X₀.card : ℝ) + (X₂.card : ℝ) ≤ ((m - B₀.card : ℕ) : ℝ) + ((m - C₀.card : ℕ) : ℝ) := by
        have hb : B₀.card ≤ Ball.card := Finset.card_le_card hB0_sub_Ball
        have hc' : C₀.card ≤ Call.card := Finset.card_le_card hC0_sub_Call
        exact_mod_cast (show X₀.card + X₂.card ≤ (m - B₀.card) + (m - C₀.card) by omega)
      linarith
    exact_mod_cast hR
  have hAD0_ge : m + 10 * d ≤ A''.card + D₀.card := by
    have hTotal : ((W 0).card : ℝ) + ((W 1).card : ℝ) +
        ((W 2).card : ℝ) + ((W 3).card : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hsumW
    have hCleanA : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
    have hMatching : (A''.card : ℝ) + (M.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hA''_card_add
    have hW1 : ((W 1).card : ℝ) ≤ (m : ℝ) + (d : ℝ) := by exact_mod_cast hW1_le
    have hW2 : ((W 2).card : ℝ) ≤ (m : ℝ) + (d : ℝ) := by exact_mod_cast hW2_le
    have hCleanD : ((W 3).card : ℝ) ≤ (D₀.card : ℝ) + (d : ℝ) := by exact_mod_cast hD0_card
    have hR : (m : ℝ) + 10 * (d : ℝ) ≤ (A''.card : ℝ) + (D₀.card : ℝ) := by
      linarith only [hTotal, hCleanA, hMatching, hW1, hW2, hCleanD, hM_card, hd_upper, hμm_upper]
    exact_mod_cast hR
  have hDall_le : Dall.card ≤ D₀.card + 10 * d := by
    have hsub : Dall \ D₀ ⊆ (W 0 \ A') ∪ (W 1 \ B₀) ∪ (W 2 \ C₀) ∪ (W 3 \ D₀) := by
      intro x hx
      have hxDall : x ∈ Dall := (Finset.mem_sdiff.mp hx).1
      have hxnotD0 : x ∉ D₀ := (Finset.mem_sdiff.mp hx).2
      have hxout : x ∈ outA := (Finset.mem_filter.mp hxDall).1
      have hxnotA' : x ∉ A' := (Finset.mem_sdiff.mp hxout).2
      have hxdeg1 : A'.card ≤ 3 * (A'.filter ((c 1).Adj x)).card := (Finset.mem_filter.mp hxDall).2
      have hcase : x ∈ W 0 ∨ x ∈ W 1 ∨ x ∈ W 2 ∨ x ∈ W 3 := by
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize f x = j
        fin_cases j <;> decide
      rcases hcase with hx0 | hx1 | hx2 | hx3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx0, hxnotA'⟩)))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx1, fun hxB0 => ?_⟩)))
        have hmiss : (A'.filter (fun y => ¬ (c 0).Adj x y)).card ≤ d :=
          (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hxB0).2
        have hdisj01 : A'.filter ((c 1).Adj x) ⊆ A'.filter (fun y => ¬ (c 0).Adj x y) := by
          intro y hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, fun h0 =>
            SimpleGraph.disjoint_left.mp (hc.2 0 1 (by decide)) x y h0 (Finset.mem_filter.mp hy).2⟩
        have := Finset.card_le_card hdisj01
        omega
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx2, fun hxC0 => ?_⟩))
        have hmiss : (A'.filter (fun y => ¬ (c 2).Adj x y)).card ≤ d :=
          (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)).trans (Finset.mem_filter.mp hxC0).2
        have hdisj21 : A'.filter ((c 1).Adj x) ⊆ A'.filter (fun y => ¬ (c 2).Adj x y) := by
          intro y hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, fun h2 =>
            SimpleGraph.disjoint_left.mp (hc.2 2 1 (by decide)) x y h2 (Finset.mem_filter.mp hy).2⟩
        have := Finset.card_le_card hdisj21
        omega
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx3, hxnotD0⟩)
    have h1' := Finset.card_sdiff_add_card_eq_card hD0_sub_Dall
    have h2' := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hs0 := Finset.card_sdiff_add_card_eq_card hA'_sub
    have hs1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (W 1) : B₀ ⊆ W 1)
    have hs2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (W 2) : C₀ ⊆ W 2)
    have hs3 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (W 3) : D₀ ⊆ W 3)
    change (W 1 \ B₀).card + B₀.card = (W 1).card at hs1
    change (W 2 \ C₀).card + C₀.card = (W 2).card at hs2
    change (W 3 \ D₀).card + D₀.card = (W 3).card at hs3
    omega
  have hMsmall : 12 * M.card ≤ A''.card := by
    have hR : 12 * (M.card : ℝ) ≤ (A''.card : ℝ) := by
      have h1' : ((W 0).card : ℝ) ≤ (A'.card : ℝ) + 3 * (d : ℝ) := by exact_mod_cast hA'_card
      have h2' : (A''.card : ℝ) + (M.card : ℝ) = (A'.card : ℝ) := by exact_mod_cast hA''_card_add
      linarith
    exact_mod_cast hR
  have hQsmall : 12 * Q.card ≤ A''.card :=
    (Nat.mul_le_mul_left 12
      (Finset.card_le_card (Finset.sdiff_subset : Q ⊆ M))).trans hMsmall
  refine ⟨1, h3 m d (c 1) A'' Q D₀ Dall (by omega) hd_pos h100d
    (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)
    (Finset.disjoint_sdiff.mono Finset.sdiff_subset (Finset.filter_subset _ _))
    (Finset.disjoint_sdiff.mono (Finset.sdiff_subset.trans hM_sub) (Finset.filter_subset _ _))
    hD0_sub_Dall hDall_le ?_ hA''_90 hQsmall htotal_green hAQ_ge hAD0_ge ?_ ?_ ?_⟩
  · intro x hx y hy hne
    have hxM0 : x ∈ A' \ M₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
    have hyM0 : y ∈ A' \ M₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ h)⟩
    have hxM2 : x ∈ A' \ M₂ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)⟩
    have hyM2 : y ∈ A' \ M₂ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ h)⟩
    have hno0 : ¬ (c 0).Adj x y := hM0_max x hxM0 y hyM0
    have hno2 : ¬ (c 2).Adj x y := hM2_max x hxM2 y hyM2
    have hedge : (⊤ : SimpleGraph (Fin (4 * m))).Adj x y := hne
    rw [hc.1, SimpleGraph.iSup_adj] at hedge
    obtain ⟨k, hk⟩ := hedge
    fin_cases k
    · exact (hno0 hk).elim
    · exact hk
    · exact (hno2 hk).elim
  · intro q hq
    have hqM : q ∈ M := (Finset.mem_sdiff.mp hq).1
    have hqnot : q ∉ X₀ ∪ X₂ := (Finset.mem_sdiff.mp hq).2
    have hqA' : q ∈ A' := hM_sub hqM
    have hqnotA'' : q ∉ A'' := fun h => (Finset.mem_sdiff.mp h).2 hqM
    have hcov : A'' ⊆ A''.filter ((c 0).Adj q) ∪ A''.filter ((c 2).Adj q) ∪ A''.filter ((c 1).Adj q) := by
      intro y hy
      have hne : q ≠ y := fun h => hqnotA'' (h ▸ hy)
      have hedge : (⊤ : SimpleGraph (Fin (4 * m))).Adj q y := hne
      rw [hc.1, SimpleGraph.iSup_adj] at hedge
      obtain ⟨k, hk⟩ := hedge
      fin_cases k
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hk⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hk⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hk⟩))
    have hsum := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h0lt : 3 * (A''.filter ((c 0).Adj q)).card < A''.card := by
      by_contra hge; push_neg at hge
      exact hqnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqM, hge⟩))
    have h2lt : 3 * (A''.filter ((c 2).Adj q)).card < A''.card := by
      by_contra hge; push_neg at hge
      exact hqnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqM, hge⟩))
    have hqnot3 : q ∉ A_bad3 := fun h => (Finset.mem_sdiff.mp hqA').2 (Finset.mem_union_right _ h)
    have hqmiss : ((W 3).filter (fun y => ¬ (c 1).Adj q y)).card ≤ d := by
      by_contra hlt; push_neg at hlt
      exact hqnot3 (Finset.mem_filter.mpr ⟨hA'_sub hqA', hlt⟩)
    exact ⟨by omega, (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans hqmiss⟩
  · intro x hx
    have hxmiss : ((W 0).filter (fun y => ¬ (c 1).Adj x y)).card ≤ d := (Finset.mem_filter.mp hx).2
    exact ⟨(Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.sdiff_subset.trans hM_sub).trans hA'_sub))).trans hxmiss,
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset.trans hA'_sub))).trans hxmiss⟩
  · intro x hx
    have hdeg := (Finset.mem_filter.mp hx).2
    have hdiff : (A'.filter ((c 1).Adj x)).card ≤ (A''.filter ((c 1).Adj x)).card + M.card := by
      have hsub : A'.filter ((c 1).Adj x) ⊆ A''.filter ((c 1).Adj x) ∪ M := by
        intro y hy
        by_cases hyM : y ∈ M
        · exact Finset.mem_union_right _ hyM
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, hyM⟩, (Finset.mem_filter.mp hy).2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega

end

end OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H3_R1



theorem _root_.MatchingStability.ec3_original :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H3 := by
  apply OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H3_R1.main
  · intro m d G _ A B₀ B
    exact EC3DenseJoinProof.dense_bipartite_cycle_with_exceptions m d G A B₀ B
  · intro m d G _ A B₀
    exact EC3Matching.matching_spliced_cycle m d G A B₀
  · intro m d G _ A Q D₀ D hm hd hmd hAQ hAD hQD hD₀D hDsize hclique
      hAsize hQsize htotal hTsize _hAD₀
    exact EC3RepairedAbsorption.repaired_clique_absorption m d G A Q D₀ D
      hm hd hmd hAQ hAD hQD hD₀D hDsize hclique hAsize hQsize htotal hTsize

end MatchingStability.EC3AbsorptionOriginalProof

end WholeModule112


/- Source module: RamseyFromUpper.lean -/
section WholeModule113
/-!
The eventual upper-cycle statement implies the original Ramsey equality.
The lower-bound construction and its final cardinality argument are from
the accepted reduction R1 by @senamakel. This named interface extracts that
last argument without using any of the reduction's unproved inputs.
-/

open Filter SimpleGraph

theorem MatchingStability.ramsey_from_upper
    (hupper : ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
        (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∃ i, cycleGraph n ⊑ c i) :
    (∀ᶠ n : ℕ in Filter.atTop, Even n → SimpleGraph.multicolourRamsey (SimpleGraph.cycleGraph n) 3 = 2 * n) := by
  filter_upwards [hupper, eventually_ge_atTop 4] with n hn hn4 hev
  have up := hn hev
  unfold multicolourRamsey
  apply le_antisymm
  · exact Nat.sInf_le up
  · refine le_csInf ⟨2 * n, up⟩ ?_
    intro N hN
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := hev
    obtain ⟨c, hc, hno⟩ :=
      OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.rc4_lower
      (r - 1) (by omega) N (by omega)
      (fun v => if v < r - 1 then 0 else if v < 2 * (r - 1) then 1 else
        if v < 3 * (r - 1) then 2 else if v < 4 * (r - 1) then 3 else v - 4 * (r - 1) + 4)
      (fun _ => rfl)
      (fun s t => if s = 6 ∨ t = 6 then 2 else
        if s = 5 ∨ t = 5 then 1 else if s = 4 ∨ t = 4 then 0 else
        if s / 2 = t / 2 then 0 else if s + t = 3 then 1 else 2)
      (fun _ _ => rfl)
    obtain ⟨i, hi⟩ := hN c hc
    have heq : n = 2 * (r - 1) + 2 := by omega
    rw [heq] at hi
    exact hno i hi

end WholeModule113


/- Source module: WholeSolution.lean -/
section WholeModule114
/-!
Full Benevides–Skokan large-even-cycle Ramsey theorem.
The finite extremal absorption and quantitative connected-matching stability
arguments are supplied in the imported proved modules. Attribution is retained
in those modules and the final self-contained submission header.
-/

theorem Erdos556.verified_benevides_skokan_large_even :
    (∀ᶠ n : ℕ in Filter.atTop, Even n → SimpleGraph.multicolourRamsey (SimpleGraph.cycleGraph n) 3 = 2 * n) := by
  apply MatchingStability.ramsey_from_upper
  exact MatchingStability.eventual_upper_of_absorptions
    MatchingStability.ec1_original MatchingStability.ec2_original MatchingStability.ec3_original

end WholeModule114


