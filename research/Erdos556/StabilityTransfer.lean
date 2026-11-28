import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1
import Mathlib.Tactic.FinCases

open Finset SimpleGraph

namespace Erdos556.StabilityTransfer

/-- Uniform in the number of clusters up to any fixed bound: once the host is
large enough, rounding its cluster size down loses at most a θ fraction. -/
theorem floor_room (θ : ℝ) (hθ : 0 < θ) (B : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ t : ℕ, 0 < t → t ≤ B →
      (1 - θ) * (4 * (m : ℝ)) ≤ t * (((4*m)/t : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / (4 * θ))
  filter_upwards [Filter.eventually_ge_atTop N] with m hm
  intro t ht htB
  have hN' := (div_lt_iff₀ (by positivity : 0 < 4 * θ)).mp hN
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hB : (B : ℝ) ≤ 4 * θ * m := by
    calc
      (B : ℝ) ≤ N * (4 * θ) := hN'.le
      _ ≤ m * (4 * θ) := by gcongr
      _ = _ := by ring
  have hrem := Nat.mod_lt (4*m) ht
  have hdiv := Nat.mod_add_div (4*m) t
  have hnat : 4*m ≤ t * ((4*m)/t) + B := by omega
  have hreal : 4 * (m : ℝ) ≤ t * (((4*m)/t : ℕ) : ℝ) + B := by exact_mod_cast hnat
  linarith

/-- A reduced matching with more than one quarter of the clusters as edges
supplies the exact length required by the connected-matching embedding theorem. -/
theorem matching_room (γ : ℝ) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ B : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
      ∀ t k : ℕ, 0 < t → t ≤ B → (1 / 4 + γ) * t ≤ (k : ℝ) →
        2 * (m : ℝ) ≤ (1 - δ) * (2 * k * (((4*m)/t : ℕ) : ℝ)) := by
  let δ := γ / (1 + 4 * γ)
  have hd : 0 < δ := div_pos hγ (by positivity)
  have hsmall : δ < 1 := (div_lt_one (by positivity : 0 < 1 + 4*γ)).mpr (by linarith)
  have hscale : (1 + 4 * γ) * δ = γ := by
    dsimp [δ]
    field_simp
  refine ⟨δ, hd, hsmall, ?_⟩
  intro B
  filter_upwards [floor_room δ hd B] with m hm
  intro t k ht htB hk
  let w := (4*m)/t
  have hfloor : (1-δ) * (4*(m:ℝ)) ≤ t * (w:ℝ) := hm t ht htB
  have hcoeff : 1 ≤ (1-δ) * (1-δ) * (1+4*γ) := by
    nlinarith only [hscale, hγ, mul_nonneg hd.le hγ.le, sq_nonneg δ,
      mul_nonneg (sq_nonneg δ) hγ.le]
  calc
    2 * (m : ℝ) ≤ ((1-δ)*(1-δ)*(1+4*γ)) * (2*m) := le_mul_of_one_le_left (by positivity) hcoeff
    _ = ((1-δ) * (2 * (1/4+γ))) * ((1-δ) * (4*m)) := by ring
    _ ≤ ((1-δ) * (2 * (1/4+γ))) * (t * (w:ℝ)) := by gcongr
    _ = (1-δ) * (2 * ((1/4+γ)*t) * w) := by ring
    _ ≤ _ := by gcongr

/-- Four classes of nearly one quarter of the clusters give the exact EC2
lower bounds on the corresponding vertex classes despite integer rounding. -/
theorem block_room (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ B : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
      ∀ t a : ℕ, 0 < t → t ≤ B → (1 - β) * t / 4 ≤ (a : ℝ) →
        (1 - α) * m ≤ (a : ℝ) * (((4*m)/t : ℕ) : ℝ) := by
  let β := min (α/2) (1/2)
  have hb : 0 < β := lt_min (by positivity) (by norm_num)
  have hb1 : 0 ≤ 1 - β := by linarith [min_le_right (α/2) (1/2 : ℝ)]
  have hc : 1 - α ≤ (1 - β)^2 := by
    nlinarith [min_le_left (α/2) (1/2 : ℝ), sq_nonneg β]
  refine ⟨β, hb, ?_⟩
  intro B
  filter_upwards [floor_room β hb B] with m hm
  intro t a ht htB ha
  let w := (4*m)/t
  calc
    _ ≤ (1-β)^2 * (m : ℝ) := by gcongr
    _ = ((1-β)/4) * ((1-β) * (4*m)) := by ring
    _ ≤ ((1-β)/4) * (t * (w:ℝ)) :=
      mul_le_mul_of_nonneg_left (hm t ht htB) (by positivity)
    _ = ((1-β)*t/4) * w := by ring
    _ ≤ _ := by gcongr

/-- A reduced edge keeps every colour of density at least d. All colours must
be regular on the pair, independently of which colour is being queried. -/
def palette {V I : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] (p : I → Finset V) (η d : ℝ)
    (i : Fin 3) : SimpleGraph I where
  Adj u v := u ≠ v ∧ (∀ j, (c j).IsUniform η (p u) (p v)) ∧ d ≤ ((c i).edgeDensity (p u) (p v) : ℝ)
  symm := ⟨fun u v h => ⟨h.1.symm, fun j => (h.2.1 j).symm, by
    rw [(c i).edgeDensity_comm (p v) (p u)]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every nonexceptional ordered pair from joint regularity is present in the
union of the three threshold graphs whenever the threshold is at most one third. -/
theorem palette_cover {V : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] {η d : ℝ} (hd : d ≤ 1/3)
    {T : Finset V} (P : Finpartition T) {E : Finset (Finset V × Finset V)}
    (good : ∀ xy ∈ P.parts.offDiag, xy ∉ E →
      (∀ j, (c j).IsUniform η xy.1 xy.2) ∧ ∃ j, (1/3 : ℚ) ≤ (c j).edgeDensity xy.1 xy.2) :
    ∀ xy ∈ P.parts.offDiag, xy ∉ E → ∃ j, (palette c id η d j).Adj xy.1 xy.2 := by
  intro xy hxy hE
  obtain ⟨hu,j,hj⟩ := good xy hxy hE
  have hdens : (1/3 : ℝ) ≤ ((c j).edgeDensity xy.1 xy.2 : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hj
    push_cast at hcast
    exact hcast
  exact ⟨j, (mem_offDiag.mp hxy).2.2, hu, hd.trans hdens⟩

/-- If only colour i survives the threshold, its deficit is bounded by the
densities of the two colours that failed the threshold. -/
theorem deficit_of_exclusive {V I : Type*} [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    {η d : ℝ} {i : Fin 3} {u v : I} (he : (palette c p η d i).Adj u v)
    (only : ∀ j, j ≠ i → ¬(palette c p η d j).Adj u v) :
    1 - ((c i).edgeDensity (p u) (p v) : ℝ) ≤ 2*d := by
  have small (j : Fin 3) (hj : j ≠ i) : ((c j).edgeDensity (p u) (p v) : ℝ) < d :=
    lt_of_not_ge fun hd => only j hj ⟨he.1, he.2.1, hd⟩
  have total : ((c 0).edgeDensity (p u) (p v) : ℝ) + (c 1).edgeDensity (p u) (p v) +
      (c 2).edgeDensity (p u) (p v) = 1 := by
    exact_mod_cast OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1.density_sum
      c hc (hne u) (hne v) (hdis he.1)
  fin_cases i
  · change 1 - ((c 0).edgeDensity (p u) (p v) : ℝ) ≤ 2*d
    linarith only [total, small 1 (by decide), small 2 (by decide)]
  · change 1 - ((c 1).edgeDensity (p u) (p v) : ℝ) ≤ 2*d
    linarith only [total, small 0 (by decide), small 2 (by decide)]
  · change 1 - ((c 2).edgeDensity (p u) (p v) : ℝ) ≤ 2*d
    linarith only [total, small 0 (by decide), small 1 (by decide)]

/-- The exclusive-colour block condition in reduced graph stability implies
the unweighted density-deficit bound in the EC2 branch of the reduction. -/
theorem exclusive_blocks {V I : Type*} [DecidableEq V] [DecidableEq I] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    {η d β : ℝ} (hd : 0 ≤ d) (i : Fin 3) (A B : Finset I) (E : Finset (I × I))
    (hE : E ⊆ A ×ˢ B) (hfrac : (E.card : ℝ) ≤ β * A.card * B.card)
    (hex : ∀ xy ∈ A ×ˢ B, xy ∉ E → (palette c p η d i).Adj xy.1 xy.2 ∧
      ∀ j, j ≠ i → ¬(palette c p η d j).Adj xy.1 xy.2) :
    ∑ xy ∈ A ×ˢ B, (1 - ((c i).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β + 2*d) * A.card * B.card := by
  let f := fun xy : I × I => 1 - ((c i).edgeDensity (p xy.1) (p xy.2) : ℝ)
  have hbad : ∑ xy ∈ E, f xy ≤ ∑ _ ∈ E, (1 : ℝ) :=
    sum_le_sum fun xy _ => sub_le_self _ (by exact_mod_cast (c i).edgeDensity_nonneg _ _)
  have hgood : ∑ xy ∈ (A ×ˢ B) \ E, f xy ≤ ∑ _ ∈ (A ×ˢ B) \ E, (2*d) := by
    apply sum_le_sum
    intro xy hxy
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hxy
    obtain ⟨he,ho⟩ := hex xy hin hout
    exact deficit_of_exclusive c hc p hne hdis he ho
  have hcount : (((A ×ˢ B) \ E).card : ℝ) ≤ (A.card : ℝ) * B.card := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s := A ×ˢ B) (t := E))).trans_eq
      (Finset.card_product A B)
  change ∑ xy ∈ A ×ˢ B, f xy ≤ _
  rw [← Finset.sum_sdiff hE]
  simp only [sum_const, nsmul_eq_mul, mul_one] at hbad hgood
  calc
    _ ≤ (((A ×ˢ B) \ E).card : ℝ) * (2*d) + E.card := add_le_add hgood hbad
    _ ≤ ((A.card : ℝ) * B.card) * (2*d) + β * A.card * B.card :=
      add_le_add (mul_le_mul_of_nonneg_right hcount (by positivity)) hfrac
    _ = _ := by ring

end Erdos556.StabilityTransfer
