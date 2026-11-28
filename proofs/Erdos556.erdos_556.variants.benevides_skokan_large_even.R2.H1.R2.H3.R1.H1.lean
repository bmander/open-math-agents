import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2_H3_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/- The tiny-class argument uses the accepted Łuczak connected-matching embedding. Original source notices follow. -/
namespace Erdos556ClassificationProof

section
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

namespace CommonPartition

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

open Filter SimpleGraph Finset

/-- Connected matching embedding, exactly as in Łuczak R1.H2 (already proved upstream). -/
def EmbeddingStatement : Prop :=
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
        (cycleGraph n).IsContained G


end CommonPartition
end

section
/- The connected-matching embedding is reused from the accepted Łuczak R1.H2 proof. -/

open SimpleGraph Finset

namespace H2Proof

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

end H2Proof

set_option maxHeartbeats 800000 in
theorem connected_matching_embedding : CommonPartition.EmbeddingStatement := by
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
    H2Proof.extract_matching_pairs M hM k M.verts.toFinset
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
    H2Proof.build_closed_walk chosen hchosen_ne hchosen_adj hchosen_nodup hchosen_reach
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
  set lens := H2Proof.assignList B W D
  obtain ⟨hlens_len, hlens_sum, hlens_leB, hlens_zero⟩ := H2Proof.assignList_props B W D (hWcnt ▸ hD_le)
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
      have hsum_rng := H2Proof.sum_range_eq_list_sum lens len (fun i hi => by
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
    fun i => H2Proof.split_cluster (parts i) q (h2q_le.trans (hparts i).1)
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
    H2Proof.embed_tour_vertices G hη parts R hparts_pos hR Res Cap Body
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
        H2Proof.bridge_segment G hη hd_gt (hRes_sub (w i)) (hCap_sub (w i)) (hBody_sub (w i)) (hBody_sub (w' i))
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
    · exact H2Proof.true_indices_disjoint W hWnodup i₁ i₂ hi₁ hi₂ hlt ht1 ht2
    · exact (H2Proof.true_indices_disjoint W hWnodup i₂ i₁ hi₂ hi₁ hlt ht2 ht1).symm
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
        exact H2Proof.sum_range_eq_list_sum lens len (fun i hi => by
          have hiL : i < L := hlens_L ▸ hi
          simp [len, hiL])
      exact h3.trans hlens_sum
    omega
  exact H2Proof.assemble_cycle G hn4 (by omega) z segs
    (fun i hi => (hsegs_spec i hi).1)
    (fun i hi => (hsegs_spec i hi).2.2.1)
    (fun i hi => (hsegs_spec i hi).2.2.2.2.1)
    (fun i hi => (hsegs_spec i hi).2.2.2.2.2.1)
    (fun i hi => (hsegs_spec i hi).2.2.2.1)
    hdisj_segs
    hsum_segs
end

section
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
    exact_mod_cast CommonPartition.density_sum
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
end

section
open Finset SimpleGraph

namespace Erdos556.ConnectedCuts

/-- At least k rows miss at most d neighbors if the total deficit is
too small to support |A| − k + 1 exceptional rows. -/
theorem many_good {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {d k : ℕ} (hk : k ≤ A.card)
    (hmiss : ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card < (A.card-k+1)*(d+1)) :
    k ≤ (A.filter fun x => (B.filter fun y => ¬G.Adj x y).card ≤ d).card := by
  classical
  let S := A.filter fun x => (B.filter fun y => ¬G.Adj x y).card ≤ d
  have hS : S ⊆ A := filter_subset ..
  have hcut : (A \ S).card * (d+1) ≤ ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card := by
    calc
      _ = ∑ _ ∈ A \ S, (d+1) := by simp
      _ ≤ ∑ x ∈ A \ S, (B.filter fun y => ¬G.Adj x y).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxA,hh⟩ := mem_sdiff.mp hx
        exact Nat.lt_of_not_ge fun h => hh (mem_filter.mpr ⟨hxA,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  change k ≤ S.card
  have h := Nat.lt_of_mul_lt_mul_right (hcut.trans_lt hmiss)
  have := card_sdiff_add_card_eq_card hS
  omega

/-- If every selected row misses at most d partners, two rows see
a common neighbor as soon as there are more than 2d partners. -/
theorem common_neighbor {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {x z : V} {d : ℕ} (hB : 2*d < B.card)
    (hx : (B.filter fun y => ¬G.Adj x y).card ≤ d)
    (hz : (B.filter fun y => ¬G.Adj z y).card ≤ d) :
    ∃ y ∈ B, G.Adj x y ∧ G.Adj z y := by
  by_contra! h
  have sub : B.filter (G.Adj x) ⊆ B.filter (fun y => ¬G.Adj z y) := by
    intro y hy
    obtain ⟨hy',hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',h y hy' hxy⟩
  have hdeg := card_filter_add_card_filter_not (s := B) (G.Adj x)
  have hle := card_le_card sub
  omega

/-- A one-sided form of the dense bipartite matching lemma. The matching
has exactly k edges in one component of G. -/
theorem connected_cut_matching_with_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hAB : Disjoint A B)
    {k d : ℕ} (hk : 0 < k) (hA : k ≤ A.card) (hB : k+d ≤ B.card) (hwide : 2*d < B.card)
    (hgood : ∀ x ∈ A, (B.filter fun y => ¬G.Adj x y).card ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      (∀ u ∈ M.verts, ∀ v ∈ M.verts, G.Reachable u v) ∧
      M.verts ⊆ ↑(A ∪ B) ∧ ∃ x ∈ A, x ∈ M.verts := by
  classical
  obtain ⟨S,hSA,hSk⟩ := exists_subset_card_eq hA
  let N := fun x : S => B.filter (G.Adj x.val)
  have hHall : ∀ X : Finset S, X.card ≤ (X.biUnion N).card := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have hsize : X.card ≤ k := by simpa [hSk] using card_le_univ X
    have hdeg := card_filter_add_card_filter_not (s := B) (G.Adj x.val)
    have hrow := hgood _ (hSA x.property)
    have hN : k ≤ (N x).card := by dsimp [N]; omega
    exact hsize.trans (hN.trans (card_le_card (subset_biUnion_of_mem N hx)))
  obtain ⟨f,hfi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hb (x : S) : f x ∈ B := (mem_filter.mp (hf x)).1
  have ha (x : S) : G.Adj x.val (f x) := (mem_filter.mp (hf x)).2
  have hsep : Disjoint (S : Set V) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨y,rfl⟩
    exact Finset.disjoint_left.mp hAB (hSA hx) (hb y)
  obtain ⟨M,hM,hm⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hsep
    (Equiv.ofInjective f hfi) ha
  refine ⟨M,hm,?_,?_,?_,?_⟩
  · rw [hM,Set.ncard_union_eq hsep,Set.ncard_range_of_injective hfi]
    simp [hSk, two_mul]
  · obtain ⟨r,hr⟩ := card_pos.mp (hSk.symm ▸ hk)
    have toRoot (v : V) (hv : v ∈ S) : G.Reachable v r := by
      obtain ⟨y,_,hvy,hry⟩ := common_neighbor G B hwide (hgood v (hSA hv)) (hgood r (hSA hr))
      exact hvy.reachable.trans hry.symm.reachable
    have inside (v : V) (hv : v ∈ M.verts) : G.Reachable v r := by
      rw [hM] at hv
      rcases hv with hs | ⟨x,rfl⟩
      · exact toRoot v hs
      · exact (ha x).symm.reachable.trans (toRoot x.val x.property)
    exact fun u hu v hv => (inside u hu).trans (inside v hv).symm

  · intro x hx
    rw [hM] at hx
    rcases hx with hs | ⟨u,rfl⟩
    · exact mem_union_left B (hSA hs)
    · exact mem_union_right A (hb u)
  · obtain ⟨x,hx⟩ := card_pos.mp (hSk.symm ▸ hk)
    exact ⟨x,hSA hx,hM ▸ Set.mem_union_left _ hx⟩

theorem connected_cut_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hAB : Disjoint A B)
    {k d : ℕ} (hk : 0 < k) (hA : k ≤ A.card) (hB : k+d ≤ B.card) (hwide : 2*d < B.card)
    (hgood : ∀ x ∈ A, (B.filter fun y => ¬G.Adj x y).card ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      (∀ u ∈ M.verts, ∀ v ∈ M.verts, G.Reachable u v) := by
  obtain ⟨M,hm,hn,hc,_,_⟩ := connected_cut_matching_with_support G A B hAB hk hA hB hwide hgood
  exact ⟨M,hm,hn,hc⟩

/-- An exceptional set of ordered pairs bounds the sum of the missing
degrees on any oriented cut on which all other pairs are edges. -/
theorem cut_deficit {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (E : Finset (V × V))
    (hedge : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∉ E → G.Adj x y) :
    ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card ≤ E.card := by
  calc
    _ ≤ ∑ x ∈ A, (E.filter fun xy => xy.1 = x).card := by
      apply sum_le_sum
      intro x hx
      apply card_le_card_of_injOn (fun y => (x,y))
      · intro y hy
        obtain ⟨hyB,hno⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨Classical.byContradiction (fun hE => hno (hedge x hx y hyB hE)), rfl⟩
      · exact (Prod.mk_right_injective x).injOn
    _ = (E.filter fun xy => xy.1 ∈ A).card := sum_card_fiberwise_eq_card_filter E A Prod.fst
    _ ≤ _ := card_filter_le ..

/-- In an almost-complete multicolouring, suppose two different colour
components together leave few vertices outside and neither component is too
large. Their two exclusive regions then carry a connected matching in the
third colour. The integer d bounds the square root of the number of missing
ordered pairs. The statement also permits unions of same-colour components. -/
theorem near_cover_matching {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (U C D : Finset V) (hC : C ⊆ U) (hD : D ⊆ U)
    (closedC : ∀ x ∈ C, ∀ y ∈ U, (R 0).Adj x y → y ∈ C)
    (closedD : ∀ x ∈ D, ∀ y ∈ U, (R 1).Adj x y → y ∈ D)
    (E : Finset (V × V))
    (cover : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    {k d : ℕ} (hdk : d < k) (hE : E.card < (d+1)*(d+1))
    (hcSize : C.card + (U \ (C ∪ D)).card + k + d ≤ U.card)
    (hdSize : D.card + (U \ (C ∪ D)).card + k + d ≤ U.card) :
    ∃ M : (R 2).Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      (∀ u ∈ M.verts, ∀ v ∈ M.verts, (R 2).Reachable u v) := by
  classical
  let A := C \ D
  let B := D \ C
  have hu := card_sdiff_add_card_eq_card (union_subset hC hD)
  have ac : A.card + D.card = (C ∪ D).card := by
    simpa [A] using card_sdiff_add_card C D
  have bc : B.card + C.card = (C ∪ D).card := by
    simpa [B, union_comm] using card_sdiff_add_card D C
  have hA : k+d ≤ A.card := by omega
  have hB : k+d ≤ B.card := by omega
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hgreen : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∉ E → (R 2).Adj x y := by
    intro x hx y hy he
    obtain ⟨hxC,hxD⟩ := mem_sdiff.mp hx
    obtain ⟨hyD,hyC⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi⟩ := cover x (hC hxC) y (hD hyD) (fun h => hyC (h ▸ hxC)) he
    fin_cases i
    · exact (hyC (closedC x hxC y (hD hyD) hi)).elim
    · exact (hxD (closedD y hyD x (hC hxC) hi.symm)).elim
    · exact hi
  have loss := cut_deficit (R 2) A B E hgreen
  have small := loss.trans_lt (hE.trans_le (Nat.mul_le_mul_right (d+1) (by omega : d+1 ≤ A.card-k+1)))
  let S := A.filter fun x => (B.filter fun y => ¬(R 2).Adj x y).card ≤ d
  have hS : k ≤ S.card := many_good (R 2) A B (by omega) small
  exact connected_cut_matching (R 2) S B (hAB.mono_left (filter_subset ..)) (by omega) hS hB
    (by omega) (fun _ hx => (mem_filter.mp hx).2)


/-- A pair of components as in Lemma 13 of Gyárfás, Ruszinkó, Sárközy and
Szemerédi. The first two colours have no edges leaving C and D respectively.
Maximality of their union is needed only when we replace one of these sets
by the third-colour component through a point of their intersection. -/
theorem component_pair_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (C D : Finset V) (hCD : (C ∩ D).Nonempty)
    (cClosed : ∀ x ∈ C, ∀ y, (R 0).Adj x y → y ∈ C)
    (dClosed : ∀ x ∈ D, ∀ y, (R 1).Adj x y → y ∈ D)
    {k d : ℕ} (hdk : d < k)
    (holes : ∀ x : V, (univ.filter fun y => x ≠ y ∧ ∀ i, ¬(R i).Adj x y).card ≤ d)
    (cSize : C.card + k + 5*d ≤ Fintype.card V)
    (dSize : D.card + k + 5*d ≤ Fintype.card V)
    (optimal : ∀ r ∈ C ∩ D, ∀ K : Finset V, (∀ x, x ∈ K ↔ (R 2).Reachable r x) →
      (C ∪ K).card ≤ (C ∪ D).card ∧ (D ∪ K).card ≤ (C ∪ D).card ∧
      K.card + d < Fintype.card V) :
    (∃ M : (R 2).Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R 2).Reachable u v) ∨
    (∃ K : Finset V, (∀ x ∈ K, ∀ y, (R 2).Adj x y → y ∈ K) ∧
      C ∩ D ⊆ K ∧ Disjoint (C \ D) K ∧ Disjoint (D \ C) K ∧
      ((univ \ (C ∪ D)) \ K).card ≤ d ∧
      2*d < (C \ D).card ∧ 2*d < (D \ C).card ∧ 2*d < ((univ \ (C ∪ D)) ∩ K).card) := by
  classical
  let I := C ∩ D
  let A := C \ D
  let B := D \ C
  let O := univ \ (C ∪ D)
  have ab : Disjoint A B := by
    exact Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have abgreen (x) (hx : x ∈ A) (y) (hy : y ∈ B) (j : Fin 3) (hj : (R j).Adj x y) : j = 2 := by
    obtain ⟨xc,xd⟩ := mem_sdiff.mp hx
    obtain ⟨yd,yc⟩ := mem_sdiff.mp hy
    fin_cases j
    · exact (yc (cClosed x xc y hj)).elim
    · exact (xd (dClosed y yd x hj.symm)).elim
    · rfl
  have row (S : Finset V) (x : V) (hxs : x ∉ S)
      (force : ∀ y ∈ S, ∀ j, (R j).Adj x y → j = 2) :
      (S.filter fun y => ¬(R 2).Adj x y).card ≤ d := by
    apply (card_le_card ?_).trans (holes x)
    intro y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_univ _,fun h => hxs (h ▸ hy),fun j hj => ?_⟩
    exact hn (force y hy j hj ▸ hj)
  have rowsAB (x) (hx : x ∈ A) := row B x (fun h => Finset.disjoint_left.mp ab hx h) (abgreen x hx)
  have rowsBA (y) (hy : y ∈ B) := row A y (fun h => Finset.disjoint_left.mp ab h hy)
    (fun x hx j hj => abgreen x hx y hy j hj.symm)
  have total : O.card + (C ∪ D).card = Fintype.card V := by
    simpa [O] using card_sdiff_add_card_eq_card (subset_univ (C ∪ D))
  have ac : A.card + D.card = (C ∪ D).card := card_sdiff_add_card C D
  have bc : B.card + C.card = (C ∪ D).card := by simpa [B,union_comm] using card_sdiff_add_card D C
  by_cases small : O.card ≤ 4*d
  · exact Or.inl (connected_cut_matching (R 2) A B ab (by omega) (by omega) (by omega) (by omega) rowsAB)
  right
  obtain ⟨r,hr⟩ := hCD
  let K := univ.filter fun x => (R 2).Reachable r x
  have hK (x) : x ∈ K ↔ (R 2).Reachable r x := by simp [K]
  obtain ⟨optC,optD,cap⟩ := optimal r hr K hK
  have closeK (x) (hx : x ∈ K) (y) (hxy : (R 2).Adj x y) : y ∈ K :=
    (hK y).mpr (((hK x).mp hx).trans hxy.reachable)
  have rowsIO (x) (hx : x ∈ I) : (O.filter fun y => ¬(R 2).Adj x y).card ≤ d := by
    obtain ⟨xc,xd⟩ := mem_inter.mp hx
    apply row
    · exact fun h => (mem_sdiff.mp h).2 (mem_union_left D xc)
    intro y hy j hj
    have outside := (mem_sdiff.mp hy).2
    fin_cases j
    · exact (outside (mem_union_left D (cClosed x xc y hj))).elim
    · exact (outside (mem_union_right C (dClosed x xd y hj))).elim
    · rfl
  have iK : I ⊆ K := by
    intro x hx
    obtain ⟨y,_,hry,hxy⟩ := common_neighbor (R 2) O (by omega) (rowsIO r hr) (rowsIO x hx)
    exact (hK x).mpr (hry.reachable.trans hxy.symm.reachable)
  have outsideLoss : (O \ K).card ≤ d := by
    apply (card_le_card ?_).trans (rowsIO r hr)
    intro y hy
    obtain ⟨hyO,hno⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨hyO, fun he => hno ((hK y).mpr he.reachable)⟩
  let T := O ∩ K
  have tcard : (O \ K).card + T.card = O.card := card_sdiff_add_card_inter O K
  have tC : T ⊆ K \ C := by
    intro x hx
    obtain ⟨xo,xk⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xk,fun xc => (mem_sdiff.mp xo).2 (mem_union_left D xc)⟩
  have tD : T ⊆ K \ D := by
    intro x hx
    obtain ⟨xo,xk⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xk,fun xd => (mem_sdiff.mp xo).2 (mem_union_right C xd)⟩
  have bigA : 2*d < A.card := by
    have h := card_le_card tD
    have u : (K \ D).card + D.card = (D ∪ K).card := by simpa [union_comm] using card_sdiff_add_card K D
    omega
  have bigB : 2*d < B.card := by
    have h := card_le_card tC
    have u : (K \ C).card + C.card = (C ∪ K).card := by simpa [union_comm] using card_sdiff_add_card K C
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have toA (x) (hx : x ∈ A) : (R 2).Reachable a x := by
    obtain ⟨y,_,hay,hxy⟩ := common_neighbor (R 2) B bigB (rowsAB a ha) (rowsAB x hx)
    exact hay.reachable.trans hxy.symm.reachable
  have toB (y) (hy : y ∈ B) : (R 2).Reachable a y := by
    have count := card_filter_add_card_filter_not (s := A) ((R 2).Adj y)
    have loss := rowsBA y hy
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter ((R 2).Adj y)).card by omega)
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    exact (toA x hx).trans hxy.symm.reachable
  have aOut : a ∉ K := by
    intro haK
    have reachIn (x) (hax : (R 2).Reachable a x) := (hK x).mpr (((hK a).mp haK).trans hax)
    have sub : univ \ K ⊆ O \ K := by
      intro x hx
      obtain ⟨_,hn⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,hn⟩
      intro hu
      rcases mem_union.mp hu with xc | xd
      · by_cases xd : x ∈ D
        · exact hn (iK (mem_inter.mpr ⟨xc,xd⟩))
        · exact hn (reachIn x (toA x (mem_sdiff.mpr ⟨xc,xd⟩)))
      · by_cases xc : x ∈ C
        · exact hn (iK (mem_inter.mpr ⟨xc,xd⟩))
        · exact hn (reachIn x (toB x (mem_sdiff.mpr ⟨xd,xc⟩)))
    have loss := (card_le_card sub).trans outsideLoss
    have hu : (univ \ K).card + K.card = Fintype.card V := by
      simpa using card_sdiff_add_card_eq_card (subset_univ K)
    omega
  have out (x) (hax : (R 2).Reachable a x) : x ∉ K :=
    fun hx => aOut ((hK a).mpr (((hK x).mp hx).trans hax.symm))
  exact ⟨K,closeK,iK,Finset.disjoint_left.mpr (fun x hx => out x (toA x hx)),
    Finset.disjoint_left.mpr (fun x hx => out x (toB x hx)),outsideLoss,bigA,bigB,by change 2*d < T.card; omega⟩


/-- Connected component of a root, represented by a finset of vertices. -/
noncomputable def component {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) : Finset V := by
  classical exact univ.filter (G.Reachable r)

theorem mem_component {V : Type*} [Fintype V] (G : SimpleGraph V) (r x : V) :
    x ∈ component G r ↔ G.Reachable r x := by classical simp [component]

/-- All edges present between the two classes have the indicated colour.
The three graphs may overlap elsewhere. -/
def exclusive {V : Type*} (R : Fin 3 → SimpleGraph V) (i : Fin 3) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ j, (R j).Adj x y → j = i

/-- Four disjoint classes with the six exclusive cuts of a one-factorization of K₄.
The parameter exc bounds the number of uncovered vertices. -/
def FourBlocks {V : Type*} [Fintype V] [DecidableEq V] (R : Fin 3 → SimpleGraph V)
    (d exc : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (I A B T : Finset V),
      I.Nonempty ∧ 2*d < A.card ∧ 2*d < B.card ∧ 2*d < T.card ∧
      (univ \ (I ∪ A ∪ B ∪ T)).card ≤ exc ∧
      Disjoint I A ∧ Disjoint (I ∪ A) B ∧ Disjoint (I ∪ A ∪ B) T ∧
      exclusive R (σ 0) I A ∧ exclusive R (σ 0) B T ∧
      exclusive R (σ 1) I B ∧ exclusive R (σ 1) A T ∧
      exclusive R (σ 2) I T ∧ exclusive R (σ 2) A B

/-- Integer version of the small-component dichotomy in GRSS Lemma 13.
Outside at most d vertices, all six cuts have the K₄ factorization colours.
The class order is I, A, B, T in the proof (red on IA and BT). -/
theorem small_components {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    {k d : ℕ} (hdk : d < k)
    (holes : ∀ x : V, (univ.filter fun y => x ≠ y ∧ ∀ i, ¬(R i).Adj x y).card ≤ d)
    (small : ∀ i r, (component (R i) r).card + k + 5*d ≤ Fintype.card V) :
    (∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) ∨
    FourBlocks R d d := by
  classical
  let score := fun z : V × Equiv.Perm (Fin 3) =>
    ((component (R (z.2 0)) z.1) ∪ (component (R (z.2 1)) z.1)).card
  obtain ⟨⟨r,σ⟩,_,hmax⟩ := exists_max_image univ score univ_nonempty
  let Q := fun j => R (σ j)
  let C := component (Q 0) r
  let D := component (Q 1) r
  have close (i : Fin 3) (x : V) (hx : x ∈ component (Q i) r) (y : V)
      (he : (Q i).Adj x y) : y ∈ component (Q i) r :=
    (mem_component ..).mpr (((mem_component ..).mp hx).trans he.reachable)
  have hr : (C ∩ D).Nonempty := ⟨r,mem_inter.mpr ⟨(mem_component ..).mpr .rfl,
    (mem_component ..).mpr .rfl⟩⟩
  have holesQ (x : V) : (univ.filter fun y => x ≠ y ∧ ∀ i, ¬(Q i).Adj x y).card ≤ d := by
    apply (card_le_card ?_).trans (holes x)
    intro y hy
    obtain ⟨_,hne,hn⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,hne,fun j => by simpa [Q] using hn (σ.symm j)⟩
  have same (i : Fin 3) (s : V) (hs : s ∈ component (Q i) r) :
      component (Q i) s = component (Q i) r := by
    ext x
    rw [mem_component,mem_component]
    have hrs := (mem_component ..).mp hs
    exact ⟨hrs.trans,hrs.symm.trans⟩
  have best (s) (hs : s ∈ C ∩ D) (K : Finset V)
      (hK : ∀ x, x ∈ K ↔ (Q 2).Reachable s x) :
      (C ∪ K).card ≤ (C ∪ D).card ∧ (D ∪ K).card ≤ (C ∪ D).card ∧ K.card + d < Fintype.card V := by
    have eK : K = component (Q 2) s := Finset.ext fun x => (hK x).trans (mem_component ..).symm
    rw [eK]
    have eC := same 0 s (mem_inter.mp hs).1
    have eD := same 1 s (mem_inter.mp hs).2
    have m₁ := hmax (s, (Equiv.swap (1 : Fin 3) 2).trans σ) (mem_univ _)
    have m₂ := hmax (s, (Equiv.swap (0 : Fin 3) 2).trans σ) (mem_univ _)
    have l₁ : (component (Q 0) s ∪ component (Q 2) s).card ≤ (C ∪ D).card := by
      simpa [score, Q, C, D, Equiv.swap_apply_def] using m₁
    have l₂ : (component (Q 2) s ∪ component (Q 1) s).card ≤ (C ∪ D).card := by
      simpa [score, Q, C, D, Equiv.swap_apply_def] using m₂
    have cap := small (σ 2) s
    change (component (Q 2) s).card + k + 5*d ≤ _ at cap
    rw [eC] at l₁
    rw [eD, union_comm (component (Q 2) s)] at l₂
    exact ⟨l₁,l₂, by omega⟩
  rcases component_pair_dichotomy Q C D hr (close 0) (close 1) hdk holesQ
    (small (σ 0) r) (small (σ 1) r) best with hm | hblocks
  · obtain ⟨M,hM,hk,hconn⟩ := hm
    exact Or.inl ⟨σ 2,M,hM,hk,hconn⟩
  right
  obtain ⟨K,ck,iK,ak,bk,hmiss,hA,hB,hT⟩ := hblocks
  let I := C ∩ D
  let A := C \ D
  let B := D \ C
  let T := (univ \ (C ∪ D)) ∩ K
  have covers : univ \ (I ∪ A ∪ B ∪ T) = (univ \ (C ∪ D)) \ K := by
    ext x
    simp only [I,A,B,T,mem_sdiff,mem_union,mem_inter,mem_univ,true_and]
    tauto
  have dis₁ : Disjoint I A := by
    apply Finset.disjoint_left.mpr
    exact fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  have dis₂ : Disjoint (I ∪ A) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hi | ha
    · exact (mem_sdiff.mp hy).2 (mem_inter.mp hi).1
    · exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hy).1
  have dis₃ : Disjoint (I ∪ A ∪ B) T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    have hn := (mem_sdiff.mp (mem_inter.mp ht).1).2
    rcases mem_union.mp hx with h | hb
    · rcases mem_union.mp h with hi | ha
      · exact hn (mem_union_left D (mem_inter.mp hi).1)
      · exact hn (mem_union_left D (mem_sdiff.mp ha).1)
    · exact hn (mem_union_right C (mem_sdiff.mp hb).1)
  refine ⟨σ,I,A,B,T,hr,hA,hB,hT,covers ▸ hmiss,dis₁,dis₂,dis₃,?_⟩
  have status (i : Fin 3) (X : Finset V) (cl : ∀ a ∈ X, ∀ b, (Q i).Adj a b → b ∈ X)
      {x y : V} (h : (Q i).Adj x y) : x ∈ X ↔ y ∈ X :=
    ⟨fun hx => cl x hx y h, fun hy => cl y hy x h.symm⟩
  have flagsI {x : V} (hx : x ∈ I) : x ∈ C ∧ x ∈ D ∧ x ∈ K :=
    ⟨(mem_inter.mp hx).1,(mem_inter.mp hx).2,iK hx⟩
  have flagsA {x : V} (hx : x ∈ A) : x ∈ C ∧ x ∉ D ∧ x ∉ K :=
    ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,Finset.disjoint_left.mp ak hx⟩
  have flagsB {x : V} (hx : x ∈ B) : x ∉ C ∧ x ∈ D ∧ x ∉ K :=
    ⟨(mem_sdiff.mp hx).2,(mem_sdiff.mp hx).1,Finset.disjoint_left.mp bk hx⟩
  have flagsT {x : V} (hx : x ∈ T) : x ∉ C ∧ x ∉ D ∧ x ∈ K := by
    obtain ⟨ho,hk⟩ := mem_inter.mp hx
    have hn := (mem_sdiff.mp ho).2
    exact ⟨fun hc => hn (mem_union_left D hc),fun hd => hn (mem_union_right C hd),hk⟩
  have force {i : Fin 3} {X Y : Finset V}
      (e : ∀ x ∈ X, ∀ y ∈ Y, ∀ j, (Q j).Adj x y → j = i) : exclusive R (σ i) X Y := by
    intro x hx y hy j h
    obtain ⟨u,rfl⟩ := σ.surjective j
    exact congrArg σ (e x hx y hy u h)
  have red {x y : V} (he : (Q 0).Adj x y) : x ∈ C ↔ y ∈ C := status 0 C (close 0) he
  have blue {x y : V} (he : (Q 1).Adj x y) : x ∈ D ↔ y ∈ D := status 1 D (close 1) he
  have green {x y : V} (he : (Q 2).Adj x y) : x ∈ K ↔ y ∈ K := status 2 K ck he
  refine ⟨force ?_,force ?_,force ?_,force ?_,force ?_,force ?_⟩ <;>
    intro x hx y hy j he
  all_goals
    first | obtain ⟨xc,xd,xk⟩ := flagsI hx | obtain ⟨xc,xd,xk⟩ := flagsA hx |
      obtain ⟨xc,xd,xk⟩ := flagsB hx
    first | obtain ⟨yc,yd,yk⟩ := flagsA hy | obtain ⟨yc,yd,yk⟩ := flagsB hy |
      obtain ⟨yc,yd,yk⟩ := flagsT hy
    fin_cases j <;> first | rfl | exact False.elim (by
      first | exact yc ((red he).mp xc) | exact xc ((red he).mpr yc) |
        exact yd ((blue he).mp xd) | exact xd ((blue he).mpr yd) |
        exact yk ((green he).mp xk) | exact xk ((green he).mpr yk))


/-- Delete at most s high-defect vertices from a graph in which the missing
ordered pairs are covered by an exception set of size below (s+1)(d+1). -/
theorem trim {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {s d : ℕ}
    (hE : E.card < (s+1)*(d+1)) :
    ∃ Z : Finset V, Fintype.card V ≤ Z.card + s ∧
      ∀ x ∈ Z, (E.filter fun xy => xy.1 = x).card ≤ d := by
  let Z := (univ : Finset V).filter fun x => (E.filter fun xy => xy.1 = x).card ≤ d
  refine ⟨Z,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have bound : (univ \ Z).card * (d+1) ≤ E.card := by
    calc
      _ = ∑ _ ∈ univ \ Z, (d+1) := by simp
      _ ≤ ∑ x ∈ univ \ Z, (E.filter fun xy => xy.1 = x).card := by
        apply sum_le_sum
        intro x hx
        exact Nat.lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      _ ≤ ∑ x : V, (E.filter fun xy => xy.1 = x).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = _ := by simpa using sum_card_fiberwise_eq_card_filter E univ Prod.fst
  have h := Nat.lt_of_mul_lt_mul_right (bound.trans_lt hE)
  have total : (univ \ Z).card + Z.card = Fintype.card V := by
    simpa using card_sdiff_add_card_eq_card (subset_univ Z)
  omega

/-- Push an exclusive four-block partition from an induced subgraph back
to the original graph, charging all deleted vertices to the exception set. -/
theorem FourBlocks.of_induce {V : Type*} [Fintype V] [DecidableEq V] (R : Fin 3 → SimpleGraph V)
    (Z : Finset V) {d exc s : ℕ} (hz : Fintype.card V ≤ Z.card + s)
    (h : FourBlocks (fun i => (R i).induce (Z : Set V)) d exc) : FourBlocks R d (exc+s) := by
  classical
  obtain ⟨σ,I,A,B,T,hI,hA,hB,hT,hmiss,dis₁,dis₂,dis₃,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  let f : Z ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have transport {i : Fin 3} {X Y : Finset Z}
      (e : exclusive (fun j => (R j).induce (Z : Set V)) i X Y) : exclusive R i (X.map f) (Y.map f) := by
    intro x hx y hy j hj
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact e u hu v hv j hj
  refine ⟨σ,I.map f,A.map f,B.map f,T.map f,hI.map,by simpa using hA,by simpa using hB,
    by simpa using hT,?_,(disjoint_map f).mpr dis₁,?_,?_,transport h₁,transport h₂,
    transport h₃,transport h₄,transport h₅,transport h₆⟩
  · have orig := card_sdiff_add_card_eq_card (subset_univ (I ∪ A ∪ B ∪ T))
    simp only [card_univ] at orig
    change (univ \ (I ∪ A ∪ B ∪ T)).card + (I ∪ A ∪ B ∪ T).card = Fintype.card (Z : Set V) at orig
    have hcard : Fintype.card (Z : Set V) = Z.card := Fintype.card_coe Z
    rw [← map_union, ← map_union, ← map_union,card_sdiff_of_subset (subset_univ _),card_map,card_univ]
    omega
  · rw [← map_union]; exact (disjoint_map f).mpr dis₂
  · rw [← map_union,← map_union]; exact (disjoint_map f).mpr dis₃

/-- Small-component stability with a global bound on the irregular pairs.
A vertex may have arbitrarily many irregular partners before the trimming step. -/
theorem small_components_of_few_missing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V))
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    {k d s : ℕ} (hdk : d < k) (hE : E.card < (s+1)*(d+1))
    (cap : ∀ i r, (component (R i) r).card + k + 5*d + s ≤ Fintype.card V) :
    (∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) ∨ FourBlocks R d (d+s) := by
  classical
  obtain ⟨Z,hsize,hrow⟩ := trim E hE
  let Q := fun i => (R i).induce (Z : Set V)
  have zpos : 0 < Z.card := by have := cap 0 (Classical.arbitrary V); omega
  have : Nonempty Z := Finset.Nonempty.coe_sort (card_pos.mp zpos)
  let emb (i : Fin 3) : Q i ↪g R i := Embedding.induce (Z : Set V)
  have qholes (x : Z) : (univ.filter fun y : Z => x ≠ y ∧ ∀ i, ¬(Q i).Adj x y).card ≤ d := by
    apply (Finset.card_le_card_of_injOn (t := E.filter fun xy => xy.1 = x.val)
      (fun y : Z => (x.val,y.val)) ?_ ?_).trans (hrow x.val x.property)
    · intro y hy
      obtain ⟨_,hne,hn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,rfl⟩
      by_contra h
      obtain ⟨i,hi⟩ := cover x.val y.val (fun he => hne (Subtype.ext he)) h
      exact hn i hi
    · exact ((Prod.mk_right_injective x.val).comp Subtype.val_injective).injOn
  have qcap (i : Fin 3) (x : Z) : (component (Q i) x).card + k + 5*d ≤ Fintype.card Z := by
    have le : (component (Q i) x).card ≤ (component (R i) x.val).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro y hy
      exact (mem_component ..).mpr (((mem_component ..).mp hy).map (emb i).toHom)
    have := cap i x.val
    rw [Fintype.card_coe]
    omega
  rcases small_components Q hdk qholes qcap with hm | hf
  · obtain ⟨i,M,hM,hn,hconn⟩ := hm
    refine Or.inl ⟨i,M.map (emb i).toHom,hM.map _ (emb i).injective,?_,?_⟩
    · exact (Set.ncard_image_of_injective (f := (emb i).toHom) M.verts (emb i).injective).trans hn
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (hconn x hx y hy).map (emb i).toHom
  · exact Or.inr (hf.of_induce R Z hsize)


/-- Two disjoint classes with an exclusive cut, both large enough to
absorb the missing pairs. -/
def OversizedCut {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) (k d : ℕ) : Prop :=
  ∃ (i : Fin 3) (X Y : Finset V), Disjoint X Y ∧ k+d ≤ X.card ∧ k+d ≤ Y.card ∧ exclusive R i X Y

/-- The two-large-classes subcase of the four-partition analysis. This
uses only a total exception bound, even if its pairs concentrate in a few rows. -/
theorem matching_of_oversized_cut {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V))
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    {k d : ℕ} (hdk : d < k) (hE : E.card < (d+1)*(d+1)) (hcut : OversizedCut R k d) :
    ∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v := by
  classical
  obtain ⟨i,X,Y,hXY,hX,hY,he⟩ := hcut
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (hxy : (x,y) ∉ E) : (R i).Adj x y := by
    obtain ⟨j,h⟩ := cover x y (hXY.forall_ne_finset hx hy) hxy
    exact he x hx y hy j h ▸ h
  have loss := cut_deficit (R i) X Y E cross
  have small := loss.trans_lt (hE.trans_le (Nat.mul_le_mul_right (d+1) (by omega : d+1 ≤ X.card-k+1)))
  let S := X.filter fun x => (Y.filter fun y => ¬(R i).Adj x y).card ≤ d
  have hS : k ≤ S.card := many_good (R i) X Y (by omega) small
  exact ⟨i,connected_cut_matching (R i) S Y (hXY.mono_left (filter_subset ..)) (by omega) hS hY
    (by omega) (fun _ hx => (mem_filter.mp hx).2)⟩


/-- Extend a matching inside one block using unused vertices and an exclusive
cut to another block (GRSS, Subcase 1.2). The internal matching need not
itself be connected. All the vertices reach a common anchor across the cut. -/
theorem extend_internal_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (hXY : Disjoint X Y)
    (M : G.Subgraph) (hM : M.IsMatching) (hin : M.verts ⊆ ↑X)
    {a b d : ℕ} (hsize : M.verts.ncard = 2*a) (hb : 0 < b)
    (hx : 2*a+b ≤ X.card) (hy : b+d ≤ Y.card) (hwide : 2*d < Y.card)
    (rows : ∀ x ∈ X, (Y.filter fun y => ¬G.Adj x y).card ≤ d) :
    ∃ N : G.Subgraph, M ≤ N ∧ N.IsMatching ∧ N.verts.ncard = 2*(a+b) ∧
      (∀ u ∈ N.verts, ∀ v ∈ N.verts, G.Reachable u v) := by
  classical
  let A := X \ M.verts.toFinset
  have sub : M.verts.toFinset ⊆ X := fun _ h => hin (Set.mem_toFinset.mp h)
  have size : M.verts.toFinset.card = 2*a := M.verts.ncard_eq_toFinset_card'.symm.trans hsize
  have remain : A.card + M.verts.toFinset.card = X.card := card_sdiff_add_card_eq_card sub
  obtain ⟨J,hJ,hj,conn,supp,r,hr,hrJ⟩ := connected_cut_matching_with_support G A Y
    (hXY.mono_left sdiff_subset) hb (by omega) hy hwide (fun x ha => rows x (mem_sdiff.mp ha).1)
  have dis : Disjoint M.verts J.verts := by
    apply Set.disjoint_left.mpr
    intro x hm hj
    rcases mem_union.mp (supp hj) with ha | hy
    · exact (mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr hm)
    · exact Finset.disjoint_left.mp hXY (hin hm) hy
  have hd : Disjoint M.support J.support := by rwa [hM.support_eq_verts,hJ.support_eq_verts]
  refine ⟨M ⊔ J,le_sup_left,hM.sup hJ hd,?_,?_⟩
  · rw [Subgraph.verts_sup,Set.ncard_union_eq dis,hsize,hj,Nat.mul_add]
  · have inside (x : V) (hm : x ∈ (M ⊔ J).verts) : G.Reachable x r := by
      rcases hm with h | h
      · obtain ⟨y,_,hxy,hry⟩ := common_neighbor G Y hwide (rows x (hin h)) (rows r (mem_sdiff.mp hr).1)
        exact hxy.reachable.trans hry.symm.reachable
      · exact conn x h r hrJ
    exact fun u hu v hv => (inside u hu).trans (inside v hv).symm

end Erdos556.ConnectedCuts
end

section
open Finset SimpleGraph

namespace Erdos556.StrongEndpoints

variable {V : Type*} [DecidableEq V]

private def ends (e : V × V) : Finset V := {e.1,e.2}
private def used (F : Finset (V × V)) : Finset V := F.biUnion ends

private def Packing (G : SimpleGraph V) (C : Finset V) (F : Finset (V × V)) : Prop :=
  (∀ e ∈ F, e.1 ∈ C ∧ e.2 ∈ C ∧ G.Adj e.1 e.2) ∧ (F : Set (V × V)).PairwiseDisjoint ends

private theorem add_edge {G : SimpleGraph V} {C : Finset V} {F : Finset (V × V)}
    (h : Packing G C F) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (he : G.Adj x y)
    (xf : x ∉ used F) (yf : y ∉ used F) :
    Packing G C (insert (x,y) F) ∧ (insert (x,y) F).card = F.card + 1 := by
  classical
  have ds (p : V × V) (hp : p ∈ F) : Disjoint (ends (x,y)) (ends p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hap
    have hu : a ∈ used F := mem_biUnion.mpr ⟨p,hp,hap⟩
    rcases (by simpa [ends] using ha : a = x ∨ a = y) with rfl | rfl
    · exact xf hu
    · exact yf hu
  have fresh : (x,y) ∉ F := fun hf => xf (mem_biUnion.mpr ⟨_,hf,by simp [ends]⟩)
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem fresh⟩
  · intro e he'
    rcases mem_insert.mp he' with rfl | hf
    · exact ⟨hx,hy,he⟩
    · exact h.1 e hf
  · intro e he' f hf' hne
    rcases mem_insert.mp he' with rfl | he'
    · rcases mem_insert.mp hf' with rfl | hf'
      · exact (hne rfl).elim
      · exact ds f hf'
    · rcases mem_insert.mp hf' with rfl | hf'
      · exact (ds e he').symm
      · exact h.2 he' hf' hne

/-- In a maximum packing the uncovered vertices are independent. For each
matched edge at least one endpoint has at most one neighbor among them. -/
private theorem local_exchange {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    {F : Finset (V × V)} (h : Packing G C F)
    (maximal : ∀ F', Packing G C F' → F'.card ≤ F.card) :
    let W := C \ used F
    (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) ∧ ∀ e ∈ F,
      (W.filter (G.Adj e.1)).card ≤ 1 ∨ (W.filter (G.Adj e.2)).card ≤ 1 := by
  classical
  let W := C \ used F
  constructor
  · intro x hx y hy hxy
    obtain ⟨xc,xf⟩ := mem_sdiff.mp hx
    obtain ⟨yc,yf⟩ := mem_sdiff.mp hy
    obtain ⟨hv,hh⟩ := add_edge h xc yc hxy xf yf
    have := maximal _ hv
    omega
  · rintro ⟨x,y⟩ he
    by_contra! hn
    obtain ⟨a,ha,a',ha',haa⟩ := one_lt_card.mp hn.1
    obtain ⟨b,hb,_,_,_⟩ := one_lt_card.mp hn.2
    have pick : ∃ u ∈ W, G.Adj x u ∧ u ≠ b := by
      by_cases hab : a = b
      · exact ⟨a',(mem_filter.mp ha').1,(mem_filter.mp ha').2,hab ▸ haa.symm⟩
      · exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,hab⟩
    obtain ⟨a,ha,hxa,hab⟩ := pick
    obtain ⟨hbW,hyb⟩ := mem_filter.mp hb
    obtain ⟨xc,yc,hxy⟩ := h.1 _ he
    let D := F.erase (x,y)
    have sub : D ⊆ F := erase_subset ..
    have hv : Packing G C D := ⟨fun e he => h.1 e (sub he),fun _ hp _ hq hne => h.2 (sub hp) (sub hq) hne⟩
    have fresh {v : V} (hv : v ∈ ends (x,y)) : v ∉ used D := by
      intro hu
      obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hu
      obtain ⟨hne,hp⟩ := mem_erase.mp hp
      exact Finset.disjoint_left.mp (h.2 he hp hne.symm) hv hvp
    have monot : used D ⊆ used F := fun v hv => by
      obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨p,sub hp,hvp⟩
    have xf := fresh (v := x) (by simp [ends])
    have yf := fresh (v := y) (by simp [ends])
    have au := (mem_sdiff.mp ha).2
    have bu := (mem_sdiff.mp hbW).2
    obtain ⟨h₁,n₁⟩ := add_edge hv xc (mem_sdiff.mp ha).1 hxa xf (fun hm => au (monot hm))
    have yu : y ∈ used F := mem_biUnion.mpr ⟨_,he,by simp [ends]⟩
    have xu : x ∈ used F := mem_biUnion.mpr ⟨_,he,by simp [ends]⟩
    have fy : y ∉ used (insert (x,a) D) := by
      simp [used,ends,hxy.ne.symm,show y ≠ a from fun h => au (h ▸ yu)] at yf ⊢
      exact yf
    have fb : b ∉ used (insert (x,a) D) := by
      have bd : b ∉ used D := fun hm => bu (monot hm)
      simpa [used,ends,show b ≠ x from fun h => bu (h ▸ xu),hab.symm] using bd
    obtain ⟨h₂,n₂⟩ := add_edge h₁ yc (mem_sdiff.mp hbW).1 hyb fy fb
    have n₀ : D.card+1 = F.card := card_erase_add_one he
    have := maximal _ h₂
    omega


private theorem packing_subgraph {G : SimpleGraph V} {C : Finset V} {F : Finset (V × V)}
    (valid : Packing G C F) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = ↑(used F) ∧ used F ⊆ C := by
  classical
  let edge := fun e : F => G.subgraphOfAdj (valid.1 e.val e.property).2.2
  have matchEdge (e : F) : (edge e).IsMatching := Subgraph.IsMatching.subgraphOfAdj _
  have vertsEdge (e : F) : (edge e).verts = (ends e.val : Set V) := by
    ext x; simp [edge,subgraphOfAdj_verts,ends]
  let M := ⨆ e : F, edge e
  have matchM : M.IsMatching := by
    apply Subgraph.IsMatching.iSup matchEdge
    intro i j hij
    rw [(matchEdge i).support_eq_verts,(matchEdge j).support_eq_verts,vertsEdge,vertsEdge]
    exact_mod_cast valid.2 i.property j.property (fun h => hij (Subtype.ext h))
  have vertsM : M.verts = ↑(used F) := by
    ext x
    simp [M,Subgraph.verts_iSup,vertsEdge,used]
  have sub : used F ⊆ C := by
    intro x hx
    obtain ⟨e,he,hm⟩ := mem_biUnion.mp hx
    rcases (by simpa [ends] using hm : x = e.1 ∨ x = e.2) with rfl | rfl
    · exact (valid.1 e he).1
    · exact (valid.1 e he).2.1
  exact ⟨M,matchM,vertsM,sub⟩

/-- Split a vertex set into the two ends of a maximum matching and the
unmatched set. We orient each edge toward a strong endpoint: it has at most
one neighbor among the unmatched vertices (GRSS, Lemma 8). -/
theorem strong_endpoints [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    ∃ (S T W : Finset V) (M : G.Subgraph), C = S ∪ T ∪ W ∧
      Disjoint S T ∧ Disjoint (S ∪ T) W ∧ S.card = T.card ∧
      M.IsMatching ∧ M.verts = ↑(S ∪ T) ∧ M.verts.ncard = 2*S.card ∧
      (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) ∧ ∀ x ∈ S, (W.filter (G.Adj x)).card ≤ 1 := by
  classical
  let pool := (univ : Finset (Finset (V × V))).filter (Packing G C)
  have empty : (∅ : Finset (V × V)) ∈ pool := by simp [pool,Packing]
  obtain ⟨F,hf,hmax⟩ := exists_max_image pool Finset.card ⟨_,empty⟩
  have valid := (mem_filter.mp hf).2
  let W := C \ used F
  obtain ⟨hW,strong⟩ := local_exchange valid (fun F' h => hmax F' (mem_filter.mpr ⟨mem_univ _,h⟩))
  let sel := fun e : V × V => if (W.filter (G.Adj e.1)).card ≤ 1 then e.1 else e.2
  let opp := fun e : V × V => if (W.filter (G.Adj e.1)).card ≤ 1 then e.2 else e.1
  have selmem (e : V × V) : sel e ∈ ends e := by dsimp [sel]; split <;> simp [ends]
  have oppmem (e : V × V) : opp e ∈ ends e := by dsimp [opp]; split <;> simp [ends]
  have inj (f : V × V → V) (h : ∀ e, f e ∈ ends e) : Set.InjOn f F := by
    intro e he p hp eq
    by_contra ne
    exact Finset.disjoint_left.mp (valid.2 he hp ne) (h e) (eq ▸ h p)
  let S := F.image sel
  let T := F.image opp
  have sk : S.card = F.card := card_image_of_injOn (inj sel selmem)
  have tk : T.card = F.card := card_image_of_injOn (inj opp oppmem)
  have dST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp hy
    by_cases han : e = p
    · subst p
      have hne := (valid.1 e he).2.2.ne
      dsimp [sel,opp] at eq
      split at eq <;> simp_all
    · exact Finset.disjoint_left.mp (valid.2 he hp han) (selmem e) (eq ▸ oppmem p)
  have usedEq : used F = S ∪ T := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,hm⟩ := mem_biUnion.mp hx
      have pair : x = sel e ∨ x = opp e := by
        rcases (by simpa [ends] using hm : x = e.1 ∨ x = e.2) with rfl | rfl <;>
          dsimp [sel,opp] <;> split <;> simp
      rcases pair with rfl | rfl
      · exact mem_union_left T (mem_image_of_mem _ he)
      · exact mem_union_right S (mem_image_of_mem _ he)
    · intro hx
      rcases mem_union.mp hx with hs | ht
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hs
        exact mem_biUnion.mpr ⟨e,he,selmem e⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        exact mem_biUnion.mpr ⟨e,he,oppmem e⟩
  obtain ⟨M,matchM,vu,sub⟩ := packing_subgraph valid
  have vertsM : M.verts = ↑(S ∪ T) := by rwa [←usedEq]
  refine ⟨S,T,W,M,?_,dST,?_,sk.trans tk.symm,matchM,vertsM,?_,hW,?_⟩
  · rw [←usedEq]; exact (union_sdiff_of_subset sub).symm
  · rw [←usedEq]; exact disjoint_sdiff
  · rw [vertsM,Set.ncard_coe_finset,card_union_of_disjoint dST,sk,tk,two_mul]
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    dsimp [sel]; split
    · assumption
    · exact (strong e he).resolve_left (by assumption)

/-- The large-component branch when all connected matchings have fewer than k edges.
S and T have one vertex per edge of a largest matching, and W consists of the
unmatched vertices. -/
def IsSplit (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (k : ℕ)
    (S T W : Finset V) : Prop :=
    C = S ∪ T ∪ W ∧ Disjoint S T ∧ Disjoint (S ∪ T) W ∧
    S.card = T.card ∧ S.card < k ∧ C.card = 2*S.card + W.card ∧
    (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) ∧ ∀ x ∈ S, (W.filter (G.Adj x)).card ≤ 1

def SparseSplit (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (k : ℕ) : Prop :=
  ∃ S T W : Finset V, IsSplit G C k S T W

/-- Every component either supplies a matching of the required size in a
single component or admits the strong-endpoint decomposition. -/
theorem component_matching_or_split [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (k : ℕ) :
    (∃ M : G.Subgraph, M.IsMatching ∧ 2*k ≤ M.verts.ncard ∧
      ∀ x ∈ M.verts, ∀ y ∈ M.verts, G.Reachable x y) ∨
    SparseSplit G (ConnectedCuts.component G r) k := by
  let C := ConnectedCuts.component G r
  obtain ⟨S,T,W,M,hC,hst,hw,heq,hM,hv,hcard,ind,rows⟩ := strong_endpoints G C
  by_cases hs : k ≤ S.card
  · refine Or.inl ⟨M,hM,by omega,?_⟩
    have reach (x : V) (hx : x ∈ M.verts) : G.Reachable r x := by
      rw [hv] at hx
      exact (ConnectedCuts.mem_component G r x).mp (show x ∈ C from hC ▸ mem_union_left W hx)
    exact fun x hx y hy => (reach x hx).symm.trans (reach y hy)
  · refine Or.inr ⟨S,T,W,hC,hst,hw,heq,by omega,?_,ind,rows⟩
    change C.card = 2*S.card + W.card
    rw [hC,card_union_of_disjoint hw,card_union_of_disjoint hst,← heq,two_mul]


/-- A sufficiently edge-rich block contains an internal matching of the
specified size. Edges here are counted as ordered pairs. -/
theorem matching_in_block [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (a : ℕ) (edges : 4*(a-1)*X.card < (G.interedges X X).card) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ ↑X ∧ M.verts.ncard = 2*a := by
  classical
  let pool := (univ : Finset (V × V)).filter (fun e => e.1 ∈ X ∧ e.2 ∈ X ∧ G.Adj e.1 e.2)
  let packs := pool.powerset.filter (Packing G X)
  obtain ⟨F,hf,hmax⟩ := exists_max_image packs Finset.card (show packs.Nonempty from
    ⟨∅,by simp [packs,Packing]⟩)
  have hv := (mem_filter.mp hf).2
  have maximal (J : Finset (V × V)) (hp : Packing G X J) : J.card ≤ F.card := by
    apply hmax
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (fun e he => mem_filter.mpr ⟨mem_univ _,hp.1 e he⟩), hp⟩
  have free := (local_exchange hv maximal).1
  have used_count (F' : Finset (V × V)) (v : Packing G X F') : (used F').card = 2*F'.card := by
    rw [used,card_biUnion v.2]
    calc
      _ = ∑ _p ∈ F', (2:ℕ) := sum_congr rfl fun p hp => by simp [ends,(v.1 p hp).2.2.ne]
      _ = _ := by simp [Nat.mul_comm]
  have edge_cover : G.interedges X X ⊆ ((used F) ×ˢ X) ∪ (X ×ˢ (used F)) := by
    intro e he
    obtain ⟨hx,hy,adj⟩ := G.mem_interedges_iff.mp he
    by_cases h₁ : e.1 ∈ used F
    · exact mem_union_left _ (mem_product.mpr ⟨h₁,hy⟩)
    by_cases h₂ : e.2 ∈ used F
    · exact mem_union_right _ (mem_product.mpr ⟨hx,h₂⟩)
    exact (free _ (mem_sdiff.mpr ⟨hx,h₁⟩) _ (mem_sdiff.mpr ⟨hy,h₂⟩) adj).elim
  have ecount := (card_le_card edge_cover).trans (card_union_le _ _)
  rw [card_product,card_product,used_count F hv] at ecount
  have enough : a ≤ F.card := by
    by_contra! h
    have l : F.card ≤ a-1 := by omega
    have upper : (2*F.card)*X.card + X.card*(2*F.card) ≤ 4*(a-1)*X.card := by
      calc
        _ = 4*F.card*X.card := by ring
        _ ≤ _ := by gcongr
    exact (not_lt_of_ge (ecount.trans upper)) edges
  obtain ⟨J,hJF,hJ⟩ := exists_subset_card_eq enough
  have valid : Packing G X J := ⟨fun e he => hv.1 e (hJF he),fun _ he _ hf hne => hv.2 (hJF he) (hJF hf) hne⟩
  obtain ⟨M,hM,hvM,hin⟩ := packing_subgraph valid
  exact ⟨M,hM,fun x hx => hin (by rwa [hvM] at hx),by rw [hvM,Set.ncard_coe_finset,used_count J valid,hJ]⟩

/-- If one colour is dense inside X as well as across X,Y, a matching
entirely within X can be extended across the cut to the target size.
Contrapositively this bounds the internal density of the cross colour. -/
theorem matching_from_internal_density [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (hXY : Disjoint X Y) {a b d : ℕ} (hb : 0 < b)
    (hx : 2*a+b ≤ X.card) (hy : b+d ≤ Y.card) (hwide : 2*d < Y.card)
    (rows : ∀ x ∈ X, (Y.filter fun y => ¬G.Adj x y).card ≤ d)
    (edges : 4*(a-1)*X.card < (G.interedges X X).card) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts.ncard = 2*(a+b) ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, G.Reachable u v := by
  obtain ⟨M,hM,hin,hn⟩ := matching_in_block G X a edges
  obtain ⟨N,_,hN,hn',hc⟩ := ConnectedCuts.extend_internal_matching G X Y hXY M hM hin hn hb hx hy hwide rows
  exact ⟨N,hN,hn',hc⟩


/-- Internal ordered-edge bound for an exclusively coloured cut, allowing
arbitrary concentration of the missing ordered pairs before cleaning X. -/
theorem matching_from_exclusive_density [Fintype V] (R : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V)) (i : Fin 3)
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ j, (R j).Adj x y)
    (X Y : Finset V) (hXY : Disjoint X Y) (hex : ConnectedCuts.exclusive R i X Y)
    {a b d : ℕ} (hE : E.card < (d+1)*(d+1)) (hb : 0 < b)
    (hx : 2*a+b+d ≤ X.card) (hy : b+d ≤ Y.card) (hwide : 2*d < Y.card)
    (edges : (4*(a-1)+2*d)*X.card < ((R i).interedges X X).card) :
    ∃ N : (R i).Subgraph, N.IsMatching ∧ N.verts.ncard = 2*(a+b) ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v := by
  classical
  let G := R i
  let S := X.filter fun x => (Y.filter fun y => ¬G.Adj x y).card ≤ d
  have sub : S ⊆ X := filter_subset ..
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (hxy : (x,y) ∉ E) : G.Adj x y := by
    obtain ⟨j,hj⟩ := cover x y (hXY.forall_ne_finset hx hy) hxy
    change (R i).Adj x y
    exact hex x hx y hy j hj ▸ hj
  have loss := ConnectedCuts.cut_deficit G X Y E cross
  have dx : d ≤ X.card := by omega
  have good : X.card - d ≤ S.card := by
    apply ConnectedCuts.many_good G X Y (Nat.sub_le ..)
    have eq : X.card - (X.card - d) = d := by omega
    rw [eq]
    exact loss.trans_lt hE
  have cut := card_sdiff_add_card_eq_card sub
  let bad := X \ S
  have badSize : bad.card ≤ d := by change (X \ S).card ≤ d; omega
  have incl : G.interedges X X ⊆ G.interedges S S ∪ ((bad ×ˢ X) ∪ (X ×ˢ bad)) := by
    intro z hz
    obtain ⟨lx,rx,had⟩ := G.mem_interedges_iff.mp hz
    by_cases l : z.1 ∈ S
    · by_cases r : z.2 ∈ S
      · exact mem_union_left _ (G.mem_interedges_iff.mpr ⟨l,r,had⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨lx,mem_sdiff.mpr ⟨rx,r⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨lx,l⟩,rx⟩))
  have edgeLoss : (G.interedges X X).card ≤ (G.interedges S S).card + 2*d*X.card := by
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (card_union_le _ _) _
      _ = (G.interedges S S).card + 2*bad.card*X.card := by rw [card_product,card_product]; ring
      _ ≤ _ := by gcongr
  have eS : 4*(a-1)*S.card < (G.interedges S S).card := by
    have h := edges
    change (4*(a-1)+2*d)*X.card < (G.interedges X X).card at h
    rw [Nat.add_mul] at h
    have lt : 4*(a-1)*X.card < (G.interedges S S).card := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sub)) lt
  exact matching_from_internal_density G S Y (hXY.mono_left sub) hb (by omega) hy hwide
    (fun _ hs => (mem_filter.mp hs).2) eS

end Erdos556.StrongEndpoints
end

section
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
end

section
open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.StrongEndpoints
open CommonPartition

namespace Erdos556.ReducedCases

/-- The independent unmatched set is nearly spanned by another colour. -/
def OtherColourSplit {V : Type*} [Fintype V] [DecidableEq V] (R : Fin 3 → SimpleGraph V)
    (i : Fin 3) (r : V) (k b : ℕ) : Prop := by
  classical
  exact ∃ S T W : Finset V, IsSplit (R i) (component (R i) r) k S T W ∧
    (W.Nonempty → ∃ j ≠ i, ∃ u ∈ W, W.card ≤ (W ∩ component (R j) u).card + 3*b)

theorem other_colour_split {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V))
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ j, (R j).Adj x y)
    {k b : ℕ} (hE : E.card < (b+1)*(b+1)) {i : Fin 3} {r : V}
    (h : SparseSplit (R i) (component (R i) r) k) : OtherColourSplit R i r k b := by
  classical
  obtain ⟨S,T,W,hs⟩ := h
  have splitWith (dec : DecidableRel (R i).Adj) : @IsSplit V _ (R i) dec (component (R i) r) k S T W := by
    rw [Subsingleton.elim dec (‹∀ j, DecidableRel (R j).Adj› i)]
    exact hs
  refine ⟨S,T,W,splitWith _,?_⟩
  intro hw
  let σ := Equiv.swap (0 : Fin 3) i
  have hzero : σ 0 = i := Equiv.swap_apply_left ..
  have wcover (x) (hx : x ∈ W) (y) (hy : y ∈ W) (hne : x ≠ y) (hxy : (x,y) ∉ E) :
      (R (σ 1)).Adj x y ∨ (R (σ 2)).Adj x y := by
    obtain ⟨j,hj⟩ := cover x y hne hxy
    obtain ⟨a,rfl⟩ := σ.surjective j
    fin_cases a
    · have ind := hs.2.2.2.2.2.2.1 x hx y hy
      exact (ind (hzero ▸ (show (R (σ 0)).Adj x y from hj))).elim
    · exact Or.inl hj
    · exact Or.inr hj
  obtain ⟨u,hu,h₁ | h₂⟩ := TwoColour.almost_spanning_of_few_missing (R (σ 1)) (R (σ 2))
    W hw E hE wcover
  · exact ⟨σ 1,fun eq => (by decide : (1 : Fin 3) ≠ 0) (σ.injective (eq.trans hzero.symm)),u,hu,by omega⟩
  · exact ⟨σ 2,fun eq => (by decide : (2 : Fin 3) ≠ 0) (σ.injective (eq.trans hzero.symm)),u,hu,by omega⟩

/-- A cycle-free host bounds the internal density of the cut colour in
each large class. This inequality can be applied twice to force the third
colour to dominate within the largest class in the tiny-class case. -/
def InternalBound {V : Type*} [Fintype V] [DecidableEq V] (R : Fin 3 → SimpleGraph V)
    (k d : ℕ) : Prop := by
  classical
  exact ∀ (i : Fin 3) (X Y : Finset V) (a b : ℕ), Disjoint X Y → exclusive R i X Y →
    a+b = k → 0 < b → 2*a+b+d ≤ X.card → b+d ≤ Y.card → 2*d < Y.card →
    ((R i).interedges X X).card ≤ (4*(a-1)+2*d)*X.card

/-- The same three-colour regularity data as in the stability step of the reduction. -/
def Joint {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] (P : Finpartition (univ : Finset V)) (η : ℝ) : Prop :=
  ∃ E ⊆ P.parts.offDiag, (E.card : ℝ) ≤ P.parts.offDiag.card * η ∧
    ∀ xy ∈ P.parts.offDiag, xy ∉ E → (∀ i, (c i).IsUniform η xy.1 xy.2) ∧
      ∃ i, (1/3 : ℚ) ≤ (c i).edgeDensity xy.1 xy.2

/-- The global missing ordered pairs and the absence of a threshold matching
on a partition returned in the cycle-free branch. -/
def Evidence {I : Type*} [Fintype I] [DecidableEq I] (R : Fin 3 → SimpleGraph I) (k b : ℕ) : Prop :=
  (∃ E : Finset (I × I), E.card < (b+1)*(b+1) ∧
    ∀ u v, u ≠ v → (u,v) ∉ E → ∃ i, (R i).Adj u v) ∧
  ∀ i (M : (R i).Subgraph), M.IsMatching → 2*k ≤ M.verts.ncard →
    (∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) → False

/-- On an arbitrary bounded regular partition the large connected matching
already gives a cycle in the host. The two remaining alternatives are a large
monochromatic component and four blocks with the six exclusive cuts of the K₄ factorization. -/
theorem cases_of_partition_with_evidence (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) (hd₁ : d ≤ 1/3) :
    ∃ η₀ > (0 : ℝ), ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj]
      (P : Finpartition (univ : Finset (Fin (4*m)))) (η : ℝ) (k b : ℕ)
      (e : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition → P.parts.card ≤ B → η ≤ η₀ → Joint c P η →
      (P.parts.offDiag.card : ℝ)*η < ((b : ℝ)+1)^2 → b < k →
      (1/4 + γ) * P.parts.card ≤ (k : ℝ) →
      let R := palette c (fun j => (e j).val) η d
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨
      ((∃ i u, P.parts.card < (component (R i) u).card + k + 6*b ∧
        OtherColourSplit R i u k b) ∨ FourBlocks R b (b+b)) ∧
        ¬OversizedCut R k b ∧ InternalBound R k b ∧ Evidence R k b := by
  classical
  obtain ⟨δ,hδ,hδ₁,room⟩ := matching_room γ hγ
  obtain ⟨η₀,hη₀,hemb⟩ := connected_matching_embedding d δ hd hδ hδ₁
  choose cut emb using hemb
  refine ⟨η₀,hη₀,?_⟩
  intro B
  let K := (range (B+1)).sup cut
  filter_upwards [room B, eventually_ge_atTop (max 2 (K*B))] with m hroom hm
  intro c _ P η k b e hp hB hη hJ herr hbk hk
  let t := P.parts.card
  let p := fun j => (e j).val
  let R := palette c p η d
  have pi : Function.Injective p := Subtype.val_injective.comp e.injective
  let v₀ : Fin (4*m) := ⟨0,by omega⟩
  have ht : 0 < t := Finset.card_pos.mpr ⟨P.part v₀,P.part_mem.mpr (mem_univ _)⟩
  have : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  obtain ⟨E,_,hcard,hgood⟩ := hJ
  let exc := (univ : Finset (Fin t × Fin t)).filter (fun xy => (p xy.1,p xy.2) ∈ E)
  have einj : Function.Injective (fun xy : Fin t × Fin t => (p xy.1,p xy.2)) :=
    fun x y h => Prod.ext (pi (congrArg Prod.fst h)) (pi (congrArg Prod.snd h))
  have excCard : exc.card ≤ E.card := card_le_card_of_injOn _ (fun _ hx => (mem_filter.mp hx).2) einj.injOn
  have bound : exc.card < (b+1)*(b+1) := by
    have : (E.card : ℝ) < (b+1 : ℝ)*(b+1 : ℝ) := by simpa [sq] using hcard.trans_lt herr
    exact lt_of_le_of_lt excCard (by exact_mod_cast this)
  have cover (u v : Fin t) (hne : u ≠ v) (hE : (u,v) ∉ exc) : ∃ i, (R i).Adj u v := by
    have hpair : (p u,p v) ∈ P.parts.offDiag :=
      mem_offDiag.mpr ⟨(e u).property,(e v).property,pi.ne hne⟩
    obtain ⟨i,he⟩ := palette_cover c hd₁ P hgood _ hpair (fun h => hE (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact ⟨i,hne,he.2⟩
  have cycle_of_matching {i : Fin 3} (M : (R i).Subgraph) (hM : M.IsMatching)
      (hn : 2*k ≤ M.verts.ncard) (hconn : ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) :
      ∃ i, cycleGraph (2*m) ⊑ c i := by
    let w := (4*m)/t
    have hKt : cut t ≤ K := Finset.le_sup (f := cut) (mem_range.mpr (by omega : t < B+1))
    have hw : cut t ≤ w := (Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_le_mul hKt hB).trans (by omega))
    refine ⟨i,emb t _ _ w k (c i) p (R i) M (even_two_mul m) (by omega) (by omega) hw
      (by simpa using hroom t k ht hB hk) ?_ ?_ ?_ hM hn hconn⟩
    · intro u v huv
      exact P.disjoint (e u).property (e v).property (pi.ne huv)
    · intro u
      exact ⟨by simpa [w,t,p] using hp.average_le_card_part (e u).property,
        by simpa [w,t,p] using hp.card_part_le_average_add_one (e u).property⟩
    · intro u v huv
      exact ⟨(huv.2.1 i).mono hη,huv.2.2⟩
  change (∃ i, cycleGraph (2*m) ⊑ c i) ∨
    ((∃ i u, t < (component (R i) u).card + k + 6*b ∧
        OtherColourSplit R i u k b) ∨ FourBlocks R b (b+b)) ∧ ¬OversizedCut R k b ∧ InternalBound R k b ∧ Evidence R k b
  by_cases cyc : ∃ i, cycleGraph (2*m) ⊑ c i
  · exact Or.inl cyc
  have ev : Evidence R k b := ⟨⟨exc,bound,cover⟩,fun _ M hm hn con => cyc (cycle_of_matching M hm hn con)⟩
  by_cases hugeCut : OversizedCut R k b
  · obtain ⟨i,M,hM,hn,hconn⟩ := matching_of_oversized_cut R exc cover hbk bound hugeCut
    exact Or.inl (cycle_of_matching M hM hn.ge hconn)
  by_cases intBound : InternalBound R k b
  swap
  · unfold InternalBound at intBound
    push Not at intBound
    obtain ⟨i,X,Y,a,c',hdis,hex,hk',hpos,hx,hy,hwide,edges⟩ := intBound
    obtain ⟨M,hM,hn,hconn⟩ := matching_from_exclusive_density R exc i cover X Y hdis hex bound hpos hx hy hwide edges
    exact Or.inl (cycle_of_matching M hM (hk' ▸ hn.ge) hconn)
  by_cases big : ∃ i u, t < (component (R i) u).card + k + 6*b
  · obtain ⟨i,u,hu⟩ := big
    rcases component_matching_or_split (R i) u k with hmch | hs
    · obtain ⟨M,hM,hn,hconn⟩ := hmch
      exact Or.inl (cycle_of_matching M hM hn hconn)
    · exact Or.inr ⟨Or.inl ⟨i,u,hu,other_colour_split R exc cover bound hs⟩,hugeCut,intBound,ev⟩
  have cap (i) (u : Fin t) : (component (R i) u).card + k + 5*b + b ≤ Fintype.card (Fin t) := by
    have h := not_lt.mp (fun hc => big ⟨i,u,hc⟩)
    simp only [Fintype.card_fin]
    omega
  rcases small_components_of_few_missing R exc cover hbk bound cap with hmch | hf
  · obtain ⟨i,M,hM,hn,hconn⟩ := hmch
    exact Or.inl (cycle_of_matching M hM hn.ge hconn)
  · exact Or.inr ⟨Or.inr hf,hugeCut,intBound,ev⟩


/-- Every sufficiently large three-coloured K_(4m) has a bounded common
regular partition on which the classification has just these two residual
cases if there is no monochromatic C_(2m). The precision ξ and the
matching surplus γ can be chosen arbitrarily small. -/
theorem three_colour_cases_with_evidence (γ ξ d : ℝ) (hξ : 0 < ξ) (hξγ : ξ ≤ γ)
    (hd : 0 < d) (hd₁ : d ≤ 1/3) :
    ∃ η > (0 : ℝ), η ≤ ξ^2 ∧ ∀ L : ℕ, ∃ B : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj],
      (⊤ : SimpleGraph (Fin (4*m))).IsEdgeColouring c →
      ∃ (P : Finpartition (univ : Finset (Fin (4*m)))) (e : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition ∧ L ≤ P.parts.card ∧ P.parts.card ≤ B ∧ Joint c P η ∧
      let t := P.parts.card
      let k := ⌈(1/4 + γ) * t⌉₊
      let b := ⌈ξ * t⌉₊
      let R := palette c (fun u => (e u).val) η d
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨
      ((∃ i u, t < (component (R i) u).card + k + 6*b ∧
        OtherColourSplit R i u k b) ∨ FourBlocks R b (b+b)) ∧
        ¬OversizedCut R k b ∧ InternalBound R k b ∧ Evidence R k b := by
  classical
  have hγ := hξ.trans_le hξγ
  obtain ⟨η₀,hη₀,hcases⟩ := cases_of_partition_with_evidence γ d hγ hd hd₁
  let ε := min 1 (min η₀ (ξ^2) / 2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos (lt_min hη₀ (sq_pos_of_pos hξ)))
  have hmin : 2*ε ≤ min η₀ (ξ^2) := by linarith [min_le_right (1:ℝ) (min η₀ (ξ^2)/2)]
  have hprec := hmin.trans (min_le_right η₀ (ξ^2))
  refine ⟨2*ε,by positivity,hprec,?_⟩
  intro L
  obtain ⟨B,common⟩ := simultaneous_equipartition.{0} ε hε (min_le_left ..) (max L 8)
  refine ⟨B,?_⟩
  filter_upwards [hcases B,eventually_ge_atTop B] with m hcM hm
  intro c _ hc
  obtain ⟨P,hp,hlo,hhi,hr,hg⟩ := common (c 0) (c 1) (by simp only [Fintype.card_fin]; omega)
  let t := P.parts.card
  let e : Fin t ≃ P.parts := (Finset.equivFin P.parts).symm
  let k := ⌈(1/4+γ)*(t : ℝ)⌉₊
  let b := ⌈ξ*(t : ℝ)⌉₊
  have hj : Joint c P (2*ε) := joint_pairs c hc P hr hg
  refine ⟨P,e,hp,(le_max_left ..).trans hlo,hhi,hj,?_⟩
  have ht : (8:ℝ) ≤ t := by exact_mod_cast (show 8 ≤ t from (le_max_right ..).trans hlo)
  have hb : ξ*t ≤ (b : ℝ) := Nat.le_ceil _
  have hb' : (b : ℝ) < ξ*t+1 := Nat.ceil_lt_add_one (by positivity)
  have hk : (1/4+γ)*t ≤ (k : ℝ) := Nat.le_ceil _
  have hbk : b < k := by
    have hmul := mul_le_mul_of_nonneg_right hξγ (by positivity : 0 ≤ (t:ℝ))
    exact_mod_cast (show (b:ℝ) < k by linarith)
  have nd : (P.parts.offDiag.card : ℝ) ≤ (t : ℝ)^2 := by
    exact_mod_cast (show P.parts.offDiag.card ≤ t^2 by rw [Finset.offDiag_card]; simp [t,sq])
  have herr : (P.parts.offDiag.card : ℝ)*(2*ε) < ((b:ℝ)+1)^2 := by
    calc
      _ ≤ (t:ℝ)^2 * ξ^2 := mul_le_mul nd hprec (by positivity) (by positivity)
      _ = (ξ*t)^2 := by ring
      _ ≤ (b:ℝ)^2 := by gcongr
      _ < _ := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
  exact hcM c P (2*ε) k b e hp hhi (hmin.trans (min_le_left ..)) hj herr hbk hk

end Erdos556.ReducedCases
end

section
open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases

namespace Erdos556.ThreeBlock

/-- A cross-colour attached to the large class X through Y has few edges
inside X when the target matching cannot be extended through Y. -/
structure Attachment {I : Type*} [Fintype I] [DecidableEq I]
    (R : Fin 3 → SimpleGraph I) (i : Fin 3) (X Y : Finset I) (k d a : ℕ) : Prop where
  disjoint : Disjoint X Y
  pure : exclusive R i X Y
  room : a < k ∧ 2*a+(k-a)+d ≤ X.card ∧ (k-a)+d ≤ Y.card ∧ 2*d < Y.card

/-- Split X in two. Almost every pair across the split carries exclusively
the third colour if the other two colours have few internal edges.
The estimate uses ordered pairs and does not charge the diagonal. -/
theorem split_exceptions {I : Type*} [Fintype I] [DecidableEq I]
    (R : Fin 3 → SimpleGraph I) [∀ i, DecidableRel (R i).Adj]
    (E : Finset (I × I)) (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    (σ : Equiv.Perm (Fin 3)) (A B X : Finset I) (hAB : Disjoint A B) (hA : A ⊆ X) (hB : B ⊆ X)
    {m₁ m₂ : ℕ} (h₁ : ((R (σ 1)).interedges X X).card ≤ m₁)
    (h₂ : ((R (σ 2)).interedges X X).card ≤ m₂) :
    ∃ F ⊆ A ×ˢ B, F.card ≤ E.card + m₁ + m₂ ∧
      ∀ xy ∈ A ×ˢ B, xy ∉ F → (R (σ 0)).Adj xy.1 xy.2 ∧
        ∀ j, j ≠ σ 0 → ¬(R j).Adj xy.1 xy.2 := by
  classical
  let D := E ∪ (R (σ 1)).interedges X X ∪ (R (σ 2)).interedges X X
  refine ⟨(A ×ˢ B) ∩ D,inter_subset_left,?_,?_⟩
  · have le := (card_le_card (inter_subset_right (s₁ := A ×ˢ B) (s₂ := D))).trans (card_union_le _ _)
    have le' := card_union_le E ((R (σ 1)).interedges X X)
    omega
  · intro xy hxy hf
    have hD : xy ∉ D := fun h => hf (mem_inter.mpr ⟨hxy,h⟩)
    obtain ⟨ha,hb⟩ := mem_product.mp hxy
    have hnE : xy ∉ E := fun h => hD (mem_union_left _ (mem_union_left _ h))
    have no₁ : ¬(R (σ 1)).Adj xy.1 xy.2 := fun h => hD (mem_union_left _ (mem_union_right _
      ((R (σ 1)).mem_interedges_iff.mpr ⟨hA ha,hB hb,h⟩)))
    have no₂ : ¬(R (σ 2)).Adj xy.1 xy.2 := fun h => hD (mem_union_right _
      ((R (σ 2)).mem_interedges_iff.mpr ⟨hA ha,hB hb,h⟩))
    have only (j : Fin 3) (hj : (R j).Adj xy.1 xy.2) : j = σ 0 := by
      obtain ⟨u,rfl⟩ := σ.surjective j
      fin_cases u
      · rfl
      · exact (no₁ hj).elim
      · exact (no₂ hj).elim
    have hpair : (xy.1,xy.2) ∉ E := hnE
    obtain ⟨j,hj⟩ := cover xy.1 xy.2 (hAB.forall_ne_finset ha hb) hpair
    exact ⟨only j hj ▸ hj,fun i hn hi => hn (only i hi)⟩

/-- Applying the cycle-free internal edge bound to two attachments yields
the designated EC2 density estimate between the two parts of X. This is the
colour-forcing step in the small-fourth-class configuration. -/
theorem split_density {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ β : ℝ) (hτ : 0 ≤ τ) (k d : ℕ) (σ : Equiv.Perm (Fin 3)) (A B X Y Z : Finset I)
    (hAB : Disjoint A B) (hA : A ⊆ X) (hB : B ⊆ X) (E : Finset (I × I)) (a₁ a₂ : ℕ)
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (internal : InternalBound (palette c p η τ) k d)
    (one : Attachment (palette c p η τ) (σ 1) X Y k d a₁)
    (two : Attachment (palette c p η τ) (σ 2) X Z k d a₂)
    (budget : ((E.card + (4*(a₁-1)+2*d)*X.card + (4*(a₂-1)+2*d)*X.card : ℕ) : ℝ) ≤
      β*A.card*B.card) :
    ∑ xy ∈ A ×ˢ B, (1 - ((c (σ 0)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β+2*τ)*A.card*B.card := by
  classical
  let R := palette c p η τ
  have bound (i : Fin 3) (Y : Finset I) (a : ℕ) (h : Attachment R i X Y k d a) :
      ((R i).interedges X X).card ≤ (4*(a-1)+2*d)*X.card := by
    obtain ⟨ds,he,ha,hx,hy,hw⟩ := h
    exact internal i X Y a (k-a) ds he (by omega) (by omega) hx hy hw
  obtain ⟨F,hF,hcount,exclusiveF⟩ := split_exceptions R E cover σ A B X hAB hA hB
    (bound (σ 1) Y a₁ one) (bound (σ 2) Z a₂ two)
  exact exclusive_blocks c hc p hne hdis hτ (σ 0) A B F hF
    ((by exact_mod_cast hcount : (F.card:ℝ) ≤ ((E.card + (4*(a₁-1)+2*d)*X.card +
      (4*(a₂-1)+2*d)*X.card : ℕ) : ℝ)).trans budget) exclusiveF

end Erdos556.ThreeBlock
end

section
open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases

namespace Erdos556.ThreeBlock

/-- Enlarging an exclusive class by arbitrary vertices charges only the new rows. -/
theorem enlarged_cut_density {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ β : ℝ) (hτ : 0 ≤ τ) (i : Fin 3) (X Y C : Finset I) (ds : Disjoint X Y)
    (pure : exclusive (palette c p η τ) i X Y) (E : Finset (I × I))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ j, (palette c p η τ j).Adj x y)
    (budget : ((E.card + (C \ Y).card * X.card : ℕ) : ℝ) ≤ β*C.card*X.card) :
    ∑ xy ∈ C ×ˢ X, (1 - ((c i).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β+2*τ)*C.card*X.card := by
  classical
  let D := E ∪ ((C \ Y) ×ˢ X)
  let F := (C ×ˢ X) ∩ D
  have size : F.card ≤ E.card + (C \ Y).card * X.card := by
    simpa only [card_product] using
      (card_le_card (inter_subset_right (s₁ := C ×ˢ X) (s₂ := D))).trans (card_union_le _ _)
  have realSize : (F.card : ℝ) ≤ ((E.card + (C \ Y).card * X.card : ℕ) : ℝ) := by exact_mod_cast size
  apply exclusive_blocks c hc p hne hdis hτ i C X F inter_subset_left (realSize.trans budget)
  intro xy hxy hf
  obtain ⟨hC,hX⟩ := mem_product.mp hxy
  have hD : xy ∉ D := fun h => hf (mem_inter.mpr ⟨hxy,h⟩)
  have hY : xy.1 ∈ Y := by
    by_contra hy
    exact hD (mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hC,hy⟩,hX⟩))
  have nE : (xy.1,xy.2) ∉ E := fun h => hD (mem_union_left _ h)
  have only (j) (hj : (palette c p η τ j).Adj xy.1 xy.2) : j = i :=
    pure _ hX _ hY j hj.symm
  obtain ⟨j,hj⟩ := cover _ _ (ds.symm.forall_ne_finset hY hX) nE
  exact ⟨only j hj ▸ hj,fun j neq hj => neq (only j hj)⟩

/-- In the small-fourth-class configuration, split the largest class X and
assign every uncovered cluster to the class containing Y. This gives a total
four-class labelling, all three EC2 density bounds, and a uniform size bound q. -/
theorem ec2_of_three_blocks {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ β : ℝ) (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (k d q : ℕ) (σ : Equiv.Perm (Fin 3)) (X Y Z : Finset I)
    (yz : Disjoint Y Z) (E : Finset (I × I)) (a₁ a₂ : ℕ)
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (internal : InternalBound (palette c p η τ) k d)
    (one : Attachment (palette c p η τ) (σ 1) X Y k d a₁)
    (two : Attachment (palette c p η τ) (σ 2) X Z k d a₂)
    (hx : 2*q ≤ X.card) (hy : q ≤ Y.card) (hz : q ≤ Z.card)
    (budget : ((E.card + (4*(a₁-1)+2*d)*X.card + (4*(a₂-1)+2*d)*X.card +
      (univ \ (X ∪ Y ∪ Z)).card * X.card : ℕ) : ℝ) ≤ β*q*q) :
    ∃ g : I → Fin 4,
      let S := fun j => univ.filter (fun x => g x = j)
      let dense := fun (i : Fin 3) (A B : Finset I) =>
        ∑ xy ∈ A ×ˢ B, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
          (β+2*τ)*A.card*B.card
      (∀ j, q ≤ (S j).card) ∧ dense 0 (S 0) (S 1) ∧
        dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1) := by
  classical
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (s := X) (by omega : q ≤ X.card)
  let B := X \ A
  let C := univ \ (X ∪ Z)
  have hB : B ⊆ X := sdiff_subset
  have hb : q ≤ B.card := by rw [show B = X \ A from rfl,card_sdiff_of_subset hA,ha]; omega
  have yC : Y ⊆ C := by
    intro u hu
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim
      (fun h => Finset.disjoint_left.mp one.disjoint h hu) (fun h => Finset.disjoint_left.mp yz hu h)⟩
  have hC := hy.trans (card_le_card yC)
  have omittedRows : C \ Y = univ \ (X ∪ Y ∪ Z) := by ext u; simp [C]; tauto
  have big (U T : Finset I) (hu : q ≤ U.card) (ht : q ≤ T.card) :
      β*(q:ℝ)*q ≤ β*U.card*T.card := by gcongr
  let g := fun u : I => if u ∈ A then (0 : Fin 4) else if u ∈ X then 1 else if u ∈ Z then 3 else 2
  let S := fun j => univ.filter (fun u => g u = j)
  have idsA : S 0 = A := by ext u; simp [S,g]; split_ifs <;> simp_all
  have idsB : S 1 = B := by ext u; simp [S,g,B]; split_ifs <;> simp_all
  have idsC : S 2 = C := by ext u; simp [S,g,C]; split_ifs <;> simp_all [hA _]
  have idsZ : S 3 = Z := by
    ext u
    have za (h : u ∈ Z) : u ∉ A := fun ha => Finset.disjoint_left.mp two.disjoint (hA ha) h
    have zx (h : u ∈ Z) : u ∉ X := fun hx => Finset.disjoint_left.mp two.disjoint hx h
    simp [S,g]
    split_ifs <;> simp_all
  have un : A ∪ B = X := union_sdiff_of_subset hA
  refine ⟨g,?_⟩
  change (∀ j, q ≤ (S j).card) ∧ _
  refine ⟨?_,?_⟩
  · intro j
    fin_cases j
    · change q ≤ (S 0).card
      rw [idsA,ha]
    · exact idsB ▸ hb
    · exact idsC ▸ hC
    · exact idsZ ▸ hz
  let dense := fun (i : Fin 3) (U T : Finset I) =>
    ∑ xy ∈ U ×ˢ T, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β+2*τ)*U.card*T.card
  change dense 0 (S 0) (S 1) ∧ dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1)
  rw [idsA,idsB,idsC,idsZ,un]
  refine ⟨split_density c hc p hne hdis η τ β hτ k d σ A B X Y Z ?_ hA hB E a₁ a₂ cover internal one two ?_,
    enlarged_cut_density c hc p hne hdis η τ β hτ (σ 1) X Y C one.disjoint one.pure E cover ?_,
    enlarged_cut_density c hc p hne hdis η τ β hτ (σ 2) X Z Z two.disjoint two.pure E cover ?_⟩
  · exact disjoint_sdiff
  · exact (by exact_mod_cast (Nat.le_add_right _ _) : _ ≤ _).trans (budget.trans (big A B ha.ge hb))
  · rw [omittedRows]
    apply le_trans _ (budget.trans (big C X hC (by omega)))
    exact_mod_cast (by omega : E.card + (univ \ (X ∪ Y ∪ Z)).card * X.card ≤ _)
  · simp only [sdiff_self,bot_eq_empty,card_empty,zero_mul,add_zero]
    apply le_trans _ (budget.trans (big Z X hz (by omega)))
    exact_mod_cast (by omega : E.card ≤ _)

end Erdos556.ThreeBlock
end

section
open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases

namespace Erdos556.ThreeBlock

/-- An exclusive cut puts all but 2d of its vertices into one component,
even when all exceptional ordered pairs are concentrated in a few rows. -/
theorem component_of_exclusive_cut {I : Type*} [Fintype I] [DecidableEq I]
    (R : Fin 3 → SimpleGraph I) [∀ i, DecidableRel (R i).Adj] (i : Fin 3)
    (X Y : Finset I) (ds : Disjoint X Y) (he : exclusive R i X Y) (E : Finset (I × I)) {d : ℕ}
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ j, (R j).Adj x y)
    (err : E.card < (d+1)*(d+1)) (hx : d < X.card) (hy : 2*d < Y.card) :
    ∃ r, X.card + Y.card ≤ (component (R i) r).card + 2*d := by
  classical
  let G := R i
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (hxy : (x,y) ∉ E) : G.Adj x y := by
    obtain ⟨j,h⟩ := cover x y (ds.forall_ne_finset hx hy) hxy
    change (R i).Adj x y
    exact he x hx y hy j h ▸ h
  have loss := (cut_deficit G X Y E cross).trans_lt err
  let S := X.filter fun x => (Y.filter fun y => ¬G.Adj x y).card ≤ d
  have hS : X.card-d ≤ S.card := many_good G X Y (Nat.sub_le ..)
    (loss.trans_le (Nat.mul_le_mul_right (d+1) (by omega : d+1 ≤ X.card-(X.card-d)+1)))
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < S.card)
  let N := Y.filter (G.Adj r)
  have row (u) (hu : u ∈ S) := (mem_filter.mp hu).2
  have hdeg := card_filter_add_card_filter_not (s := Y) (G.Adj r)
  have hrdeg := row r hr
  have conn : S ∪ N ⊆ component G r := by
    intro v hv
    apply (mem_component G r v).mpr
    rcases mem_union.mp hv with hs | hn
    · obtain ⟨y,_,hry,hvy⟩ := common_neighbor G Y hy (row r hr) (row v hs)
      exact hry.reachable.trans hvy.symm.reachable
    · exact (mem_filter.mp hn).2.reachable
  have dis : Disjoint S N := ds.mono (filter_subset ..) (filter_subset ..)
  have le := card_le_card conn
  rw [card_union_of_disjoint dis] at le
  change N.card + _ = Y.card at hdeg
  exact ⟨r,by change X.card + Y.card ≤ (component G r).card + 2*d; omega⟩

/-- GRSS small-fourth-class case. Here 4Q ≤ t ≤ 4Q+3, k is the matching
threshold, d bounds the defects after trimming, and at most 12e clusters
are outside the three principal classes. The conclusion gives an actual
total EC2 partition. All its errors tend to zero with e/Q and τ. -/
theorem small_fourth_class {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ : ℝ) (hτ : 0 ≤ τ) (Q e k d : ℕ) (σ : Equiv.Perm (Fin 3)) (X Y Z : Finset I)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (E : Finset (I × I))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (err : E.card < (d+1)*(d+1))
    (pY : exclusive (palette c p η τ) (σ 1) X Y) (pZ : exclusive (palette c p η τ) (σ 2) X Z)
    (internal : InternalBound (palette c p η τ) k d) (noCut : ¬OversizedCut (palette c p η τ) k d)
    (cap : ∀ i u, (component (palette c p η τ i) u).card + Q ≤ Fintype.card I)
    (widthY : 2*d < Y.card) (widthZ : 2*d < Z.card) (largestY : Y.card ≤ X.card) (largestZ : Z.card ≤ X.card)
    (few : (univ \ (X ∪ Y ∪ Z)).card ≤ 12*e)
    (ht : 4*Q ≤ Fintype.card I) (ht' : Fintype.card I ≤ 4*Q+3)
    (he : 0 < e) (small : 100*e ≤ Q) (hd : d ≤ e) (hk : Q ≤ k) (hk' : k ≤ Q+e) :
    ∃ g : I → Fin 4,
      let S := fun j => univ.filter (fun x => g x = j)
      let dense := fun (i : Fin 3) (A B : Finset I) =>
        ∑ xy ∈ A ×ˢ B, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
          (3000*(e:ℝ)/Q+2*τ)*A.card*B.card
      (∀ j, Q-14*e ≤ (S j).card) ∧ dense 0 (S 0) (S 1) ∧
        dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1) := by
  classical
  let R := palette c p η τ
  have dy : Y.card < k+d := Nat.lt_of_not_ge fun h =>
    noCut ⟨σ 1,X,Y,xy,h.trans largestY,h,pY⟩
  have dz : Z.card < k+d := Nat.lt_of_not_ge fun h =>
    noCut ⟨σ 2,X,Z,xz,h.trans largestZ,h,pZ⟩
  have count := card_sdiff_add_card_eq_card (subset_univ (X ∪ Y ∪ Z))
  rw [card_univ,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    card_union_of_disjoint xy] at count
  obtain ⟨r,cr⟩ := component_of_exclusive_cut R (σ 1) X Y xy pY E cover err (by omega) widthY
  obtain ⟨v,cv⟩ := component_of_exclusive_cut R (σ 2) X Z xz pZ E cover err (by omega) widthZ
  have cy : (component (R (σ 1)) r).card + Q ≤ Fintype.card I := cap _ _
  have cz : (component (R (σ 2)) v).card + Q ≤ Fintype.card I := cap _ _
  have lowerY : Q-14*e ≤ Y.card := by omega
  have lowerZ : Q-14*e ≤ Z.card := by omega
  have lowerX : 2*(Q-14*e) ≤ X.card := by omega
  let a := 16*e
  have one : Attachment R (σ 1) X Y k d a := ⟨xy,pY,by dsimp [a]; omega⟩
  have two : Attachment R (σ 2) X Z k d a := ⟨xz,pZ,by dsimp [a]; omega⟩
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  apply ec2_of_three_blocks c hc p hne hdis η τ _ hτ (by positivity) k d (Q-14*e) σ X Y Z yz E a a
    cover internal one two lowerX lowerY lowerZ
  have ec : E.card ≤ 4*e*Q := by
    have mult := Nat.mul_le_mul (by omega : d+1 ≤ 2*e) (by omega : d+1 ≤ 2*Q)
    nlinarith only [err.le,mult]
  have xc : X.card ≤ 5*Q := by have := card_le_univ X; omega
  have coeff : 4*(a-1)+2*d ≤ 66*e := by dsimp [a]; omega
  have iBound := Nat.mul_le_mul coeff xc
  have rest := Nat.mul_le_mul few xc
  have total : E.card + (4*(a-1)+2*d)*X.card + (4*(a-1)+2*d)*X.card +
      (univ \ (X ∪ Y ∪ Z)).card * X.card ≤ 724*e*Q := by nlinarith only [ec,iBound,rest]
  have qhalf : (Q:ℝ) ≤ 2*((Q-14*e : ℕ):ℝ) := by exact_mod_cast (by omega : Q ≤ 2*(Q-14*e))
  calc
    _ ≤ (724 : ℝ)*e*Q := by exact_mod_cast total
    _ ≤ 3000*(e:ℝ)/Q*((Q-14*e : ℕ):ℝ)*((Q-14*e : ℕ):ℝ) := by
      have sqle := mul_self_le_mul_self (by positivity : 0 ≤ (Q:ℝ)) qhalf
      field_simp
      nlinarith only [sqle, sq_nonneg (Q:ℝ)]

end Erdos556.ThreeBlock
end

section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! The Tutte–Berge formula below is adapted from Juan Pablo Traverso Gianini,
 jtraverso/berge-matching, commit f01d042c071c778fb3f432312356136a92369076,
 Apache-2.0. Extracted from the accepted open-math-agents Erdos757 lowerBound.R1.H1.R1.H3.R1.H1 proof. -/

open SimpleGraph

namespace BergeMatching

variable {V : Type*}

/-- The number of connected components of odd order of `G − U` (as in Mathlib's
`SimpleGraph.IsTutteViolator`). -/
noncomputable def oddCount (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
private lemma ncard_oddComponents_congr {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : H.oddComponents.ncard = H'.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (e.connectedComponentEquiv.subtypeEquiv fun c => ?_)
  simp only [Set.mem_ofPred_eq]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (ConnectedComponent.isoEquivSupp e c)]

open Finset in
lemma ncard_verts_eq_two_mul [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have h := M.spanningCoe.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    split_ifs with hv
    · exact (Subgraph.isMatching_iff_forall_degree.1 hM) v hv
    · exact Subgraph.degree_of_notMem_verts hv
  simp only [hdeg, Finset.sum_boole, Nat.cast_id] at h
  have e1 : M.verts.ncard = #{x | x ∈ M.verts} := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  have e2 : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  rw [e1, e2, h]

/-- The graph `G` with `d` extra universal vertices. -/
private def aug (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ a b, x = .inl a → y = .inl b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b hx hy => (h.2 b a hy hx).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] private lemma aug_adj_inl_inl {G : SimpleGraph V} {d : ℕ} {a b : V} :
    (aug G d).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  change _ ∧ _ ↔ _
  refine ⟨fun h => h.2 a b rfl rfl, fun h => ⟨fun h' => h.ne (Sum.inl_injective h'), ?_⟩⟩
  rintro a' b' ha hb
  cases ha; cases hb; exact h

@[simp] private lemma aug_adj_inl_inr {G : SimpleGraph V} {d : ℕ} {a : V} {i : Fin d} :
    (aug G d).Adj (.inl a) (.inr i) :=
  show _ ∧ _ from ⟨Sum.inl_ne_inr, fun _ _ _ h => by cases h⟩

@[simp] private lemma aug_adj_inr_inl {G : SimpleGraph V} {d : ℕ} {a : V} {i : Fin d} :
    (aug G d).Adj (.inr i) (.inl a) :=
  aug_adj_inl_inr.symm

/-- The set of vertices of `aug G d` corresponding to `U` together with all new vertices. -/
private def augSet (U : Set V) (d : ℕ) : Set (V ⊕ Fin d) := Sum.inl '' U ∪ Set.range Sum.inr

@[simp] private lemma inl_mem_augSet {U : Set V} {d : ℕ} {a : V} :
    (Sum.inl a : V ⊕ Fin d) ∈ augSet U d ↔ a ∈ U := by
  simp [augSet]

@[simp] private lemma inr_mem_augSet {U : Set V} {d : ℕ} {i : Fin d} :
    (Sum.inr i : V ⊕ Fin d) ∈ augSet U d := by
  simp [augSet]

private lemma ncard_augSet [Finite V] (U : Set V) (d : ℕ) : (augSet U d).ncard = U.ncard + d := by
  rw [augSet, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
  cases hi

private lemma oddCount_aug_augSet [Finite V] (G : SimpleGraph V) (U : Set V) (d : ℕ) :
    oddCount (aug G d) (augSet U d) = oddCount G U := by
  let f : ((⊤ : G.Subgraph).deleteVerts U).verts →
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).verts :=
    fun a => ⟨Sum.inl a.1, by
      have := a.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and, augSet, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        Set.mem_range, reduceCtorEq, exists_false, or_false] at this ⊢
      exact this⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      true_and, augSet, Set.mem_union, Set.mem_image, Set.mem_range, not_or] at hx
    rcases x with a | i
    · refine ⟨⟨a, ?_⟩, rfl⟩
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and]
      exact fun ha => hx.1 ⟨a, ha, rfl⟩
    · exact absurd ⟨i, rfl⟩ hx.2
  let e : ((⊤ : G.Subgraph).deleteVerts U).coe ≃g
      ((⊤ : (aug G d).Subgraph).deleteVerts (augSet U d)).coe :=
    { Equiv.ofBijective f hf with
      map_rel_iff' := by
        intro a b
        simp [f, inl_mem_augSet] }
  exact (ncard_oddComponents_congr e).symm

/-- The copy of a subgraph `M` of `G` inside `aug G d`. -/
private def liftSub {G : SimpleGraph V} (M : G.Subgraph) (d : ℕ) : (aug G d).Subgraph where
  verts := Sum.inl '' M.verts
  Adj x y := ∃ a b, x = .inl a ∧ y = .inl b ∧ M.Adj a b
  adj_sub := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact aug_adj_inl_inl.2 (M.adj_sub h)
  edge_vert := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨a, M.edge_vert h, rfl⟩
  symm := ⟨by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, h.symm⟩⟩

private lemma liftSub_isMatching {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (d : ℕ) :
    (liftSub M d).IsMatching := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hu⟩ := hM ha
  refine ⟨.inl b, ⟨a, b, rfl, rfl, hb⟩, ?_⟩
  rintro _ ⟨a', b', h1, rfl, h⟩
  cases h1
  rw [hu b' h]

lemma card_deleteVerts_add [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
  have : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by ext; simp
  rw [this, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]

private lemma aug_no_tutteViolator [Finite V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ U : Set V, oddCount G U ≤ U.ncard + d) (hpar : Even (Nat.card V + d))
    (W : Set (V ⊕ Fin d)) : ¬ (aug G d).IsTutteViolator W := by
  intro hW
  rw [IsTutteViolator] at hW
  by_cases h : ∀ i, Sum.inr i ∈ W
  · have hWeq : W = augSet (Sum.inl ⁻¹' W) d := by
      ext x
      rcases x with a | i
      · simp
      · simp [h i]
    have h1 : oddCount (aug G d) W ≤ W.ncard := by
      rw [hWeq, oddCount_aug_augSet, ncard_augSet]
      exact hd _
    exact absurd hW (not_lt.2 h1)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    set H := ((⊤ : (aug G d).Subgraph).deleteVerts W).coe
    have hj : (Sum.inr i : V ⊕ Fin d) ∈ ((⊤ : (aug G d).Subgraph).deleteVerts W).verts := by
      simpa using hi
    have hconn : ∀ x : ((⊤ : (aug G d).Subgraph).deleteVerts W).verts,
        H.connectedComponentMk x = H.connectedComponentMk ⟨_, hj⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxi : x = Sum.inr i
      · subst hxi; rfl
      · apply ConnectedComponent.connectedComponentMk_eq_of_adj
        have hx' : x ∉ W := by simpa using hx
        simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top,
          Set.mem_univ, true_and, Subgraph.top_adj]
        refine ⟨hx', hi, ?_⟩
        rcases x with a | i'
        · exact aug_adj_inl_inr
        · refine ⟨hxi, fun _ _ h _ => by cases h⟩
    have hle : H.oddComponents.ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).2 fun c _ c' _ => ?_
      induction c using ConnectedComponent.ind
      induction c' using ConnectedComponent.ind
      exact (hconn _).trans (hconn _).symm
    have hW0 : W.ncard = 0 := by
      change W.ncard < H.oddComponents.ncard at hW
      omega
    have hodd : Odd H.oddComponents.ncard := by
      change W.ncard < H.oddComponents.ncard at hW
      have : H.oddComponents.ncard = 1 := by omega
      rw [this]; exact odd_one
    rw [odd_ncard_oddComponents] at hodd
    have := card_deleteVerts_add (aug G d) W
    rw [hW0, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at this
    rw [Nat.add_zero] at this
    change Odd (Nat.card ((⊤ : (aug G d).Subgraph).deleteVerts W).verts) at hodd
    rw [this] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) hpar
theorem two_mul_card_add_le [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (U : Set V) : 2 * M.edgeSet.ncard + oddCount G U ≤ Nat.card V + U.ncard := by
  classical
  set d := (M.vertsᶜ).ncard with hd
  let s : Set (V ⊕ Fin d) := Sum.inl '' M.vertsᶜ
  let t : Set (V ⊕ Fin d) := Set.range Sum.inr
  have hst : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
    cases hi
  have hcard : Nat.card s = Nat.card t := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨f⟩ := Finite.card_eq.1 hcard
  have hadj : ∀ v : s, (aug G d).Adj v (f v) := by
    rintro ⟨_, a, _, rfl⟩
    generalize f _ = y
    obtain ⟨_, i, rfl⟩ := y
    exact aug_adj_inl_inr
  obtain ⟨M2, hM2v, hM2⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hst f hadj
  have hM1 := liftSub_isMatching hM d
  have hdisj : Disjoint (liftSub M d).support M2.support := by
    rw [hM1.support_eq_verts, hM2.support_eq_verts, hM2v, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      cases hab
      exact hb ha
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨i, hi⟩
      cases hi
  have hperf : (liftSub M d ⊔ M2).IsPerfectMatching := by
    refine ⟨hM1.sup hM2 hdisj, fun x => ?_⟩
    rw [Subgraph.verts_sup, hM2v]
    rcases x with a | i
    · by_cases ha : a ∈ M.verts
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have h1 := not_isTutteViolator_of_isPerfectMatching hperf (augSet U d)
  rw [IsTutteViolator, not_lt] at h1
  have h2 : oddCount (aug G d) (augSet U d) ≤ U.ncard + d := by
    rw [← ncard_augSet]; exact h1
  rw [oddCount_aug_augSet] at h2
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [ncard_verts_eq_two_mul hM] at h3
  omega

/-- **The Tutte–Berge formula.** A finite graph has a matching `M` and a vertex set `U` with
`2 |M| + odd(G − U) = |V| + |U|`. -/
theorem exists_tutte_berge [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      2 * M.edgeSet.ncard + oddCount G U = Nat.card V + U.ncard := by
  classical
  obtain ⟨U0, hU0⟩ := Finite.exists_max (fun U : Set V => (oddCount G U : ℤ) - U.ncard)
  have hge : U0.ncard ≤ oddCount G U0 := by
    have := hU0 ∅
    simp only [Set.ncard_empty, Nat.cast_zero, sub_zero] at this
    omega
  set d := oddCount G U0 - U0.ncard with hd
  have hdU : ∀ U : Set V, oddCount G U ≤ U.ncard + d := by
    intro U
    have := hU0 U
    omega
  have hpar : Even (Nat.card V + d) := by
    have h1 := (odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U0).coe))
    have h2 := card_deleteVerts_add G U0
    change Odd (oddCount G U0) ↔ _ at h1
    rw [← h2]
    rcases Nat.even_or_odd (oddCount G U0) with he | ho
    · have : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts) := by
        rw [← Nat.not_odd_iff_even, ← h1, Nat.not_odd_iff_even]; exact he
      have : Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + U0.ncard + d =
          Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + oddCount G U0 := by omega
      rw [this]; exact Even.add (by assumption) he
    · have h3 := h1.1 ho
      have : Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + U0.ncard + d =
          Nat.card ((⊤ : G.Subgraph).deleteVerts U0).verts + oddCount G U0 := by omega
      rw [this]; exact Odd.add_odd h3 ho
  obtain ⟨M', hM'⟩ := tutte.2 (aug_no_tutteViolator G d hdU hpar)
  let M : G.Subgraph :=
    { verts := {a | ∃ b, M'.Adj (.inl a) (.inl b)}
      Adj a b := M'.Adj (.inl a) (.inl b)
      adj_sub := fun h => aug_adj_inl_inl.1 (M'.adj_sub h)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM : M.IsMatching := by
    rintro a ⟨b, hb⟩
    exact ⟨b, hb, fun c hc => Sum.inl_injective (hM'.1.eq_of_adj_left hc hb)⟩
  have hp : ∀ a : V, ∃ y, M'.Adj (.inl a) y := fun a => (hM'.1 (hM'.2 (.inl a))).exists
  choose p hp using hp
  have hcompl : (M.vertsᶜ).ncard ≤ d := by
    have := Set.ncard_le_ncard_of_injOn (s := M.vertsᶜ)
      (t := Set.range (Sum.inr : Fin d → V ⊕ Fin d)) p ?_ ?_
    · rwa [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at this
    · intro a ha
      rcases hpa : p a with b | i
      · exact absurd ⟨b, hpa ▸ hp a⟩ ha
      · exact ⟨i, rfl⟩
    · intro a _ a' _ h
      have := hM'.1.eq_of_adj_right (hp a) (h ▸ hp a')
      exact Sum.inl_injective this
  have hweak := two_mul_card_add_le hM U0
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [ncard_verts_eq_two_mul hM] at h3
  exact ⟨M, U0, hM, by omega⟩

end BergeMatching
end

section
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
end

section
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
end

section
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
end

section
open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.IntermediateBlocks
namespace Erdos556.FourBlockSizes

/-- If each smaller class has at least 24e clusters, the asymmetric matching
bound rules out every obstruction except a pair of nearly quarter-sized
classes. In the residual case the two complementary classes together have
fewer than 2k+2d vertices, which explicitly records the capacity obstruction. -/
theorem intermediate_or_two_quarters {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (E : Finset (V × V)) (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    (X : Finset V) (Y : Fin 3 → Finset V) (ds : ∀ i, Disjoint X (Y i))
    (pure : ∀ i, exclusive R i X (Y i)) (Q e k d : ℕ)
    (err : E.card < (d+1)*(d+1)) (he : 0 < e) (hd : d ≤ e) (hk : k ≤ Q+e)
    (scale : X.card/(e+1) ≤ e) (covered : 4*Q ≤ X.card+(Y 0).card+(Y 1).card+(Y 2).card+2*d)
    (large : ∀ i, (Y i).card ≤ X.card) (medium : ∀ i, 24*e ≤ (Y i).card)
    (noCut : ¬OversizedCut R k d) :
    (∃ (i : Fin 3) (N : (R i).Subgraph), N.IsMatching ∧ N.verts.ncard = 2*k ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v) ∨
    ∃ j : Fin 3, X.card+(Y j).card < 2*k+2*d ∧
      ∀ i ≠ j, Q-8*e ≤ (Y i).card ∧ (Y i).card ≤ Q+2*e := by
  classical
  have upper (i) : (Y i).card < k+d := Nat.lt_of_not_ge fun le =>
    noCut ⟨i,X,Y i,ds i,le.trans (large i),le,pure i⟩
  by_cases room : ∀ i, 2*k+2*d ≤ X.card+(Y i).card
  · left
    let a := fun i => k+d-(Y i).card
    let b := fun i => (Y i).card-d
    apply matching_from_three_cuts R E cover X Y ds pure a b k d e (k+d-24*e) err
    · intro i; dsimp [a]; have := upper i; omega
    · intro i; dsimp [b]; have := medium i; omega
    · intro i; dsimp [a,b]; have := upper i; have := medium i; omega
    · intro i; dsimp [a]; exact Nat.sub_le_sub_left (medium i) _
    · intro i; dsimp [a,b]; have := medium i; have := upper i; have := room i; omega
    · intro i; dsimp [b]; have := medium i; omega
    · intro i; have := medium i; omega
    · have := upper 0; have := upper 1; have := upper 2
      have := medium 0
      dsimp [a]; omega
  · right
    push Not at room
    obtain ⟨j,hj⟩ := room
    refine ⟨j,hj,?_⟩
    have u0 := upper 0; have u1 := upper 1; have u2 := upper 2
    intro i ne
    have cases (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> decide
    rcases cases j with rfl | rfl | rfl <;> rcases cases i with rfl | rfl | rfl <;> omega

end Erdos556.FourBlockSizes
end

section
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
end

section
open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases Erdos556.ThreeBlock
namespace Erdos556.FourBlockSizes

def QuarterPair {I : Type*} [Fintype I] [DecidableEq I] (R : Fin 3 → SimpleGraph I)
    (Q e k d : ℕ) : Prop :=
  ∃ (F : Fin 4 → Finset I) (σ : Equiv.Perm (Fin 3)), Monotone (fun i => (F i).card) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧ Pattern R F σ ∧
    Fintype.card I ≤ (F 3).card + (F 0).card + (F 1).card + (F 2).card + 2*d ∧
    Q-8*e ≤ (F 1).card ∧ (F 2).card ≤ Q+2*e ∧
    2*Q-6*e ≤ (F 0).card+(F 3).card ∧ (F 0).card+(F 3).card < 2*k+2*d ∧ 24*e ≤ (F 0).card

def ClusterEC2 {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (p : I → Finset V) (q : ℕ) (ε : ℝ) : Prop :=
  ∃ (g : I → Fin 4) (σ : Equiv.Perm (Fin 3)),
    let S := fun j => univ.filter (fun x => g x = j)
    let dense := fun (i : Fin 3) (A B : Finset I) =>
      ∑ xy ∈ A ×ˢ B, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤ ε*A.card*B.card
    (∀ j, q ≤ (S j).card) ∧ dense 0 (S 0) (S 1) ∧
      dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1)

/-- All possible class sizes of the original four-block dichotomy. Either a
connected matching reaches the cycle threshold, a total EC2 partition exists,
or the two middle classes are near quarters and the complementary pair has
total size near half. The last alternative includes EC1 and the unbalanced
case; it retains the colours of all six cuts. -/
theorem classify_four_blocks {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ : ℝ) (hτ : 0 ≤ τ) (Q e k d : ℕ) (E : Finset (I × I))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (err : E.card < (d+1)*(d+1)) (four : FourBlocks (palette c p η τ) d (d+d))
    (internal : InternalBound (palette c p η τ) k d) (noCut : ¬OversizedCut (palette c p η τ) k d)
    (cap : ∀ i u, (component (palette c p η τ i) u).card + Q ≤ Fintype.card I)
    (ht : 4*Q ≤ Fintype.card I) (ht' : Fintype.card I ≤ 4*Q+3) (he : 0 < e)
    (small : 300*e ≤ Q) (hd : d ≤ e) (hk : Q ≤ k) (hk' : k ≤ Q+e)
    (scale : Fintype.card I/(e+1) ≤ e) :
    let R := palette c p η τ
    (∃ (i : Fin 3) (N : (R i).Subgraph), N.IsMatching ∧ N.verts.ncard = 2*k ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v) ∨
    ClusterEC2 c p (Q-42*e) (9000*(e:ℝ)/Q+2*τ) ∨ QuarterPair R Q e k d := by
  classical
  let R := palette c p η τ
  obtain ⟨F,σ,ord,dis,cov,wide,pat⟩ := ordered_four_blocks R d (d+d) four
  let X := F 3
  let Y := fun i : Fin 3 => F i.castSucc
  have toX (i : Fin 3) : (Y i).card ≤ X.card := ord (Fin.le_last _)
  have xdis (i : Fin 3) : Disjoint X (Y i) := dis (i := 3) (j := i.castSucc) (Fin.castSucc_ne_last i).symm
  have outer : (F 1).card ≤ (F 2).card := ord (by decide : (1 : Fin 4) ≤ 2)
  have x0 := toX 0; have x1 := toX 1; have x2 := toX 2
  by_cases medium : 24*e ≤ (F 0).card
  · let R' := fun i => R (σ i)
    have cov' (x y) (ne : x ≠ y) (good : (x,y) ∉ E) : ∃ i, (R' i).Adj x y := by
      obtain ⟨j,hj⟩ := cover x y ne good
      exact ⟨σ.symm j,by simpa [R'] using hj⟩
    have pure (i : Fin 3) : exclusive R' i X (Y i) :=
      fun x hx y hy j hj => σ.injective (pat.1 i x hx y hy _ hj)
    have no' : ¬OversizedCut R' k d := by
      rintro ⟨i,A,B,ds,ha,hb,pure'⟩
      apply noCut
      refine ⟨σ i,A,B,ds,ha,hb,?_⟩
      intro x hx y hy j hj
      obtain ⟨l,rfl⟩ := σ.surjective j
      exact congrArg σ (pure' x hx y hy l hj)
    have base : 4*Q ≤ X.card+(Y 0).card+(Y 1).card+(Y 2).card+2*d := by
      change 4*Q ≤ (F 3).card+(F 0).card+(F 1).card+(F 2).card+2*d
      omega
    have sc : X.card/(e+1) ≤ e := (Nat.div_le_div_right (card_le_univ X)).trans scale
    rcases intermediate_or_two_quarters R' E cov' X Y xdis pure Q e k d err he hd hk' sc base toX
      (fun i => medium.trans (ord (Fin.zero_le i.castSucc))) no' with matchR | ⟨j,short,near⟩
    · obtain ⟨i,N,hm,sz,conn⟩ := matchR
      exact Or.inl ⟨σ i,N,hm,sz,conn⟩
    · right; right
      have upper (i) : (Y i).card < k+d := Nat.lt_of_not_ge fun le =>
        no' ⟨i,X,Y i,xdis i,le.trans (toX i),le,pure i⟩
      have short0 := (Nat.add_le_add_left (ord (Fin.zero_le j.castSucc)) X.card).trans_lt short
      have u1 := upper 1; have u2 := upper 2
      change (F 1).card < k+d at u1
      change (F 2).card < k+d at u2
      change (F 3).card+(F 0).card < 2*k+2*d at short0
      exact ⟨F,σ,ord,dis,pat,by omega,by omega,by omega,by omega,by omega,medium⟩
  · right; left
    have ij (i j : Fin 4) (ne : i ≠ j) := dis ne
    have leftout := card_sdiff_add_card_eq_card (subset_univ (X ∪ F 1 ∪ F 2))
    rw [card_univ,card_union_of_disjoint (disjoint_union_left.mpr
      ⟨ij 3 2 (by decide),ij 1 2 (by decide)⟩),card_union_of_disjoint (ij 3 1 (by decide))] at leftout
    have few : (univ \ (X ∪ F 1 ∪ F 2)).card ≤ 12*(3*e) := by dsimp [X] at leftout ⊢; omega
    obtain ⟨g,ok⟩ := small_fourth_class c hc p hne hdis η τ hτ Q (3*e) k d σ X (F 1) (F 2)
      (xdis 1) (xdis 2) (ij 1 2 (by decide)) E cover err (pat.1 1) (pat.1 2) internal noCut cap
      wide (wide.trans_le outer) x1 x2 few ht ht' (by omega) (by omega) (by omega) hk (by omega)
    refine ⟨g,σ,?_⟩
    have lo : Q-14*(3*e) = Q-42*e := by omega
    have coeff : 3000*((3*e:ℕ):ℝ)/Q = 9000*(e:ℝ)/Q := by push_cast; ring
    simpa only [lo,coeff] using ok

end Erdos556.FourBlockSizes
end

section
open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases
open Erdos556.StrongEndpoints
namespace Erdos556.FourBlockSizes

/-- Integer rounding for quarter-sized classes and the asymmetric matching
estimate. Increasing H makes the fractional errors arbitrarily small. -/
theorem host_parameters (H t : ℕ) (hH : 2400 ≤ H) (ht : H*H ≤ t) :
    let Q := t/4
    let e := t/H+3
    let b := ⌈(1/(H:ℝ)) * t⌉₊
    let k := ⌈(1/4 + 1/(H:ℝ)) * t⌉₊
    4*Q ≤ t ∧ t ≤ 4*Q+3 ∧ 0 < e ∧ 300*e ≤ Q ∧ b ≤ e ∧ Q ≤ k ∧ k ≤ Q+e ∧
      t/(e+1) ≤ e := by
  dsimp only
  have pos : 0 < H := by omega
  have u := Nat.div_mul_le_self t H
  have z := Nat.mod_add_div t H
  have z' := Nat.mod_lt t pos
  have l : H ≤ t/H := (Nat.le_div_iff_mul_le pos).mpr ht
  have m := Nat.mul_le_mul_right (t/H) hH
  have quarter := Nat.mod_add_div t 4
  have quarter' := Nat.mod_lt t (by decide : 0<4)
  have huge : 300*(t/H+3) ≤ t/4 := by
    rw [Nat.mul_comm (t/H) H] at u
    omega
  have bound : t < (t/H+1)*H := by nlinarith only [z,z']
  have realBound : (t:ℝ) < ((t/H:ℕ)+1:ℝ)*H := by exact_mod_cast bound
  have rpos : 0 < (H:ℝ) := by exact_mod_cast pos
  have hratio : (1/(H:ℝ)) * t < (t/H : ℕ)+1 := by rwa [one_div,inv_mul_eq_div,(div_lt_iff₀ rpos)]
  have qr : (t/4:ℕ) ≤ (1/4:ℝ)*t := by
    have h : (4:ℝ)*(t/4:ℕ) ≤ t := by exact_mod_cast (show 4*(t/4) ≤ t by omega)
    linarith
  have qr' : (1/4:ℝ)*t < (t/4:ℕ)+1 := by
    have h : (t:ℝ) < 4*((t/4:ℕ)+1:ℝ) := by exact_mod_cast (show t < 4*(t/4+1) by omega)
    linarith
  refine ⟨by omega,by omega,by omega,huge,Nat.ceil_le.mpr ?_,?_,Nat.ceil_le.mpr ?_,?_⟩
  · push_cast; linarith
  · have h := Nat.le_ceil ((1/4+1/(H:ℝ))*t)
    have plus : 0 ≤ (1/(H:ℝ))*t := by positivity
    exact_mod_cast (show ((t/4:ℕ):ℝ) ≤ ⌈(1/4+1/(H:ℝ))*t⌉₊ by linarith)
  · push_cast; linarith
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    exact bound.trans_le (Nat.mul_le_mul (by omega) (by omega))

/-- Universal form for the original host. For any prescribed precision and
minimum number of clusters, every sufficiently large three-coloured K_(4m)
contains C_(2m) in a colour or has a common partition in one of three
concrete configurations. In the four-block obstruction the two middle blocks
are nearly quarters and all six cuts retain their designated colours. -/
theorem host_cases (H : ℕ) (hH : 2400 ≤ H) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/3) :
    ∃ η > (0 : ℝ), η ≤ (1/(H:ℝ))^2 ∧ ∀ L : ℕ, ∃ B : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj],
      (⊤ : SimpleGraph (Fin (4*m))).IsEdgeColouring c →
      ∃ (P : Finpartition (univ : Finset (Fin (4*m)))) (idx : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition ∧ L ≤ P.parts.card ∧ P.parts.card ≤ B ∧ Joint c P η ∧
      let t := P.parts.card
      let Q := t/4
      let e := t/H+3
      let k := ⌈(1/4+1/(H:ℝ))*t⌉₊
      let d := ⌈(1/(H:ℝ))*t⌉₊
      let p := fun u => (idx u).val
      let R := palette c p η τ
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨
      ((∃ i u, t < (component (R i) u).card + k + 6*d ∧ OtherColourSplit R i u k d) ∨
        ClusterEC2 c p (Q-42*e) (9000*(e:ℝ)/Q+2*τ) ∨ (QuarterPair R Q e k d ∧ ∀ i u, (component (R i) u).card+Q ≤ t)) ∧
        ¬OversizedCut R k d ∧ InternalBound R k d ∧ Evidence R k d := by
  classical
  let ξ := 1/(H:ℝ)
  have hH' : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hξ : 0 < ξ := one_div_pos.mpr hH'
  obtain ⟨η,hη,prec,main⟩ := three_colour_cases_with_evidence ξ ξ τ hξ le_rfl hτ hτ'
  refine ⟨η,hη,prec,fun L => ?_⟩
  obtain ⟨B,hB⟩ := main (max L (H*H))
  refine ⟨B,?_⟩
  filter_upwards [hB] with m hm
  intro c dec hc
  obtain ⟨P,idx,equip,lo,hi,joint,rest⟩ := hm c hc
  refine ⟨P,idx,equip,(le_max_left ..).trans lo,hi,joint,?_⟩
  let t := P.parts.card
  let p := fun u => (idx u).val
  let R := palette c p η τ
  let d := ⌈ξ*t⌉₊
  let k := ⌈(1/4+ξ)*t⌉₊
  let Q := t/4
  let e := t/H+3
  rcases rest with cyc | ⟨cases,cut,inside,ev⟩
  · exact Or.inl cyc
  refine Or.inr ⟨?_,cut,inside,ev⟩
  rcases cases with large | four
  · exact Or.inl large
  have tsize : H*H ≤ t := (le_max_right ..).trans lo
  obtain ⟨hQ,hQ',he,small,hd,hk,hk',sc⟩ := host_parameters H t hH tsize
  obtain ⟨E,err,cover⟩ := ev.1
  by_cases cap : ∀ i u, (component (R i) u).card + Q ≤ t
  · have nonempty (u) : (p u).Nonempty := P.nonempty_of_mem_parts (idx u).property
    have dis : Pairwise fun u v => Disjoint (p u) (p v) := fun u v ne =>
      P.disjoint (idx u).property (idx v).property (fun h => ne (idx.injective (Subtype.ext h)))
    rcases classify_four_blocks c hc p nonempty dis η τ hτ.le Q e k d E cover err four inside cut
      (by simpa using cap) (by simpa using hQ) (by simpa using hQ') he small hd hk hk' (by simpa using sc) with
      matchR | ec | pair
    · obtain ⟨i,M,hm,hn,conn⟩ := matchR
      exact (ev.2 i M hm hn.ge conn).elim
    · exact Or.inr (Or.inl ec)
    · exact Or.inr (Or.inr ⟨pair,cap⟩)
  · push Not at cap
    obtain ⟨i,u,high⟩ := cap
    rcases component_matching_or_split (R i) u k with matchR | split
    · obtain ⟨M,hm,hn,conn⟩ := matchR
      exact (ev.2 i M hm hn.ge conn).elim
    · refine Or.inl ⟨i,u,?_,other_colour_split R E cover err split⟩
      change t < (component (R i) u).card + k + 6*d
      change Q ≤ k at hk
      omega

end Erdos556.FourBlockSizes
end

section
open Finset SimpleGraph Filter
open CommonPartition
open Erdos556.StabilityTransfer
namespace Erdos556.FourBlockSizes

/-- The exact host conclusion used in the project's stability step. -/
def HostEC2 {m : ℕ} (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj] (α : ℝ) : Prop :=
  ∃ (f : Fin (4*m) → Fin 4) (σ : Equiv.Perm (Fin 3)),
    let W := fun j : Fin 4 => univ.filter (fun v => f v = j)
    let U := W 0 ∪ W 1
    let dense := fun (i : Fin 3) (X Y : Finset (Fin (4*m))) =>
      (1-α)*(X.card : ℝ)*Y.card ≤ ∑ x ∈ X, ((Y.filter ((c (σ i)).Adj x)).card : ℝ)
    (∀ j, (1-α)*(m:ℝ) ≤ (W j).card) ∧ dense 0 (W 0) (W 1) ∧ dense 1 (W 2) U ∧ dense 2 (W 3) U

theorem host_of_cluster_ec2 {m : ℕ} (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj]
    (P : Finpartition (univ : Finset (Fin (4*m)))) (idx : Fin P.parts.card ≃ P.parts)
    (hp : P.IsEquipartition) {q : ℕ} {ε α : ℝ} (ha : 0 ≤ α) (prec : ε ≤ α/4)
    (size : (1-α)*(m:ℝ) ≤ q*(((4*m)/P.parts.card : ℕ):ℝ))
    (blocks : ClusterEC2 c (fun u => (idx u).val) q ε) : HostEC2 c α := by
  classical
  obtain ⟨g,σ,hs,h01,h2,h3⟩ := blocks
  let S := fun j : Fin 4 => univ.filter (fun x => g x = j)
  let emb : Fin P.parts.card ↪ Finset (Fin (4*m)) := idx.toEmbedding.trans (Function.Embedding.subtype _)
  let f := fun v : Fin (4*m) => g (idx.symm ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩)
  let w := (4*m)/P.parts.card
  have partsize (X) (hx : X ∈ P.parts) : w ≤ X.card ∧ X.card ≤ 2*w := by
    have wpos : 0 < w := Nat.div_pos (by simpa using P.card_parts_le_card) (card_pos.mpr ⟨X,hx⟩)
    have lo : w ≤ X.card := by simpa [w] using hp.average_le_card_part hx
    have hi : X.card ≤ w+1 := by simpa [w] using hp.card_part_le_average_add_one hx
    omega
  have sub (A : Finset (Fin P.parts.card)) : A.map emb ⊆ P.parts := by
    rintro _ h; obtain ⟨a,_,rfl⟩ := mem_map.mp h; exact (idx a).property
  have fiber (j : Fin 4) : univ.filter (fun v => f v = j) = ((S j).map emb).sup id := by
    rw [sup_eq_biUnion]
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,id_eq]
    constructor
    · intro hv
      let a : P.parts := ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩
      refine ⟨P.part v,mem_map.mpr ⟨idx.symm a,mem_filter.mpr ⟨mem_univ _,hv⟩,?_⟩,P.mem_part (mem_univ _)⟩
      exact congrArg Subtype.val (idx.apply_symm_apply a)
    · rintro ⟨X,hX,hv⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hX
      have eq := P.part_eq_of_mem (idx a).property hv
      have inv : (⟨P.part v,P.part_mem.mpr (mem_univ _)⟩ : P.parts) = idx a := Subtype.ext eq
      simpa only [f,inv,Equiv.symm_apply_apply] using (mem_filter.mp ha).2
  have dense (i : Fin 3) (A B : Finset (Fin P.parts.card))
      (h : ∑ xy ∈ A ×ˢ B, (1-((c (σ i)).edgeDensity (emb xy.1) (emb xy.2):ℝ)) ≤ ε*A.card*B.card) :
      (1-α)*(((A.map emb).sup id).card:ℝ)*((B.map emb).sup id).card ≤
        ∑ x ∈ (A.map emb).sup id, ((((B.map emb).sup id).filter ((c (σ i)).Adj x)).card:ℝ) := by
    apply lift_density P _ (sub A) (sub B) partsize ha
    have sumEq : ∑ xy ∈ (A.map emb) ×ˢ (B.map emb), (1-((c (σ i)).edgeDensity xy.1 xy.2:ℝ)) =
        ∑ xy ∈ A ×ˢ B, (1-((c (σ i)).edgeDensity (emb xy.1) (emb xy.2):ℝ)) := by
      simp [sum_product]
    rw [sumEq,card_map,card_map]
    exact h.trans (by gcongr)
  refine ⟨f,σ,?_⟩
  dsimp only
  simp_rw [fiber]
  have un : ((S 0).map emb).sup id ∪ ((S 1).map emb).sup id = (((S 0 ∪ S 1).map emb).sup id) := by
    rw [map_union]; exact (Finset.sup_union ..).symm
  rw [un]
  refine ⟨?_,dense 0 _ _ h01,dense 1 _ _ h2,dense 2 _ _ h3⟩
  intro j
  have count : ((S j).map emb).card*w ≤ (((S j).map emb).sup id).card := by
    rw [← (P.ofSubset (sub (S j)) rfl).sum_card_parts]
    simpa using (sum_le_sum (s := (S j).map emb) (f := fun _ => w) (g := Finset.card)
      fun x hx => (partsize x (sub (S j) hx)).1)
  rw [card_map] at count
  apply size.trans
  exact_mod_cast (Nat.mul_le_mul_right w (hs j)).trans count

end Erdos556.FourBlockSizes
end

section
open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.ReducedCases Erdos556.StabilityTransfer Erdos556.FourBlockSizes
namespace Erdos556.FourBlockSizes

/-- Choose a single precision for the matching surplus, density threshold
and regular partition. The integer slack in the small-class case then fits
the prescribed block-size fraction and density tolerance. -/
theorem transfer_precision (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    ∀ᶠ H : ℕ in atTop, 2400 ≤ H ∧ 0 < 1/(H:ℝ) ∧ 1/(H:ℝ) ≤ 1/3 ∧
      ∀ t : ℕ, H*H ≤ t →
        (1-β)*t/4 ≤ ((t/4-42*(t/H+3) : ℕ):ℝ) ∧
        9000*((t/H+3:ℕ):ℝ)/(t/4:ℕ) + 2*(1/(H:ℝ)) ≤ α/4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2000000/min α β)
  filter_upwards [eventually_ge_atTop (max 2400 n)] with H hH
  have high : 2400 ≤ H := (le_max_left ..).trans hH
  have hn' : n ≤ H := (le_max_right ..).trans hH
  have pos : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have prec : 2000000 ≤ (H:ℝ)*min α β :=
    ((div_lt_iff₀ (lt_min ha hb)).mp hn).le.trans (by gcongr)
  have pa : 2000000 ≤ (H:ℝ)*α := prec.trans (by gcongr; exact min_le_left ..)
  have pb : 2000000 ≤ (H:ℝ)*β := prec.trans (by gcongr; exact min_le_right ..)
  refine ⟨high,one_div_pos.mpr pos,?_,?_⟩
  · have h : (3:ℝ) ≤ H := by exact_mod_cast (show 3≤H by omega)
    exact (div_le_iff₀ pos).mpr (by linarith)
  intro t ht
  let Q := t/4
  let e := t/H+3
  have ⟨hQ,hQ',ep,small,_,_,_,_⟩ := host_parameters H t high ht
  change 300*e ≤ Q at small
  have hfloor : H ≤ t/H := (Nat.le_div_iff_mul_le (by omega)).mpr ht
  have mul := Nat.div_mul_le_self t H
  have loss : H*e ≤ 2*t := by
    have add := Nat.mul_le_mul_right H (show 3 ≤ t/H by omega)
    dsimp [e]; nlinarith only [mul,add]
  have l : (H:ℝ)*e ≤ 2*t := by exact_mod_cast loss
  have qUpper : (t:ℝ) ≤ 4*(Q:ℝ)+3 := by exact_mod_cast hQ'
  have qpos : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have qscale : (t:ℝ) ≤ 8*Q := by linarith [show (1:ℝ) ≤ Q by exact_mod_cast (show 1 ≤ Q by omega)]
  have epos : (1:ℝ) ≤ e := by exact_mod_cast (show 1≤e by omega)
  have hb' : 172*(e:ℝ) ≤ β*t := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [l,mul_le_mul_of_nonneg_right pb (by positivity : 0 ≤ (t:ℝ))]
  have frac : 9000*(e:ℝ)/(Q:ℝ) ≤ α/8 := by
    apply (div_le_iff₀ qpos).mpr
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [l,qscale,mul_le_mul_of_nonneg_right pa qpos.le]
  have tau : 2*(1/(H:ℝ)) ≤ α/8 := by
    rw [←mul_div_assoc,(div_le_iff₀ pos)]; linarith
  change (1-β)*t/4 ≤ ((Q-42*e : ℕ):ℝ) ∧ 9000*(e:ℝ)/Q + 2*(1/(H:ℝ)) ≤ α/4
  rw [Nat.cast_sub (show 42*e ≤ Q by omega)]
  push_cast
  exact ⟨by nlinarith only [qUpper,hb',epos],by linarith⟩


end Erdos556.FourBlockSizes
end

section
open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases
open Erdos556.StrongEndpoints Erdos556.ThreeBlock
namespace Erdos556.FourBlockSizes

/-- The embedding threshold and matching slack stay fixed while the
original partition can be arbitrarily fine. The only exception bound needed
is the one for the supplied graph of clusters. -/
theorem matching_constraints (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) :
    ∃ η₀ > (0 : ℝ), ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj]
      (P : Finpartition (univ : Finset (Fin (4*m)))) (η : ℝ) (k b : ℕ)
      (e : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition → P.parts.card ≤ B → η ≤ η₀ → b < k →
      (1/4 + γ) * P.parts.card ≤ (k : ℝ) →
      let R := palette c (fun j => (e j).val) η d
      ∀ E : Finset (Fin P.parts.card × Fin P.parts.card), E.card < (b+1)*(b+1) →
      (∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y) →
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨ ¬OversizedCut R k b ∧ InternalBound R k b := by
  classical
  obtain ⟨δ,hδ,hδ₁,room⟩ := matching_room γ hγ
  obtain ⟨η₀,hη₀,hemb⟩ := connected_matching_embedding d δ hd hδ hδ₁
  choose cut emb using hemb
  refine ⟨η₀,hη₀,?_⟩
  intro B
  let K := (range (B+1)).sup cut
  filter_upwards [room B, eventually_ge_atTop (max 2 (K*B))] with m hroom hm
  intro c _ P η k b e hp hB hη hbk hk
  dsimp only
  intro exc bound cover
  let t := P.parts.card
  let p := fun j => (e j).val
  let R := palette c p η d
  have pi : Function.Injective p := Subtype.val_injective.comp e.injective
  let v₀ : Fin (4*m) := ⟨0,by omega⟩
  have ht : 0 < t := Finset.card_pos.mpr ⟨P.part v₀,P.part_mem.mpr (mem_univ _)⟩
  have : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have cycle_of_matching {i : Fin 3} (M : (R i).Subgraph) (hM : M.IsMatching)
      (hn : 2*k ≤ M.verts.ncard) (hconn : ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) :
      ∃ i, cycleGraph (2*m) ⊑ c i := by
    let w := (4*m)/t
    have hKt : cut t ≤ K := Finset.le_sup (f := cut) (mem_range.mpr (by omega : t < B+1))
    have hw : cut t ≤ w := (Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_le_mul hKt hB).trans (by omega))
    refine ⟨i,emb t _ _ w k (c i) p (R i) M (even_two_mul m) (by omega) (by omega) hw
      (by simpa using hroom t k ht hB hk) ?_ ?_ ?_ hM hn hconn⟩
    · intro u v huv
      exact P.disjoint (e u).property (e v).property (pi.ne huv)
    · intro u
      exact ⟨by simpa [w,t,p] using hp.average_le_card_part (e u).property,
        by simpa [w,t,p] using hp.card_part_le_average_add_one (e u).property⟩
    · intro u v huv
      exact ⟨(huv.2.1 i).mono hη,huv.2.2⟩
  by_cases cyc : ∃ i, cycleGraph (2*m) ⊑ c i
  · exact Or.inl cyc
  by_cases hugeCut : OversizedCut R k b
  · obtain ⟨i,M,hM,hn,hconn⟩ := matching_of_oversized_cut R exc cover hbk bound hugeCut
    exact Or.inl (cycle_of_matching M hM hn.ge hconn)
  by_cases intBound : InternalBound R k b
  swap
  · unfold InternalBound at intBound
    push Not at intBound
    obtain ⟨i,X,Y,a,c',hdis,hex,hk',hpos,hx,hy,hwide,edges⟩ := intBound
    obtain ⟨M,hM,hn,hconn⟩ := matching_from_exclusive_density R exc i cover X Y hdis hex bound hpos hx hy hwide edges
    exact Or.inl (cycle_of_matching M hM (hk' ▸ hn.ge) hconn)
  exact Or.inr ⟨hugeCut,intBound⟩

/-- A smallest class of size at most t/J+3 yields a host cycle or the EC2
partition. J depends only on the requested EC2 precision, independently of H.
Increasing the reduced colour-density threshold to 1/J retains all six
exclusivities and the component bound and makes the fixed-slack embedding
theorem applicable. -/
theorem tiny_endpoint (α : ℝ) (ha : 0 < α) :
    ∃ J : ℕ, 2400 ≤ J ∧ ∀ᶠ H : ℕ in atTop, ∀ η : ℝ, η ≤ (1/(H:ℝ))^2 →
      ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj],
      (⊤ : SimpleGraph (Fin (4*m))).IsEdgeColouring c →
      ∀ (P : Finpartition (univ : Finset (Fin (4*m)))) (idx : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition → H*H ≤ P.parts.card → P.parts.card ≤ B →
      let t := P.parts.card
      let d := ⌈(1/(H:ℝ))*t⌉₊
      let R := palette c (fun u => (idx u).val) η (1/(H:ℝ))
      ∀ E : Finset (Fin t × Fin t), E.card < (d+1)^2 →
      (∀ x y, x≠y → (x,y) ∉ E → ∃ i, (R i).Adj x y) →
      (∀ i u, (component (R i) u).card+t/4 ≤ t) →
      ∀ (F : Fin 4 → Finset (Fin t)) (σ : Equiv.Perm (Fin 3)), Monotone (fun i => (F i).card) →
      Pairwise (fun i j => Disjoint (F i) (F j)) → Pattern R F σ →
      t ≤ (∑ j, (F j).card)+2*d → t/4-8*(t/H+3) ≤ (F 1).card → (F 0).card ≤ t/J+3 →
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨ HostEC2 c α := by
  classical
  obtain ⟨β,hβ,round⟩ := block_room α ha
  obtain ⟨J,hJ,pos,third,prec⟩ := (transfer_precision α β ha hβ).exists
  obtain ⟨η₀,hη₀,cb⟩ := matching_constraints (1/(J:ℝ)) (1/(J:ℝ)) pos pos
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η₀)
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop (max J N)] with H hH
  have jh : J ≤ H := (le_max_left ..).trans hH
  have zeroH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have zeroJ : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hh : (1/(H:ℝ)) ≤ 1/(J:ℝ) := by gcongr
  have small : (1/(H:ℝ))^2 ≤ η₀ := by
    have hn' : (1:ℝ) < η₀*H := by
      have h := (div_lt_iff₀ hη₀).mp hN
      have le : (N:ℝ) ≤ H := by exact_mod_cast (le_max_right J N).trans hH
      nlinarith only [h,mul_le_mul_of_nonneg_left le hη₀.le]
    have r := (div_le_iff₀ zeroH).mpr hn'.le
    have lim : 1/(H:ℝ) ≤ 1 := hh.trans (third.trans (by norm_num))
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(H:ℝ)) (sub_nonneg.mpr lim)]
  intro η hη B
  filter_upwards [cb B,round B] with m embed hr
  intro c dec hc P idx hp ht hB
  dsimp only
  intro E err cover cap F σ ord dis pat cnt low tiny
  let t := P.parts.card
  let p := fun i => (idx i).val
  let R := palette c p η (1/(H:ℝ))
  let R' := palette c p η (1/(J:ℝ))
  let d := ⌈(1/(H:ℝ))*t⌉₊
  let k := ⌈(1/4+1/(J:ℝ))*t⌉₊
  let Q := t/4
  let e := t/J+3
  have jt : J*J ≤ t := (Nat.mul_le_mul jh jh).trans ht
  obtain ⟨hq,hq',ep,eqSize,dd,klo,khi,sc⟩ := host_parameters J t hJ jt
  have dsmall : d ≤ e := (Nat.ceil_mono (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (t:ℝ)))).trans dd
  have de : t/H+3 ≤ e := Nat.add_le_add_right (Nat.div_le_div_left jh (by omega)) _
  have mono (i) : R' i ≤ R i := fun _ _ h => ⟨h.1,h.2.1,hh.trans h.2.2⟩
  have ne (u) : (p u).Nonempty := P.nonempty_of_mem_parts (idx u).property
  have ds : Pairwise fun u v => Disjoint (p u) (p v) :=
    fun u v uv => P.disjoint (idx u).property (idx v).property (fun eq => uv (idx.injective (Subtype.ext eq)))
  have cover' (u v) (uv : u ≠ v) (out : (u,v) ∉ E) : ∃ i, (R' i).Adj u v := by
    obtain ⟨j,hj⟩ := cover u v uv out
    have sum := CommonPartition.density_sum c hc (ne u) (ne v) (ds uv)
    have realSum : ((c 0).edgeDensity (p u) (p v):ℝ) + (c 1).edgeDensity (p u) (p v) +
        (c 2).edgeDensity (p u) (p v) = 1 := by exact_mod_cast sum
    by_contra! no
    have weak (i) : ((c i).edgeDensity (p u) (p v):ℝ) < 1/J :=
      lt_of_not_ge fun high => no i ⟨uv,hj.2.1,high⟩
    linarith only [weak 0,weak 1,weak 2,realSum,third]
  have err' : E.card < (d+1)*(d+1) := by simpa only [sq,d,t] using err
  have cap' (i u) : (component (R' i) u).card + Q ≤ Fintype.card (Fin t) := by
    have le : component (R' i) u ⊆ component (R i) u := fun y hy =>
      (mem_component ..).mpr (((mem_component ..).mp hy).mono (mono i))
    simpa only [Fintype.card_fin] using (Nat.add_le_add_right (card_le_card le) Q).trans (cap i u)
  rcases embed c P η k d idx hp hB (hη.trans small) (by change 300*e ≤ Q at eqSize; change Q ≤ k at klo; omega)
    (Nat.le_ceil _) E err' cover' with cyc | ⟨noCut,inside⟩
  · exact Or.inl cyc
  have strong (i : Fin 3) : exclusive R' (σ i) (F 3) (F i.castSucc) :=
    fun x hx y hy j h => pat.1 i x hx y hy j (mono j h)
  have rem := card_sdiff_add_card_eq_card (subset_univ (F 3 ∪ F 1 ∪ F 2))
  rw [card_univ,Fintype.card_fin,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨dis (by decide : (3:Fin 4) ≠ 2),dis (by decide : (1:Fin 4) ≠ 2)⟩),
    card_union_of_disjoint (dis (by decide : (3:Fin 4) ≠ 1))] at rem
  rw [Fin.sum_univ_four] at cnt
  have few : (univ \ (F 3 ∪ F 1 ∪ F 2)).card ≤ 12*e := by change (F 0).card ≤ e at tiny; change t ≤ _ + 2*d at cnt; change _ + _ = t at rem; omega
  have wide : 2*d < (F 1).card := by change 300*e ≤ Q at eqSize; change Q-8*(t/H+3) ≤ (F 1).card at low; change 0 < e at ep; omega
  have ⟨g,part⟩ := small_fourth_class c hc p ne ds η _ pos.le Q e k d σ (F 3) (F 1) (F 2)
    (dis (by decide)) (dis (by decide)) (dis (by decide)) E cover' err' (strong 1) (strong 2) inside noCut cap'
    wide (wide.trans_le (ord (by decide))) (ord (by decide)) (ord (by decide)) few (by simpa using hq)
    (by simpa using hq') ep (by omega) dsmall klo khi
  have spec := prec t jt
  have bound : 3000*(e:ℝ)/Q+2*(1/(J:ℝ)) ≤ α/4 :=
    le_trans (by gcongr <;> norm_num) spec.2
  apply Or.inr
  apply host_of_cluster_ec2 c P idx hp ha.le bound _ ⟨g,σ,part⟩
  apply hr t (Q-14*e) (by change 300*e ≤ Q at eqSize; omega) hB
  apply spec.1.trans
  exact_mod_cast (show Q-42*e ≤ Q-14*e by omega)

end Erdos556.FourBlockSizes
end
section
open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.FourBlockSizes

theorem Erdos556.tiny_fourth_class :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2_H3_R1.H1 := by
  classical
  intro α ha
  obtain ⟨J,hJ,tiny⟩ := tiny_endpoint α ha
  refine ⟨J,by omega,?_⟩
  filter_upwards [tiny] with H htiny
  intro η _ hi B
  filter_upwards [htiny η hi B] with m hsmall
  dsimp only
  intro c dec hc P equip lo hi idx R graph exc input
  obtain ⟨E,hE,cover⟩ := exc
  obtain ⟨cap,F,σ,ord,dis,cov,small,midlo,centre,opposite⟩ := input
  let p := fun u => (idx u).val
  let τ := 1/(H:ℝ)
  have eq : R = palette c p η τ := by funext i; ext x y; exact graph i x y
  subst R
  apply hsmall c hc P idx equip lo hi E hE cover _ F σ ord dis ⟨centre,opposite⟩ cov midlo small
  intro i u
  have eq' (D : DecidablePred ((palette c p η τ i).Reachable u)) :
      @Finset.filter _ ((palette c p η τ i).Reachable u) D univ = component (palette c p η τ i) u := by
    ext; simp [component]
  simpa only [eq'] using cap i u
end
end Erdos556ClassificationProof

theorem OMA.solution : OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2_H3_R1.H1 :=
  Erdos556ClassificationProof.Erdos556.tiny_fourth_class
