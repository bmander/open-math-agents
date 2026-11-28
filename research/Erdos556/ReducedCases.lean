import research.Erdos556.StabilityTransfer
import research.Erdos556.ConnectedCuts
import proofs.«Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H1.R1.H1»

open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer
open OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1

namespace Erdos556.ReducedCases

/-- The same three-colour regularity data as in the stability step of the reduction. -/
def Joint {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] (P : Finpartition (univ : Finset V)) (η : ℝ) : Prop :=
  ∃ E ⊆ P.parts.offDiag, (E.card : ℝ) ≤ P.parts.offDiag.card * η ∧
    ∀ xy ∈ P.parts.offDiag, xy ∉ E → (∀ i, (c i).IsUniform η xy.1 xy.2) ∧
      ∃ i, (1/3 : ℚ) ≤ (c i).edgeDensity xy.1 xy.2

/-- On an arbitrary bounded regular partition the large connected matching
already gives a cycle in the host. The two remaining alternatives are a large
monochromatic component and four blocks with the six exclusive cuts of the K₄ factorization. -/
theorem cases_of_partition (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d) (hd₁ : d ≤ 1/3) :
    ∃ η₀ > (0 : ℝ), ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj]
      (P : Finpartition (univ : Finset (Fin (4*m)))) (η : ℝ) (k b : ℕ)
      (e : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition → P.parts.card ≤ B → η ≤ η₀ → Joint c P η →
      (P.parts.offDiag.card : ℝ)*η < ((b : ℝ)+1)^2 → b < k →
      (1/4 + γ) * P.parts.card ≤ (k : ℝ) →
      let R := palette c (fun j => (e j).val) η d
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨
      ((∃ i u, P.parts.card < (component (R i) u).card + k + 6*b) ∨ FourBlocks R b (b+b)) ∧
        ¬OversizedCut R k b := by
  classical
  obtain ⟨δ,hδ,hδ₁,room⟩ := matching_room γ hγ
  obtain ⟨η₀,hη₀,hemb⟩ := OMA.solution d δ hd hδ hδ₁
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
      (hn : M.verts.ncard = 2*k) (hconn : ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) :
      ∃ i, cycleGraph (2*m) ⊑ c i := by
    let w := (4*m)/t
    have hKt : cut t ≤ K := Finset.le_sup (f := cut) (mem_range.mpr (by omega : t < B+1))
    have hw : cut t ≤ w := (Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_le_mul hKt hB).trans (by omega))
    refine ⟨i,emb t _ _ w k (c i) p (R i) M (even_two_mul m) (by omega) (by omega) hw
      (by simpa using hroom t k ht hB hk) ?_ ?_ ?_ hM hn.ge hconn⟩
    · intro u v huv
      exact P.disjoint (e u).property (e v).property (pi.ne huv)
    · intro u
      exact ⟨by simpa [w,t,p] using hp.average_le_card_part (e u).property,
        by simpa [w,t,p] using hp.card_part_le_average_add_one (e u).property⟩
    · intro u v huv
      exact ⟨(huv.2.1 i).mono hη,huv.2.2⟩
  change (∃ i, cycleGraph (2*m) ⊑ c i) ∨
    ((∃ i u, t < (component (R i) u).card + k + 6*b) ∨ FourBlocks R b (b+b)) ∧ ¬OversizedCut R k b
  by_cases hugeCut : OversizedCut R k b
  · obtain ⟨i,M,hM,hn,hconn⟩ := matching_of_oversized_cut R exc cover hbk bound hugeCut
    exact Or.inl (cycle_of_matching M hM hn hconn)
  by_cases big : ∃ i u, t < (component (R i) u).card + k + 6*b
  · exact Or.inr ⟨Or.inl big,hugeCut⟩
  have cap (i) (u : Fin t) : (component (R i) u).card + k + 5*b + b ≤ Fintype.card (Fin t) := by
    have h := not_lt.mp (fun hc => big ⟨i,u,hc⟩)
    simp only [Fintype.card_fin]
    omega
  rcases small_components_of_few_missing R exc cover hbk bound cap with hmch | hf
  · obtain ⟨i,M,hM,hn,hconn⟩ := hmch
    exact Or.inl (cycle_of_matching M hM hn hconn)
  · exact Or.inr ⟨Or.inr hf,hugeCut⟩


/-- Every sufficiently large three-coloured K_(4m) has a bounded common
regular partition on which the classification has just these two residual
cases if there is no monochromatic C_(2m). The precision ξ and the
matching surplus γ can be chosen arbitrarily small. -/
theorem three_colour_cases (γ ξ d : ℝ) (hξ : 0 < ξ) (hξγ : ξ ≤ γ)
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
      ((∃ i u, t < (component (R i) u).card + k + 6*b) ∨ FourBlocks R b (b+b)) ∧
        ¬OversizedCut R k b := by
  classical
  have hγ := hξ.trans_le hξγ
  obtain ⟨η₀,hη₀,hcases⟩ := cases_of_partition γ d hγ hd hd₁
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
