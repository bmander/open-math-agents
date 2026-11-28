import research.Erdos556.HostTransfer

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

/-- Both remaining hypotheses receive the same bounded regular partition,
cut bounds, and missing-pair certificate. Each only concerns its specified
configuration in an actual host colouring. -/
def FinishConfiguration (configuration :
    ∀ t : ℕ, (Fin 3 → SimpleGraph (Fin t)) → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ᶠ H : ℕ in atTop, ∀ η : ℝ, 0 < η → η ≤ (1/(H:ℝ))^2 →
    ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj],
      (⊤ : SimpleGraph (Fin (4*m))).IsEdgeColouring c →
      ∀ (P : Finpartition (univ : Finset (Fin (4*m)))) (idx : Fin P.parts.card ≃ P.parts),
      P.IsEquipartition → H*H ≤ P.parts.card → P.parts.card ≤ B → Joint c P η →
      let t := P.parts.card
      let k := ⌈(1/4+1/(H:ℝ))*t⌉₊
      let d := ⌈(1/(H:ℝ))*t⌉₊
      let R := palette c (fun u => (idx u).val) η (1/(H:ℝ))
      ¬OversizedCut R k d → InternalBound R k d → Evidence R k d →
      configuration t R (t/4) (t/H+3) k d →
      (∃ i, cycleGraph (2*m) ⊑ c i) ∨ HostEC2 c α

end Erdos556.FourBlockSizes

namespace Erdos556.ResearchReduction

/-- Finish the large-component configuration, whose unmatched set is
independent and almost spanned by another colour. -/
def H1 : Prop := FinishConfiguration (fun t R _ _ k d =>
  ∃ i u, t < (component (R i) u).card+k+6*d ∧ OtherColourSplit R i u k d)

/-- Finish the exclusive four-block pattern with two near-quarter middle
classes and a complementary pair of total size near half. -/
def H2 : Prop := FinishConfiguration (fun _ R Q e k d => QuarterPair R Q e k d)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2.H1 := by
  intro large pair α ha
  obtain ⟨β,hβ,rounding⟩ := block_room α ha
  obtain ⟨H,spec,largeH,pairH⟩ := ((transfer_precision α β ha hβ).and
    ((large α ha).and (pair α ha))).exists
  obtain ⟨η,hη,regular,hosts⟩ := host_cases H spec.1 _ spec.2.1 spec.2.2.1
  obtain ⟨B,partitions⟩ := hosts (H*H)
  filter_upwards [partitions,rounding B,largeH η hη regular B,pairH η hη regular B]
    with m hp hr hl hq
  intro c dec hc
  obtain ⟨P,idx,equip,lo,hi,joint,rest⟩ := hp c hc
  rcases rest with cycle | ⟨cases,cut,inside,ev⟩
  · exact Or.inl cycle
  rcases cases with big | ec | middle
  · exact hl c hc P idx equip lo hi joint cut inside ev big
  · have spec' := spec.2.2.2 P.parts.card lo
    have ht : 0 < P.parts.card := by have := spec.1; have hp := Nat.mul_le_mul (show 1 ≤ H by omega) (show 1 ≤ H by omega); omega
    exact Or.inr (host_of_cluster_ec2 c P idx equip ha.le spec'.2
      (hr _ _ ht hi spec'.1) ec)
  · exact hq c hc P idx equip lo hi joint cut inside ev middle.1

end Erdos556.ResearchReduction
