import research.Erdos556.FourBlockClassification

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
