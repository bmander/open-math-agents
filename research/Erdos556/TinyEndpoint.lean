import research.Erdos556.RemainingCases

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
  obtain ⟨η₀,hη₀,hemb⟩ := OMA.solution d δ hd hδ hδ₁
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
    have sum := OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1.density_sum c hc (ne u) (ne v) (ds uv)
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
