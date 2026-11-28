import research.Erdos556.VertexSizes
import research.Erdos556.TinyEndpoint
import research.Erdos556.EmbeddingInterface
import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2

open Finset SimpleGraph Filter
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer
namespace Erdos556.FourBlockSizes

theorem precision_for_weights (μ : ℝ) (hp : 0 < μ) :
    ∀ᶠ H : ℕ in atTop, ∀ t : ℕ, H*H ≤ t → 200*((t/H+3:ℕ):ℝ) ≤ μ*t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (400/μ)
  filter_upwards [eventually_ge_atTop (max 3 N)] with H hH
  have h3 : 3 ≤ H := (le_max_left ..).trans hH
  have pos : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hm : 400 ≤ (H:ℝ)*μ := ((div_lt_iff₀ hp).mp hN).le.trans (by gcongr; exact_mod_cast (le_max_right 3 N).trans hH)
  intro t ht
  have hq : H ≤ t/H := (Nat.le_div_iff_mul_le (by omega)).mpr ht
  have prod := Nat.mul_le_mul_right H (h3.trans hq)
  have flo := Nat.div_mul_le_self t H
  have nat : H*(t/H+3) ≤ 2*t := by nlinarith only [prod,flo]
  have h : (H:ℝ)*((t/H+3:ℕ):ℝ) ≤ 2*t := by exact_mod_cast nat
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [h,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (t:ℝ))]

set_option maxHeartbeats 2200000 in
/-- The entire four-block endpoint of the new reduction follows from precisely
the project's registered balanced and unbalanced embedding lemmas. The
smallest-class case is proved internally for arbitrary host accuracy. -/
theorem four_block_endpoint_of_embeddings
    (ec1 : OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H1)
    (ec3 : OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1.H3) :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2.H3 := by
  classical
  intro α ha
  obtain ⟨J,hJ,tiny⟩ := tiny_endpoint α ha
  obtain ⟨a,apos,balanced⟩ := ec1
  obtain ⟨μ₀,μpos,unbalanced⟩ := ec3
  have jpos : 0 < (J:ℝ) := by exact_mod_cast (show 0<J by omega)
  let μ := min μ₀ (min (a/8) (1/(J:ℝ)))
  have μp : 0 < μ := lt_min μpos (lt_min (by positivity) (by positivity))
  have sep : 8*μ ≤ a := by have := (min_le_right .. : μ ≤ min (a/8) (1/(J:ℝ))).trans (min_le_left ..); linarith
  have jp : μ*J ≤ 1 := (le_div_iff₀ jpos).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨δ,δpos,emb3⟩ := unbalanced μ μp (min_le_left ..)
  obtain ⟨L₁,emb1⟩ := eventually_atTop.mp (balanced a apos le_rfl)
  obtain ⟨L₃,emb₃⟩ := eventually_atTop.mp emb3
  filter_upwards [tiny,transfer_precision (min a δ) 1 (lt_min apos δpos) zero_lt_one,
    precision_for_weights μ μp] with H htiny hs hw
  intro η hη high B
  filter_upwards [htiny η high B,eventually_ge_atTop (max (B*B) (max L₁ L₃))] with m hsmall hm
  dsimp only
  intro c dec hc P equip lo hi idx R graph exc input
  obtain ⟨E,hE,cover⟩ := exc
  obtain ⟨cap,F,σ,ord,dis,cov,small0,midlo,midhi,halfhi,centre,opposite⟩ := input
  let t := P.parts.card
  let p := fun u => (idx u).val
  let τ := 1/(H:ℝ)
  let Q := t/4
  let e := t/H+3
  let d := ⌈τ*t⌉₊
  have eq : R = palette c p η τ := by funext i; ext x y; exact graph i x y
  subst R
  have pat : Pattern (palette c p η τ) F σ := ⟨centre,opposite⟩
  by_cases small : (F 0).card ≤ t/J+3
  · apply hsmall c hc P idx equip lo hi E hE cover _ F σ ord dis pat cov midlo small
    intro i u
    have eq' (D : DecidablePred ((palette c p η τ i).Reachable u)) :
        @Finset.filter _ ((palette c p η τ i).Reachable u) D univ = component (palette c p η τ i) u := by
      ext; simp [component]
    simpa only [eq'] using cap i u
  obtain ⟨qlo,qhi,ep,room,ds,klo,khi,sc⟩ := host_parameters H t hs.1 lo
  change 300*e ≤ Q at room
  change d ≤ e at ds
  change 0 < e at ep
  change Q-8*e ≤ (F 1).card at midlo
  change 24*e ≤ (F 0).card at small0
  have err : E.card < (d+1)*(d+1) := by simpa only [sq,d,t,τ] using hE
  obtain ⟨f,size,cuts⟩ := six_cut_partition c hc P idx equip η τ hs.2.1.le Q e d (by omega) ep ds F σ ord dis
    (by simpa only [Fintype.card_fin] using cov) (by omega) (by omega) E err cover pat
  let W := fun j : Fin 4 => univ.filter (fun x => f x=j)
  have sum : ∑ j, (W j).card = 4*m := by
    simpa [W] using (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm
  have sizes (j) : (F j).card*((4*m)/t) ≤ (W j).card ∧
      (W j).card ≤ ((F j).card+2*d)*((4*m)/t+1) := by
    obtain ⟨l,u⟩ := size j
    simp only [Fintype.card_fin] at l u
    refine ⟨l,u.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _))⟩
    split_ifs <;> omega
  have bnd : t*t ≤ m := (Nat.mul_le_mul hi hi).trans ((le_max_left ..).trans hm)
  have et : e ≤ t := by change 4*Q ≤ t at qlo; omega
  have options := vertex_size_alternatives (t:=t) (by omega) bnd ep ds (ds.trans et) (show 0<J by omega) jp μp sep
    (hw t lo) (fun j => (F j).card) (fun j => (W j).card) ord (fun j => by simpa using card_le_univ (F j))
    sum midlo midhi (Nat.lt_of_not_ge small) sizes
  let K := fun i => c (σ (namedColours i))
  let g := fun x => namedBlocks (f x)
  have coloured : (⊤ : SimpleGraph (Fin (4*m))).IsEdgeColouring K := recolour c hc (namedColours.trans σ)
  have dens (s : ℝ) (h : min a δ ≤ s) : PublishedDensity K g s := by
    apply published_density c f σ
    intro i j ij
    have lim := (hs.2.2.2 t lo).2
    have x : 12*(e:ℝ)/Q ≤ 9000*(e:ℝ)/Q := by gcongr <;> norm_num
    change 9000*(e:ℝ)/Q+2*τ ≤ min a δ/4 at lim
    have err' : 4*(12*(e:ℝ)/Q+2*τ) ≤ s := by linarith
    exact le_trans (by gcongr) (cuts i j ij)
  have labels (i) : Nat.card {x // g x=i} = (W (namedBlocks i)).card := card_label f i
  have use (cyc : ∃ i, cycleGraph (2*m) ⊑ K i) : ∃ i, cycleGraph (2*m) ⊑ c i := by
    obtain ⟨i,h⟩ := cyc; exact ⟨σ (namedColours i),h⟩
  left
  rcases options with bal | extSizes
  · have emb := emb1 (2*m) (by omega) (even_two_mul m)
    rw [show 2*(2*m)=4*m by omega] at emb
    apply use (emb K coloured g _ (dens a (min_le_left ..)))
    intro j
    rw [labels]
    convert bal (namedBlocks j) using 1 <;> push_cast <;> ring
  · have emb := emb₃ (2*m) (by omega) (even_two_mul m) δ δpos le_rfl
    rw [show 2*(2*m)=4*m by omega] at emb
    apply use (emb K coloured g _ (dens δ (min_le_right ..)))
    dsimp only
    simp only [labels]
    change (1-4/5*μ)*((2*m:ℕ):ℝ)/2 ≤ min ((W 3).card:ℝ) (min ((W 1).card:ℝ) ((W 2).card:ℝ)) ∧
      μ*((2*m:ℕ):ℝ)/2 ≤ ((W 0).card:ℝ) ∧
      max ((W 1).card:ℝ) (max ((W 2).card:ℝ) ((W 0).card:ℝ)) + μ*((2*m:ℕ):ℝ)/2 ≤ ((W 3).card:ℝ) ∧
      ((W 3).card:ℝ)+(W 0).card ≤ (1+3/10*μ)*((2*m:ℕ):ℝ)
    push_cast
    convert extSizes using 2 <;> ring

end Erdos556.FourBlockSizes
