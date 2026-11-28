import research.Erdos556.SixCutPartition

open Finset SimpleGraph Filter
namespace Erdos556.FourBlockSizes

/-- Multiplying class sizes by the number of clusters avoids dividing by a
rounded cluster size. The first inequality has only one unit of error per
cluster. The second also allows the uncovered clusters to join one class. -/
theorem scale_class {t m a v e d : ℕ} (ht : 0 < t) (tm : t*t ≤ m) (a_t : a ≤ t)
    (ep : 0 < e) (de : d ≤ e) (dt : d ≤ t)
    (low : a*((4*m)/t) ≤ v) (high : v ≤ (a+2*d)*((4*m)/t+1)) :
    4*a*m ≤ t*v+m ∧ t*v ≤ 4*a*m+12*e*m := by
  let w := (4*m)/t
  have flo := Nat.div_mul_le_self (4*m) t
  have rem := Nat.mod_add_div (4*m) t
  have rem' := Nat.mod_lt (4*m) ht
  have lr : 4*m ≤ t*w+t := by dsimp [w]; omega
  have ur : t*(w+1) ≤ 4*m+t := by dsimp [w]; nlinarith only [flo]
  have ac := Nat.mul_le_mul_right t a_t
  have dc := Nat.mul_le_mul_right t dt
  have dm := Nat.mul_le_mul_right m de
  have em := Nat.mul_le_mul_right m (show 1≤e by omega)
  change a*w ≤ v at low
  change v ≤ (a+2*d)*(w+1) at high
  constructor
  · nlinarith only [Nat.mul_le_mul_left t low,Nat.mul_le_mul_left a lr,ac,tm]
  · nlinarith only [Nat.mul_le_mul_left t high,Nat.mul_le_mul_left (a+2*d) ur,ac,dc,tm,dm,em]

/-- Host EC1/EC3 size conditions at fixed μ, including the rounding when
two cluster classes have equal size. The hypothesis on the smallest class
is the complement of the range handled by tiny_endpoint. -/
theorem vertex_size_alternatives {t m J e d : ℕ} {α μ : ℝ}
    (ht : 0 < t) (tm : t*t ≤ m) (ep : 0 < e) (de : d ≤ e) (dt : d ≤ t)
    (jp : 0 < J) (jμ : μ*J ≤ 1) (μp : 0 < μ) (gap : 8*μ ≤ α)
    (precision : 200*(e:ℝ) ≤ μ*t) (F W : Fin 4 → ℕ)
    (ord : Monotone F) (ft : ∀ j, F j ≤ t) (total : ∑ j,W j = 4*m)
    (low1 : t/4-8*e ≤ F 1) (high2 : F 2 ≤ t/4+2*e) (notTiny : t/J+3 < F 0)
    (weights : ∀ j, F j*((4*m)/t) ≤ W j ∧ W j ≤ (F j+2*d)*((4*m)/t+1)) :
    (∀ j, (1-α)*(m:ℝ) ≤ W j) ∨
    ((1-(4/5)*μ)*(m:ℝ) ≤ min (W 3:ℝ) (min (W 1:ℝ) (W 2:ℝ)) ∧
      μ*m ≤ (W 0:ℝ) ∧ max (W 1:ℝ) (max (W 2:ℝ) (W 0:ℝ))+μ*m ≤ W 3 ∧
      (W 3:ℝ)+W 0 ≤ (1+(3/10)*μ)*(2*m)) := by
  have htp : 0 < (t:ℝ) := by exact_mod_cast ht
  have jpos : 0 < (J:ℝ) := by exact_mod_cast jp
  have bounds (j) := scale_class ht tm (ft j) ep de dt (weights j).1 (weights j).2
  have left (j) : 4*(F j:ℝ)*m ≤ t*(W j:ℝ)+m := by exact_mod_cast (bounds j).1
  have right (j) : (t:ℝ)*W j ≤ 4*(F j:ℝ)*m+12*e*m := by exact_mod_cast (bounds j).2
  have prec := mul_le_mul_of_nonneg_right precision (by positivity : 0 ≤ (m:ℝ))
  have ep' : (1:ℝ) ≤ e := by exact_mod_cast (show 1≤e by omega)
  have em := mul_le_mul_of_nonneg_right ep' (by positivity : 0 ≤ (m:ℝ))
  have quarter := Nat.mod_add_div t 4
  have rem := Nat.mod_lt t (by decide : 0 < 4)
  have lower (j) (h : (1:Fin 4) ≤ j) : (1-μ/5)*(m:ℝ) ≤ W j := by
    have r := ord h
    have diff : (t:ℝ) ≤ 4*(F j:ℝ)+35*e := by exact_mod_cast (show t ≤ 4*F j+35*e by omega)
    apply le_of_mul_le_mul_left _ htp
    nlinarith only [mul_le_mul_of_nonneg_right diff (by positivity : 0 ≤ (m:ℝ)),left j,prec,em]
  have upper (j) (h : j ≤ (2:Fin 4)) : (W j:ℝ) ≤ (1+μ/5)*m := by
    have r := ord h
    have diff : 4*(F j:ℝ) ≤ t+8*e := by exact_mod_cast (show 4*F j ≤ t+8*e by omega)
    apply le_of_mul_le_mul_left _ htp
    nlinarith only [mul_le_mul_of_nonneg_right diff (by positivity : 0 ≤ (m:ℝ)),right j,prec]
  have comparable (j) : (W 0:ℝ) ≤ W j + μ/5*m := by
    have diff : (F 0:ℝ) ≤ F j := by exact_mod_cast ord (Fin.zero_le j)
    apply le_of_mul_le_mul_left _ htp
    nlinarith only [mul_le_mul_of_nonneg_right diff (by positivity : 0 ≤ (m:ℝ)),left j,right 0,prec,em]
  have fixed : μ*m ≤ (W 0:ℝ) := by
    have modh := Nat.mod_add_div t J
    have remh := Nat.mod_lt t jp
    have ih : t < (t/J+1)*J := by nlinarith only [modh,remh]
    have product := Nat.mul_le_mul_right J (show t/J+1 ≤ F 0 by omega)
    have one : 1 ≤ F 0 := (by decide : 1 ≤ 3).trans ((Nat.le_add_left 3 (t/J)).trans notTiny.le)
    have mult := Nat.mul_le_mul_right J one
    have margin : t + J ≤ 4*F 0*J := by nlinarith only [ih,product,mult]
    have margin' : (t:ℝ)+J ≤ 4*(F 0:ℝ)*J := by exact_mod_cast margin
    apply le_of_mul_le_mul_left _ htp
    apply le_of_mul_le_mul_left _ jpos
    nlinarith only [mul_le_mul_of_nonneg_right jμ (by positivity : 0 ≤ (t:ℝ)*m),
      mul_le_mul_of_nonneg_right margin' (by positivity : 0 ≤ (m:ℝ)),mul_le_mul_of_nonneg_left (left 0) jpos.le]
  have numer := mul_le_mul_of_nonneg_right gap (by positivity : 0 ≤ (m:ℝ))
  have μm := mul_nonneg μp.le (by positivity : 0 ≤ (m:ℝ))
  by_cases bal : (1-α/2)*(m:ℝ) ≤ W 0
  · exact Or.inl (fun j => by nlinarith only [numer,bal,comparable j,μm])
  right
  rw [Fin.sum_univ_four] at total
  have total' : (W 0:ℝ)+W 1+W 2+W 3 = 4*m := by exact_mod_cast total
  have b := lower 1 (by decide); have c := lower 2 (by decide)
  have a := lower 3 (by decide)
  have ub := upper 1 (by decide); have uc := upper 2 (by decide)
  push Not at bal
  refine ⟨le_min ?_ (le_min ?_ ?_),fixed,?_,?_⟩
  · nlinarith only [a,μm]
  · nlinarith only [b,μm]
  · nlinarith only [c,μm]
  · rw [←le_sub_iff_add_le,max_le_iff,max_le_iff]
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  · nlinarith only [b,c,total',μm]

end Erdos556.FourBlockSizes
