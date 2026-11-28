import research.Erdos556.FourBlockClassification

/-- Numerical part of the Benevides–Skokan EC1/EC3 distinction, in units
of one quarter of the host. A fourth class below μq is the separate
three-principal-class regime. Otherwise the six-cut pattern satisfies the
balanced EC1 size conditions or the EC3 conditions with c₁=4/5, c₂=3/10. -/
theorem Erdos556.FourBlockSizes.ec1_or_ec3_sizes
    {a b c d q err α μ : ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ μ) (sep : 3*μ ≤ α)
    (db : d ≤ b) (bc : b ≤ c) (ca : c ≤ a)
    (midLo : q-err ≤ b) (midHi : c ≤ q+err)
    (halfLo : 2*q-err ≤ a+d) (halfHi : a+d ≤ 2*q+err)
    (tol : err ≤ (3/5)*μ*q) :
    d < μ*q ∨
    ((1-α)*q ≤ a ∧ (1-α)*q ≤ b ∧ (1-α)*q ≤ c ∧ (1-α)*q ≤ d) ∨
    ((1-(4/5)*μ)*q ≤ min a (min b c) ∧ μ*q ≤ d ∧
      max b (max c d)+μ*q ≤ a ∧ a+d ≤ (1+(3/10)*μ)*(2*q)) := by
  rcases lt_or_ge d (μ*q) with small | lower
  · exact Or.inl small
  right
  by_cases balanced : (1-α)*q ≤ d
  · exact Or.inl ⟨balanced.trans ((db.trans bc).trans ca),balanced.trans db,balanced.trans (db.trans bc),balanced⟩
  right
  rw [min_eq_left bc,min_eq_right (bc.trans ca),max_eq_left (db.trans bc),max_eq_right bc]
  have μq := mul_nonneg hm hq
  have αq := mul_le_mul_of_nonneg_right sep hq
  push Not at balanced
  refine ⟨?_,lower,?_,?_⟩ <;> nlinarith
