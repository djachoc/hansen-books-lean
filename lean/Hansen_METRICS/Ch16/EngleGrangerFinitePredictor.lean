import Hansen_METRICS.Ch16.EngleGrangerGrowingGram

noncomputable section

open Filter Matrix Set WithLp
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The scalar population autocovariance matrix for the first `q` lags. -/
def engleGrangerPopulationLagGram (γ : ℤ → ℝ) (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => γ ((i.val : ℤ) - j.val)

/-- ECON Theorem 16.20. The scalar population lag predictor in the finite normal equations. -/
def engleGrangerFinitePredictor (γ : ℤ → ℝ) (q : ℕ) : Fin q → ℝ :=
  (engleGrangerPopulationLagGram γ q)⁻¹ *ᵥ fun i => γ ((i.val : ℤ) + 1)

/-- ECON Theorem 16.20. A summable first moment of the infinite predictor
and a uniform population inverse bound give convergence in coefficient ℓ¹
of the finite Yule-Walker predictor to the restricted infinite predictor. -/
theorem engleGranger_finite_predictor_l1_tendsto (a : ℕ → ℝ) (γ : ℤ → ℝ)
    (ha : Summable fun j : ℕ => ((j : ℝ)+1) * |a j|)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hγ : ∀ k, |γ k| ≤ M)
    (hInv : ∀ q, IsUnit (engleGrangerPopulationLagGram γ q).det ∧
      ‖(engleGrangerPopulationLagGram γ q)⁻¹‖ ≤ B)
    (hYW : ∀ i : ℕ, γ ((i:ℤ)+1) = ∑' j : ℕ, a j * γ ((i:ℤ)-j)) :
    Tendsto (fun q => ∑ i : Fin q, |engleGrangerFinitePredictor γ q i - a i.val|)
      atTop (𝓝 0) := by
  let w (j : ℕ) := ((j : ℝ)+1) * |a j|
  let tail (q : ℕ) := ∑' j : ℕ, w (j+q)
  have hwt (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have htail (q : ℕ) : 0 ≤ tail q := tsum_nonneg fun j => hwt (j+q)
  have hT : Tendsto tail atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' j, w j)).sub ha.hasSum.tendsto_sum_nat
    rw [sub_self] at h
    refine h.congr fun q => ?_
    rw [← ha.sum_add_tsum_nat_add q]
    ring
  have hlim : Tendsto (fun q => (B*M)*tail q) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT.const_mul (B*M)
  apply squeeze_zero (fun q => Finset.sum_nonneg fun i _ => abs_nonneg _) _ hlim
  intro q
  by_cases hq : q = 0
  · subst q
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  let A := engleGrangerPopulationLagGram γ q
  let x : Fin q → ℝ := fun i => a i.val
  let v : Fin q → ℝ := fun i => γ ((i.val : ℤ)+1)
  let r : Fin q → ℝ := fun i => ∑' j : ℕ, a (j+q) * γ ((i.val : ℤ)-(j+q : ℕ))
  have ha' : Summable fun j => |a j| := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg (a j)) _ ha
    intro j
    have hj : 1 ≤ (j : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj (abs_nonneg (a j))
  have hRow (i : Fin q) : Summable fun j : ℕ => a j * γ ((i.val : ℤ)-j) := by
    refine Summable.of_norm_bounded (ha'.mul_right M) fun j => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hγ _) (abs_nonneg _)
  have hEq (i : Fin q) : v i = (A *ᵥ x) i + r i := by
    change γ ((i.val:ℤ)+1) = _
    rw [hYW i.val, ← (hRow i).sum_add_tsum_nat_add q]
    change _ = (∑ j : Fin q, γ ((i.val : ℤ)-j.val) * a j.val) + r i
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => γ ((i.val : ℤ)-j) * a j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _
  have hVec : v - A *ᵥ x = r := by
    funext i
    exact sub_eq_iff_eq_add.mpr ((hEq i).trans (add_comm _ _))
  have hDiff : engleGrangerFinitePredictor γ q - x = A⁻¹ *ᵥ r := by
    change A⁻¹ *ᵥ v - x = _
    rw [← hVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hInv q).1,
      Matrix.one_mulVec]
  have hRb (i : Fin q) : |r i| ≤ (M / (q : ℝ)) * tail q := by
    let f (j : ℕ) := a (j+q) * γ ((i.val : ℤ)-(j+q : ℕ))
    have hfs : Summable f := (summable_nat_add_iff q).2 (hRow i)
    have hws : Summable (fun j : ℕ => w (j+q)) := (summable_nat_add_iff q).2 ha
    have hpt (j : ℕ) : ‖f j‖ ≤ (M/(q : ℝ)) * w (j+q) := by
      have hcast : (q : ℝ) ≤ ((j+q : ℕ) : ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hA : (q : ℝ) * |a (j+q)| ≤ w (j+q) := mul_le_mul_of_nonneg_right hcast (abs_nonneg _)
      rw [Real.norm_eq_abs, show f j = a (j+q) * γ ((i.val : ℤ)-(j+q : ℕ)) from rfl, abs_mul]
      calc
        _ ≤ |a (j+q)| * M := mul_le_mul_of_nonneg_left (hγ _) (abs_nonneg _)
        _ = (M/(q : ℝ)) * ((q : ℝ) * |a (j+q)|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hA (div_nonneg hM hq'.le)
    have hAbs : Summable fun j => ‖f j‖ := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hpt
      (hws.mul_left (M/(q : ℝ)))
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hAbs).trans (by
      change (∑' j, ‖f j‖) ≤ (M/(q : ℝ)) * ∑' j : ℕ, w (j+q)
      rw [← tsum_mul_left]
      exact hAbs.tsum_le_tsum hpt (hws.mul_left _))
  let rv : EuclideanSpace ℝ (Fin q) := toLp 2 r
  let d : EuclideanSpace ℝ (Fin q) := toLp 2 (engleGrangerFinitePredictor γ q - x)
  have hd : d = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ rv := by
    apply WithLp.ofLp_injective
    exact hDiff
  have hDn : ‖d‖ ≤ B * ‖rv‖ := by
    rw [hd]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm rv).trans
      (mul_le_mul_of_nonneg_right (hInv q).2 (norm_nonneg _))
  have H : 0 ≤ (M/(q : ℝ))*tail q := mul_nonneg (div_nonneg hM hq'.le) (htail q)
  have hRn : ‖rv‖ ≤ Real.sqrt q * ((M/(q : ℝ))*tail q) := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq H, ← Real.sqrt_mul hq'.le]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ i : Fin q, ((M/(q : ℝ))*tail q)^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hRb i) 2
      _ = _ := by simp
  have hCauchy : (∑ i : Fin q, |engleGrangerFinitePredictor γ q i - a i.val|) ≤ Real.sqrt q * ‖d‖ := by
    have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin q => 1)
      (fun i => |engleGrangerFinitePredictor γ q i - a i.val|)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, EuclideanSpace.norm_eq, Real.norm_eq_abs, d, x, WithLp.ofLp_toLp, Pi.sub_apply] using hs
  calc
    _ ≤ Real.sqrt q * (B * (Real.sqrt q * ((M/(q : ℝ))*tail q))) := by
      refine hCauchy.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact hDn.trans (mul_le_mul_of_nonneg_left hRn hB)
    _ = (Real.sqrt q)^2 * (B * ((M/(q : ℝ))*tail q)) := by ring
    _ = (B*M)*tail q := by rw [Real.sq_sqrt hq'.le]; field_simp

end Hansen_METRICS.Ch16
