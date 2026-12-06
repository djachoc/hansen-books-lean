import Hansen_METRICS.Ch16.DickeyFullerLimitSupport
import Hansen_METRICS.Ch16.BrownianSpatialTransform

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix Kronecker

namespace Hansen_METRICS.Ch16

private def dfAffineGrid : Fin 2 → UnitTime := ![
  ⟨(1:ℝ)/2, by constructor <;> norm_num⟩, ⟨1, zero_le_one, le_rfl⟩]

private def dfAffineChange (p : UnitPath 1) : ℝ :=
  2 * p (dfAffineGrid 0,0) - p (dfAffineGrid 1,0)

private theorem dfAffineChange_marginal {ν : Measure (UnitPath 1)}
    (hν : IsVectorBrownianPathLaw 1 ν) : ν.map dfAffineChange = gaussianReal 0 1 := by
  let T := Fin 2 × Fin 1
  let X := EuclideanSpace ℝ T
  let Z := EuclideanSpace ℝ (Fin 1)
  let f (p : UnitPath 1) : X := WithLp.toLp 2 (fun c : T => p (dfAffineGrid c.1,c.2))
  let V : Matrix T T ℝ := brownianTimeCovariance dfAffineGrid ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let A : Matrix (Fin 1) T ℝ := fun _ j => if j.1 = 0 then 2 else -1
  let L : X →L[ℝ] Z := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let Q : Z →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i =>
    (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (dfAffineGrid i.1,i.2)).continuous.measurable)
  have hνf : ν.map f = multivariateGaussian 0 V := hν.gaussian_marginals dfAffineGrid
  have hV : V.PosSemidef :=
    (brownianTimeCovariance_posSemidef dfAffineGrid).kronecker (Matrix.PosSemidef.one)
  have hA : A * V * Aᵀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    change (∑ k : T, (∑ l : T, A 0 l * V l k) * A 0 k) = 1
    norm_num [T, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, A, V,
      Matrix.kroneckerMap_apply, brownianTimeCovariance, dfAffineGrid]
  have hL : (ν.map f).map L = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hνf]
    exact (multivariateGaussian_zero_map_matrix hV A).trans (congrArg (multivariateGaussian (0:Z)) hA)
  have hQL : ((ν.map f).map L).map Q = gaussianReal 0 1 := by
    rw [hL]
    change (multivariateGaussian (0 : Z) (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
      (fun x : Z => x.ofLp 0) = _
    simpa using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : Z))
        (Matrix.PosSemidef.one (R := ℝ)) (i := 0)).map_eq
  rw [Measure.map_map L.continuous.measurable hf, Measure.map_map Q.continuous.measurable
    (L.continuous.measurable.comp hf)] at hQL
  have hEq : Q ∘ (L ∘ f) = dfAffineChange := by
    funext p
    change (∑ j : T, A 0 j * p (dfAffineGrid j.1,j.2)) = _
    norm_num [T, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, A, dfAffineChange] ; ring
  rwa [hEq] at hQL

/-- The squared integral after subtracting any affine path from scalar
standard Brownian motion is almost surely strictly positive. -/
theorem scalarBrownian_affineResidual_squareIntegral_pos_ae {ν : Measure (UnitPath 1)}
    (hν : IsVectorBrownianPathLaw 1 ν) :
    ∀ᵐ p ∂ν, ∀ a b : ℝ, 0 < scalarPathSquareIntegral
      (removeAffinePath p (fun _ => a) (fun _ => b)) := by
  let t0 : UnitTime := ⟨0, le_rfl, zero_le_one⟩
  have h0 := scalarBrownian_start_eq_zero_ae hν t0 rfl
  have hMeas : Measurable dfAffineChange := by
    unfold dfAffineChange
    let H (i : Fin 2) := lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (dfAffineGrid i,0)
    exact (measurable_const.mul (H 0).continuous.measurable).sub (H 1).continuous.measurable
  have hC : ∀ᵐ p ∂ν, dfAffineChange p ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change ν (dfAffineChange ⁻¹' {0}) = 0
    rw [← Measure.map_apply hMeas (measurableSet_singleton _), dfAffineChange_marginal hν,
      gaussianReal_apply 0 one_ne_zero]
    simp
  filter_upwards [h0,hC,hν.continuous_paths] with p hp0 hpC hpCont
  intro a b
  let q := removeAffinePath p (fun _ => a) (fun _ => b)
  have hq (t : UnitTime) : q (t,0) = p (t,0) - a - (t : ℝ) * b := rfl
  have hqt : Continuous (fun t : UnitTime => q (t,0)) := by
    simp_rw [hq]
    exact ((hpCont 0).sub continuous_const).sub (continuous_subtype_val.mul continuous_const)
  have hQ : ∃ t : UnitTime, q (t,0) ≠ 0 := by
    by_contra! hn
    have h0' := hn t0
    have h1' := hn (dfAffineGrid 1)
    have hhalf := hn (dfAffineGrid 0)
    have ht0 : (t0 : ℝ) = 0 := rfl
    have ht1 : (dfAffineGrid 1 : ℝ) = 1 := rfl
    have hth : (dfAffineGrid 0 : ℝ) = (1:ℝ)/2 := rfl
    rw [hq, ht0, hp0] at h0'
    rw [hq, ht1] at h1'
    rw [hq, hth] at hhalf
    apply hpC
    unfold dfAffineChange
    linarith
  unfold scalarPathSquareIntegral
  apply intervalIntegral.integral_pos zero_lt_one
  · have h : ContinuousOn (fun t : ℝ => unitPathCoordinate q 0 t) UnitTime := by
      apply (hqt.comp continuous_projIcc).continuousOn.congr
      intro t ht
      change t ∈ Icc (0:ℝ) 1 at ht
      change (if h : t ∈ UnitTime then q (⟨t,h⟩,0) else 0) =
        q (projIcc 0 1 zero_le_one t,0)
      rw [dite_eq_left ht, projIcc_of_mem zero_le_one ht]
    exact h.pow 2
  · intro t _
    exact sq_nonneg _
  · obtain ⟨t, ht⟩ := hQ
    refine ⟨t, t.prop, ?_⟩
    change 0 < (unitPathCoordinate q 0 t)^2
    unfold unitPathCoordinate
    rw [dite_eq_left t.prop]
    exact sq_pos_of_ne_zero ht

private theorem sum_dickeyFuller_differences (Y : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (Y (i+1) - Y i) = Y n - Y 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_dickeyFuller_clock_differences (Y : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (i+1 : ℝ) * (Y (i+1) - Y i) =
      (n : ℝ) * Y n - ∑ i ∈ Finset.range n, Y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Summation by parts for the Dickey-Fuller score after projecting on
an intercept and the right-endpoint time regressor. -/
theorem dickeyFuller_residualized_score (Y : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    (∑ i ∈ Finset.range n, (Y i - a - b * ((i+1 : ℝ) / n)) * (Y (i+1) - Y i)) =
      ((Y n)^2 - (Y 0)^2 - ∑ i ∈ Finset.range n, (Y (i+1)-Y i)^2)/2 -
        a * (Y n - Y 0) -
        b * (Y n - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i) := by
  have hNum := dickeyFuller_score_identity Y n
  have hClock := sum_dickeyFuller_clock_differences Y n
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hScale : (n : ℝ)⁻¹ * ((n : ℝ) * Y n - ∑ i ∈ Finset.range n, Y i) =
      Y n - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  calc
    _ = (∑ i ∈ Finset.range n, Y i * (Y (i+1)-Y i)) -
        a * (∑ i ∈ Finset.range n, (Y (i+1)-Y i)) -
        b * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (i+1 : ℝ) * (Y (i+1)-Y i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [sum_dickeyFuller_differences, hClock, hScale]
      linarith only [hNum]

end Hansen_METRICS.Ch16

