import Hansen_METRICS.Ch17.Dummies
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace Hansen_METRICS.Ch17

/-- ECON Result (17.4 unbiasedness of pooled regression estimator).
At almost every realized full-rank panel design, the conditional outcome law
has linear mean, and the conditional mean of the pooled estimate is the slope. -/
theorem result_17_4_unbiasedness_pooled_regression_estimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ}
    (X : Ω → Matrix (Fin n) (Fin k) ℝ) (Y : Ω → Fin n → ℝ) (β : Fin k → ℝ)
    (hRank : ∀ᵐ x ∂(P.map X), x.rank = k)
    (hInt : ∀ᵐ x ∂(P.map X), ∀ i : Fin n,
      Integrable (fun y : Fin n → ℝ => y i) (condDistrib Y X P x))
    (hMean : ∀ᵐ x ∂(P.map X), ∀ i : Fin n,
      (∫ y, y i ∂(condDistrib Y X P x)) = (x *ᵥ β) i) :
    ∀ᵐ x ∂(P.map X), (∫ y, Ch03.olsCoef x y ∂(condDistrib Y X P x)) = β := by
  filter_upwards [hRank, hInt, hMean] with x hx hi hm
  exact Ch04.theorem_4_1 hx hi hm

/-- ECON Assumption 17.1. In the full-design conditional law, unit effects
and idiosyncratic disturbances are centered and uncorrelated across the
specified indices, with common variances within each component. -/
structure Assumption17_1 {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    {n N : ℕ} (u : Fin N → Ξ → ℝ) (e : Fin n → Ξ → ℝ) (v η : ℝ) : Prop where
  idiosyncratic_pos : 0 < v
  individual_nonnegative : 0 ≤ η
  individual_square : ∀ g, MemLp (u g) 2 Q
  error_square : ∀ l, MemLp (e l) 2 Q
  individual_mean : ∀ g, (∫ q, u g q ∂Q) = 0
  error_mean : ∀ l, (∫ q, e l q ∂Q) = 0
  individual_cov : ∀ g l, cov[u g, u l; Q] = if g = l then η else 0
  error_cov : ∀ i j, cov[e i, e j; Q] = if i = j then v else 0
  mixed_cov : ∀ i g, cov[u g, e i; Q] = 0

/-- ECON Assumption 17.1. The full error covariance, scaled by the
idiosyncratic variance, is identity plus the random-effects dummy Gram. -/
def randomEffectsCorrelation {n N : ℕ} (unit : Fin n → Fin N) (v η : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + (η / v) • (panelDummies unit * (panelDummies unit)ᵀ)

private theorem randomEffectsCorrelation_apply {n N : ℕ} (unit : Fin n → Fin N)
    (v η : ℝ) (i j : Fin n) :
    randomEffectsCorrelation unit v η i j =
      (if i = j then 1 else 0) + (η / v) * (if unit i = unit j then 1 else 0) := by
  classical
  simp only [randomEffectsCorrelation, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  rw [Finset.sum_eq_single (unit i)]
  · by_cases h : unit i = unit j
    · simp [panelDummies, h]
    · simp [panelDummies, h, Ne.symm h]
  · intro g _ hg
    simp [panelDummies, Ne.symm hg]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem randomEffectsCorrelation_posDef {n N : ℕ} (unit : Fin n → Fin N)
    {v η : ℝ} (hv : 0 < v) (hη : 0 ≤ η) : (randomEffectsCorrelation unit v η).PosDef := by
  have hD : (panelDummies unit * (panelDummies unit)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact Matrix.PosDef.one.add_posSemidef (hD.smul (div_nonneg hη hv.le))

/-- ECON Result (17.6 conditional unbiasedness and variance of random effects GLS).
In the conditional law given the full design, the random-effects GLS estimate
is unbiased and has the inverse GLS information matrix times the idiosyncratic variance. -/
theorem result_17_6_conditional_unbiasedness_variance_random {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {n N k : ℕ}
    (unit : Fin n → Fin N) (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ)
    (hRank : X.rank = k) (u : Fin N → Ξ → ℝ) (e : Fin n → Ξ → ℝ)
    {v η : ℝ} (h : Assumption17_1 Q u e v η) :
    let Y := fun q i => (X *ᵥ β) i + (u (unit i) q + e i q)
    let S := randomEffectsCorrelation unit v η
    let QY := Q.map Y
    (∫ y, Ch04.glsCoef X S y ∂QY) = β ∧
      Ch02.covMat QY (Ch04.glsCoef X S) = v • (Xᵀ * S⁻¹ * X)⁻¹ := by
  intro Y S QY
  have hL (i : Fin n) : MemLp (fun q => Y q i) 2 Q :=
    (memLp_const ((X *ᵥ β) i)).add ((h.individual_square (unit i)).add (h.error_square i))
  have hYm : AEMeasurable Y Q := aemeasurable_pi_iff.mpr fun i => (hL i).aemeasurable
  have hQY : IsProbabilityMeasure QY := by
    refine ⟨?_⟩
    change Q.map Y Set.univ = 1
    rw [Measure.map_apply_of_aemeasurable hYm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hL' (i : Fin n) : MemLp (fun y : Fin n → ℝ => y i) 2 QY :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hYm).mpr (hL i)
  have hMean (i : Fin n) : (∫ y, y i ∂QY) = (X *ᵥ β) i := by
    have hi : Integrable (u (unit i)) Q := (h.individual_square _).integrable one_le_two
    have he : Integrable (e i) Q := (h.error_square _).integrable one_le_two
    rw [integral_map hYm (measurable_pi_apply i).aestronglyMeasurable]
    change (∫ q, (fun _ : Ξ => (X *ᵥ β) i) q + (u (unit i) + e i) q ∂Q) = _
    rw [integral_add (integrable_const _) (hi.add he)]
    have hInt := integral_add hi he
    change (∫ _ : Ξ, (X *ᵥ β) i ∂Q) + (∫ q, ((u (unit i)) + e i) q ∂Q) = _
    have hInt' : (∫ q, u (unit i) q + e i q ∂Q) = 0 := by
      simpa only [h.individual_mean, h.error_mean, add_zero] using hInt
    simpa using hInt'
  have hCov (i j : Fin n) :
      cov[fun y : Fin n → ℝ => y i, fun y => y j; QY] = (v • S) i j := by
    rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hYm]
    change cov[fun q => (X *ᵥ β) i + (u (unit i) + e i) q,
      fun q => (X *ᵥ β) j + (u (unit j) + e j) q; Q] = _
    have hUi := h.individual_square (unit i)
    have hUj := h.individual_square (unit j)
    have hEi := h.error_square i
    have hEj := h.error_square j
    rw [covariance_const_add_left ((hUi.add hEi).integrable one_le_two),
      covariance_const_add_right ((hUj.add hEj).integrable one_le_two),
      covariance_add_left hUi hEi (hUj.add hEj),
      covariance_add_right hUi hUj hEj, covariance_add_right hEi hUj hEj,
      covariance_comm (X := e i) (Y := u (unit j)), h.mixed_cov, h.mixed_cov,
      h.individual_cov, h.error_cov]
    have hv := h.idiosyncratic_pos.ne'
    simp only [S, Matrix.smul_apply, randomEffectsCorrelation_apply, smul_eq_mul]
    split <;> split <;> field_simp <;> ring
  exact (Ch04.result_4_9_gls_moments_efficiency hRank
    (randomEffectsCorrelation_posDef unit h.idiosyncratic_pos h.individual_nonnegative)
    hL' hMean hCov).2

/-- ECON Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13).
Among linear unbiased estimators with the conditional random-effects
covariance, the GLS covariance is minimal in the Loewner order. -/
theorem result_17_6_gauss_markov_efficiency_random {n N k : ℕ}
    (unit : Fin n → Fin N) (X : Matrix (Fin n) (Fin k) ℝ)
    (hX : (Xᵀ * X).PosDef) {v η : ℝ} (hv : 0 < v) (hη : 0 ≤ η)
    (A : Matrix (Fin n) (Fin k) ℝ) (hAX : Aᵀ * X = 1) :
    let S := randomEffectsCorrelation unit v η
    v • (Xᵀ * S⁻¹ * X)⁻¹ ≤ v • (Aᵀ * S * A) := by
  intro S
  let B := Xᵀ * S⁻¹ * X
  have hS : S.PosDef := randomEffectsCorrelation_posDef unit hv hη
  have hSm : S⁻¹ᵀ = S⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian
  have hx : Function.Injective X.mulVec := (Ch03.posDef_transpose_mul_self_iff X).mp hX
  have hB : B.PosDef := by
    dsimp [B]
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hS.inv.conjTranspose_mul_mul_same hx
  have hBm : B⁻¹ᵀ = B⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB.inv.isHermitian
  let G := S⁻¹ * X * B⁻¹
  let D := A - G
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hGt : Gᵀ = B⁻¹ * Xᵀ * S⁻¹ := by
    simp only [G, transpose_mul, hBm, hSm, Matrix.mul_assoc]
  have hGX : Gᵀ * X = 1 := by
    rw [hGt, Matrix.mul_assoc B⁻¹ Xᵀ S⁻¹, Matrix.mul_assoc B⁻¹]
    exact Matrix.nonsing_inv_mul _ hBdet
  have hDX : Dᵀ * X = 0 := by
    dsimp only [D]
    rw [transpose_sub, Matrix.sub_mul, hAX, hGX, sub_self]
  have hSG : S * G = X * B⁻¹ := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul]
  have hDG : Dᵀ * S * G = 0 := by
    rw [Matrix.mul_assoc, hSG, ← Matrix.mul_assoc, hDX, zero_mul]
  have hGG : Gᵀ * S * G = B⁻¹ := by
    rw [Matrix.mul_assoc, hSG, ← Matrix.mul_assoc, hGX, one_mul]
  have hSsym : Sᵀ = S := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hGD : Gᵀ * S * D = 0 := by
    simpa only [transpose_mul, hSsym, Matrix.mul_assoc, transpose_zero, transpose_transpose] using congrArg Matrix.transpose hDG
  have hA : A = D + G := by dsimp [D]; abel
  have hEq : Aᵀ * S * A - B⁻¹ = Dᵀ * S * D := by
    nth_rw 1 [hA]
    nth_rw 1 [hA]
    rw [transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hDG, hGD, hGG,
      zero_add, add_zero, add_sub_cancel_right]
  rw [Matrix.le_iff, ← smul_sub, hEq]
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (hS.posSemidef.conjTranspose_mul_mul_same D).smul hv.le

/-- ECON Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13).
The pooled estimator's covariance (17.12) under random effects is dominated by the
random-effects GLS covariance, with equality when the individual variance is zero. -/
theorem result_17_6_gauss_markov_efficiency_random_pool {n N k : ℕ}
    (unit : Fin n → Fin N) (X : Matrix (Fin n) (Fin k) ℝ)
    (hX : (Xᵀ * X).PosDef) {v η : ℝ} (hv : 0 < v) (hη : 0 ≤ η) :
    let S := randomEffectsCorrelation unit v η
    v • (Xᵀ * S⁻¹ * X)⁻¹ ≤ v • ((Xᵀ * X)⁻¹ * (Xᵀ * S * X) * (Xᵀ * X)⁻¹) ∧
      (η = 0 → v • (Xᵀ * S⁻¹ * X)⁻¹ =
        v • ((Xᵀ * X)⁻¹ * (Xᵀ * S * X) * (Xᵀ * X)⁻¹)) := by
  intro S
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hsym : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      hX.inv.isHermitian
  have hAX : (X * (Xᵀ * X)⁻¹)ᵀ * X = 1 := by
    rw [transpose_mul, hsym, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hEq : (X * (Xᵀ * X)⁻¹)ᵀ * S * (X * (Xᵀ * X)⁻¹) =
      (Xᵀ * X)⁻¹ * (Xᵀ * S * X) * (Xᵀ * X)⁻¹ := by
    rw [transpose_mul, hsym]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, fun h0 => ?_⟩
  · have h := result_17_6_gauss_markov_efficiency_random unit X hX hv hη
      (X * (Xᵀ * X)⁻¹) hAX
    rw [← hEq]
    exact h
  · have hS : S = 1 := by
      subst h0
      simp [S, randomEffectsCorrelation]
    rw [hS, inv_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

end Hansen_METRICS.Ch17
