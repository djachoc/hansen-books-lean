import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Tactic

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory RealInnerProductSpace

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The scalar multiple of a standard Gaussian vector. -/
def seriesScaledStandardGaussian (q : ℕ) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin q)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun z => a • z)

instance (q : ℕ) (a : ℝ) : IsProbabilityMeasure (seriesScaledStandardGaussian q a) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Independent scaled standard Gaussian vectors add by adding their variances. -/
theorem seriesScaledStandardGaussian_conv (q : ℕ) (a b : ℝ) :
    seriesScaledStandardGaussian q a ∗ seriesScaledStandardGaussian q b =
      seriesScaledStandardGaussian q (Real.sqrt (a^2+b^2)) := by
  apply Measure.ext_of_charFun
  funext t
  simp only [charFun_conv, seriesScaledStandardGaussian, charFun_map_smul, charFun_stdGaussian,
    norm_smul, Real.norm_eq_abs]
  rw [← Complex.exp_add]
  congr 1
  norm_cast
  simp only [mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ a^2+b^2)]
  ring

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The law of the sum of n independent draws with a common law τ. -/
def seriesConvolutionPower {E : Type*} [AddMonoid E] [MeasurableSpace E]
    (τ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | n + 1 => seriesConvolutionPower τ n ∗ τ

instance {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (τ : Measure E) [IsProbabilityMeasure τ] (n : ℕ) :
    IsProbabilityMeasure (seriesConvolutionPower τ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ _ _ => unfold seriesConvolutionPower; infer_instance

private theorem integrable_series_bounded_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Measurable F) (hBound : ∀ x, |F x| ≤ 1) :
    Integrable F μ :=
  (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBound x)

private theorem series_integral_conv_scaled_inner {q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure ν]
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : Continuous F) (hF₁ : ∀ x, |F x| ≤ 1)
    (a b : ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    (∫ x, F (v + x) ∂((ν.map (fun y => a • y)) ∗ seriesScaledStandardGaussian q b)) =
      ∫ y, ∫ z, F (v + b • z + a • y) ∂stdGaussian (EuclideanSpace ℝ (Fin q)) ∂ν := by
  let M := ν.map (fun y => a • y)
  let G := seriesScaledStandardGaussian q b
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hv : Integrable (fun x => F (v+x)) (M ∗ G) :=
    integrable_series_bounded_test (by fun_prop) fun _ => hF₁ _
  change (∫ x, F (v + x) ∂(M ∗ G)) = _
  rw [integral_conv hv]
  have hy : AEStronglyMeasurable (fun y => ∫ z, F (v + (y + z)) ∂G) M :=
    ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) =>
      F (v + (p.1 + p.2)))).measurable.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  rw [show M = ν.map (fun y => a • y) from rfl, integral_map (by fun_prop) hy]
  apply integral_congr_ae
  filter_upwards with y
  rw [show G = (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun z => b • z) from rfl,
    integral_map (by fun_prop) ((by fun_prop : Continuous (fun z => F (v + (a • y + z)))).aestronglyMeasurable)]
  simp only [add_comm (a • y) _, ← add_assoc]

private theorem series_integral_conv_scaled {q : ℕ}
    {ν ρ : Measure (EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : Continuous F) (hF₁ : ∀ x, |F x| ≤ 1)
    (a b : ℝ) :
    (∫ x, F x ∂(ρ ∗ ((ν.map (fun y => a • y)) ∗ seriesScaledStandardGaussian q b))) =
      ∫ v, ∫ y, ∫ z, F (v + b • z + a • y) ∂stdGaussian (EuclideanSpace ℝ (Fin q)) ∂ν ∂ρ := by
  let M := ν.map (fun y => a • y)
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  change (∫ x, F x ∂(ρ ∗ (M ∗ seriesScaledStandardGaussian q b))) = _
  rw [integral_conv (integrable_series_bounded_test hF.measurable hF₁)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (series_integral_conv_scaled_inner hF hF₁ a b)

private theorem series_integrable_gaussian_smoothed {q : ℕ}
    {ν ρ : Measure (EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (hF : Continuous F) (hF₁ : ∀ x, |F x| ≤ 1)
    (a b : ℝ) :
    Integrable (fun v => ∫ y, ∫ z, F (v + b • z + a • y)
      ∂stdGaussian (EuclideanSpace ℝ (Fin q)) ∂ν) ρ := by
  let M := ν.map (fun y => a • y)
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hI : Integrable (fun p : _ × _ => F (p.1 + p.2))
      (ρ.prod (M ∗ seriesScaledStandardGaussian q b)) :=
    integrable_series_bounded_test (by fun_prop) fun _ => hF₁ _
  exact hI.integral_prod_left.congr (Filter.Eventually.of_forall
    (series_integral_conv_scaled_inner hF hF₁ a b))

/-- ECON Result (20.21 Gaussian strong approximation for series process).
If one Gaussian-smoothed replacement costs K(a/√s)³, the n-replacement
bound sums the errors at successively larger smoothing variances. -/
theorem series_gaussian_hybrid_telescope {q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure ν]
    (F : EuclideanSpace ℝ (Fin q) → ℝ) (hF : Continuous F) (hF₁ : ∀ x, |F x| ≤ 1)
    {a K : ℝ}
    (hSwap : ∀ (v : EuclideanSpace ℝ (Fin q)) (b : ℝ), 0 < b →
      |(∫ y, ∫ z, F (v + b • z + a • y) ∂stdGaussian (EuclideanSpace ℝ (Fin q)) ∂ν) -
        (∫ y, ∫ z, F (v + b • z + a • y) ∂stdGaussian (EuclideanSpace ℝ (Fin q))
          ∂stdGaussian (EuclideanSpace ℝ (Fin q)))| ≤ K*(a/b)^3)
    (n : ℕ) (s : ℝ) (hs : 0 < s) :
    let τ := ν.map (fun y => a • y)
    |(∫ x, F x ∂(seriesConvolutionPower τ n ∗ seriesScaledStandardGaussian q (Real.sqrt s))) -
      (∫ x, F x ∂seriesScaledStandardGaussian q (Real.sqrt (s + (n : ℝ)*a^2)))| ≤
        ∑ j ∈ Finset.range n, K*(a/Real.sqrt (s + (j : ℝ)*a^2))^3 := by
  let τ := ν.map (fun y => a • y)
  let : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  induction n generalizing s with
  | zero =>
    simp [seriesConvolutionPower, Measure.dirac_conv]
  | succ n ih =>
    let G := stdGaussian (EuclideanSpace ℝ (Fin q))
    let W := seriesConvolutionPower τ n
    let Z := seriesScaledStandardGaussian q (Real.sqrt s)
    let Z' := seriesScaledStandardGaussian q (Real.sqrt (s+a^2))
    have hZ : (G.map (fun y => a • y)) ∗ Z = Z' := by
      change seriesScaledStandardGaussian q a ∗ seriesScaledStandardGaussian q (Real.sqrt s) = _
      rw [seriesScaledStandardGaussian_conv, Real.sq_sqrt hs.le, add_comm (a^2) s]
    let A := ∫ x, F x ∂(W ∗ (τ ∗ Z))
    let B := ∫ x, F x ∂(W ∗ Z')
    let D := ∫ x, F x ∂seriesScaledStandardGaussian q (Real.sqrt (s + (n+1 : ℕ) * a^2))
    have hAB : |A-B| ≤ K*(a / Real.sqrt s)^3 := by
      dsimp only [A,B]
      rw [← hZ]
      unfold W τ Z G
      rw [series_integral_conv_scaled hF hF₁, series_integral_conv_scaled hF hF₁]
      let f (v : EuclideanSpace ℝ (Fin q)) := ∫ y, ∫ z, F (v + Real.sqrt s • z + a • y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin q)) ∂ν
      let g (v : EuclideanSpace ℝ (Fin q)) := ∫ y, ∫ z, F (v + Real.sqrt s • z + a • y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin q)) ∂stdGaussian (EuclideanSpace ℝ (Fin q))
      have hfi : Integrable f W := series_integrable_gaussian_smoothed hF hF₁ a _
      have hgi : Integrable g W := series_integrable_gaussian_smoothed hF hF₁ a _
      change |(∫ v, f v ∂W) - (∫ v, g v ∂W)| ≤ _
      rw [← integral_sub hfi hgi]
      calc
        _ ≤ ∫ v, |f v - g v| ∂W := abs_integral_le_integral_abs
        _ ≤ ∫ _ : EuclideanSpace ℝ (Fin q), K*(a / Real.sqrt s)^3 ∂W :=
          integral_mono (hfi.sub hgi).abs (integrable_const _) fun v => hSwap v _ (Real.sqrt_pos.2 hs)
        _ = _ := by simp
    have hRe (j : ℕ) : s+a^2+(j : ℝ)*a^2 = s+((j+1 : ℕ) : ℝ)*a^2 := by
      push_cast
      ring
    have hBD : |B-D| ≤ ∑ j ∈ Finset.range n, K*(a / Real.sqrt (s+((j+1 : ℕ) : ℝ)*a^2))^3 := by
      have h := ih (s+a^2) (by positivity)
      dsimp only at h
      simp_rw [hRe] at h
      exact h
    have hGoal : |A-D| ≤ ∑ j ∈ Finset.range (n+1), K*(a / Real.sqrt (s+(j : ℝ)*a^2))^3 := by
      calc
        _ ≤ |A-B|+|B-D| := abs_sub_le A B D
        _ ≤ K*(a / Real.sqrt s)^3 + ∑ j ∈ Finset.range n,
            K*(a / Real.sqrt (s+((j+1 : ℕ) : ℝ)*a^2))^3 := add_le_add hAB hBD
        _ = _ := by rw [Finset.sum_range_succ']; simp [add_comm]
    simpa only [seriesConvolutionPower, Measure.conv_assoc, A, W, Z, τ, D] using hGoal


private theorem series_convolutionPower_charFun {q : ℕ}
    (τ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure τ]
    (n : ℕ) (t : EuclideanSpace ℝ (Fin q)) :
    charFun (seriesConvolutionPower τ n) t = (charFun τ t)^n := by
  induction n with
  | zero => simp [seriesConvolutionPower, charFun_dirac]
  | succ n ih =>
    rw [seriesConvolutionPower, charFun_conv, ih, pow_succ]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The law of an independent finite row sum with a common summand law is its
convolution power. -/
theorem series_map_indepSum_eq_convolutionPower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin q))
    (hM : ∀ i, AEMeasurable (X i) μ) (hI : iIndepFun X μ)
    (τ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure τ]
    (hτ : ∀ i, μ.map (X i) = τ) :
    μ.map (fun ω => ∑ i, X i ω) = seriesConvolutionPower τ n := by
  have hm : AEMeasurable (fun ω => ∑ i, X i ω) μ := by
    have h := Finset.aemeasurable_sum Finset.univ (fun i _ => hM i)
    have heq : (∑ i, X i) = (fun ω => ∑ i, X i ω) :=
      funext fun ω => Finset.sum_apply _ _ _
    rw [heq] at h
    exact h
  let : IsProbabilityMeasure (μ.map (fun ω => ∑ i, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  have h := congrFun (hI.charFun_map_sum_eq_prod hM) t
  change charFun (μ.map (∑ i, X i)) t = _ at h
  rw [show (∑ i, X i) = (fun ω => ∑ i, X i ω) from
    funext fun ω => Finset.sum_apply _ _ _] at h
  rw [h, series_convolutionPower_charFun]
  simp [hτ]

end Hansen_METRICS.Ch20
