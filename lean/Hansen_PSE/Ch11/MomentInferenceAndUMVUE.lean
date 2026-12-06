import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Hansen_PSE.Ch06.SampleMomentsAndBLUE
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch11

open Hansen_PSE.Common

/-! ### Local Algebraic Helpers for `TendstoInMeasure` and 1D Euclidean Embedding -/

private lemma continuous_single_fin1 :
    Continuous (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) := by
  have heq : (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) =
      fun x : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => x) := by
    ext x i
    fin_cases i
    simp
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)

private lemma tendstoInMeasure_add_const'
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω + Y n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun n => μ {ω | ε / 2 ≤ ‖X n ω - a‖} + μ {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ε ≤ ‖(X n ω + Y n ω) - (a + b)‖ at hω
  have htri : ‖(X n ω + Y n ω) - (a + b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    rw [show (X n ω + Y n ω) - (a + b) = (X n ω - a) + (Y n ω - b) from by ring]
    exact norm_add_le _ _
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  linarith [not_le.mp h1, not_le.mp h2]

private lemma tendstoInMeasure_sub_const'
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω - Y n ω) atTop (fun _ => a - b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun n => μ {ω | ε / 2 ≤ ‖X n ω - a‖} + μ {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ε ≤ ‖(X n ω - Y n ω) - (a - b)‖ at hω
  have htri : ‖(X n ω - Y n ω) - (a - b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    rw [show (X n ω - Y n ω) - (a - b) = (X n ω - a) - (Y n ω - b) from by ring]
    exact norm_sub_le _ _
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  linarith [not_le.mp h1, not_le.mp h2]

private lemma tendstoInMeasure_mul_const'
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => a * b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  set K : ℝ := 1 + |a| + |b|
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set δ : ℝ := min 1 (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hsum : Tendsto (fun n => μ {ω | δ ≤ ‖X n ω - a‖} + μ {ω | δ ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX δ hδ_pos).add (hY δ hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ε ≤ ‖X n ω * Y n ω - a * b‖ at hω
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  have hx : |X n ω - a| < δ := by simpa [Real.norm_eq_abs] using not_le.mp h1
  have hy : |Y n ω - b| < δ := by simpa [Real.norm_eq_abs] using not_le.mp h2
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : δ * K ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * K) := min_le_right _ _
    calc δ * K ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right hle hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  have hid : X n ω * Y n ω - a * b =
      (X n ω - a) * (Y n ω - b) + b * (X n ω - a) + a * (Y n ω - b) := by ring
  have hprod_le : |X n ω * Y n ω - a * b| < ε := by
    rw [hid]
    have h_ab : |(X n ω - a) * (Y n ω - b) + b * (X n ω - a) + a * (Y n ω - b)| ≤
        |X n ω - a| * |Y n ω - b| + |b| * |X n ω - a| + |a| * |Y n ω - b| := by
      calc |(X n ω - a) * (Y n ω - b) + b * (X n ω - a) + a * (Y n ω - b)|
          ≤ |(X n ω - a) * (Y n ω - b) + b * (X n ω - a)| + |a * (Y n ω - b)| := abs_add_le _ _
        _ ≤ |X n ω - a| * |Y n ω - b| + |b| * |X n ω - a| + |a| * |Y n ω - b| := by
            rw [← abs_mul, ← abs_mul, ← abs_mul]
            linarith [abs_add_le ((X n ω - a) * (Y n ω - b)) (b * (X n ω - a))]
    have hxy : |X n ω - a| * |Y n ω - b| ≤ δ * 1 :=
      mul_le_mul hx.le (hy.le.trans hδ1) (abs_nonneg _) hδ_pos.le
    have hbx : |b| * |X n ω - a| ≤ |b| * δ := mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
    have hay : |a| * |Y n ω - b| ≤ |a| * δ := mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
    have hsum_δ : δ * 1 + |b| * δ + |a| * δ = δ * K := by dsimp [K]; ring
    linarith
  have hω' : ε ≤ |X n ω * Y n ω - a * b| := by simpa [Real.norm_eq_abs] using hω
  linarith

/-! ### Section 11.2: Multivariate Sample Mean and Transformed Mean Inference -/

/-- PSE Result (11.2 multivariate sample mean inference).
Multivariate sample mean `X̄_n = n⁻¹ • ∑_{i<n} X_i` (Definition 11.2). -/
def mvSampleMean {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω

/-- PSE Result (11.2 multivariate sample mean inference).
Unbiased sample covariance matrix `Σ̂_n = (n - 1)⁻¹ ∑_{i<n} (X_i - X̄_n)(X_i - X̄_n)ᵀ`. -/
def mvSampleCov {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  Hansen_PSE.Ch08.pluginSampleCov id X n ω

/-- PSE Result (11.2 inference for a transformed mean).
Sample mean `θ̂_n = n⁻¹ • ∑_{i<n} g(X_i)` of a transformed random vector (Definition 11.2). -/
def transformedSampleMean {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin ℓ) :=
  Hansen_PSE.Ch08.pluginSampleMean g X n ω

/-- PSE Result (11.2 inference for a transformed mean).
Sample covariance matrix `V̂_θ = (n - 1)⁻¹ ∑_{i<n} (g(X_i) - θ̂_n)(g(X_i) - θ̂_n)ᵀ` (equation 11.1). -/
def transformedSampleCov {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Hansen_PSE.Ch08.pluginSampleCov g X n ω

/-- PSE Result (11.2 inference for a transformed mean).
Part (i): `√n • (θ̂_n - E[g(X_0)]) ⇝ N(0, V_θ)` where `V_θ = covMatrix (g ∘ X_0) P`. -/
theorem result_11_2_inference_transformed_mean_part1
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {Y : Ω' → EuclideanSpace ℝ (Fin ℓ)}
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (fun ω => g (X 0 ω)) P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (transformedSampleMean g X n ω - P[fun ω => g (X 0 ω)]))
      atTop Y (fun _ => P) P' := by
  have hid_mat : clmToMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) = 1 := by
    ext r s
    rw [clmToMatrix_apply]
    simp [PiLp.single_apply, Matrix.one_apply]
  have hasymp : Hansen_PSE.Ch08.asympCov g
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) X P =
      covMatrix (fun ω => g (X 0 ω)) P := by
    simp [Hansen_PSE.Ch08.asympCov, hid_mat]
  have hY' : HasLaw Y (multivariateGaussian 0
      (Hansen_PSE.Ch08.asympCov g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) X P)) P' := by
    rwa [hasymp]
  simpa [transformedSampleMean] using
    Hansen_PSE.Ch08.theorem_8_9 hindep hident hg_meas hL2 measurable_id (hasFDerivAt_id _) hY'

/-- PSE Result (11.2 inference for a transformed mean).
Part (ii): entrywise consistency `V̂_θ a b →_p V_θ a b`. -/
theorem result_11_2_inference_transformed_mean_part2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P) :
    ∀ a b : Fin ℓ,
      TendstoInMeasure P (fun n ω => transformedSampleCov g X n ω a b) atTop
        (fun _ => covMatrix (fun ω => g (X 0 ω)) P a b) :=
  Hansen_PSE.Ch08.theorem_8_10_sampleCov hindep hident hg_meas hL2

/-- PSE Result (11.2 inference for a transformed mean).
Part (iii): componentwise studentized inference `(θ̂_{n,j} - θ_j) / √(V̂_{θ,jj} / n) ⇝ N(0, 1)`
whenever `V_{θ,jj} > 0`. -/
theorem result_11_2_inference_transformed_mean_part3
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    (j : Fin ℓ) (hVjj : 0 < covMatrix (fun ω => g (X 0 ω)) P j j)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        (transformedSampleMean g X n ω j - (P[fun ω => g (X 0 ω)]) j) /
          Real.sqrt (transformedSampleCov g X n ω j j / (n : ℝ)))
      atTop Z (fun _ => P) P' := by
  let L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj j) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin ℓ), L u 0 = u j := by
    intro u
    simp [L]
  have hL_mat : ∀ r : Fin ℓ, clmToMatrix L 0 r = if r = j then 1 else 0 := by
    intro r
    rw [clmToMatrix_apply, hL_apply]
    simp [PiLp.single_apply, eq_comm]
  have hasymp_jj : Hansen_PSE.Ch08.asympCov g L X P 0 0 =
      covMatrix (fun ω => g (X 0 ω)) P j j := by
    simp [Hansen_PSE.Ch08.asympCov, Matrix.mul_apply, hL_mat]
  have hplugin_jj : ∀ n ω, Hansen_PSE.Ch08.pluginAsympCov g L X n ω 0 0 =
      transformedSampleCov g X n ω j j := by
    intro n ω
    have hfd : fderiv ℝ (L : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1))
        (Hansen_PSE.Ch08.pluginSampleMean g X n ω) = L := L.fderiv
    simp [Hansen_PSE.Ch08.pluginAsympCov, Hansen_PSE.Ch08.pluginTransposedJacobian,
      transformedSampleCov, hfd, Matrix.mul_apply, hL_mat]
  have ht := Hansen_PSE.Ch08.theorem_8_11 hindep hident hg_meas hL2
    L.continuous.measurable (L.hasFDerivAt)
    (by
      have hconst : fderiv ℝ (L : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)) =
          fun _ => L := funext fun _ => L.fderiv
      rw [hconst]
      exact continuousAt_const)
    (by rwa [hasymp_jj]) hZ
  refine ht.congr ?_ (EventuallyEq.refl _ _)
  intro n
  refine ae_of_all P fun ω => ?_
  simp only [hL_apply, hplugin_jj, transformedSampleMean]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.sqrt_div' _ hn_pos.le, div_div_eq_mul_div, mul_comm]

/-- PSE Result (11.2 inference for a transformed mean).
Combined inference theorem for transformed sample means `θ̂_n = n⁻¹ ∑_{i<n} g(X_i)`:
(i) `√n • (θ̂_n - θ) ⇝ N(0, V_θ)`, (ii) `V̂_θ →_p V_θ` entrywise, and
(iii) `(θ̂_{n,j} - θ_j) / √(V̂_{θ,jj} / n) ⇝ N(0, 1)` whenever `V_{θ,jj} > 0`. -/
theorem result_11_2_inference_transformed_mean
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {Y : Ω' → EuclideanSpace ℝ (Fin ℓ)}
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (fun ω => g (X 0 ω)) P)) P')
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P'') :
    TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) • (transformedSampleMean g X n ω - P[fun ω => g (X 0 ω)]))
        atTop Y (fun _ => P) P' ∧
      (∀ a b : Fin ℓ,
        TendstoInMeasure P (fun n ω => transformedSampleCov g X n ω a b) atTop
          (fun _ => covMatrix (fun ω => g (X 0 ω)) P a b)) ∧
      (∀ j : Fin ℓ, 0 < covMatrix (fun ω => g (X 0 ω)) P j j →
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            (transformedSampleMean g X n ω j - (P[fun ω => g (X 0 ω)]) j) /
              Real.sqrt (transformedSampleCov g X n ω j j / (n : ℝ)))
          atTop Z (fun _ => P) P'') :=
  ⟨result_11_2_inference_transformed_mean_part1 hindep hident hg_meas hL2 hY,
    result_11_2_inference_transformed_mean_part2 hindep hident hg_meas hL2,
    fun j hpos => result_11_2_inference_transformed_mean_part3 hindep hident hg_meas hL2 j hpos hZ⟩

/-- PSE Result (11.2 multivariate sample mean inference).
Part (i): `√n • (X̄_n - E[X_0]) ⇝ N(0, Σ)` where `Σ = covMatrix (X 0) P`. -/
theorem result_11_2_multivariate_sample_mean_inference_part1
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (X 0) P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (mvSampleMean X n ω - P[X 0]))
      atTop Y (fun _ => P) P' :=
  result_11_2_inference_transformed_mean_part1 hindep hident measurable_id hL2 hY

/-- PSE Result (11.2 multivariate sample mean inference).
Part (ii): entrywise consistency `Σ̂_n a b →_p Σ a b` where `Σ = covMatrix (X 0) P`. -/
theorem result_11_2_multivariate_sample_mean_inference_part2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) :
    ∀ a b : Fin k,
      TendstoInMeasure P (fun n ω => mvSampleCov X n ω a b) atTop
        (fun _ => covMatrix (X 0) P a b) :=
  result_11_2_inference_transformed_mean_part2 hindep hident measurable_id hL2

/-- PSE Result (11.2 multivariate sample mean inference).
Part (iii): componentwise studentized inference `(X̄_{n,j} - μ_j) / √(Σ̂_{n,jj} / n) ⇝ N(0, 1)`
whenever `Σ_{jj} > 0`. -/
theorem result_11_2_multivariate_sample_mean_inference_part3
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    (j : Fin k) (hSjj : 0 < covMatrix (X 0) P j j)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        (mvSampleMean X n ω j - (P[X 0]) j) / Real.sqrt (mvSampleCov X n ω j j / (n : ℝ)))
      atTop Z (fun _ => P) P' :=
  result_11_2_inference_transformed_mean_part3 hindep hident measurable_id hL2 j hSjj hZ

/-- PSE Result (11.2 multivariate sample mean inference).
Combined multivariate sample mean inference theorem:
(i) `√n • (X̄_n - E[X_0]) ⇝ N(0, Σ)`, (ii) `Σ̂_n →_p Σ` entrywise, and
(iii) `(X̄_{n,j} - μ_j) / √(Σ̂_{n,jj} / n) ⇝ N(0, 1)` whenever `Σ_{jj} > 0`. -/
theorem result_11_2_multivariate_sample_mean_inference
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P)
    {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0 (covMatrix (X 0) P)) P')
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P'') :
    TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (mvSampleMean X n ω - P[X 0]))
        atTop Y (fun _ => P) P' ∧
      (∀ a b : Fin k,
        TendstoInMeasure P (fun n ω => mvSampleCov X n ω a b) atTop
          (fun _ => covMatrix (X 0) P a b)) ∧
      (∀ j : Fin k, 0 < covMatrix (X 0) P j j →
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            (mvSampleMean X n ω j - (P[X 0]) j) / Real.sqrt (mvSampleCov X n ω j j / (n : ℝ)))
          atTop Z (fun _ => P) P'') :=
  result_11_2_inference_transformed_mean hindep hident measurable_id hL2 hY hZ

/-! ### Section 11.3: Raw Moments -/

/-- PSE Result (11.3 asymptotic variance of a raw moment).
Sample `m`-th raw moment `μ̂'_m = n⁻¹ ∑_{i<n} X_i^m` (Definition 11.3). -/
def sampleRawMoment {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ m

/-- PSE Result (11.3 asymptotic variance of a raw moment).
Population asymptotic variance `V_m = E[X_0^{2m}] - (E[X_0^m])² = μ'_{2m} - (μ'_m)²`
(corrected for the missing primes in the printed text). -/
def rawMomentVar {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (m : ℕ) (P : Measure Ω) : ℝ :=
  (∫ ω, (X 0 ω) ^ (2 * m) ∂P) - (∫ ω, (X 0 ω) ^ m ∂P) ^ 2

/-- PSE Result (11.3 asymptotic variance of a raw moment).
Sample variance estimator `V̂_m = (n - 1)⁻¹ ∑_{i<n} (X_i^m - μ̂'_m)²`. -/
def sampleRawMomentVar {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.range n, ((X i ω) ^ m - sampleRawMoment X m n ω) ^ 2

private lemma memLp_pow_two_of_memLp_two_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {m : ℕ} (_hm : 1 ≤ m) (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω => (f ω) ^ m) 2 P := by
  have hm_aem : AEStronglyMeasurable (fun ω => (f ω) ^ m) P :=
    (continuous_pow m).comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm_aem]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp at _hm
  · have h2m_ne : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hint := hf.integrable_norm_rpow h2m_ne (ENNReal.natCast_ne_top (2 * m))
    refine hint.congr (ae_of_all P fun ω => ?_)
    dsimp
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    rw [pow_mul, sq_abs, ← pow_mul, mul_comm, pow_mul]

private lemma integrable_pow_of_memLp_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} {p r : ℕ} (hrp : r ≤ p) (hf : MemLp f (p : ℝ≥0∞) P) :
    Integrable (fun ω => (f ω) ^ r) P := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hfr : MemLp f (r : ℝ≥0∞) P := hf.mono_exponent (by exact_mod_cast hrp)
    have hr_ne : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hnorm := hfr.integrable_norm_rpow hr_ne (ENNReal.natCast_ne_top r)
    have hpow_aem : AEStronglyMeasurable (fun ω => (f ω) ^ r) P :=
      (continuous_pow r).comp_aestronglyMeasurable hf.aestronglyMeasurable
    refine hnorm.mono' hpow_aem (ae_of_all P fun ω => ?_)
    dsimp
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, abs_pow]
    exact le_rfl

/-- PSE Result (11.3 asymptotic variance of a raw moment).
For scalar i.i.d. `X` with `1 ≤ m` and `MemLp (X 0) (2 * m) P`,
(i) `√n * (μ̂'_m - E[X_0^m]) ⇝ gaussianReal 0 (V_m).toNNReal` (`V_m = 0` allowed), and
(ii) `V̂_m →_p V_m`. -/
theorem result_11_3_asymptotic_variance_raw_moment
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m : ℕ} (hm : 1 ≤ m) (hL2m : MemLp (X 0) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (rawMomentVar X m P).toNNReal) P') :
    TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) * (sampleRawMoment X m n ω - ∫ ω', (X 0 ω') ^ m ∂P))
        atTop Y (fun _ => P) P' ∧
      TendstoInMeasure P (sampleRawMomentVar X m) atTop (fun _ => rawMomentVar X m P) := by
  let Z : ℕ → Ω → ℝ := fun i ω => (X i ω) ^ m
  have hpow_meas : Measurable (fun x : ℝ => x ^ m) := (continuous_pow m).measurable
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ => fun x : ℝ => x ^ m) (fun _ => hpow_meas)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i => (hident i).comp hpow_meas
  have hZ_L2 : MemLp (Z 0) 2 P := memLp_pow_two_of_memLp_two_mul hm hL2m
  have hvar_eq : Var[Z 0; P] = rawMomentVar X m P := by
    rw [variance_eq_sub hZ_L2]
    dsimp [rawMomentVar, Z]
    congr 1
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    change ((X 0 ω) ^ m) ^ 2 = (X 0 ω) ^ (2 * m)
    rw [← pow_mul, mul_comm]
  have hY' : HasLaw Y (gaussianReal 0 (Var[Z 0; P]).toNNReal) P' := by rwa [hvar_eq]
  have hclt := Hansen_PSE.Ch08.theorem_8_3 hZ_indep hZ_ident hZ_L2 hY'
  have hclt_scaled : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (sampleRawMoment X m n ω - ∫ ω', (X 0 ω') ^ m ∂P))
      atTop Y (fun _ => P) P' := by
    refine hclt.congr ?_ (EventuallyEq.refl _ _)
    intro n
    refine ae_of_all P fun ω => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleRawMoment]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp [sampleRawMoment, Z]
      field_simp [hn_pos.ne', hsn_ne]
      rw [hsq]
  -- Part (ii): consistency of `sampleRawMomentVar` via 1D `pluginSampleCov`
  let X1 : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω => EuclideanSpace.single 0 (X i ω)
  let g1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun v => EuclideanSpace.single 0 ((v 0) ^ m)
  have h1_meas : Measurable (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) :=
    continuous_single_fin1.measurable
  have hX1_indep : iIndepFun X1 P := hindep.comp _ (fun _ => h1_meas)
  have hX1_ident : ∀ i, IdentDistrib (X1 i) (X1 0) P P := fun i => (hident i).comp h1_meas
  have hg1_meas : Measurable g1 :=
    h1_meas.comp (hpow_meas.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable)
  have hg1_L2 : MemLp (fun ω => g1 (X1 0 ω)) 2 P := by
    rw [memLp_piLp_iff]
    intro j
    fin_cases j
    simpa [g1, X1, PiLp.single_apply] using hZ_L2
  have hcov_inm := Hansen_PSE.Ch08.theorem_8_10_sampleCov hX1_indep hX1_ident hg1_meas hg1_L2 0 0
  have hcov00 : covMatrix (fun ω => g1 (X1 0 ω)) P 0 0 = rawMomentVar X m P := by
    have hfun : (fun ω => (g1 (X1 0 ω)) 0) = Z 0 := by
      ext ω
      simp [g1, X1, Z]
    dsimp [covMatrix]
    rw [hfun, covariance_self hZ_L2.aemeasurable, hvar_eq]
  rw [hcov00] at hcov_inm
  refine ⟨hclt_scaled,
    hcov_inm.congr (fun n => ae_of_all P fun ω => ?_) (Eventually.of_forall fun _ => rfl)⟩
  simp [Hansen_PSE.Ch08.pluginSampleCov, Hansen_PSE.Ch08.pluginSampleMean,
    sampleRawMomentVar, sampleRawMoment, g1, X1, PiLp.single_apply, sq]

/-! ### Section 11.4: Smooth Function Model -/

/-- PSE Result (11.4 smooth function inference).
Part 1 (minimal Fréchet-differentiability version): under `HasFDerivAt h H' θ` where
`θ = E[g(X_0)]`, `√n • (h(θ̂_n) - h(θ)) ⇝ N(0, Hᵀ V_θ H)` (`asympCov g H' X P`). -/
theorem result_11_4_smooth_function_inference_part1
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h H' (P[fun ω => g (X 0 ω)]))
    {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0 (Hansen_PSE.Ch08.asympCov g H' X P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) -
          h (P[fun ω => g (X 0 ω)])))
      atTop Y (fun _ => P) P' :=
  Hansen_PSE.Ch08.theorem_8_9 hindep hident hg_meas hL2 hh_meas hh_deriv hY

/-- PSE Result (11.4 smooth function inference).
Part 2 (minimal derivative-continuity version): under `HasFDerivAt h H' θ` and
`ContinuousAt (fderiv ℝ h) θ`, `Ĥᵀ V̂_θ Ĥ →_p Hᵀ V_θ H` entrywise. -/
theorem result_11_4_smooth_function_inference_part2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)}
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h H' (P[fun ω => g (X 0 ω)]))
    (hh_cont : ContinuousAt (fderiv ℝ h) (P[fun ω => g (X 0 ω)])) :
    ∀ a b : Fin k,
      TendstoInMeasure P (fun n ω => Hansen_PSE.Ch08.pluginAsympCov g h X n ω a b) atTop
        (fun _ => Hansen_PSE.Ch08.asympCov g H' X P a b) :=
  Hansen_PSE.Ch08.theorem_8_10 hindep hident hg_meas hL2 hh_deriv hh_cont

/-- PSE Result (11.4 smooth function inference).
Smooth function model inference under `ContDiffAt ℝ 1 h θ` (`θ = E[g(X_0)]`):
(i) `√n • (h(θ̂_n) - h(θ)) ⇝ N(0, Hᵀ V_θ H)` and
(ii) `Ĥᵀ V̂_θ Ĥ →_p Hᵀ V_θ H` entrywise. -/
theorem result_11_4_smooth_function_inference
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    (hh_c1 : ContDiffAt ℝ 1 h (P[fun ω => g (X 0 ω)]))
    {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0
      (Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P)) P') :
    TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) • (h (Hansen_PSE.Ch08.pluginSampleMean g X n ω) -
            h (P[fun ω => g (X 0 ω)])))
        atTop Y (fun _ => P) P' ∧
      ∀ a b : Fin k,
        TendstoInMeasure P (fun n ω => Hansen_PSE.Ch08.pluginAsympCov g h X n ω a b) atTop
          (fun _ => Hansen_PSE.Ch08.asympCov g (fderiv ℝ h (P[fun ω => g (X 0 ω)])) X P a b) := by
  have hh_diff : DifferentiableAt ℝ h (P[fun ω => g (X 0 ω)]) := hh_c1.differentiableAt one_ne_zero
  have hh_deriv : HasFDerivAt h (fderiv ℝ h (P[fun ω => g (X 0 ω)])) (P[fun ω => g (X 0 ω)]) :=
    hh_diff.hasFDerivAt
  have hh_cont : ContinuousAt (fderiv ℝ h) (P[fun ω => g (X 0 ω)]) :=
    hh_c1.continuousAt_fderiv one_ne_zero
  exact ⟨result_11_4_smooth_function_inference_part1 hindep hident hg_meas hL2 hh_meas hh_deriv hY,
    result_11_4_smooth_function_inference_part2 hindep hident hg_meas hL2 hh_deriv hh_cont⟩

/-! ### Section 11.5: Central Moments -/

/-- PSE Result (11.5 central moment variance).
Population `r`-th central moment `μ_r = E[(X_0 - E[X_0])^r]` with explicit convention `μ_1 = 0`
(Definition 11.5). -/
def centralMoment {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (r : ℕ) (P : Measure Ω) : ℝ :=
  if r = 1 then 0 else ∫ ω, (X 0 ω - P[X 0]) ^ r ∂P

/-- PSE Result (11.5 central moment variance).
Sample `r`-th central moment `μ̂_r = n⁻¹ ∑_{i<n} (X_i - X̄_n)^r` (Definition 11.5). -/
def sampleCentralMoment {Ω : Type*} (X : ℕ → Ω → ℝ) (r n : ℕ) (ω : Ω) : ℝ :=
  if r = 1 then 0 else
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (X i ω - (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω) ^ r

/-- PSE Result (11.5 central moment variance).
Asymptotic variance `V_m = μ_{2m} - μ_m² - 2 m μ_{m-1} μ_{m+1} + m² μ_{m-1}² μ_2` of the `m`-th
sample central moment `μ̂_m`. -/
def centralMomentAsympVar {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (m : ℕ) (P : Measure Ω) : ℝ :=
  centralMoment X (2 * m) P - (centralMoment X m P) ^ 2 -
    2 * (m : ℝ) * centralMoment X (m - 1) P * centralMoment X (m + 1) P +
    (m : ℝ) ^ 2 * (centralMoment X (m - 1) P) ^ 2 * centralMoment X 2 P

/-- PSE Result (11.5 central moment variance).
Plug-in estimator `V̂_m = μ̂_{2m} - μ̂_m² - 2 m μ̂_{m-1} μ̂_{m+1} + m² μ̂_{m-1}² μ̂_2` of `V_m`. -/
def sampleCentralMomentAsympVar {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  sampleCentralMoment X (2 * m) n ω - (sampleCentralMoment X m n ω) ^ 2 -
    2 * (m : ℝ) * sampleCentralMoment X (m - 1) n ω * sampleCentralMoment X (m + 1) n ω +
    (m : ℝ) ^ 2 * (sampleCentralMoment X (m - 1) n ω) ^ 2 * sampleCentralMoment X 2 n ω

private lemma centralMoment_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) P) (r : ℕ) :
    centralMoment X r P = ∫ ω, (X 0 ω - P[X 0]) ^ r ∂P := by
  dsimp [centralMoment]
  split_ifs with hr
  · subst hr
    simp only [pow_one]
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  · rfl

private lemma sampleCentralMoment_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleCentralMoment X r n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (X i ω - (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω) ^ r := by
  dsimp [sampleCentralMoment]
  split_ifs with hr
  · subst hr
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [pow_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn0]
    ring
  · rfl

private lemma sampleCentralMoment_shift_invariant {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleCentralMoment (fun i ω' => X i ω' - c) r n ω = sampleCentralMoment X r n ω := by
  rw [sampleCentralMoment_eq_sum _ r hn ω, sampleCentralMoment_eq_sum _ r hn ω]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]
  ring

private lemma tendstoInMeasure_sampleCentralMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {r : ℕ} (hr : MemLp (X 0) (r : ℝ≥0∞) P) (hX_int : Integrable (X 0) P) :
    TendstoInMeasure P (sampleCentralMoment X r) atTop (fun _ => centralMoment X r P) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hcm0 : centralMoment X 0 P = 1 := by
      rw [centralMoment_eq_integral hX_int 0]
      simp
    rw [hcm0]
    refine (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => tendsto_const_nhds)).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all P fun ω => ?_
    rw [sampleCentralMoment_eq_sum X 0 hn ω]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn0]
  · by_cases hr1 : r = 1
    · subst hr1
      have hsc1 : sampleCentralMoment X 1 = fun _ _ => (0 : ℝ) := by
        ext n ω; simp [sampleCentralMoment]
      rw [hsc1]
      simp only [centralMoment, ↓reduceIte]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all P fun _ => tendsto_const_nhds)
    · set μ := P[X 0]
      let Xc : ℕ → Ω → ℝ := fun i ω => X i ω - μ
      have hXc_indep : iIndepFun Xc P :=
        hindep.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
      have hXc_ident : ∀ i, IdentDistrib (Xc i) (Xc 0) P P :=
        fun i => (hident i).comp (measurable_id.sub_const μ)
      have hXc_Lp : MemLp (Xc 0) (r : ℝ≥0∞) P := hr.sub (memLp_const μ)
      have hXc_mean : P[Xc 0] = 0 := by
        change (∫ ω, (X 0 ω - μ) ∂P) = 0
        rw [integral_sub hX_int (integrable_const μ), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
      have hXcbar_inm : TendstoInMeasure P
          (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Xc i ω) atTop (fun _ => (0 : ℝ)) := by
        have h := Hansen_PSE.Ch07.theorem_7_4 hXc_indep hXc_ident
          ((integrable_pow_of_memLp_nat hr_pos hXc_Lp).congr (ae_of_all P fun ω => pow_one _))
        rwa [hXc_mean] at h
      let term : ℕ → ℕ → Ω → ℝ := fun k n ω =>
        (r.choose k : ℝ) * (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Xc j ω) ^ (r - k) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Xc i ω) ^ k)
      have hterm_inm : ∀ k ∈ Finset.range (r + 1),
          TendstoInMeasure P (term k) atTop
            (fun _ => if k = r then centralMoment X r P else 0) := by
        intro k hk
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpowk_int : Integrable (fun ω => (Xc 0 ω) ^ k) P :=
          integrable_pow_of_memLp_nat hkr hXc_Lp
        have hpowk_meas : Measurable (fun x : ℝ => x ^ k) := (continuous_pow k).measurable
        have hk_inm : TendstoInMeasure P
            (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Xc i ω) ^ k) atTop
            (fun _ => if k = 0 then (1 : ℝ) else ∫ ω, (Xc 0 ω) ^ k ∂P) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp only [↓reduceIte, pow_zero]
            refine (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
              (ae_of_all P fun _ => tendsto_const_nhds)).congr' ?_
              (Eventually.of_forall fun _ => rfl)
            filter_upwards [eventually_ge_atTop 1] with n hn
            refine ae_of_all P fun _ω => ?_
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp [hn0]
          · simp only [hk_pos.ne', ↓reduceIte]
            exact Hansen_PSE.Ch07.theorem_7_4 (hXc_indep.comp _ (fun _ => hpowk_meas))
              (fun i => (hXc_ident i).comp hpowk_meas) hpowk_int
        have hpow1_inm : TendstoInMeasure P
            (fun (n : ℕ) ω => (r.choose k : ℝ) * (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Xc j ω) ^ (r - k))
            atTop (fun _ => (r.choose k : ℝ) * (-0 : ℝ) ^ (r - k)) := by
          let ψ : ℝ → ℝ := fun u => (r.choose k : ℝ) * (-u) ^ (r - k)
          have hψ_cont : Continuous ψ := continuous_const.mul (continuous_id.neg.pow (r - k))
          have hm := tendstoInMeasure_comp_continuousAt_const hψ_cont.continuousAt hXcbar_inm
          refine hm.congr (fun n => ae_of_all P fun ω => ?_) (Eventually.of_forall fun _ => rfl)
          dsimp [ψ]
          congr 2
          ring
        have hprod := tendstoInMeasure_mul_const' hpow1_inm hk_inm
        have hval : ((r.choose k : ℝ) * (-0 : ℝ) ^ (r - k)) *
            (if k = 0 then (1 : ℝ) else ∫ ω, (Xc 0 ω) ^ k ∂P) =
            if k = r then centralMoment X r P else 0 := by
          rcases eq_or_lt_of_le hkr with rfl | hlt
          · simp [hr_pos.ne', centralMoment_eq_integral hX_int k, Xc, μ]
          · have hsub_ne : r - k ≠ 0 := by omega
            simp [hlt.ne, zero_pow hsub_ne]
        rwa [hval] at hprod
      have hsum_inm : ∀ s : Finset ℕ, (∀ k ∈ s, k ∈ Finset.range (r + 1)) →
          TendstoInMeasure P (fun n ω => ∑ k ∈ s, term k n ω) atTop
            (fun _ => ∑ k ∈ s, if k = r then centralMoment X r P else 0) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
            (ae_of_all P fun _ => tendsto_const_nhds)
        | insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact tendstoInMeasure_add_const' (hterm_inm j (hs j (Finset.mem_insert_self j s)))
            (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
      have htot := hsum_inm (Finset.range (r + 1)) (fun _ h => h)
      have htot_lim : (∑ k ∈ Finset.range (r + 1),
          if k = r then centralMoment X r P else 0) = centralMoment X r P := by
        simp [Finset.mem_range]
      rw [htot_lim] at htot
      refine htot.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine ae_of_all P fun ω => ?_
      rw [← sampleCentralMoment_shift_invariant X μ r hn ω,
        sampleCentralMoment_eq_sum Xc r hn ω]
      set xb := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Xc j ω
      have hbinom : ∀ i, (Xc i ω - xb) ^ r =
          ∑ k ∈ Finset.range (r + 1), (Xc i ω) ^ k * (-xb) ^ (r - k) * (r.choose k : ℝ) := by
        intro i
        rw [sub_eq_add_neg, add_pow]
      simp_rw [hbinom]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [term]
      have hneg_xb : -(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Xc j ω = -xb := by
        dsimp [xb]; ring
      rw [hneg_xb]
      have hpull : ∑ i ∈ Finset.range n, (Xc i ω) ^ k * (-xb) ^ (r - k) * (r.choose k : ℝ) =
          ((-xb) ^ (r - k) * (r.choose k : ℝ)) * ∑ i ∈ Finset.range n, (Xc i ω) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      ring

/-- PSE Result (11.5 central moment variance).
Asymptotic normality and variance consistency for the `m`-th sample central moment (`2 ≤ m`)
under `MemLp (X 0) (2 * m) P`:
(i) `√n * (μ̂_m - μ_m) ⇝ gaussianReal 0 (V_m).toNNReal`, where
`V_m = μ_{2m} - μ_m² - 2 m μ_{m-1} μ_{m+1} + m² μ_{m-1}² μ_2 = Var[(X_0 - μ)^m - m μ_{m-1} (X_0 - μ)]`,
and (ii) `V̂_m →_p V_m`. -/
theorem result_11_5_central_moment_variance
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m : ℕ} (hm : 2 ≤ m) (hL2m : MemLp (X 0) ((2 * m : ℕ) : ℝ≥0∞) P)
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (centralMomentAsympVar X m P).toNNReal) P') :
    TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) * (sampleCentralMoment X m n ω - centralMoment X m P))
        atTop Y (fun _ => P) P' ∧
      TendstoInMeasure P (sampleCentralMomentAsympVar X m) atTop
        (fun _ => centralMomentAsympVar X m P) := by
  have hm_pos : 0 < m := by omega
  let idx0 : Fin m := ⟨0, hm_pos⟩
  let idx_last : Fin m := ⟨m - 1, by omega⟩
  have hX_int : Integrable (X 0) P := by
    have h1 := integrable_pow_of_memLp_nat (by omega : 1 ≤ 2 * m) hL2m
    simpa using h1
  set μ := P[X 0]
  let Xc : ℕ → Ω → ℝ := fun i ω => X i ω - μ
  have hXc_L2m : MemLp (Xc 0) ((2 * m : ℕ) : ℝ≥0∞) P := hL2m.sub (memLp_const μ)
  have hXc_mean : P[Xc 0] = 0 := by
    change (∫ ω, (X 0 ω - μ) ∂P) = 0
    rw [integral_sub hX_int (integrable_const μ), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  let X1 : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω => EuclideanSpace.single 0 (Xc i ω)
  let gZ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin m) :=
    fun v => WithLp.toLp 2 fun j : Fin m => (v 0) ^ (j.val + 1)
  have h1_meas : Measurable (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) :=
    continuous_single_fin1.measurable
  have hXc_indep : iIndepFun Xc P :=
    hindep.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
  have hXc_ident : ∀ i, IdentDistrib (Xc i) (Xc 0) P P :=
    fun i => (hident i).comp (measurable_id.sub_const μ)
  have hX1_indep : iIndepFun X1 P := hXc_indep.comp _ (fun _ => h1_meas)
  have hX1_ident : ∀ i, IdentDistrib (X1 i) (X1 0) P P := fun i => (hXc_ident i).comp h1_meas
  have hgZ_cont : Continuous gZ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      (continuous_pi fun j => (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).pow (j.val + 1))
  have hgZ_L2 : MemLp (fun ω => gZ (X1 0 ω)) 2 P := by
    rw [memLp_piLp_iff]
    intro j
    have hj_pos : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hj_le : 2 * (j.val + 1) ≤ 2 * m := by omega
    have hmem_j : MemLp (Xc 0) ((2 * (j.val + 1) : ℕ) : ℝ≥0∞) P :=
      hXc_L2m.mono_exponent (by exact_mod_cast hj_le)
    simpa [gZ, X1, PiLp.single_apply] using memLp_pow_two_of_memLp_two_mul hj_pos hmem_j
  set θ := P[fun ω => gZ (X1 0 ω)]
  have hθ_coord : ∀ j : Fin m, θ j = centralMoment X (j.val + 1) P := by
    intro j
    let proj_j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hproj := (proj_j.integral_comp_comm (hgZ_L2.integrable one_le_two)).symm
    rw [centralMoment_eq_integral hX_int (j.val + 1)]
    simpa [θ, proj_j, gZ, X1, PiLp.single_apply, Xc, μ] using hproj
  have hθ0 : θ idx0 = 0 := by
    rw [hθ_coord idx0]
    simp [idx0, centralMoment]
  let g_factor : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun r u =>
    if hr : r = 0 then 1 else if hrm : r ≤ m then u ⟨r - 1, by omega⟩ else 0
  let h_term : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun r u =>
    (m.choose r : ℝ) * (-u idx0) ^ (m - r) * g_factor r u
  let h_scalar : EuclideanSpace ℝ (Fin m) → ℝ := fun u =>
    ∑ r ∈ Finset.range (m + 1), h_term r u
  let h_cm : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) :=
    fun u => EuclideanSpace.single 0 (h_scalar u)
  have hsample_eq : ∀ {n : ℕ}, 1 ≤ n → ∀ ω,
      h_scalar (Hansen_PSE.Ch08.pluginSampleMean gZ X1 n ω) = sampleCentralMoment X m n ω := by
    intro n hn ω
    rw [← sampleCentralMoment_shift_invariant X μ m hn ω, sampleCentralMoment_eq_sum Xc m hn ω]
    set u := Hansen_PSE.Ch08.pluginSampleMean gZ X1 n ω
    have hu_apply : ∀ j : Fin m, u j = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Xc i ω) ^ (j.val + 1) := by
      intro j
      simp [u, Hansen_PSE.Ch08.pluginSampleMean, gZ, X1]
    have hu0 : u idx0 = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Xc i ω := by
      simpa [idx0] using hu_apply idx0
    have hbinom : ∀ i, (Xc i ω - u idx0) ^ m =
        ∑ r ∈ Finset.range (m + 1), (Xc i ω) ^ r * (-u idx0) ^ (m - r) * (m.choose r : ℝ) := by
      intro i
      rw [sub_eq_add_neg, add_pow]
    rw [← hu0]
    simp_rw [hbinom]
    rw [Finset.sum_comm, Finset.mul_sum]
    dsimp [h_scalar, h_term]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [g_factor, hn0]
    · have hg_val : g_factor r u = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Xc i ω) ^ r := by
        dsimp [g_factor]
        simp only [hr_pos.ne', ↓reduceIte, hrm, ↓reduceDIte]
        have h1 := hu_apply ⟨r - 1, by omega⟩
        have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
        simpa [hsub] using h1
      rw [hg_val]
      have hpull : ∑ i ∈ Finset.range n, (Xc i ω) ^ r * (-u idx0) ^ (m - r) * (m.choose r : ℝ) =
          ((-u idx0) ^ (m - r) * (m.choose r : ℝ)) * ∑ i ∈ Finset.range n, (Xc i ω) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      ring
  have hθ_val : h_scalar θ = centralMoment X m P := by
    dsimp [h_scalar]
    rw [Finset.sum_eq_single m]
    · dsimp [h_term, g_factor]
      simp only [hm_pos.ne', ↓reduceIte, le_rfl, ↓reduceDIte,
        Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      have h1 := hθ_coord idx_last
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      simpa [idx_last, hsub] using h1
    · intro r hr hne
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub_ne : m - r ≠ 0 := by omega
      dsimp [h_term]
      rw [hθ0, neg_zero, zero_pow hsub_ne]
      ring
    · intro hm_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
  let L_sc : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    EuclideanSpace.proj idx_last -
      ((m : ℝ) * centralMoment X (m - 1) P) • EuclideanSpace.proj idx0
  have hh_sc_cont : Continuous h_scalar := by
    dsimp [h_scalar, h_term]
    refine continuous_finsetSum _ fun r _ => ?_
    refine (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) idx0).neg.pow (m - r))).mul ?_
    dsimp [g_factor]
    split_ifs
    · exact continuous_const
    · exact PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) _
    · exact continuous_const
  have hh_sc_deriv : HasFDerivAt h_scalar L_sc θ := by
    let d_term : ℕ → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun r =>
      if r = m then EuclideanSpace.proj idx_last
      else if r = m - 1 then
        -((m : ℝ) * centralMoment X (m - 1) P) • EuclideanSpace.proj idx0
      else 0
    have hterm_deriv : ∀ r ∈ Finset.range (m + 1),
        HasFDerivAt (h_term r) (d_term r) θ := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      let p0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj idx0
      have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) => -u idx0) (-p0) θ :=
        (p0.hasFDerivAt (x := θ)).neg
      by_cases hrm_eq : r = m
      · subst hrm_eq
        simp only [d_term, ↓reduceIte]
        have hfun : h_term r = fun u => u idx_last := by
          ext u
          dsimp [h_term, g_factor, idx_last]
          simp [hm_pos.ne']
        rw [hfun]
        let plast : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := EuclideanSpace.proj idx_last
        exact plast.hasFDerivAt (x := θ)
      · by_cases hrm1 : r = m - 1
        · subst hrm1
          have hr_pos : 0 < m - 1 := by omega
          have hsub1 : m - (m - 1) = 1 := by omega
          have hchoose : (m.choose (m - 1) : ℝ) = (m : ℝ) := by
            have hcs : m.choose (m - 1) = m := by
              simpa [Nat.sub_sub_self (show 1 ≤ m by omega)] using
                (Nat.choose_symm (show 1 ≤ m by omega))
            exact_mod_cast hcs
          let idx_r : Fin m := ⟨(m - 1) - 1, by omega⟩
          have hθ_r : θ idx_r = centralMoment X (m - 1) P := by
            rw [hθ_coord idx_r]
            congr 2
            dsimp [idx_r]
            omega
          simp only [d_term, hrm_eq, ↓reduceIte]
          have hfun : h_term (m - 1) =
              fun u => ((m.choose (m - 1) : ℝ) * (-u idx0)) * u idx_r := by
            ext u
            dsimp [h_term, g_factor, idx_r]
            simp only [hr_pos.ne', ↓reduceIte, hrm, ↓reduceDIte, hsub1, pow_one]
          rw [hfun]
          let pr : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj idx_r
          have hprod := (hp0.const_mul (m.choose (m - 1) : ℝ)).mul (pr.hasFDerivAt (x := θ))
          refine hprod.congr_fderiv ?_
          ext v
          simp [p0, pr, hθ0, hchoose, hθ_r]
          ring
        · have hpow_d : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) =>
              (m.choose r : ℝ) * (-u idx0) ^ (m - r))
              (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) θ := by
            have hp := (hp0.pow (m - r)).const_mul (m.choose r : ℝ)
            refine hp.congr_fderiv ?_
            ext v
            have hsub_ne : m - r - 1 ≠ 0 := by omega
            simp [p0, hθ0, zero_pow hsub_ne]
          have hg_r_deriv : ∃ Lr : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ,
              HasFDerivAt (g_factor r) Lr θ := by
            dsimp [g_factor]
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte]
              exact ⟨0, hasFDerivAt_const 1 θ⟩
            · simp only [hr0, ↓reduceIte, hrm, ↓reduceDIte]
              let idx_g : Fin m := ⟨r - 1, by omega⟩
              let pg : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj idx_g
              exact ⟨pg, pg.hasFDerivAt (x := θ)⟩
          obtain ⟨Lr, hLr⟩ := hg_r_deriv
          have hprod := hpow_d.mul hLr
          simp only [d_term, hrm_eq, hrm1, ↓reduceIte]
          refine hprod.congr_fderiv ?_
          ext v
          have hsub_ne : m - r ≠ 0 := by omega
          simp [hθ0, zero_pow hsub_ne]
    have hsum := HasFDerivAt.sum hterm_deriv
    have hsum_fn : (∑ r ∈ Finset.range (m + 1), h_term r) = h_scalar := by
      ext u; simp [h_scalar]
    rw [hsum_fn] at hsum
    refine hsum.congr_fderiv ?_
    have hm_mem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hm1_mem : m - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hm_mem,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1_mem⟩)]
    have hrest : ∑ r ∈ ((Finset.range (m + 1)).erase m).erase (m - 1), d_term r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_erase] at hr
      simp [d_term, hr.1, hr.2.1]
    have hne_m1 : m - 1 ≠ m := by omega
    rw [hrest]
    simp [d_term, hne_m1, L_sc, sub_eq_add_neg]
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let L_cm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1) := e1.comp L_sc
  have hh_cm_eq : h_cm = fun u => e1 (h_scalar u) := by
    ext u j
    fin_cases j
    simp [h_cm, e1]
  have hh_cm_deriv : HasFDerivAt h_cm L_cm θ := by
    rw [hh_cm_eq]
    exact (e1.hasFDerivAt (x := h_scalar θ)).comp θ hh_sc_deriv
  have hh_cm_meas : Measurable h_cm := h1_meas.comp hh_sc_cont.measurable
  -- Identify `asympCov gZ L_cm X1 P 0 0` with `centralMomentAsympVar X m P`:
  let ψ_inf : Ω → ℝ := fun ω =>
    (Xc 0 ω) ^ m - (m : ℝ) * centralMoment X (m - 1) P * Xc 0 ω
  have hL_Z : ∀ ω, L_sc (gZ (X1 0 ω)) = ψ_inf ω := by
    intro ω
    have hsub_m : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    simp [L_sc, idx_last, idx0, gZ, X1, ψ_inf, hsub_m]
  have hasymp_00 : Hansen_PSE.Ch08.asympCov gZ L_cm X1 P 0 0 = centralMomentAsympVar X m P := by
    let t_vec : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun j : Fin m => clmToMatrix L_cm 0 j
    have ht_apply : ∀ j : Fin m, t_vec j = clmToMatrix L_cm 0 j := fun _ => rfl
    have hinner_eq : (fun ω => ⟪t_vec, gZ (X1 0 ω)⟫) = ψ_inf := by
      ext ω
      rw [← hL_Z ω]
      have h1 : L_cm (gZ (X1 0 ω)) 0 = L_sc (gZ (X1 0 ω)) := by
        simp [L_cm, e1]
      rw [← h1, ← matrixToEuclideanCLMRect_clmToMatrix L_cm,
        ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      simp only [PiLp.inner_apply, ht_apply, mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hquad := variance_inner_eq_dotProduct_covMatrix hgZ_L2 t_vec
    rw [hinner_eq] at hquad
    have hmat_quad : t_vec.ofLp ⬝ᵥ (covMatrix (fun ω => gZ (X1 0 ω)) P) *ᵥ t_vec.ofLp =
        Hansen_PSE.Ch08.asympCov gZ L_cm X1 P 0 0 := by
      change (∑ r : Fin m, clmToMatrix L_cm 0 r *
          ∑ s : Fin m, covMatrix (fun ω => gZ (X1 0 ω)) P r s * clmToMatrix L_cm 0 s) =
        ∑ s : Fin m, (∑ r : Fin m, clmToMatrix L_cm 0 r *
          covMatrix (fun ω => gZ (X1 0 ω)) P r s) * clmToMatrix L_cm 0 s
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [← hmat_quad, ← hquad]
    have hXm_L2 : MemLp (fun ω => (Xc 0 ω) ^ m) 2 P :=
      memLp_pow_two_of_memLp_two_mul hm_pos hXc_L2m
    have hX1_L2 : MemLp (Xc 0) 2 P := by
      have hmem2 : MemLp (Xc 0) ((2 * 1 : ℕ) : ℝ≥0∞) P :=
        hXc_L2m.mono_exponent (by exact_mod_cast (show 2 ≤ 2 * m by omega))
      simpa using memLp_pow_two_of_memLp_two_mul le_rfl hmem2
    set c := (m : ℝ) * centralMoment X (m - 1) P
    have hψ_L2 : MemLp ψ_inf 2 P := hXm_L2.sub (hX1_L2.const_mul c)
    rw [variance_eq_sub hψ_L2]
    have hψ_mean : P[ψ_inf] = centralMoment X m P := by
      change (∫ ω, ((Xc 0 ω) ^ m - c * Xc 0 ω) ∂P) = centralMoment X m P
      rw [integral_sub (hXm_L2.integrable one_le_two) ((hX1_L2.const_mul c).integrable one_le_two),
        integral_const_mul, hXc_mean, mul_zero, sub_zero, centralMoment_eq_integral hX_int m]
    have hψ_sq : P[ψ_inf ^ 2] =
        centralMoment X (2 * m) P - 2 * c * centralMoment X (m + 1) P +
          c ^ 2 * centralMoment X 2 P := by
      have hi_2m : Integrable (fun ω => (Xc 0 ω) ^ (2 * m)) P :=
        integrable_pow_of_memLp_nat le_rfl hXc_L2m
      have hi_m1 : Integrable (fun ω => (Xc 0 ω) ^ (m + 1)) P :=
        integrable_pow_of_memLp_nat (by omega) hXc_L2m
      have hi_2 : Integrable (fun ω => (Xc 0 ω) ^ 2) P :=
        integrable_pow_of_memLp_nat (by omega) hXc_L2m
      have hcongr_sq : P[ψ_inf ^ 2] =
          ∫ ω, (((Xc 0 ω) ^ (2 * m) - 2 * c * (Xc 0 ω) ^ (m + 1)) + c ^ 2 * (Xc 0 ω) ^ 2) ∂P := by
        refine integral_congr_ae (ae_of_all P fun ω => ?_)
        change ((Xc 0 ω) ^ m - c * Xc 0 ω) ^ 2 = _
        have h2m : ((Xc 0 ω) ^ m) ^ 2 = (Xc 0 ω) ^ (2 * m) := by rw [← pow_mul, mul_comm]
        have hm1 : (Xc 0 ω) ^ m * Xc 0 ω = (Xc 0 ω) ^ (m + 1) := (pow_succ _ _).symm
        calc ((Xc 0 ω) ^ m - c * Xc 0 ω) ^ 2
            = ((Xc 0 ω) ^ m) ^ 2 - 2 * c * ((Xc 0 ω) ^ m * Xc 0 ω) + c ^ 2 * (Xc 0 ω) ^ 2 := by ring
          _ = ((Xc 0 ω) ^ (2 * m) - 2 * c * (Xc 0 ω) ^ (m + 1)) + c ^ 2 * (Xc 0 ω) ^ 2 := by
            rw [h2m, hm1]
      have h1_int := integral_add (hi_2m.sub (hi_m1.const_mul (2 * c))) (hi_2.const_mul (c ^ 2))
      have h2_int := integral_sub hi_2m (hi_m1.const_mul (2 * c))
      have h3_int : (∫ ω, 2 * c * (Xc 0 ω) ^ (m + 1) ∂P) = 2 * c * centralMoment X (m + 1) P := by
        rw [integral_const_mul, centralMoment_eq_integral hX_int (m + 1)]
      have h4_int : (∫ ω, c ^ 2 * (Xc 0 ω) ^ 2 ∂P) = c ^ 2 * centralMoment X 2 P := by
        rw [integral_const_mul, centralMoment_eq_integral hX_int 2]
      have h5_int : (∫ ω, (Xc 0 ω) ^ (2 * m) ∂P) = centralMoment X (2 * m) P :=
        (centralMoment_eq_integral hX_int (2 * m)).symm
      simp only [Pi.sub_apply] at h1_int
      linarith [hcongr_sq, h1_int, h2_int, h3_int, h4_int, h5_int]
    rw [hψ_sq, hψ_mean]
    dsimp [centralMomentAsympVar, c]
    ring
  let P_mv : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (Hansen_PSE.Ch08.asympCov gZ L_cm X1 P)
  have hY_mv : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hvec := Hansen_PSE.Ch08.theorem_8_9 hX1_indep hX1_ident hgZ_cont.measurable hgZ_L2
    hh_cm_meas hh_cm_deriv hY_mv
  have hcoord0 := hvec.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hV_psd : (Hansen_PSE.Ch08.asympCov gZ L_cm X1 P).PosSemidef := by
    have hcov_psd := covMatrix_posSemidef hgZ_L2
    have h1 := hcov_psd.mul_mul_conjTranspose_same (clmToMatrix L_cm)
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hy0_law : HasLaw (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (gaussianReal 0 (centralMomentAsympVar X m P).toNNReal) P_mv := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) hV_psd (i := (0 : Fin 1))
    refine ⟨hmp.measurable.aemeasurable, ?_⟩
    simpa [hasymp_00] using hmp.map_eq
  have hlaw_eq : P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0) = P'.map Y :=
    hy0_law.map_eq.trans hY.map_eq.symm
  have : IsProbabilityMeasure (P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0)) :=
    isProbabilityMeasure_map_of_aemeasurable hcoord0.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Y) :=
    isProbabilityMeasure_map_of_aemeasurable hY.aemeasurable
  have hclt_h : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) * (h_scalar (Hansen_PSE.Ch08.pluginSampleMean gZ X1 n ω) -
          centralMoment X m P))
      atTop Y (fun _ => P) P' := by
    have hpt : (⟨P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨P'.map Y, inferInstance⟩ := Subtype.ext hlaw_eq
    have hcoord0' : TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) * (h_scalar (Hansen_PSE.Ch08.pluginSampleMean gZ X1 n ω) -
            centralMoment X m P))
        atTop (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (fun _ => P) P_mv := by
      refine hcoord0.congr (fun n => ae_of_all P fun ω => ?_) (EventuallyEq.refl _ _)
      simp [h_cm, θ, hθ_val]
    refine ⟨hcoord0'.forall_aemeasurable, hY.aemeasurable, ?_⟩
    rw [← hpt]
    exact hcoord0'.tendsto
  have hsub_diff : TendstoInMeasure P
      ((fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) * (sampleCentralMoment X m n ω - centralMoment X m P)) -
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) * (h_scalar (Hansen_PSE.Ch08.pluginSampleMean gZ X1 n ω) -
            centralMoment X m P)))
      atTop 0 := by
    refine (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => tendsto_const_nhds)).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all P fun ω => ?_
    change (0 : ℝ) = Real.sqrt (n : ℝ) * (sampleCentralMoment X m n ω - centralMoment X m P) -
      Real.sqrt (n : ℝ) * (h_scalar (Hansen_PSE.Ch08.pluginSampleMean gZ X1 n ω) - centralMoment X m P)
    rw [hsample_eq hn ω, sub_self]
  have hscm_aem : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) * (sampleCentralMoment X m n ω - centralMoment X m P)) P := by
    intro n
    dsimp [sampleCentralMoment]
    split_ifs
    · exact aemeasurable_const
    · have hXi_aem : ∀ i, AEMeasurable (X i) P := fun i => (hident i).aemeasurable_fst
      have hbar_aem : AEMeasurable (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω) P :=
        (Finset.aemeasurable_fun_sum _ fun j _ => hXi_aem j).const_mul _
      have hsum_aem : AEMeasurable (fun ω => ∑ i ∈ Finset.range n,
          (X i ω - (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, X j ω) ^ m) P :=
        Finset.aemeasurable_fun_sum _ fun i _ =>
          ((continuous_pow m).measurable.comp_aemeasurable ((hXi_aem i).sub hbar_aem))
      exact ((hsum_aem.const_mul _).sub_const _).const_mul _
  have hpart1 : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) * (sampleCentralMoment X m n ω - centralMoment X m P))
      atTop Y (fun _ => P) P' :=
    MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub _ Y hclt_h hsub_diff hscm_aem
  -- Part (ii): `V̂_m →_p V_m` via pairwise `TendstoInMeasure` algebra:
  have hcm_2m := tendstoInMeasure_sampleCentralMoment hindep hident hL2m hX_int
  have hcm_m := tendstoInMeasure_sampleCentralMoment hindep hident
    (hL2m.mono_exponent (by exact_mod_cast (show m ≤ 2 * m by omega))) hX_int
  have hcm_m1 := tendstoInMeasure_sampleCentralMoment hindep hident
    (hL2m.mono_exponent (by exact_mod_cast (show m - 1 ≤ 2 * m by omega))) hX_int
  have hcm_mp1 := tendstoInMeasure_sampleCentralMoment hindep hident
    (hL2m.mono_exponent (by exact_mod_cast (show m + 1 ≤ 2 * m by omega))) hX_int
  have hcm_2 := tendstoInMeasure_sampleCentralMoment hindep hident
    (hL2m.mono_exponent (by exact_mod_cast (show 2 ≤ 2 * m by omega))) hX_int
  have hc_2m : TendstoInMeasure P (fun _ _ => 2 * (m : ℝ)) atTop (fun _ => 2 * (m : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => tendsto_const_nhds)
  have hc_m2 : TendstoInMeasure P (fun _ _ => (m : ℝ) ^ 2) atTop (fun _ => (m : ℝ) ^ 2) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => tendsto_const_nhds)
  have ht1 := tendstoInMeasure_sub_const' hcm_2m
    (tendstoInMeasure_comp_continuousAt_const (continuous_pow 2).continuousAt hcm_m)
  have ht2 := tendstoInMeasure_mul_const' (tendstoInMeasure_mul_const' hc_2m hcm_m1) hcm_mp1
  have ht3 := tendstoInMeasure_mul_const'
    (tendstoInMeasure_mul_const' hc_m2
      (tendstoInMeasure_comp_continuousAt_const (continuous_pow 2).continuousAt hcm_m1))
    hcm_2
  have hpart2 : TendstoInMeasure P (sampleCentralMomentAsympVar X m) atTop
      (fun _ => centralMomentAsympVar X m P) :=
    tendstoInMeasure_add_const' (tendstoInMeasure_sub_const' ht1 ht2) ht3
  exact ⟨hpart1, hpart2⟩

/-! ### Section 11.6: Nonparametric Best Unbiased Estimation (Theorems 11.1 and 11.2) -/

/-- PSE Theorem 11.1.
Nonparametric variance lower bound over `𝒫₂ = {Q prob. on ℝ | MemLp id 2 Q}` (`L²` form):
if `n ≥ 1` and `μ_tilde : (Fin n → ℝ) → ℝ` is measurable and unbiased for `∫ x dQ` for every
`Q ∈ 𝒫₂`, then for every `P ∈ 𝒫₂` with `MemLp μ_tilde 2 (P^⊗n)`,
`Var[id; P] / n ≤ Var[μ_tilde; P^⊗n]`. -/
theorem theorem_11_1 (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (hP : MemLp id 2 P) {μ_tilde : (Fin n → ℝ) → ℝ} (hμ_meas : Measurable μ_tilde)
    (hμ_unbiased : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
      Integrable μ_tilde (Measure.pi fun _ : Fin n => Q) ∧
        (∫ x, μ_tilde x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q)
    (hμ_L2 : MemLp μ_tilde 2 (Measure.pi fun _ : Fin n => P)) :
    Var[id; P] / (n : ℝ) ≤ Var[μ_tilde; Measure.pi fun _ : Fin n => P] :=
  Hansen_PSE.Ch06.theorem_6_7 P hn hP hμ_meas hμ_unbiased hμ_L2

/-- PSE Theorem 11.1.
Extended-variance (`evariance`) version of Theorem 11.1 requiring no `L²` assumption on `μ_tilde`:
`ENNReal.ofReal (Var[id; P] / n) ≤ evariance μ_tilde (P^⊗n)`. -/
theorem theorem_11_1_evariance (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (hP : MemLp id 2 P) {μ_tilde : (Fin n → ℝ) → ℝ} (hμ_meas : Measurable μ_tilde)
    (hμ_unbiased : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
      Integrable μ_tilde (Measure.pi fun _ : Fin n => Q) ∧
        (∫ x, μ_tilde x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q) :
    ENNReal.ofReal (Var[id; P] / (n : ℝ)) ≤
      evariance μ_tilde (Measure.pi fun _ : Fin n => P) := by
  let Pn := Measure.pi fun _ : Fin n => P
  by_cases hL2 : MemLp μ_tilde 2 Pn
  · have hbound := theorem_11_1 P hn hP hμ_meas hμ_unbiased hL2
    have hfin : evariance μ_tilde Pn ≠ ∞ := evariance_ne_top hL2
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hbound
  · rw [evariance_eq_top hμ_meas.aestronglyMeasurable hL2]
    exact le_top

/-- PSE Theorem 11.2.
Coordinate sample mean `(Fin n → ℝ) → ℝ` on the canonical product space `ℝ^n`. -/
def tupleSampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- PSE Theorem 11.2.
Nonparametric UMVUE optimality of the sample mean over `𝒫₂`:
(a) `tupleSampleMean` is unbiased for `∫ u dQ` over all `Q ∈ 𝒫₂` and satisfies
`Var[tupleSampleMean; P^⊗n] = Var[id; P] / n` for every `P ∈ 𝒫₂`.
(b) for every measurable `μ_tilde` unbiased over `𝒫₂` with `MemLp μ_tilde 2 (P^⊗n)`,
`Var[tupleSampleMean; P^⊗n] ≤ Var[μ_tilde; P^⊗n]`. -/
theorem theorem_11_2 (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (hP : MemLp id 2 P) :
    ((∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
        Integrable (tupleSampleMean (n := n)) (Measure.pi fun _ : Fin n => Q) ∧
          (∫ x, tupleSampleMean x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q) ∧
      Var[tupleSampleMean (n := n); Measure.pi fun _ : Fin n => P] = Var[id; P] / (n : ℝ)) ∧
    (∀ {μ_tilde : (Fin n → ℝ) → ℝ}, Measurable μ_tilde →
      (∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], MemLp id 2 Q →
        Integrable μ_tilde (Measure.pi fun _ : Fin n => Q) ∧
          (∫ x, μ_tilde x ∂Measure.pi fun _ : Fin n => Q) = ∫ u, u ∂Q) →
      MemLp μ_tilde 2 (Measure.pi fun _ : Fin n => P) →
      Var[tupleSampleMean (n := n); Measure.pi fun _ : Fin n => P] ≤
        Var[μ_tilde; Measure.pi fun _ : Fin n => P]) := by
  have hvar : Var[tupleSampleMean (n := n); Measure.pi fun _ : Fin n => P] =
      Var[id; P] / (n : ℝ) := by
    let Pn := Measure.pi fun _ : Fin n => P
    have hcoord_ind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) Pn :=
      iIndepFun_pi fun _ : Fin n => aemeasurable_id
    have hcoord_L2 : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) 2 Pn :=
      fun i => hP.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
    have hcoord_var : ∀ i : Fin n, Var[fun x : Fin n → ℝ => x i; Pn] = Var[id; P] := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin n => P) i
      change Var[id ∘ Function.eval i; Pn] = Var[id; P]
      rw [← variance_map measurable_id.aemeasurable (measurable_pi_apply i).aemeasurable,
        hmp.map_eq]
    exact Hansen_PSE.Ch06.theorem_6_3_pairwise Pn hn
      (fun _ _ hij => hcoord_ind.indepFun hij) hcoord_L2 hcoord_var
  refine ⟨⟨fun Q _ hQ => ?_, hvar⟩, fun hmeas hunb hL2 => ?_⟩
  · let Qn := Measure.pi fun _ : Fin n => Q
    have hcoord_int : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) Qn := fun i =>
      (hQ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => Q) i)).integrable
        one_le_two
    refine ⟨Hansen_PSE.Ch06.integrable_sampleMean hcoord_int, ?_⟩
    refine Hansen_PSE.Ch06.theorem_6_1 Qn hn hcoord_int fun i => ?_
    have hmp := measurePreserving_eval (fun _ : Fin n => Q) i
    have hmap : Qn.map (fun x : Fin n → ℝ => x i) = Q := hmp.map_eq
    have hi_aem : AEMeasurable (fun x : Fin n → ℝ => x i) Qn :=
      (measurable_pi_apply i).aemeasurable
    have h := integral_map hi_aem (aestronglyMeasurable_id (μ := Qn.map (fun x : Fin n → ℝ => x i)))
    simpa [hmap] using h.symm
  · rw [hvar]
    exact theorem_11_1 P hn hP hmeas hunb hL2

end Hansen_PSE.Ch11
