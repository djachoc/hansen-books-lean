import Hansen_METRICS.Ch20.SeriesGaussianScoreMoments
import Mathlib.Analysis.Matrix.PosDef
import Hansen_METRICS.Ch20.SeriesGaussianCouplingReadout

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch20



/-- ECON Result (20.21 Gaussian strong approximation for series process).
The transpose of a real score matrix acts on the evaluation direction. -/
theorem series_inner_matrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫_ℝ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toEuclideanCLM]
  exact (Matrix.dotProduct_transpose_mulVec A x.ofLp y.ofLp).symm.trans
    (dotProduct_comm _ _)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A coercive transpose bounds the inverse map on the entire score space. -/
theorem series_inverse_score_norm_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) {b : ℝ} (hb : 0 < b)
    (hLower : ∀ y : EuclideanSpace ℝ (Fin d),
      b * ‖y‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x‖ ≤ b⁻¹ * ‖x‖ := by
  let y := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x
  let z := Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ y
  have ht : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hA
  have hEq : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ z = y := by
    apply PiLp.ext
    intro i
    change (Aᵀ *ᵥ ((A⁻¹)ᵀ *ᵥ y.ofLp)) i = y.ofLp i
    rw [Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ht, Matrix.one_mulVec]
  have hZ : ‖z‖ ≤ b⁻¹ * ‖y‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]
    simpa only [hEq] using hLower z
  have hI : ‖y‖^2 ≤ ‖x‖*(b⁻¹*‖y‖) := by
    calc
      _ = ⟪y,y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪x,z⟫_ℝ := series_inner_matrix _ _ _
      _ ≤ |⟪x,z⟫_ℝ| := le_abs_self _
      _ ≤ ‖x‖*‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (norm_nonneg _)
  change ‖y‖ ≤ b⁻¹ * ‖x‖
  rcases (norm_nonneg y).eq_or_lt with h | h
  · simpa only [← h] using mul_nonneg (inv_nonneg.mpr hb.le) (norm_nonneg x)
  · apply le_of_mul_le_mul_right _ h
    calc
      _ = ‖y‖^2 := by rw [pow_two]
      _ ≤ _ := hI
      _ = _ := by ring

/-- ECON Result (20.21 Gaussian strong approximation for series process).
An evaluation vector normalized by its score variance has unit norm in
the Gaussian covariance coordinates. -/
theorem series_score_normalized_matrix_direction {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y u : EuclideanSpace ℝ (Fin d))
    (hU : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ u‖ ≤ 1) :
    |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x - Matrix.toEuclideanCLM (𝕜 := ℝ) A y, u⟫_ℝ| ≤ ‖x-y‖ := by
  rw [← map_sub, series_inner_matrix]
  calc
    _ ≤ ‖x-y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ u‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (norm_nonneg (x-y))

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ} [IsProbabilityMeasure P]
  (R : SeriesRegression Ω Ξ S P μ k)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The raw score covariance, before applying the population Gram inverse. -/
def seriesRawStructuralScoreCovariance (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  seriesGram P (fun ω j => R.basis d (R.regressor ω) j * (R.outcome - R.mean ∘ R.regressor) ω)

private theorem series_raw_score_memLp (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) (j : Fin d) :
    MemLp (fun ω => R.basis d (R.regressor ω) j * (R.outcome - R.mean ∘ R.regressor) ω) 2 P := by
  let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M j)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (series_whitening_properties R d hQ).1.isUnit
  have heq (x : S) : ⟪whitenedSeries (P.map R.regressor) (R.basis d) x, v⟫_ℝ =
      R.basis d x j := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v]
    change (M *ᵥ (M⁻¹ *ᵥ R.basis d x)) j = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  simpa only [heq] using series_whitened_inner_weight_memLp R d v

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The raw weighted population covariance is positive semidefinite. -/
theorem series_raw_score_covariance_posSemidef (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) :
    (seriesRawStructuralScoreCovariance R d).PosSemidef := by
  let X (ω : Ω) (j : Fin d) := R.basis d (R.regressor ω) j * (R.outcome - R.mean ∘ R.regressor) ω
  change (seriesGram P X).PosSemidef
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  · rw [star_trivial, ← series_predictor_second_moment (series_raw_score_memLp R d hQ)]
    exact integral_nonneg (fun _ => sq_nonneg _)

omit [IsProbabilityMeasure P] in
private theorem series_structuralCovariance_eq (d : ℕ) :
    seriesStructuralCovariance R d =
      (seriesGram (P.map R.regressor) (R.basis d))⁻¹ * seriesRawStructuralScoreCovariance R d *
      (seriesGram (P.map R.regressor) (R.basis d))⁻¹ := by
  have heq : (fun j l : Fin d => ∫ ω, R.basis d (R.regressor ω) j *
      R.basis d (R.regressor ω) l * (R.outcome ω - R.mean (R.regressor ω)) ^ 2 ∂P) =
      seriesRawStructuralScoreCovariance R d := by
    ext j l
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Function.comp_apply, Pi.sub_apply]
    ring
  unfold seriesStructuralCovariance
  rw [heq]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The covariance induced by the book's Gaussian oracle map is the raw error-score
covariance in the population-whitened coordinates. -/
theorem series_gaussianOracle_covariance_matrix (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) :
    let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d))
    let A := M * CFC.sqrt (seriesStructuralCovariance R d)
    A * Aᵀ = M⁻¹ * seriesRawStructuralScoreCovariance R d * M⁻¹ := by
  intro M A
  let Q := seriesGram (P.map R.regressor) (R.basis d)
  let T := seriesStructuralCovariance R d
  obtain ⟨hM, hMt, _, hMinv⟩ := series_whitening_properties R d hQ
  change M.PosDef at hM
  change Mᵀ = M at hMt
  change M⁻¹ * M⁻¹ = Q⁻¹ at hMinv
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hQt : Q⁻¹ᵀ = Q⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hQ.isHermitian.eq]
  have hT : T.PosSemidef := by
    change (seriesStructuralCovariance R d).PosSemidef
    rw [series_structuralCovariance_eq]
    change (Q⁻¹ * seriesRawStructuralScoreCovariance R d * Q⁻¹).PosSemidef
    have h := (series_raw_score_covariance_posSemidef R d hQ).mul_mul_conjTranspose_same (Q⁻¹)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] at h
  have hs : (CFC.sqrt T)ᵀ = CFC.sqrt T := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg T).isSelfAdjoint
  have hQ₁ : M * Q⁻¹ = M⁻¹ := by
    rw [← hMinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hQ₂ : Q⁻¹ * M = M⁻¹ := by
    rw [← hMinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  change (M * CFC.sqrt T) * (M * CFC.sqrt T)ᵀ = _
  rw [Matrix.transpose_mul, hs, hMt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt T),
    CFC.sqrt_mul_sqrt_self _ hT.nonneg]
  change M * (seriesStructuralCovariance R d * M) = _
  rw [series_structuralCovariance_eq]
  change M * (Q⁻¹ * seriesRawStructuralScoreCovariance R d * Q⁻¹ * M) = _
  rw [Matrix.mul_assoc _ Q⁻¹ M, hQ₂, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M, hQ₁]


/-- ECON Result (20.21 Gaussian strong approximation for series process).
The population-whitened structural score of one observation. -/
def seriesCouplingRow (d : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (R.outcome - R.mean ∘ R.regressor) ω •
    whitenedSeries (P.map R.regressor) (R.basis d) (R.regressor ω)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The linear transformation used by the Gaussian oracle. -/
def seriesCouplingFactor (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d)) *
    CFC.sqrt (seriesStructuralCovariance R d)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The variance of a projected score equals the Gaussian variance in that direction. -/
theorem series_coupling_row_square (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, ⟪seriesCouplingRow R d ω, v⟫_ℝ^2 ∂P) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R d)ᵀ v‖^2 := by
  let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d))
  let X (ω : Ω) (j : Fin d) := R.basis d (R.regressor ω) j *
    (R.outcome - R.mean ∘ R.regressor) ω
  let A := seriesCouplingFactor R d
  have hMt : Mᵀ = M := (series_whitening_properties R d hQ).2.1
  have hIt : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMt]
  have hProj (ω : Ω) :
      ⟪seriesCouplingRow R d ω, v⟫_ℝ = seriesPredictor X (M⁻¹ *ᵥ v.ofLp) ω := by
    rw [seriesCouplingRow, real_inner_smul_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (R.outcome - R.mean ∘ R.regressor) ω *
      (v.ofLp ⬝ᵥ (M⁻¹ *ᵥ R.basis d (R.regressor ω))) = _
    have hDot := Matrix.dotProduct_transpose_mulVec M⁻¹ v.ofLp (R.basis d (R.regressor ω))
    rw [hIt] at hDot
    rw [hDot]
    simp only [seriesPredictor, X, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hProj]
  rw [series_predictor_second_moment (series_raw_score_memLp R d hQ),
    ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toEuclideanCLM]
  change (M⁻¹ *ᵥ v.ofLp) ⬝ᵥ (seriesRawStructuralScoreCovariance R d *ᵥ (M⁻¹ *ᵥ v.ofLp)) =
    (Aᵀ *ᵥ v.ofLp) ⬝ᵥ (Aᵀ *ᵥ v.ofLp)
  calc
    _ = v.ofLp ⬝ᵥ (M⁻¹ *ᵥ (seriesRawStructuralScoreCovariance R d *ᵥ (M⁻¹ *ᵥ v.ofLp))) := by
      rw [dotProduct_comm (M⁻¹ *ᵥ v.ofLp)]
      have h := Matrix.dotProduct_transpose_mulVec M⁻¹
        (seriesRawStructuralScoreCovariance R d *ᵥ (M⁻¹ *ᵥ v.ofLp)) v.ofLp
      rwa [hIt] at h
    _ = v.ofLp ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ v.ofLp)) := by
      simp only [Matrix.mulVec_mulVec]
      rw [show A * Aᵀ = M⁻¹ * seriesRawStructuralScoreCovariance R d * M⁻¹ from
        series_gaussianOracle_covariance_matrix R d hQ, Matrix.mul_assoc]
    _ = _ := (Matrix.dotProduct_transpose_mulVec A (Aᵀ *ᵥ v.ofLp) v.ofLp).symm

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The covariance factor has a uniform lower bound on its transpose. -/
theorem series_coupling_factor_lower (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    {b : ℝ} (hb : 0 ≤ b)
    (hVariance : ∀ᵐ x ∂(P.map R.regressor), ENNReal.ofReal b ≤
      errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt b * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R d)ᵀ v‖ := by
  let w := fun x => ⟪whitenedSeries (P.map R.regressor) (R.basis d) x, v⟫_ℝ
  have hw : Measurable w := measurable_whitened_inner R d v
  have hw₂ : MemLp w 2 (P.map R.regressor) := by
    change MemLp (fun x => v.ofLp ⬝ᵥ (whitenedSeries (P.map R.regressor) (R.basis d) x).ofLp)
      2 (P.map R.regressor)
    exact memLp_finsetSum _ fun i _ => (series_whitened_memLp R d hQ i).const_mul _
  have h := series_weighted_second_moment_lower R.measurable_regressor R.measurable_error hw hw₂
    (series_whitened_inner_weight_memLp R d v) hb hVariance
  have hRow (ω : Ω) : ⟪seriesCouplingRow R d ω,v⟫_ℝ =
      w (R.regressor ω) * (R.outcome - R.mean ∘ R.regressor) ω := by
    rw [seriesCouplingRow, real_inner_smul_left, mul_comm]
  rw [show (∫ x, (w x)^2 ∂P.map R.regressor) = ‖v‖^2 from
    series_inner_whitened_second_moment R d hQ v] at h
  simp_rw [← hRow, series_coupling_row_square R d hQ v] at h
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hb, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h'
  exact h'

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The covariance lower bound makes the Gaussian factor invertible. -/
theorem series_coupling_factor_det_unit (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    {b : ℝ} (hb : 0 < b)
    (hVariance : ∀ᵐ x ∂(P.map R.regressor), ENNReal.ofReal b ≤
      errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x) :
    IsUnit (seriesCouplingFactor R d).det := by
  let A := seriesCouplingFactor R d
  have hSemi : (A * Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hPos : (A * Aᵀ).PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.2
    refine ⟨hSemi.isHermitian, fun x hx => ?_⟩
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hUn : u ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
    have hLower := series_coupling_factor_lower R d hQ hb.le hVariance u
    have hN : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ u‖ :=
      (mul_pos (Real.sqrt_pos.2 hb) (norm_pos_iff.2 hUn)).trans_le hLower
    have hRe : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ u‖^2 =
        x ⬝ᵥ ((A * Aᵀ) *ᵥ x) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toEuclideanCLM]
      change (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) = _
      rw [← Matrix.mulVec_mulVec]
      exact Matrix.dotProduct_transpose_mulVec A (Aᵀ *ᵥ x) x
    simpa only [star_trivial, ← hRe] using sq_pos_of_pos hN
  have h := (Matrix.isUnit_iff_isUnit_det (A * Aᵀ)).mp hPos.isUnit
  rw [Matrix.det_mul, Matrix.det_transpose] at h
  refine isUnit_iff_ne_zero.mpr fun h0 => h.ne_zero ?_
  change A.det = 0 at h0
  rw [h0, zero_mul]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The actual score in the coordinates in which its covariance is the identity. -/
def seriesCouplingIsotropicRow (d : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R d)⁻¹ (seriesCouplingRow R d ω)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The standardized score has mean zero in every direction. -/
theorem series_coupling_row_projected_mean_zero (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, ⟪seriesCouplingRow R d ω, v⟫_ℝ ∂P) = 0 := by
  let w := fun x => ⟪whitenedSeries (P.map R.regressor) (R.basis d) x, v⟫_ℝ
  have hw : Measurable w := measurable_whitened_inner R d v
  have hMom := series_whitened_inner_weight_memLp R d v
  have hRow (ω : Ω) : ⟪seriesCouplingRow R d ω,v⟫_ℝ =
      w (R.regressor ω) * (R.outcome - R.mean ∘ R.regressor) ω := by
    rw [seriesCouplingRow, real_inner_smul_left, mul_comm]
  simp_rw [hRow]
  rw [(Hansen_METRICS.Ch02.theorem_2_3 R.measurable_regressor hw
    (R.error_memLp.integrable one_le_two) (hMom.integrable one_le_two)).2]
  have h0 : (fun ω => w (R.regressor ω) *
      P[R.outcome - R.mean ∘ R.regressor | MeasurableSpace.comap R.regressor ‹MeasurableSpace S›] ω)
      =ᵐ[P] (fun _ => 0) :=
    R.condExp_error_ae_zero.mono (fun ω hω => by dsimp; rw [hω, Pi.zero_apply, mul_zero])
  rw [integral_congr_ae h0, integral_zero]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Whitening preserves the zero mean and normalizes each projected second moment. -/
theorem series_isotropic_row_mean_square (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    (hA : IsUnit (seriesCouplingFactor R d).det) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, ⟪seriesCouplingIsotropicRow R d ω, v⟫_ℝ ∂P) = 0 ∧
      (∫ ω, ⟪seriesCouplingIsotropicRow R d ω, v⟫_ℝ^2 ∂P) = ‖v‖^2 := by
  let A := seriesCouplingFactor R d
  let u := Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)ᵀ v
  have hRow (ω : Ω) : ⟪seriesCouplingIsotropicRow R d ω,v⟫_ℝ =
      ⟪seriesCouplingRow R d ω,u⟫_ℝ :=
    series_inner_matrix _ _ _
  simp_rw [hRow, series_coupling_row_projected_mean_zero, series_coupling_row_square R d hQ u]
  refine ⟨True.intro, ?_⟩
  have hEq : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ u = v := by
    have ht : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hA
    apply PiLp.ext
    intro i
    change (Aᵀ *ᵥ ((A⁻¹)ᵀ *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht,
      Matrix.one_mulVec]
  rw [hEq]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The directional normalization absorbs the Gaussian covariance factor. -/
theorem series_coupling_direction_transpose_norm (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) (a : Fin d → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R d)ᵀ
      (seriesNormalizedDirection R d a)‖ ≤ 1 := by
  let v := seriesWhitenedFunctional R d a
  let A := seriesCouplingFactor R d
  let b := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ v‖
  have hEq (ω : Ω) : seriesFunctionalScore R d a ω = ⟪seriesCouplingRow R d ω, v⟫_ℝ := by
    rw [series_functionalScore_whitened R d a hQ, seriesCouplingRow, real_inner_smul_left, mul_comm]
    rfl
  have hV : (∫ ω, (seriesFunctionalScore R d a ω)^2 ∂P) = b^2 := by
    simp_rw [hEq, series_coupling_row_square R d hQ v]
    rfl
  rw [seriesNormalizedDirection, hV, Real.sqrt_sq (show 0 ≤ b from norm_nonneg _), map_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ b from norm_nonneg _))]
  change b⁻¹*b ≤ 1
  by_cases hb : b = 0
  · simp [hb]
  · rw [inv_mul_cancel₀ hb]

omit [IsProbabilityMeasure P] in
/-- ECON Result (20.21 Gaussian strong approximation for series process).
The standardized score is a measurable transformation of an observation. -/
theorem measurable_seriesCouplingIsotropicRow (d : ℕ) :
    Measurable (seriesCouplingIsotropicRow R d) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R d)⁻¹).continuous.measurable.comp
    (R.measurable_error.smul ((R.toSeriesDesign.measurable_whitened_basis d).comp R.measurable_regressor))

private theorem series_isotropic_projection_memLp (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => ⟪seriesCouplingIsotropicRow R d ω, v⟫_ℝ) 2 P := by
  let a := Matrix.toEuclideanCLM (𝕜 := ℝ) ((seriesCouplingFactor R d)⁻¹)ᵀ v
  have h (ω : Ω) : ⟪seriesCouplingIsotropicRow R d ω, v⟫_ℝ =
      ⟪whitenedSeries (P.map R.regressor) (R.basis d) (R.regressor ω), a⟫_ℝ *
        (R.outcome - R.mean ∘ R.regressor) ω := by
    rw [seriesCouplingIsotropicRow, series_inner_matrix, seriesCouplingRow,
      real_inner_smul_left, mul_comm]
  simpa only [h] using series_whitened_inner_weight_memLp R d a

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Any two projections of the standardized score have the identity second moment. -/
theorem series_isotropic_row_cross (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    (hA : IsUnit (seriesCouplingFactor R d).det)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, ⟪u, seriesCouplingIsotropicRow R d ω⟫_ℝ *
      ⟪v, seriesCouplingIsotropicRow R d ω⟫_ℝ ∂P) = ⟪u,v⟫_ℝ := by
  let Y := seriesCouplingIsotropicRow R d
  let f (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) := ⟪Y ω,v⟫_ℝ
  have hM (v : EuclideanSpace ℝ (Fin d)) : MemLp (f v) 2 P := series_isotropic_projection_memLp R d v
  have h := (series_isotropic_row_mean_square R d hQ hA (u+v)).2
  have hEq : (fun ω => ⟪Y ω,u+v⟫_ℝ^2) =
      (fun ω => (f u ω)^2 + (f v ω)^2 + 2*(f u ω*f v ω)) := by
    funext ω
    rw [inner_add_right]
    change (f u ω + f v ω)^2 = _
    ring
  change (∫ ω, ⟪Y ω,u+v⟫_ℝ^2 ∂P) = _ at h
  rw [hEq] at h
  have hC : Integrable (fun x => f u x*f v x) P := (hM u).integrable_mul (hM v)
  have hC2 : Integrable (fun x => (2 : ℝ) * (f u x*f v x)) P := hC.const_mul 2
  have hSplit :
      (∫ ω, f u ω^2 + f v ω^2 + 2*(f u ω*f v ω) ∂P) =
        (∫ ω, f u ω^2 ∂P) + (∫ ω, f v ω^2 ∂P) + 2*(∫ ω, f u ω*f v ω ∂P) := by
    calc
      _ = (∫ ω, f u ω^2 + f v ω^2 ∂P) + (∫ ω, 2*(f u ω*f v ω) ∂P) :=
        integral_add ((hM u).integrable_sq.add (hM v).integrable_sq) hC2
      _ = _ := by rw [integral_add (hM u).integrable_sq (hM v).integrable_sq, integral_const_mul]
  rw [hSplit] at h
  have h1 : (∫ ω, (f u ω)^2 ∂P) = ‖u‖^2 := (series_isotropic_row_mean_square R d hQ hA u).2
  have h2 : (∫ ω, (f v ω)^2 ∂P) = ‖v‖^2 := (series_isotropic_row_mean_square R d hQ hA v).2
  rw [h1,h2,norm_add_sq_real] at h
  change (∫ ω, ⟪u,Y ω⟫_ℝ * ⟪v,Y ω⟫_ℝ ∂P) = _
  have hu (ω : Ω) : ⟪u,Y ω⟫_ℝ = f u ω := real_inner_comm _ _
  have hv (ω : Ω) : ⟪v,Y ω⟫_ℝ = f v ω := real_inner_comm _ _
  simp_rw [hu, hv]
  linarith

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The standardized score has squared norm with mean equal to the dimension. -/
theorem series_isotropic_row_norm_square (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    (hA : IsUnit (seriesCouplingFactor R d).det) :
    (∫ ω, ‖seriesCouplingIsotropicRow R d ω‖^2 ∂P) = d := by
  let e (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hEq (ω : Ω) (j : Fin d) :
      (seriesCouplingIsotropicRow R d ω).ofLp j =
        ⟪seriesCouplingIsotropicRow R d ω, e j⟫_ℝ := by
    simp [e, EuclideanSpace.inner_single_right]
  have he (j : Fin d) : ‖e j‖^2 = 1 := by simp [e]
  simp_rw [EuclideanSpace.real_norm_sq_eq, hEq]
  rw [integral_finsetSum _ fun j _ => (series_isotropic_projection_memLp R d (e j)).integrable_sq]
  simp_rw [(series_isotropic_row_mean_square R d hQ hA (e _)).2, he]
  simp

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A uniform conditional third error moment controls the third moment of the
standardized score with one factor of basis envelope and one of dimension. -/
theorem series_isotropic_row_third_bound (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hVariance : ∀ᵐ x ∂(P.map R.regressor), ENNReal.ofReal b ≤
      errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x)
    (hMom : ∀ᵐ x ∂(P.map R.regressor), (∫⁻ e, ENNReal.ofReal (|e|^3)
      ∂condDistrib (R.outcome - R.mean ∘ R.regressor) R.regressor P x) ≤ ENNReal.ofReal M) :
    Integrable (fun ω => ‖seriesCouplingIsotropicRow R d ω‖^3) P ∧
      (∫ ω, ‖seriesCouplingIsotropicRow R d ω‖^3 ∂P) ≤
        ((Real.sqrt b)⁻¹)^3 * M * seriesEnvelope (P.map R.regressor) (R.basis d) * d := by
  let Y := seriesCouplingIsotropicRow R d
  let C := (Real.sqrt b)⁻¹
  let ζ := seriesEnvelope (P.map R.regressor) (R.basis d)
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hY : Measurable Y := measurable_seriesCouplingIsotropicRow R d
  have hA := series_coupling_factor_det_unit R d hQ hb hVariance
  have hNorm (ω : Ω) : ‖Y ω‖^3 ≤ C^3 * ‖seriesCouplingRow R d ω‖^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (series_inverse_score_norm_le hA (Real.sqrt_pos.2 hb)
      (series_coupling_factor_lower R d hQ hb.le hVariance) (seriesCouplingRow R d ω)) _
  have hR : Measurable (fun ω => ENNReal.ofReal (‖seriesCouplingRow R d ω‖^3)) :=
    (((R.measurable_error.smul ((R.toSeriesDesign.measurable_whitened_basis d).comp
      R.measurable_regressor)).norm).pow_const 3).ennreal_ofReal
  have hBound : (∫⁻ ω, ENNReal.ofReal (‖Y ω‖^3) ∂P) ≤ ENNReal.ofReal (C^3*M*ζ*d) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (C^3) * ENNReal.ofReal (‖seriesCouplingRow R d ω‖^3) ∂P := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal (‖Y ω‖^3) ≤
          ENNReal.ofReal (C^3) * ENNReal.ofReal (‖seriesCouplingRow R d ω‖^3)
        rw [← ENNReal.ofReal_mul (pow_nonneg hC _)]
        exact ENNReal.ofReal_le_ofReal (hNorm ω)
      _ ≤ ENNReal.ofReal (C^3) * ENNReal.ofReal (M*ζ*d) := by
        rw [lintegral_const_mul _ hR]
        gcongr
        exact series_score_third_moment_le R d hQ hM hMom
      _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg hC _), mul_assoc, mul_assoc, mul_assoc]
  have hY3 : Integrable (fun ω => ‖Y ω‖^3) P := by
    refine ⟨(hY.norm.pow_const 3).aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).2 ?_⟩
    simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (Y _)) 3)]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [← ofReal_integral_eq_lintegral_ofReal hY3 (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)]
    at hReal
  have hζ : 0 ≤ ζ := by
    obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by simp)
    exact (norm_nonneg _).trans (R.toSeriesDesign.norm_whitened_basis_le_envelope d (R.regressor ω))
  have hPos : 0 ≤ C^3*M*ζ*d := by positivity
  have hIntegralPos : 0 ≤ ∫ ω, ‖Y ω‖^3 ∂P := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  exact ⟨hY3, by simpa only [ENNReal.toReal_ofReal hIntegralPos, ENNReal.toReal_ofReal hPos] using hReal⟩

end Hansen_METRICS.Ch20
