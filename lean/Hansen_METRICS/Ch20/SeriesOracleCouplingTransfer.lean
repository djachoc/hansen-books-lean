import Hansen_METRICS.Ch20.SeriesActualOracleMoments

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Matrix MatrixOrder Topology InnerProductSpace

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ} (R : SeriesRegression Ω Ξ S P μ k)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The normalized sum of the scores in the identity-covariance coordinates. -/
def seriesIsotropicSampleSum (n : ℕ) (ξ : Ξ) : EuclideanSpace ℝ (Fin (k n)) :=
  (Real.sqrt n)⁻¹ • ∑ i : Fin n, seriesCouplingIsotropicRow R (k n) (R.draw i ξ)

private theorem series_factor_inverse_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v) = v := by
  apply PiLp.ext
  intro i
  change (A *ᵥ (A⁻¹ *ᵥ v.ofLp)) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

private theorem series_inverse_factor_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) = v := by
  apply PiLp.ext
  intro i
  change (A⁻¹ *ᵥ (A *ᵥ v.ofLp)) i = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The Gaussian factor maps the standardized sample sum to the actual oracle score. -/
theorem seriesIsotropicSampleSum_readout (n : ℕ) (ξ : Ξ)
    (hA : IsUnit (seriesCouplingFactor R (k n)).det) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R (k n)) (seriesIsotropicSampleSum R n ξ) =
      seriesOracleVector R n ξ := by
  unfold seriesIsotropicSampleSum seriesOracleVector
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact series_factor_inverse_apply hA _

private theorem series_gaussian_oracle_eq_apply (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (k n))) :
    seriesGaussianOracleVector R n v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R (k n)) v := by
  apply PiLp.ext
  intro i
  change (CFC.sqrt (seriesGram (P.map R.regressor) (R.basis (k n))) *ᵥ
    (CFC.sqrt (seriesStructuralCovariance R (k n)) *ᵥ v.ofLp)) i =
    (seriesCouplingFactor R (k n) *ᵥ v.ofLp) i
  rw [Matrix.mulVec_mulVec, seriesCouplingFactor]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A scaled Euclidean coupling in the identity-covariance coordinates yields
the Gaussian oracle coupling for the population-standardized process. -/
theorem series_pairwise_of_isotropic_coupling [IsProbabilityMeasure P]
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hPos : ∀ n, IsUnit (seriesCouplingFactor R (k n)).det)
    (coupling : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))))
    (hSource : ∀ n, IsProbabilityMeasure (coupling n))
    (hfst : ∀ n, (coupling n).fst = μ.map (seriesIsotropicSampleSum R n))
    (hsnd : ∀ n, (coupling n).snd = stdGaussian (EuclideanSpace ℝ (Fin (k n))))
    (hTail : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      coupling n {z | ε ≤ Real.sqrt (Real.log (k n : ℝ)) * ‖z.1-z.2‖}) atTop (𝓝 0)) :
    ∃ ρ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))),
      (∀ n, IsProbabilityMeasure (ρ n)) ∧
      (∀ n, (ρ n).fst = μ.map (seriesOracleVector R n)) ∧
      (∀ n, (ρ n).snd = multivariateGaussian 0 (1 : Matrix (Fin (k n)) _ ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        ρ n {z | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal
          (Real.sqrt (Real.log (k n : ℝ)) *
            |⟪z.1 - seriesGaussianOracleVector R n z.2,
              seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ|)})
          atTop (𝓝 0) := by
  let E (n : ℕ) := EuclideanSpace ℝ (Fin (k n))
  let A (n : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R (k n))
  let B (n : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (seriesCouplingFactor R (k n))⁻¹
  let f (n : ℕ) (z : E n × E n) := (A n z.1,z.2)
  have hf (n : ℕ) : Measurable (f n) := ((A n).continuous.measurable.comp measurable_fst).prodMk measurable_snd
  let ρ (n : ℕ) := (coupling n).map (f n)
  have hProb (n : ℕ) : IsProbabilityMeasure (ρ n) :=
    (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 (hSource n)
  have hM (n : ℕ) : Measurable (seriesIsotropicSampleSum R n) := by
    unfold seriesIsotropicSampleSum
    have hSum : Measurable (fun ξ : Ξ =>
        ∑ i : Fin n, seriesCouplingIsotropicRow R (k n) (R.draw i ξ)) :=
      Finset.measurable_sum _ fun (i : Fin n) _ =>
        (measurable_seriesCouplingIsotropicRow R (k n)).comp (R.measurable_draw i)
    exact hSum.const_smul ((Real.sqrt (n : ℝ))⁻¹)
  refine ⟨ρ, hProb, ?_, ?_, ?_⟩
  · intro n
    change ((coupling n).map (f n)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hf n)]
    change (coupling n).map (A n ∘ Prod.fst) = _
    rw [← Measure.map_map (A n).continuous.measurable measurable_fst]
    change (coupling n).fst.map (A n) = _
    rw [hfst, Measure.map_map (A n).continuous.measurable (hM n)]
    exact congrArg (Measure.map · μ) (funext fun ξ => seriesIsotropicSampleSum_readout R n ξ (hPos n))
  · intro n
    change ((coupling n).map (f n)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hf n)]
    exact (hsnd n).trans multivariateGaussian_zero_one.symm
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hTail ε hε)
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    let t := Real.sqrt (Real.log (k n : ℝ))
    let D : Set (E n × E n) := {z | ε ≤ t * ‖B n z.1-z.2‖}
    have hD : MeasurableSet D := by
      apply measurableSet_le measurable_const
      have hc : Continuous (fun z : E n × E n => t * ‖B n z.1-z.2‖) := by
        fun_prop
      exact hc.measurable
    have hsub : {z : E n × E n | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal
        (t * |⟪z.1 - seriesGaussianOracleVector R n z.2,
          seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ|)} ⊆ D := by
      intro z hz
      have hz1 : A n (B n z.1) = z.1 := series_factor_inverse_apply (hPos n) _
      have hGauss : seriesGaussianOracleVector R n z.2 = A n z.2 := series_gaussian_oracle_eq_apply R n _
      have hSup : (⨆ x : S, ENNReal.ofReal
          (t * |⟪z.1 - seriesGaussianOracleVector R n z.2,
            seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ|)) ≤
          ENNReal.ofReal (t*‖B n z.1-z.2‖) := by
        apply iSup_le
        intro x
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        let u := seriesNormalizedDirection R (k n) (R.basis (k n) x)
        change |⟪z.1 - seriesGaussianOracleVector R n z.2,u⟫_ℝ| ≤ _
        calc
          _ = |⟪A n (B n z.1) - A n z.2,u⟫_ℝ| := by rw [hz1,hGauss]
          _ ≤ ‖B n z.1-z.2‖ := series_score_normalized_matrix_direction _ _ _ _
            (series_coupling_direction_transpose_norm R _ (hA.positiveGram _) _)
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
        ((show ENNReal.ofReal ε ≤ _ from hz).trans hSup)
    refine (measure_mono hsub).trans_eq ?_
    change (coupling n).map (f n) D = _
    rw [Measure.map_apply (hf n) hD]
    congr 1
    ext z
    have hz : B n (A n z.1) = z.1 := series_inverse_factor_apply (hPos n) _
    change (ε ≤ t * ‖B n (A n z.1)-z.2‖) ↔ (ε ≤ t * ‖z.1-z.2‖)
    rw [hz]

end Hansen_METRICS.Ch20
