import Hansen_METRICS.Ch14.Mixing
import Hansen_METRICS.Ch14.StationarySums
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Hansen_PSE.Common.MultivariateGaussian

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open Hansen_METRICS.Ch14 Hansen_PSE.Common
open scoped Topology ENNReal Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch15

/-- ECON Theorem 15.13. Reindexing the source by an integer shift preserves
its stationary ergodic path law. -/
theorem var_shifted_ergodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y)
    (a : ℤ) :
    ErgodicProcess P (fun t => Y (t + a)) := by
  have h := (strictlyStationary_shiftBy hErg.toMeasurePreserving a).map_eq
  have hp : Measurable (fun ω t => Y t ω) := measurable_pi_iff.mpr hY
  unfold processLaw at h
  rw [Measure.map_map (measurable_timeShiftBy a) hp] at h
  unfold ErgodicProcess processLaw at hErg ⊢
  change Ergodic timeShift (P.map (timeShiftBy a ∘ fun ω t => Y t ω))
  exact h.symm ▸ hErg

private lemma var_pastSigma_shift {Ω E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω → E) (t a : ℤ) :
    pastSigma (fun s => Y (s+a)) t = pastSigma Y (t+a) := by
  apply le_antisymm
  · apply iSup_le
    intro s
    exact (pastSigma_measurable (Y := Y) (show s.1 + a ≤ t + a by have := s.2; omega)).comap_le
  · apply iSup_le
    intro s
    have hs : s.1 - a ≤ t := by have := s.2; omega
    simpa only [sub_add_cancel] using
      (pastSigma_measurable (Y := fun s => Y (s+a)) hs).comap_le

private lemma var_futureSigma_shift {Ω E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω → E) (t a : ℤ) :
    futureSigma (fun s => Y (s+a)) t = futureSigma Y (t+a) := by
  apply le_antisymm
  · apply iSup_le
    intro s
    exact (futureSigma_measurable (Y := Y) (show t + a ≤ s.1 + a by have := s.2; omega)).comap_le
  · apply iSup_le
    intro s
    have hs : t ≤ s.1 - a := by have := s.2; omega
    simpa only [sub_add_cancel] using
      (futureSigma_measurable (Y := fun s => Y (s+a)) hs).comap_le

/-- ECON Theorem 15.13. The strong mixing coefficient is invariant under
an integer shift of all observation dates. -/
theorem var_shifted_alphaMix {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℤ → Ω → E) (a : ℤ) (n : ℕ) :
    alphaMix P (fun s => Y (s+a)) n = alphaMix P Y n := by
  have h (Z : ℤ → Ω → E) (b : ℤ) : alphaMix P (fun s => Z (s+b)) n ≤ alphaMix P Z n := by
    unfold alphaMix
    refine csSup_le ⟨0, 0, ∅, ∅, @MeasurableSet.empty Ω (pastSigma _ _),
      @MeasurableSet.empty Ω (futureSigma _ _), by simp⟩ ?_
    rintro _ ⟨t, A, B, ha, hb, rfl⟩
    change MeasurableSet[pastSigma (fun s => Z (s+b)) (t-(n : ℤ))] A at ha
    change MeasurableSet[futureSigma (fun s => Z (s+b)) t] B at hb
    rw [var_pastSigma_shift, show t-(n : ℤ)+b = (t+b)-(n : ℤ) by omega] at ha
    rw [var_futureSigma_shift] at hb
    exact alphaMix_bounds_events ha hb
  refine le_antisymm (h Y a) ?_
  simpa only [neg_add_cancel_right] using h (fun s => Y (s+a)) (-a)

set_option maxHeartbeats 850000 in
/-- ECON Theorem 15.11. A finite score CLT is invariant under relabeling
the product coordinates used to stack the regression equations. -/
theorem var_reindex_score_limit {Ω K : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype K] [DecidableEq K] {d : ℕ} (e : Fin d ≃ K)
    (U : ℤ → Ω → EuclideanSpace ℝ K) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    (hCLT : TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (normalizedSampleSum14 (fun t ω => WithLp.toLp 2 fun j => U t ω (e j)))
      atTop id (fun _ => P) (multivariateGaussian 0 V)) :
    TendstoInDistribution (m := fun _ : ℕ => mΩ) (normalizedSampleSum14 U)
      atTop id (fun _ => P) (multivariateGaussian 0 (V.submatrix e.symm e.symm)) := by
  let B : Matrix K (Fin d) ℝ := Matrix.of fun i j => if j = e.symm i then 1 else 0
  let L := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hL (x : EuclideanSpace ℝ (Fin d)) (k : K) : (L x) k = x (e.symm k) := by
    change (B *ᵥ x.ofLp) k = x (e.symm k)
    simp [B, Matrix.mulVec, dotProduct]
  have hB (i : K) (j : Fin d) : (B * V) i j = V (e.symm i) j := by
    simp [B, Matrix.mul_apply]
  have hCov : B * V * Bᵀ = V.submatrix e.symm e.symm := by
    ext i j
    simp [B, Matrix.mul_apply, hB]
  have hEq (n : ℕ) (ω : Ω) :
      L (normalizedSampleSum14 (fun t w => WithLp.toLp 2 fun i => U t w (e i)) n ω) =
        normalizedSampleSum14 U n ω := by
    unfold normalizedSampleSum14
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    ext k
    simp only [hL, Equiv.apply_symm_apply]
  have h := hCLT.continuous_comp L.continuous
  have hz : TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (normalizedSampleSum14 U) atTop L (fun _ => P) (multivariateGaussian 0 V) :=
    h.congr (fun _ => .of_forall fun _ => hEq _ _) (.of_forall fun _ => rfl)
  refine ⟨hz.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hLaw : (multivariateGaussian 0 V).map L =
      (multivariateGaussian 0 (V.submatrix e.symm e.symm)).map id := by
    rw [Measure.map_id, Ch16.multivariateGaussian_zero_map_matrix hV B, hCov]
  have heq : (⟨(multivariateGaussian 0 V).map L,
    isProbabilityMeasure_map_of_aemeasurable hz.aemeasurable_limit⟩ : ProbabilityMeasure _) =
      ⟨(multivariateGaussian 0 (V.submatrix e.symm e.symm)).map id, inferInstance⟩ :=
    Subtype.ext hLaw
  rw [← heq]
  exact hz.tendsto

/-- ECON Theorem 15.11. In a finite matrix, absolute summability of the
entries gives summability of the Frobenius norms. -/
theorem var_summable_frobenius {T K : Type*} [Fintype K] [DecidableEq K]
    (M : T → Matrix K K ℝ) (h : ∀ i j, Summable (fun l => |M l i j|)) :
    Summable (fun l => ‖M l‖) := by
  let B (i j : K) := Matrix.single i j (1 : ℝ)
  have hsum : Summable (fun l => ∑ i, ∑ j, |M l i j| * ‖B i j‖) :=
    summable_sum fun i _ => summable_sum fun j _ => (h i j).mul_right _
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  have hdecomp : M l = ∑ i, ∑ j, M l i j • B i j := by
    have hEntry (i j : K) : Matrix.single i j (M l i j) = M l i j • B i j := by
      ext a b
      simp [B, Matrix.single, Matrix.smul_apply, smul_eq_mul, mul_ite]
    simpa only [hEntry] using Matrix.matrix_eq_sum_single (M l)
  conv_lhs => rw [hdecomp]
  calc
    _ ≤ ∑ i, ‖∑ j, M l i j • B i j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul, Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j => M l i j • B i j))

end Hansen_METRICS.Ch15
