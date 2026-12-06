import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_METRICS.Ch14.Stationarity
import Hansen_METRICS.Ch14.Mixing
import Hansen_METRICS.Ch14.MartingaleDifferences
import Hansen_METRICS.Ch14.ErgodicAverages
import Hansen_METRICS.Ch14.StationaryMDS
import Hansen_METRICS.Ch14.MixingCLT
import Hansen_METRICS.Ch14.OLSScoreLimit

/-! # ECON Chapter 14: Stationary Time-Series Regression -/


set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter ProbabilityTheory
open Hansen_PSE.Common
open scoped Matrix Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace ProbabilityTheory
noncomputable section
namespace Hansen_METRICS.Ch14

set_option maxHeartbeats 1900000 in
/-- ECON Theorem 14.35.
Least squares for a jointly stationary ergodic time-series regression is
consistent, with Gaussian limits under the martingale-difference and
strong-mixing moment conditions and the corresponding score covariances. -/
theorem theorem_14_35 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (Y : ℤ → Ω → ℝ) (X : ℤ → Ω → EuclideanSpace ℝ (Fin k))
    (hY : ∀ t, Measurable (Y t)) (hX : ∀ t, Measurable (X t))
    (hYE : MemLp (Y 0) 2 P) (hXE : MemLp (X 0) 2 P)
    (hErg : ErgodicProcess P (fun t ω => (Y t ω, X t ω)))
    (hQ : (Ch07.popGram P (X 0)).PosDef) :
    let Q := Ch07.popGram P (X 0)
    let R := Ch07.popCross P (X 0) (Y 0)
    let β := Ch07.projCoef P (Y 0) (X 0)
    let e := fun t ω => Y t ω - ⟪X t ω, β⟫
    let u := fun t ω => e t ω • X t ω
    let Γ := fun l : ℤ => Matrix.of fun i j => ∫ ω, u (-l) ω i * u 0 ω j ∂P
    let V := fun C : Matrix (Fin k) (Fin k) ℝ => Q⁻¹ * C * Q⁻¹
    let fit := Ch07.olsEstimator (fun i : ℕ => Y i) (fun i : ℕ => X i)
    let scaled := fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (fit n ω - β)
    (∃! b : EuclideanSpace ℝ (Fin k), Q *ᵥ b.ofLp = R.ofLp) ∧
    TendstoInMeasure P fit atTop (fun _ => β) ∧
    (∀ F : ℤ → MeasurableSpace Ω, MartingaleDifferenceSequence P F e →
      (∀ t, StronglyMeasurable[F (t - 1)] (X t)) → MemLp (Y 0) 4 P → MemLp (X 0) 4 P →
      TendstoInDistribution (m := fun _ : ℕ => mΩ) scaled atTop id (fun _ : ℕ => P)
        (multivariateGaussian 0 (V (Γ 0)))) ∧
    (∀ r : ℝ, 4 < r → MemLp (Y 0) (ENNReal.ofReal r) P → MemLp (X 0) (ENNReal.ofReal r) P →
      Summable (fun l : ℕ => alphaMix P (fun t ω => (Y t ω, X t ω)) (l + 1) ^ (1 - 4 / r)) →
      Summable (fun l : ℤ => ‖Γ l‖) ∧
      TendstoInDistribution (m := fun _ : ℕ => mΩ) scaled atTop id (fun _ : ℕ => P)
        (multivariateGaussian 0 (V (∑' l : ℤ, Γ l)))) := by
  intro Q R β e u Γ V fit scaled
  let Z := fun t ω => (Y t ω, X t ω)
  have hZ (t : ℤ) : Measurable (Z t) := (hY t).prodMk (hX t)
  have hTransform {F : Type} [MeasurableSpace F] (f : ℝ × EuclideanSpace ℝ (Fin k) → F)
      (hf : Measurable f) : ErgodicProcess P (fun t ω => f (Z t ω)) := by
    have h := theorem_14_5 hZ hErg (φ := fun z => f (z 0)) (hf.comp (measurable_pi_apply 0))
    simpa only [Nat.cast_zero, sub_zero] using h
  have hLaw {p : ℝ≥0∞} (t : ℤ) (hy : MemLp (Y 0) p P) (hx : MemLp (X 0) p P) :
      MemLp (Y t) p P ∧ MemLp (X t) p P := by
    have h := strictlyStationary_identDistrib hZ hErg.toMeasurePreserving t
    exact ⟨(h.comp measurable_fst).memLp_iff.mpr hy, (h.comp measurable_snd).memLp_iff.mpr hx⟩
  have hAvg (f : ℝ × EuclideanSpace ℝ (Fin k) → ℝ) (hf : Measurable f)
      (hInt : Integrable (f ∘ Z 0) P) :
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (Z t ω))
        atTop (fun _ => ∫ ω, f (Z 0 ω) ∂P) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((Finset.measurable_fun_sum (Finset.range n) fun t _ =>
        hf.comp (hZ t)).const_mul _).aestronglyMeasurable)
      (ergodicSampleMean_ae (fun t => hf.comp (hZ t)) (hTransform f hf) hInt)
  have hGram : TendstoInMeasure P (Ch07.sampleGram (fun n : ℕ => X n)) atTop (fun _ => Q) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro i j
    let f := fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.2 i * z.2 j
    have hf : Measurable f := ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd).mul
      ((EuclideanSpace.proj j).continuous.measurable.comp measurable_snd)
    have h := hAvg f hf ((hXE.eval_piLp i).integrable_mul (hXE.eval_piLp j))
    refine h.congr (fun _ => Eventually.of_forall fun _ => ?_) (Eventually.of_forall fun _ => rfl)
    simp [f, Z, Ch07.sampleGram, Matrix.sum_apply]
  have hCross : TendstoInMeasure P (Ch07.sampleCross (fun n : ℕ => X n) (fun n : ℕ => Y n))
      atTop (fun _ => R) := by
    rw [Hansen_PSE.Common.tendstoInMeasure_euclideanSpace_iff_coord]
    intro i
    let f := fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.2 i * z.1
    have hf : Measurable f := ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd).mul
      measurable_fst
    have h := hAvg f hf ((hXE.eval_piLp i).integrable_mul hYE)
    refine h.congr (fun _ => Eventually.of_forall fun _ => ?_) (Eventually.of_forall fun _ => rfl)
    simp [f, Z, Ch07.sampleCross, PiLp.smul_apply, mul_comm]
  have hFit : TendstoInMeasure P fit atTop (fun _ => β) := by
    have hInv : TendstoInMeasure P (fun n ω => (Ch07.sampleGram (fun i : ℕ => X i) n ω)⁻¹)
        atTop (fun _ => Q⁻¹) :=
      tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQ) hGram
    let g := fun z : Matrix (Fin k) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) =>
      WithLp.toLp 2 (z.1 *ᵥ z.2.ofLp)
    have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
    have h := tendstoInMeasure_comp_continuousAt_const (h := g) hg.continuousAt
      (tendstoInMeasure_prodMk_const hInv hCross)
    exact h.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hNormal : ∃! b : EuclideanSpace ℝ (Fin k), Q *ᵥ b.ofLp = R.ofLp := by
    have hd : IsUnit Q.det := Ne.isUnit (ne_of_gt hQ.det_pos)
    refine ⟨β, ?_, ?_⟩
    · change Q *ᵥ (Q⁻¹ *ᵥ R.ofLp) = R.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    · intro b hb
      have heq := congrArg (fun v => Q⁻¹ *ᵥ v) hb
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec] at heq
      exact congrArg (WithLp.toLp 2) heq
  let score := fun z : ℝ × EuclideanSpace ℝ (Fin k) => (z.1 - ⟪z.2, β⟫) • z.2
  have hg : Measurable score := (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).smul
    measurable_snd
  have hu (t : ℤ) : Measurable (u t) := hg.comp (hZ t)
  have hErgU : ErgodicProcess P u := hTransform score hg
  have hUintegrable : Integrable (u 0) P :=
    memLp_one_iff_integrable.mp ((hYE.sub (hXE.inner_const β)).smul hXE)
  have hMeanCoord (i : Fin k) : (∫ ω, u 0 ω i ∂P) = 0 := by
    have h := Ch07.popCross_obsError_eq_zero (Y := fun n : ℕ => Y n) (X := fun n : ℕ => X n)
      hYE hXE hQ
    simpa only [Ch07.popCross, Ch07.obsError, u, e, β, Int.natCast_zero, PiLp.smul_apply,
      PiLp.zero_apply, WithLp.ofLp_toLp, smul_eq_mul, mul_comm] using congrFun (congrArg WithLp.ofLp h) i
  have hMean : (∫ ω, u 0 ω ∂P) = 0 := by
    ext i
    change (EuclideanSpace.proj i) (∫ ω, u 0 ω ∂P) = 0
    rw [← (EuclideanSpace.proj i).integral_comp_comm hUintegrable]
    exact hMeanCoord i
  refine ⟨hNormal, hFit, ?_, ?_⟩
  · intro F hM hPredict hY4 hX4
    let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    have hUlp (t : ℤ) : MemLp (u t) 2 P :=
      (((hLaw t hY4 hX4).1).sub ((hLaw t hY4 hX4).2.inner_const β)).smul (hLaw t hY4 hX4).2
    have hInt (t : ℤ) := (hUlp t).integrable (by norm_num)
    have hUM : MartingaleDifferenceSequence P F u := by
      refine ⟨hM.le, hM.monotone, fun t => (hM.adapted t).smul ((hPredict t).mono (hM.monotone (by omega))),
        hInt, ?_⟩
      intro t
      have hc (i : Fin k) : ∀ᵐ ω ∂P, (P[u t | F (t - 1)]) ω i = 0 := by
        let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj i
        have hCoord : Integrable (e t * fun ω => X t ω i) P := L.integrable_comp (hInt t)
        have hp := condExp_mul_of_stronglyMeasurable_right
          (L.continuous.comp_stronglyMeasurable (hPredict t)) hCoord (hM.integrable t)
        have hz : P[e t * (fun ω => X t ω i) | F (t - 1)] =ᵐ[P] 0 := hp.trans (by
          filter_upwards [hM.conditional_mean t] with ω hw
          change (P[e t | F (t - 1)]) ω * X t ω i = 0
          simp only [hw, Pi.zero_apply, zero_mul])
        exact (L.comp_condExp_comm (m := F (t - 1)) (hInt t)).trans hz
      filter_upwards [ae_all_iff.mpr hc] with ω hw
      ext i
      exact hw i
    have hΓ0 : Γ 0 = covMatrix (u 0) P := by
      rw [covMatrix_eq_integral_outer]
      ext i j
      simp [Γ, hMeanCoord]
    exact ols_limit_of_score_limit hY hX β hQ (hΓ0.symm ▸ covMatrix_posSemidef (hUlp 0))
      hGram (by simpa only [Γ, neg_zero] using theorem_14_11 hUM hErgU (hUlp 0))
  · intro r hr hYr hXr hMix
    have hr0 : 0 < r := by linarith
    have hr2 : 2 < r / 2 := by linarith
    have hExp : 0 < 1 - 4 / r := sub_pos.mpr ((div_lt_one hr0).mpr hr)
    have huMix : Summable (fun l => alphaMix P u l ^ (1 - 2 / (r / 2))) := by
      rw [show 1 - 2 / (r / 2) = 1 - 4 / r by ring]
      have h := (theorem_14_12 Z (q := 0) (φ := fun v => score (v 0))
        (hg.comp (measurable_pi_apply 0))).2.1 _ hExp
        ((summable_nat_add_iff 1).mp hMix)
      simpa only [Fin.val_zero, Nat.cast_zero, sub_zero, Z, u, e, score] using h
    let _ : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r) (ENNReal.ofReal (r / 2)) :=
      ⟨by
        have hh : 0 < r / 2 := by positivity
        rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_inv_of_pos hh,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp [hr0.ne']
        norm_num⟩
    have hUlp : MemLp (u 0) (ENNReal.ofReal (r / 2)) P :=
      (hYr.sub (hXr.inner_const β)).smul hXr
    have hCov := result_14_13_of_mixing hu hErgU.toMeasurePreserving hr2 hUlp huMix
    have hScore := theorem_14_15 hu hErgU.toMeasurePreserving hMean hr2 hUlp huMix
    have hΓ (l : ℤ) (i j : Fin k) :
        Γ l i j = cov[fun ω => u 0 ω i, fun ω => u l ω j; P] := by
      have hc := strictlyStationary_covariance_lag hu hErgU.toMeasurePreserving
        (EuclideanSpace.proj i).continuous.measurable (EuclideanSpace.proj j).continuous.measurable
        (-l) 0
      change cov[fun ω => u (-l) ω i, fun ω => u 0 ω j; P] =
        cov[fun ω => u 0 ω i, fun ω => u (0 - -l) ω j; P] at hc
      rw [zero_sub, neg_neg] at hc
      have hTwo (t : ℤ) : MemLp (u t) 2 P :=
        ((strictlyStationary_identDistrib hu hErgU.toMeasurePreserving t).memLp_iff.mpr hUlp).mono_exponent
          (by exact_mod_cast ENNReal.ofReal_le_ofReal hr2.le)
      rw [← hc, covariance_eq_sub ((hTwo (-l)).eval_piLp i) ((hTwo 0).eval_piLp j),
        hMeanCoord, mul_zero, sub_zero]
      rfl
    have hAbs (i j : Fin k) : Summable (fun l => |Γ l i j|) := by
      simpa only [hΓ, Matrix.of_apply] using hScore.1 i j
    have hNorm : Summable (fun l : ℤ => ‖Γ l‖) := by
      have hSum : Summable (fun l : ℤ => ∑ p : Fin k × Fin k,
          |Γ l p.1 p.2| * ‖Matrix.single p.1 p.2 (1 : ℝ)‖) :=
        summable_sum fun p _ => (hAbs p.1 p.2).mul_right _
      refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
      have hDecomp : Γ l = ∑ p : Fin k × Fin k, Γ l p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
        ext i j
        rw [Matrix.sum_apply, Finset.sum_eq_single (i,j)]
        · simp
        · intro p _ hp
          rcases p with ⟨a,b⟩
          by_cases ha : a = i
          · have hb : b ≠ j := fun h => hp (Prod.ext ha h)
            simp [Matrix.single, hb]
          · simp [Matrix.single, ha]
        · simp
      calc
        _ = ‖∑ p : Fin k × Fin k, Γ l p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ)‖ :=
          congrArg norm hDecomp
        _ ≤ ∑ p : Fin k × Fin k, ‖Γ l p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ)‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
    let B := Matrix.of fun i j => ∑' l : ℤ, cov[fun ω => u 0 ω i, fun ω => u l ω j; P]
    have hB : B = ∑' l : ℤ, Γ l := by
      ext i j
      have hEntry : HasSum (fun l : ℤ => Γ l i j) ((∑' l : ℤ, Γ l) i j) :=
        Pi.hasSum.mp (Pi.hasSum.mp hNorm.of_norm.hasSum i) j
      change (∑' l : ℤ, cov[fun ω => u 0 ω i, fun ω => u l ω j; P]) =
        (∑' l : ℤ, Γ l) i j
      calc
        _ = (∑' l : ℤ, Γ l i j) := tsum_congr fun l => (hΓ l i j).symm
        _ = _ := hEntry.tsum_eq
    have hPSD : B.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCov.2
      (Eventually.of_forall fun n => covMatrix_posSemidef
        ((memLp_finsetSum (Finset.range n) (fun i _ =>
          ((strictlyStationary_identDistrib hu hErgU.toMeasurePreserving (i : ℤ)).memLp_iff.mpr hUlp).mono_exponent
            (by exact_mod_cast ENNReal.ofReal_le_ofReal hr2.le))).const_smul (Real.sqrt (n : ℝ))⁻¹))
    rw [← hB]
    exact ⟨hNorm, ols_limit_of_score_limit hY hX β hQ hPSD hGram hScore.2⟩

end Hansen_METRICS.Ch14
