import Hansen_METRICS.Ch20.SeriesSampling
import Hansen_METRICS.Ch20.SeriesInversion
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! ECON Chapter 20: Whitening the Series Least-Squares Fit. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}

/-- ECON Theorem 20.6. The response residual from the population projection
onto the series basis. -/
def seriesRegressionResidual (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (ω : Ω) : ℝ :=
  R.outcome ω - seriesPredictor (R.basis (k n))
    (seriesCoefficient (P.map R.regressor) (R.basis (k n)) R.mean) (R.regressor ω)

/-- ECON Theorem 20.6. The sample average of the whitened series score. -/
def seriesAverageScore (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (ξ : Ξ) :
    EuclideanSpace ℝ (Fin (k n)) :=
  WithLp.toLp 2 (fun j => (n : ℝ)⁻¹ * ∑ i : Fin n,
    (whitenedSeries (P.map R.regressor) (R.basis (k n)) (R.regressor (R.draw i ξ))).ofLp j *
      seriesRegressionResidual R n (R.draw i ξ))

private theorem series_sampleGram_congruence (D : SeriesDesign Ω Ξ S P μ k)
    (n : ℕ) (ξ : Ξ) (H : Matrix (Fin (k n)) (Fin (k n)) ℝ)
    (hH : H = (CFC.sqrt (seriesGram (P.map D.regressor) (D.basis (k n))))⁻¹) :
    sampleWhitenedGram D n ξ = H * sampleSeriesGram D n ξ * Hᵀ := by
  let x (i : Fin n) := D.basis (k n) (D.regressor (D.draw i ξ))
  have hOrd : sampleSeriesGram D n ξ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i) (x i) := by
    ext j l
    simp only [sampleSeriesGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, x]
  have hWhite : sampleWhitenedGram D n ξ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (H *ᵥ x i) (H *ᵥ x i) := by
    ext j l
    simp only [sampleWhitenedGram, whitenedSeries, hH, x, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, WithLp.ofLp_toLp]
  rw [hWhite, hOrd, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

set_option maxHeartbeats 900000 in
/-- ECON Theorem 20.6. The difference between fitted and population coefficients,
expressed in whitened coordinates, solves the whitened sample normal equation. -/
theorem series_whitened_fit_error (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (ξ : Ξ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef)
    (hSample : IsUnit (sampleWhitenedGram R.toSeriesDesign n ξ)) :
    let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis (k n)))
    let b := seriesCoefficient (P.map R.regressor) (R.basis (k n)) R.mean
    M *ᵥ (fittedSeriesCoefficient R n ξ - b) =
      (sampleWhitenedGram R.toSeriesDesign n ξ)⁻¹ *ᵥ (seriesAverageScore R n ξ).ofLp := by
  intro M b
  let H := M⁻¹
  let A := sampleWhitenedGram R.toSeriesDesign n ξ
  let B := sampleSeriesGram R.toSeriesDesign n ξ
  let x (i : Fin n) := R.basis (k n) (R.regressor (R.draw i ξ))
  let y (i : Fin n) := R.outcome (R.draw i ξ)
  let a := (n : ℝ)⁻¹
  let c := fun j => a * ∑ i : Fin n, x i j * y i
  let e (i : Fin n) := seriesRegressionResidual R n (R.draw i ξ)
  let w := fun j => a * ∑ i : Fin n, x i j * e i
  obtain ⟨hM, hMt, _⟩ := series_population_gram_sqrt hQ
  change M.PosDef at hM
  change Mᵀ = M at hMt
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hHM : H * M = 1 := Matrix.nonsing_inv_mul _ hMdet
  have hMH : M * H = 1 := Matrix.mul_nonsing_inv _ hMdet
  have hHt : Hᵀ = H := by
    change (M⁻¹)ᵀ = M⁻¹
    rw [Matrix.transpose_nonsing_inv, hMt]
  have hA : A = H * B * H := by
    have hg := series_sampleGram_congruence R.toSeriesDesign n ξ H rfl
    rw [hHt] at hg
    exact hg
  have hB : B = M * A * M := by
    calc
      B = ((M * H) * B) * (H * M) := by rw [hMH, hHM, one_mul, mul_one]
      _ = M * A * M := by rw [hA]; simp only [mul_assoc]
  have hBunit : IsUnit B := hB.symm ▸ (hM.isUnit.mul hSample).mul hM.isUnit
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hSample
  have hBb (j : Fin (k n)) : (B *ᵥ b) j =
      a * ∑ i : Fin n, x i j * ∑ l, x i l * b l := by
    change (∑ l, (a * ∑ i : Fin n, x i j * x i l) * b l) = _
    calc
      _ = ∑ l : Fin (k n), ∑ i : Fin n, a * (x i j * (x i l * b l)) := by
        simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ l : Fin (k n), a * (x i j * (x i l * b l)) := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have hRaw : B *ᵥ b + w = c := by
    ext j
    rw [Pi.add_apply, hBb]
    change a * (∑ i : Fin n, x i j * ∑ l, x i l * b l) +
      a * (∑ i : Fin n, x i j * e i) = a * (∑ i : Fin n, x i j * y i)
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hExpand : e i = y i - ∑ l, x i l * b l := rfl
    rw [hExpand]
    ring
  have hScore : (seriesAverageScore R n ξ).ofLp = H *ᵥ w := by
    change (fun j => a * ∑ i : Fin n, (H *ᵥ x i) j * e i) = _
    have hW : w = a • ∑ i : Fin n, e i • x i := by
      ext j
      simp [w, Finset.sum_apply, mul_comm]
    rw [hW, Matrix.mulVec_smul]
    change (fun j => a * ∑ i : Fin n, (H *ᵥ x i) j * e i) =
      a • (Matrix.mulVecLin H) (∑ i : Fin n, e i • x i)
    rw [map_sum]
    simp only [map_smul]
    ext j
    simp [Finset.sum_apply, mul_comm]
  have hNormEq : B *ᵥ (fittedSeriesCoefficient R n ξ - b) = w := by
    change B *ᵥ (B⁻¹ *ᵥ c - b) = w
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mulVec,
      ← hRaw, add_sub_cancel_left]
  have hWhiten : A *ᵥ (M *ᵥ (fittedSeriesCoefficient R n ξ - b)) = (seriesAverageScore R n ξ).ofLp := by
    rw [hScore, ← hNormEq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA,
      mul_assoc (H * B) H M, hHM, mul_one]
  have h := congrArg (fun v => A⁻¹ *ᵥ v) hWhiten
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mulVec] at h
  exact h

set_option maxHeartbeats 750000 in
/-- ECON Theorem 20.6. On the Gram perturbation event, integrated squared
error is bounded by approximation error squared plus four times the
squared norm of the averaged whitened score. -/
theorem series_ISE_le_averageScore {R : SeriesRegression Ω Ξ S P μ k}
    (n : ℕ) (ξ : Ξ)
    (hm : MemLp R.mean 2 (P.map R.regressor))
    (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef)
    (hX : ∀ j, MemLp (fun x => R.basis (k n) x j) 2 (P.map R.regressor))
    (hGood : ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ ≤ 1/2) :
    seriesISE R n ξ ≤ (seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean)^2 +
      4 * ‖seriesAverageScore R n ξ‖^2 := by
  let Q := seriesGram (P.map R.regressor) (R.basis (k n))
  let δ := seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean
  let b := seriesCoefficient (P.map R.regressor) (R.basis (k n)) R.mean
  let B := fittedSeriesCoefficient R n ξ
  let A := sampleWhitenedGram R.toSeriesDesign n ξ
  let M := CFC.sqrt Q
  let v := seriesAverageScore R n ξ
  have hISE : seriesISE R n ξ = δ^2 + (b - B) ⬝ᵥ (Q *ᵥ (b - B)) :=
    series_ISE_identity hX hm hQ B
  rcases Nat.eq_zero_or_pos (k n) with hk | hk
  · let : IsEmpty (Fin (k n)) := ⟨fun j => Fin.elim0 (hk ▸ j)⟩
    rw [hISE, dotProduct, Finset.sum_of_isEmpty]
    exact add_le_add_right (show 0 ≤ 4 * ‖seriesAverageScore R n ξ‖^2 by positivity) _
  let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hk
  obtain ⟨hAunit, hDiff⟩ := series_inverse_perturbation A hGood
  have hInv : ‖A⁻¹‖ ≤ 2 := by
    have h := norm_add_le (A⁻¹ - 1) (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  obtain ⟨_, hM, hSq⟩ := series_population_gram_sqrt hQ
  change Mᵀ = M at hM
  change M * M = Q at hSq
  have hQuad : (b - B) ⬝ᵥ (Q *ᵥ (b - B)) =
      ‖(WithLp.toLp 2 (M *ᵥ (B - b)) : EuclideanSpace ℝ (Fin (k n)))‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (b - B) ⬝ᵥ (Q *ᵥ (b - B)) = (M *ᵥ (B - b)) ⬝ᵥ (M *ᵥ (B - b))
    calc
      _ = (B - b) ⬝ᵥ (Q *ᵥ (B - b)) := by
        rw [show B - b = -(b - B) by abel, Matrix.mulVec_neg, neg_dotProduct_neg]
      _ = _ := by
        rw [← Matrix.dotProduct_transpose_mulVec M (B - b) (M *ᵥ (B - b)), hM, Matrix.mulVec_mulVec, hSq]
  have hCoef : M *ᵥ (B - b) = A⁻¹ *ᵥ v.ofLp := series_whitened_fit_error R n ξ hQ hAunit
  have hNorm := (A⁻¹).l2_opNorm_mulVec v
  change ‖(WithLp.toLp 2 (A⁻¹ *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin (k n)))‖ ≤
    ‖A⁻¹‖ * ‖v‖ at hNorm
  have hN := hNorm.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg v))
  have hN₂ := pow_le_pow_left₀ (norm_nonneg _) hN 2
  rw [hISE, hQuad, hCoef]
  apply add_le_add_right
  calc _ ≤ (2 * ‖v‖)^2 := hN₂
       _ = _ := by ring

end Hansen_METRICS.Ch20
