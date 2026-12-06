import Hansen_METRICS.Ch16.ADFLagTransfer
import Hansen_METRICS.Ch16.ADFPartialOut
import Hansen_METRICS.Ch16.ADFSampleComponents
import Hansen_METRICS.Ch14.OLSScoreLimit
import Hansen_PSE.Common.TendstoInMeasure

/-! # ECON Theorem 16.14: the lag block perturbs the Dickey-Fuller readout negligibly

Partialling the lagged differences out of the augmented Dickey-Fuller regression changes the
normalized Dickey-Fuller Gram, score and response energy by terms that vanish in
probability. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set Matrix
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

variable {Ω : Type*}

private theorem adf_smul_mulVec {m k : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin k → ℝ) : (a • A) *ᵥ b = a • (A *ᵥ b) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum, mul_assoc]

/-- ECON Theorem 16.14. Inverting a nonzero multiple of a square matrix. -/
theorem adf_inv_smul_matrix {q : ℕ} (k : ℝ) (hk : k ≠ 0) (A : Matrix (Fin q) (Fin q) ℝ) :
    (k • A)⁻¹ = k⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hk, one_smul,
      Matrix.nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (k • A).det := by
      rw [Matrix.det_smul]
      exact fun hu => h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

/-- ECON Theorem 16.14. The lag-block perturbations of the normalized Dickey-Fuller Gram,
score and energy in terms of the normalized lag Gram, the cross block and the lag score. -/
theorem adf_perturbation_normalized {n q c : ℕ} (hn : 0 < n) (W : Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ) (u : ℝ) :
    let M : Matrix (Fin q) (Fin q) ℝ := (n : ℝ)⁻¹ • (Xᵀ * X)
    let B := Xᵀ * W
    let g := (n : ℝ)⁻¹ • (Xᵀ *ᵥ y)
    Wᵀ * X * (Xᵀ * X)⁻¹ * (Xᵀ * W) = (n : ℝ)⁻¹ • (Bᵀ * M⁻¹ * B) ∧
    (Wᵀ * X * (Xᵀ * X)⁻¹) *ᵥ (Xᵀ *ᵥ (u • y)) = u • (Bᵀ *ᵥ (M⁻¹ *ᵥ g)) ∧
    (n : ℝ)⁻¹ * ((Xᵀ *ᵥ (u • y)) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (u • y)))) =
      u^2 * (g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
  intro M B g
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hN : Xᵀ * X = (n : ℝ) • M := by
    simp only [M, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have hNinv : (Xᵀ * X)⁻¹ = (n : ℝ)⁻¹ • M⁻¹ := by
    rw [hN, adf_inv_smul_matrix _ hn']
  have hWX : Wᵀ * X = Bᵀ := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hXy : Xᵀ *ᵥ (u • y) = (u * n) • g := by
    rw [Matrix.mulVec_smul]
    simp only [g, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hn', mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hNinv, hWX]
    simp only [B, Matrix.mul_smul, Matrix.smul_mul]
  · rw [hNinv, hWX, hXy, Matrix.mulVec_smul, Matrix.mul_smul, adf_smul_mulVec,
      smul_smul, ← Matrix.mulVec_mulVec]
    congr 1
    field_simp
  · rw [hNinv, hXy]
    simp only [Matrix.mulVec_smul, adf_smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp

/-- ECON Theorem 16.14. Entrywise convergence of square matrices with a nonsingular limit gives
entrywise convergence of their inverses. -/
theorem adf_matrix_inv_tendstoInMeasure [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
    {M : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Q.det ≠ 0)
    (hM : ∀ j k, TendstoInMeasure P (fun n ω => M n ω j k) atTop (fun _ => Q j k)) (j k : Fin q) :
    TendstoInMeasure P (fun n ω => (M n ω)⁻¹ j k) atTop (fun _ => Q⁻¹ j k) := by
  have hpi : TendstoInMeasure P (fun n ω => Matrix.of.symm (M n ω)) atTop
      (fun _ => Matrix.of.symm Q) :=
    adf_tendstoInMeasure_pi fun j => adf_tendstoInMeasure_pi fun k => hM j k
  have hof : Continuous (fun A : Fin q → Fin q → ℝ => (Matrix.of A : Matrix (Fin q) (Fin q) ℝ)) :=
    continuous_id
  have hQ' : (Matrix.of (Matrix.of.symm Q)).det ≠ 0 := by simpa using hQ
  have hinv : ContinuousAt (fun A : Matrix (Fin q) (Fin q) ℝ => A⁻¹)
      (Matrix.of (Matrix.of.symm Q)) :=
    continuousAt_matrix_inv _ (by
      rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hQ')
  have hc : ContinuousAt (fun A : Fin q → Fin q → ℝ => ((Matrix.of A)⁻¹ : Matrix _ _ ℝ) j k)
      (Matrix.of.symm Q) :=
    (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp
      (hinv.comp hof.continuousAt))
  simpa only [Equiv.apply_symm_apply] using
    Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const hc hpi
/-- ECON Theorem 16.14. The determinant of an entrywise convergent square matrix sequence with
nonsingular limit vanishes with probability tending to zero. -/
theorem adf_matrix_det_zero_tendsto [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
    {M : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Q.det ≠ 0)
    (hM : ∀ j k, TendstoInMeasure P (fun n ω => M n ω j k) atTop (fun _ => Q j k)) :
    Tendsto (fun n => P {ω | (M n ω).det = 0}) atTop (𝓝 0) := by
  have hpi : TendstoInMeasure P (fun n ω => Matrix.of.symm (M n ω)) atTop
      (fun _ => Matrix.of.symm Q) :=
    adf_tendstoInMeasure_pi fun j => adf_tendstoInMeasure_pi fun k => hM j k
  have hof : Continuous (fun A : Fin q → Fin q → ℝ => (Matrix.of A : Matrix (Fin q) (Fin q) ℝ)) :=
    continuous_id
  have hc : ContinuousAt (fun A : Fin q → Fin q → ℝ => (Matrix.of A).det)
      (Matrix.of.symm Q) :=
    ((continuous_id.matrix_det : Continuous (fun A : Matrix (Fin q) (Fin q) ℝ => A.det)).comp
      hof).continuousAt
  have hd := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const hc hpi
  simp only [Equiv.apply_symm_apply] at hd
  rw [tendstoInMeasure_iff_dist] at hd
  have h := hd |Q.det| (abs_pos.2 hQ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono fun ω (hω : (M n ω).det = 0) => ?_
  change |Q.det| ≤ dist (M n ω).det Q.det
  rw [hω, Real.dist_eq, zero_sub, abs_neg]
/-- ECON Theorem 16.14. The lag-block perturbations vanish in probability when the normalized
lag Gram converges to a nonsingular matrix, the cross block is bounded in probability and the
lag score vanishes. -/
theorem adf_quadratic_perturbation_tendsto [MeasurableSpace Ω] {P : Measure Ω} {q c : ℕ}
    {M : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Q.det ≠ 0)
    (hM : ∀ j k, TendstoInMeasure P (fun n ω => M n ω j k) atTop (fun _ => Q j k))
    {B : ℕ → Ω → Matrix (Fin q) (Fin c) ℝ}
    (hB : ∀ j k, ADFBoundedInProb P (fun n ω => B n ω j k))
    {g : ℕ → Ω → Fin q → ℝ}
    (hg : ∀ j, TendstoInMeasure P (fun n ω => g n ω j) atTop (fun _ => 0)) (u : ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (Matrix.of.symm ((n : ℝ)⁻¹ • ((B n ω)ᵀ * (M n ω)⁻¹ * B n ω)),
        u • ((B n ω)ᵀ *ᵥ ((M n ω)⁻¹ *ᵥ g n ω)), u^2 * (g n ω ⬝ᵥ ((M n ω)⁻¹ *ᵥ g n ω))))
      atTop (fun _ => 0) := by
  have hMi (j k : Fin q) : ADFBoundedInProb P (fun n ω => (M n ω)⁻¹ j k) :=
    adf_boundedInProb_of_tendstoInMeasure (adf_matrix_inv_tendstoInMeasure hQ hM j k)
  have hinv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 : (0 : (Fin c → Fin c → ℝ) × (Fin c → ℝ) × ℝ) = (0, 0, 0) := rfl
  rw [h0]
  refine adf_tendstoInMeasure_prod ?_ (adf_tendstoInMeasure_prod ?_ ?_)
  · refine adf_tendstoInMeasure_pi fun k => adf_tendstoInMeasure_pi fun l => ?_
    have hS : ADFBoundedInProb P (fun (n : ℕ) ω =>
        ∑ j', (∑ j, B n ω j k * (M n ω)⁻¹ j j') * B n ω j' l) :=
      adf_boundedInProb_sum _ _ fun j' _ =>
        (adf_boundedInProb_sum _ _ fun j _ => (hB j k).mul (hMi j j')).mul (hB j' l)
    refine (adf_tendstoInMeasure_zero_mul hS (adf_tendstoInMeasure_seq_zero hinv0)).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [Matrix.of_symm_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  · refine adf_tendstoInMeasure_pi fun k => ?_
    have hS : TendstoInMeasure P (fun (n : ℕ) ω =>
        ∑ j, B n ω j k * ∑ j', (M n ω)⁻¹ j j' * g n ω j') atTop (fun _ => 0) :=
      adf_tendstoInMeasure_zero_sum _ _ fun j _ => adf_tendstoInMeasure_zero_mul (hB j k)
        (adf_tendstoInMeasure_zero_sum _ _ fun j' _ => adf_tendstoInMeasure_zero_mul (hMi j j')
          (hg j'))
    refine (adf_tendstoInMeasure_zero_mul (adf_boundedInProb_const u) hS).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul]
  · have hS : TendstoInMeasure P (fun (n : ℕ) ω =>
        ∑ j, g n ω j * ∑ j', (M n ω)⁻¹ j j' * g n ω j') atTop (fun _ => 0) :=
      adf_tendstoInMeasure_zero_sum _ _ fun j _ => adf_tendstoInMeasure_zero_mul
        (adf_boundedInProb_of_zero (hg j))
        (adf_tendstoInMeasure_zero_sum _ _ fun j' _ => adf_tendstoInMeasure_zero_mul (hMi j j')
          (hg j'))
    refine (adf_tendstoInMeasure_zero_mul (adf_boundedInProb_const (u^2)) hS).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [Matrix.mulVec, dotProduct]

section Specific

/-- ECON Theorem 16.14. The perturbations of the normalized Dickey-Fuller Gram, score and
response energy caused by partialling the lagged differences out of the regression. -/
def adfPerturbation (q n : ℕ) (d : DFDeterministic) (v : ℝ) (beta : Fin q → ℝ) (Y : ℤ → ℝ) :
    (Fin (1+0+d.columns) → Fin (1+0+d.columns) → ℝ) × (Fin (1+0+d.columns) → ℝ) × ℝ :=
  let W := adfDesign 0 n d (adfShiftedLevel beta Y) *
    Matrix.diagonal (fun j : Fin (1+0+d.columns) => adfSampleWeight v n j.val)
  let X := adfLagMatrix q n Y
  let z := (Real.sqrt v)⁻¹ • adfResponse 0 n (adfShiftedLevel beta Y)
  (Matrix.of.symm (Wᵀ * X * (Xᵀ * X)⁻¹ * (Xᵀ * W)),
    (Wᵀ * X * (Xᵀ * X)⁻¹) *ᵥ (Xᵀ *ᵥ z),
    (n : ℝ)⁻¹ * ((Xᵀ *ᵥ z) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ z))))

private theorem adfSampleWeight_ne {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    adfSampleWeight v n j ≠ 0 := by
  have h1 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have h2 : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold adfSampleWeight
  split_ifs <;> positivity

/-- ECON Theorem 16.14. For a nonsingular lag block the augmented Dickey-Fuller t-ratio is the
Dickey-Fuller readout of the perturbed normalized Gram, score and response energy of the
corrected level. -/
theorem adfStatistic_perturbed_readout {q n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v)
    (d : DFDeterministic) (beta : Fin q → ℝ) (Y : ℤ → ℝ) (hpos : 0 < 1 - ∑ l, beta l)
    (hX : IsUnit ((adfLagMatrix q n Y)ᵀ * adfLagMatrix q n Y).det) :
    adfStatistic q n d Y = (dickeyFullerFitReadout
      (dickeyFullerAffineGram d
        (scalarPathSquareIntegral (dickeyFullerAffineSamplePath v n (adfShiftedLevel beta Y)))
        ((unitPathIntegral (fun _ => 1) 0 1
          (dickeyFullerAffineSamplePath v n (adfShiftedLevel beta Y))).ofLp 0)
        ((unitPathIntegral id 0 1
          (dickeyFullerAffineSamplePath v n (adfShiftedLevel beta Y))).ofLp 0) (n : ℝ)⁻¹ -
        Matrix.of (adfPerturbation q n d v beta Y).1)
      (dickeyFullerAffineScore d
        (dickeyFullerAffineSamplePath v n (adfShiftedLevel beta Y) (dickeyFullerAffineTime0, 0))
        (dickeyFullerAffineSamplePath v n (adfShiftedLevel beta Y) (dickeyFullerAffineTime1, 0))
        ((unitPathIntegral (fun _ => 1) 0 1
          (dickeyFullerAffineSamplePath v n (adfShiftedLevel beta Y))).ofLp 0)
        (dickeyFullerAffineIncrementMean v n (adfShiftedLevel beta Y)) -
        (adfPerturbation q n d v beta Y).2.1)
      (dickeyFullerAffineIncrementMean v n (adfShiftedLevel beta Y) -
        (adfPerturbation q n d v beta Y).2.2) (n : ℝ)⁻¹ 0).2 := by
  have hw : ∀ j : Fin (1+0+d.columns), adfSampleWeight v n j.val ≠ 0 :=
    fun j => adfSampleWeight_ne hv hn j.val
  have hw0 : adfSampleWeight v n (0 : Fin (1+0+d.columns)).val =
      (Real.sqrt v)⁻¹ * (n : ℝ)⁻¹ := by
    simp [adfSampleWeight]
  have hu : 0 < (Real.sqrt v)⁻¹ / adfSampleWeight v n (0 : Fin (1+0+d.columns)).val := by
    rw [hw0]
    have h1 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    positivity
  have hc := dickeyFuller_sample_components n hn v hv d (adfShiftedLevel beta Y)
  simp only at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rw [adfStatistic_eq_split d beta Y hpos,
    olsTRatioAt_fromCols_readout _ _ _ 0 hX (fun j : Fin (1+0+d.columns) =>
      adfSampleWeight v n j.val) hw _ hu, h1, h2, h3]
  simp only [adfPerturbation, Equiv.apply_symm_apply]

private theorem adf_meas_matrix [MeasurableSpace Ω] {m k : ℕ}
    {A : Ω → Matrix (Fin m) (Fin k) ℝ} (h : ∀ i j, Measurable fun ω => A ω i j) :
    Measurable A :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => h i j

private theorem adf_meas_entry [MeasurableSpace Ω] {m k : ℕ}
    {A : Ω → Matrix (Fin m) (Fin k) ℝ} (h : Measurable A) (i : Fin m) (j : Fin k) :
    Measurable fun ω => A ω i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)

private theorem adf_meas_mul [MeasurableSpace Ω] {m k l : ℕ}
    {A : Ω → Matrix (Fin m) (Fin k) ℝ} {B : Ω → Matrix (Fin k) (Fin l) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable fun ω => A ω * B ω :=
  adf_meas_matrix fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ => (adf_meas_entry hA i r).mul (adf_meas_entry hB r j)

private theorem adf_meas_transpose [MeasurableSpace Ω] {m k : ℕ}
    {A : Ω → Matrix (Fin m) (Fin k) ℝ} (hA : Measurable A) : Measurable fun ω => (A ω)ᵀ :=
  adf_meas_matrix fun i j => adf_meas_entry hA j i

private theorem adf_meas_mulVec [MeasurableSpace Ω] {m k : ℕ}
    {A : Ω → Matrix (Fin m) (Fin k) ℝ} {b : Ω → Fin k → ℝ}
    (hA : Measurable A) (hb : Measurable b) : Measurable fun ω => A ω *ᵥ b ω :=
  measurable_pi_iff.2 fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun r _ =>
      (adf_meas_entry hA i r).mul ((measurable_pi_apply r).comp hb)

private theorem adf_meas_dot [MeasurableSpace Ω] {k : ℕ} {a b : Ω → Fin k → ℝ}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun ω => a ω ⬝ᵥ b ω := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun r _ =>
    ((measurable_pi_apply r).comp ha).mul ((measurable_pi_apply r).comp hb)

private theorem adf_shiftedLevel_measurable [MeasurableSpace Ω] {q : ℕ} (beta : Fin q → ℝ)
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (s : ℤ) :
    Measurable fun ω => adfShiftedLevel beta (fun t => Y t ω) s := by
  simp only [adfShiftedLevel, adfLevelCorrection]
  exact ((hY _).const_mul _).add (Finset.measurable_sum _ fun l _ =>
    (Finset.measurable_sum _ fun i _ => (hY _).sub (hY _)).const_mul _)

/-- ECON Theorem 16.14. The lag-block perturbations are measurable. -/
theorem adfPerturbation_measurable [MeasurableSpace Ω] {q : ℕ} (beta : Fin q → ℝ)
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (n : ℕ) (d : DFDeterministic) (v : ℝ) :
    Measurable fun ω => adfPerturbation q n d v beta (fun t => Y t ω) := by
  have hZ : Measurable fun ω => adfDesign 0 n d (adfShiftedLevel beta (fun t => Y t ω)) :=
    adf_meas_matrix fun i j => by
      simp only [adfDesign]
      split_ifs
      · exact adf_shiftedLevel_measurable beta hY _
      · exact (adf_shiftedLevel_measurable beta hY _).sub (adf_shiftedLevel_measurable beta hY _)
      · exact measurable_const
      · exact measurable_const
  have hW : Measurable fun ω => adfDesign 0 n d (adfShiftedLevel beta (fun t => Y t ω)) *
      Matrix.diagonal (fun j : Fin (1+0+d.columns) => adfSampleWeight v n j.val) :=
    adf_meas_mul hZ measurable_const
  have hX : Measurable fun ω => adfLagMatrix q n (fun t => Y t ω) :=
    adf_meas_matrix fun i j => (hY _).sub (hY _)
  have hz : Measurable fun ω =>
      (Real.sqrt v)⁻¹ • adfResponse 0 n (adfShiftedLevel beta (fun t => Y t ω)) :=
    measurable_pi_iff.2 fun i => by
      simp only [Pi.smul_apply, adfResponse, smul_eq_mul]
      exact ((adf_shiftedLevel_measurable beta hY _).sub
        (adf_shiftedLevel_measurable beta hY _)).const_mul _
  have hXX := adf_meas_mul (adf_meas_transpose hX) hX
  have hH := Hansen_METRICS.Ch14.measurable_matrix_total_inverse.comp hXX
  have hWX := adf_meas_mul (adf_meas_transpose hW) hX
  have hXz := adf_meas_mulVec (adf_meas_transpose hX) hz
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact adf_meas_mul (adf_meas_mul hWX hH) (adf_meas_mul (adf_meas_transpose hX) hW)
  · exact adf_meas_mulVec (adf_meas_mul hWX hH) hXz
  · exact measurable_const.mul (adf_meas_dot hXz (adf_meas_mulVec hH hXz))

private theorem adfDesign_zero_col0 {n : ℕ} (d : DFDeterministic) (J : ℤ → ℝ) (i : Fin n)
    (k : Fin (1+0+d.columns)) (hk : k.val = 0) : adfDesign 0 n d J i k = J (i.val : ℤ) := by
  unfold adfDesign
  simp only []
  split_ifs
  · congr 1
    push_cast
    ring

private theorem adfDesign_zero_col1 {n : ℕ} (d : DFDeterministic) (J : ℤ → ℝ) (i : Fin n)
    (k : Fin (1+0+d.columns)) (hk : k.val = 1) : adfDesign 0 n d J i k = 1 := by
  unfold adfDesign
  simp only []
  split_ifs <;> first | rfl | omega

private theorem adfDesign_zero_col2 {n : ℕ} (d : DFDeterministic) (J : ℤ → ℝ) (i : Fin n)
    (k : Fin (1+0+d.columns)) (hk : 2 ≤ k.val) :
    adfDesign 0 n d J i k = (i.val : ℝ) + 1 := by
  unfold adfDesign
  simp only []
  split_ifs
  · omega
  · omega
  · omega
  · push_cast
    ring

/-- ECON Theorem 16.14. The lag-block perturbations vanish in probability, and the lag block is
nonsingular with probability tending to one. -/
theorem adf_perturbation_limits [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e) (d : DFDeterministic)
    (v : ℝ) :
    TendstoInMeasure P (fun n ω => adfPerturbation q n d v β (fun t => Y t ω)) atTop
      (fun _ => 0) ∧
    Tendsto (fun n => P {ω | ¬ IsUnit ((adfLagMatrix q n (fun t => Y t ω))ᵀ *
      adfLagMatrix q n (fun t => Y t ω)).det}) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, hGram, hScore, hLevel, hSum, hTrend⟩ := adf_lag_statistics hM hVar hY hD
  let X (n : ℕ) (ω : Ω) := adfLagMatrix q n (fun t => Y t ω)
  let Mn (n : ℕ) (ω : Ω) : Matrix (Fin q) (Fin q) ℝ := (n : ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)
  let w (n : ℕ) : Fin (1+0+d.columns) → ℝ := fun j => adfSampleWeight v n j.val
  let Wn (n : ℕ) (ω : Ω) := adfDesign 0 n d (adfShiftedLevel β (fun t => Y t ω)) *
    Matrix.diagonal (w n)
  let Bn (n : ℕ) (ω : Ω) := (X n ω)ᵀ * Wn n ω
  let rn (n : ℕ) (ω : Ω) := adfResponse 0 n (adfShiftedLevel β (fun t => Y t ω))
  let gn (n : ℕ) (ω : Ω) : Fin q → ℝ := (n : ℝ)⁻¹ • ((X n ω)ᵀ *ᵥ rn n ω)
  have hMn : ∀ j k, TendstoInMeasure P (fun n ω => Mn n ω j k) atTop (fun _ => Q j k) := by
    intro j k
    refine (hGram j k).congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [Mn, X, adfLagGram, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
  have hJ' (ω : Ω) (s : ℤ) : adfShiftedLevel β (fun t => Y t ω) s =
      (1 - ∑ l, β l) * Y (s + q) ω + adfLevelCorrection β Y (s + q) ω := rfl
  have hentry (n : ℕ) (ω : Ω) (j : Fin q) (k : Fin (1+0+d.columns)) :
      Bn n ω j k = ∑ i : Fin n, X n ω i j *
        (adfDesign 0 n d (adfShiftedLevel β (fun t => Y t ω)) i k * w n k) := by
    simp only [Bn, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Wn, Matrix.mul_diagonal]
  have hB : ∀ j k, ADFBoundedInProb P (fun n ω => Bn n ω j k) := by
    intro j k
    rcases Nat.lt_trichotomy k.val 1 with hk | hk | hk
    · have hk0 : k.val = 0 := by omega
      refine ((adf_boundedInProb_const (Real.sqrt v)⁻¹).mul (hLevel j)).mono
        (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
      congr 1
      rw [hentry]
      simp only [adfLagLevel, w, hk0, adfSampleWeight, ite_true]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adfDesign_zero_col0 d _ i k hk0, hJ']
      ring
    · refine (hSum j).mono
        (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
      congr 1
      rw [hentry]
      simp only [adfLagSum, w, hk, adfSampleWeight, one_ne_zero, ite_false, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adfDesign_zero_col1 d _ i k hk]
      ring
    · refine (hTrend j).mono
        (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
      congr 1
      rw [hentry]
      have h0 : k.val ≠ 0 := by omega
      have h1 : k.val ≠ 1 := by omega
      simp only [adfLagTrend, w, adfSampleWeight, h0, h1, ite_false]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adfDesign_zero_col2 d _ i k (by omega)]
      ring
  have hresp : ∀ᵐ ω ∂P, ∀ (n : ℕ) (i : Fin n), rn n ω i = e ((i.val : ℤ) + q + 1) ω := by
    filter_upwards [ae_all_iff.mpr (adfLevelCorrection_increment hD)] with ω hω n i
    have h := hω ((i.val : ℤ) + q + 1)
    simp only [rn, adfResponse, hJ']
    have e1 : (i.val : ℤ) + ((0 : ℕ) : ℤ) + 1 + q = (i.val : ℤ) + q + 1 := by push_cast; ring
    have e2 : (i.val : ℤ) + ((0 : ℕ) : ℤ) + q = (i.val : ℤ) + q + 1 - 1 := by push_cast; ring
    rw [e1, e2]
    exact h
  have hg : ∀ j, TendstoInMeasure P (fun n ω => gn n ω j) atTop (fun _ => 0) := by
    intro j
    refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
      (hScore j)
    filter_upwards [hresp] with ω hω
    simp only [gn, adfLagScore, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul, X, hω]
  have hT := adf_quadratic_perturbation_tendsto hQ hMn hB hg (Real.sqrt v)⁻¹
  refine ⟨TendstoInMeasure.congr' ?_ EventuallyEq.rfl hT, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨e1, e2, e3⟩ := adf_perturbation_normalized hn (Wn n ω) (X n ω) (rn n ω)
      (Real.sqrt v)⁻¹
    simp only [adfPerturbation]
    rw [e1, e2, e3]
  · have hdet := adf_matrix_det_zero_tendsto hQ hMn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdet
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra hne
    apply hω
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hXX : (X n ω)ᵀ * X n ω = (n : ℝ) • Mn n ω := by
      simp only [Mn, smul_smul, mul_inv_cancel₀ hn', one_smul]
    change IsUnit ((X n ω)ᵀ * X n ω).det
    rw [hXX, Matrix.det_smul]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hn') hne)

end Specific

end Hansen_METRICS.Ch16
