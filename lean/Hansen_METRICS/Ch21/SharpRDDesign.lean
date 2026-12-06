import Hansen_METRICS.Ch21.SharpRDLocalMoments
import Hansen_METRICS.Ch19.BoundaryLimits
import StatLean.NonparametricStatistics.LocalPolynomial.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Matrix MeasureTheory ProbabilityTheory
open StatLean.NonparametricStatistics
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch21

def rdSide (right : Bool) (c δ : ℝ) : Set ℝ :=
  if right then Icc c (c + δ) else Ico (c - δ) c

def rdClosedSide (right : Bool) (c δ : ℝ) : Set ℝ :=
  if right then Icc c (c + δ) else Icc (c - δ) c

def rdBySide (f : Bool → ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x < c then f false x else f true x

def rdReflected (right : Bool) (x : ℝ) : ℝ :=
  if right then x else -x

def rdKernel (K : ℝ → ℝ) (right : Bool) (u : ℝ) : ℝ :=
  if (if right then 0 ≤ u else 0 < u) then K u else 0

def localGram (X : ℕ → ℝ) (K : ℝ → ℝ) (c h : ℝ) (n : ℕ) (right : Bool) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  lpMatrix (fun i : Fin n => rdReflected right (X i)) (rdKernel K right) h 1
    (rdReflected right c)

def sideWeight (X : ℕ → ℝ) (K : ℝ → ℝ) (c h : ℝ) (n : ℕ) (right : Bool)
    (i : Fin n) : ℝ :=
  lpWeight (fun j : Fin n => rdReflected right (X j)) (rdKernel K right) h 1 (rdReflected right c) i

def localWeight (X : ℕ → ℝ) (K : ℝ → ℝ) (c h : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  sideWeight X K c h n true i - sideWeight X K c h n false i

private theorem sideWeights_disjoint (X : ℕ → ℝ) (K : ℝ → ℝ) (c : ℝ) {h : ℝ}
    (hh : 0 < h) (n : ℕ) (i : Fin n) :
    sideWeight X K c h n true i * sideWeight X K c h n false i = 0 := by
  by_cases hi : X i < c
  · have hz : ¬ 0 ≤ (X i - c) / h := not_le_of_gt (div_neg_of_neg_of_pos (sub_neg.mpr hi) hh)
    have hw : sideWeight X K c h n true i = 0 := by
      simp [sideWeight, lpWeight, rdReflected, rdKernel, hz]
    rw [hw, zero_mul]
  · have hi' : 0 ≤ X i - c := sub_nonneg.mpr (le_of_not_gt hi)
    have hz : ¬ 0 < (-X i + c) / h := not_lt.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
    have hw : sideWeight X K c h n false i = 0 := by
      simp [sideWeight, lpWeight, rdReflected, rdKernel, hz]
    rw [hw, mul_zero]

theorem localVariance_sum_sides (X : ℕ → ℝ) (K : ℝ → ℝ) (c : ℝ) {h : ℝ}
    (hh : 0 < h) (n : ℕ) (v : Fin n → ℝ) :
    (∑ i, (localWeight X K c h n i)^2 * v i) =
      (∑ i, (sideWeight X K c h n true i)^2 * v i) +
      (∑ i, (sideWeight X K c h n false i)^2 * v i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a := sideWeight X K c h n true i
  let b := sideWeight X K c h n false i
  change (a-b)^2 * v i = a^2 * v i + b^2 * v i
  have hab : a*b = 0 := sideWeights_disjoint X K c hh n i
  calc
    _ = a^2 * v i + b^2 * v i - 2 * (a*b) * v i := by ring
    _ = _ := by simp only [hab, mul_zero, zero_mul, sub_zero]

def halfGram (K : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ u in Ioi (0 : ℝ), lpBasis 1 u i * lpBasis 1 u j * K u

def equivalentKernel (K : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((halfGram K)⁻¹.mulVec (lpBasis 1 u)) 0 * K u

def curvatureConstant (K : ℝ → ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ 2 * equivalentKernel K u

def varianceConstant (K : ℝ → ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (equivalentKernel K u) ^ 2

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). Kernel evaluated at the original signed offset on one side of the cutoff. -/
def signedKernel (K : ℝ → ℝ) (right : Bool) (u : ℝ) : ℝ :=
  rdKernel K right (rdReflected right u)

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). Population moments of the kernel or its square on the positive half-line. -/
def rdHalfMoment (K : ℝ → ℝ) (q j : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), K u ^ q * u ^ j

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). Sign change of an odd moment under reflection. -/
def rdSign (right : Bool) : ℝ := if right then 1 else -1

theorem rd_mem_closedSide (right : Bool) {c δ : ℝ} (hδ : 0 ≤ δ) :
    c ∈ rdClosedSide right c δ := by
  cases right <;> simp [rdClosedSide, hδ]

theorem rd_measurable_side (right : Bool) (c δ : ℝ) : MeasurableSet (rdSide right c δ) := by
  cases right <;> simp [rdSide]

theorem rd_convex_closedSide (right : Bool) (c δ : ℝ) : Convex ℝ (rdClosedSide right c δ) := by
  cases right <;> simp [rdClosedSide, convex_Icc]

theorem rd_measurable_bySide {f : Bool → ℝ → ℝ} (h : ∀ right, Measurable (f right)) (c : ℝ) :
    Measurable (rdBySide f c) :=
  Measurable.ite measurableSet_Iio (h false) (h true)

theorem rd_weighted_moment_bounds {K : ℝ → ℝ} (hKm : Measurable K)
    {a B : ℝ} (ha : 0 ≤ a) (hB : ∀ u, ‖K u‖ ≤ B) (hs : ∀ u, a < |u| → K u = 0)
    {q : ℕ} (hq : 0 < q) (j : ℕ) :
    Measurable (fun u => K u ^ q * u ^ j) ∧
      (∀ u, a < |u| → K u ^ q * u ^ j = 0) ∧
      ∀ u, ‖K u ^ q * u ^ j‖ ≤ B ^ q * a ^ j := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨(hKm.pow_const _).mul (measurable_id.pow_const _), ?_, ?_⟩
  · intro u hu
    simp [hs u hu, hq.ne']
  · intro u
    by_cases hu : |u| ≤ a
    · rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs u]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB u) _)
        (pow_le_pow_left₀ (abs_nonneg _) hu _) (pow_nonneg (abs_nonneg _) _) (pow_nonneg hB₀ _)
    · simp [hs u (lt_of_not_ge hu), hq.ne', mul_nonneg (pow_nonneg hB₀ _) (pow_nonneg ha _)]

theorem rd_signed_kernel_bounds {K : ℝ → ℝ} (hKm : Measurable K)
    {a B : ℝ} (hB : ∀ u, ‖K u‖ ≤ B) (hs : ∀ u, a < |u| → K u = 0)
    (right : Bool) :
    Measurable (signedKernel K right) ∧
      (∀ u, a < |u| → signedKernel K right u = 0) ∧
      ∀ u, ‖signedKernel K right u‖ ≤ B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  cases right
  · change Measurable (fun u => if 0 < -u then K (-u) else 0) ∧ _ ∧ _
    refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_neg)
      (hKm.comp measurable_neg) measurable_const, ?_, ?_⟩
    · intro u hu
      have h := hs (-u) (by simpa only [abs_neg] using hu)
      simp [signedKernel, rdKernel, rdReflected, h]
    · intro u
      simp only [signedKernel, rdKernel, rdReflected, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hB (-u)
      · simpa only [norm_zero] using hB₀
  · change Measurable (fun u => if 0 ≤ u then K u else 0) ∧ _ ∧ _
    refine ⟨Measurable.ite (measurableSet_le measurable_const measurable_id)
      hKm measurable_const, ?_, ?_⟩
    · intro u hu
      simp [signedKernel, rdKernel, rdReflected, hs u hu]
    · intro u
      simp only [signedKernel, rdKernel, rdReflected, ↓reduceIte]
      split
      · exact hB u
      · simpa only [norm_zero] using hB₀

private theorem rd_signed_kernel_nonzero {K : ℝ → ℝ} {right : Bool} {u : ℝ}
    (hu : signedKernel K right u ≠ 0) : if right then 0 ≤ u else u < 0 := by
  cases right
  · by_contra hun
    simp only [Bool.false_eq_true, ↓reduceIte, not_lt] at hun
    simp [signedKernel, rdKernel, rdReflected, not_lt_of_ge (neg_nonpos.mpr hun)] at hu
  · by_contra hun
    simp only [↓reduceIte, not_le] at hun
    simp [signedKernel, rdKernel, rdReflected, not_le_of_gt hun] at hu

theorem rd_offset_side {a c δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h₀ : Tendsto h atTop (𝓝 0))
    {K : ℝ → ℝ} (hKs : ∀ u, a < |u| → K u = 0) (right : Bool) :
    ∀ᶠ n in atTop, ∀ u, signedKernel K right u ≠ 0 →
      c + u * h n ∈ rdSide right c δ ∩ rdClosedSide right c δ := by
  filter_upwards [rd_small_bandwidth (x := c) ha h₀ hδ] with n hn
  intro u hu
  have hrad : |u| ≤ a := by
    by_contra h
    have hz : K (rdReflected right u) = 0 := by
      apply hKs
      cases right <;> simpa [rdReflected] using lt_of_not_ge h
    apply hu
    simp only [signedKernel, rdKernel, hz, ite_self]
  have hsmall := hn u hrad
  rw [Real.dist_eq, add_sub_cancel_left, abs_lt] at hsmall
  have hside := rd_signed_kernel_nonzero hu
  cases right
  · simp only [Bool.false_eq_true, ↓reduceIte] at hside
    have hneg := mul_neg_of_neg_of_pos hside (hh n)
    simp only [rdSide, rdClosedSide, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_Ico, mem_Icc]
    exact ⟨⟨by linarith [hsmall.1], by linarith⟩, ⟨by linarith [hsmall.1], by linarith⟩⟩
  · simp only [↓reduceIte] at hside
    have hpos := mul_nonneg hside (hh n).le
    simp only [rdSide, rdClosedSide, ↓reduceIte, mem_inter_iff, mem_Icc]
    exact ⟨⟨by linarith, by linarith [hsmall.2]⟩, ⟨by linarith, by linarith [hsmall.2]⟩⟩

theorem rd_signed_moment {K : ℝ → ℝ} {q : ℕ} (hq : 0 < q) (j : ℕ) (right : Bool) :
    (∫ u, signedKernel K right u ^ q * u ^ j) = rdSign right ^ j * rdHalfMoment K q j := by
  cases right
  · let g := fun u : ℝ => K u ^ q * u ^ j
    have hstep : (fun u : ℝ => signedKernel K false u ^ q * u ^ j) =
        (Iio (0 : ℝ)).indicator (fun u => (-1 : ℝ)^j * g (-u)) := by
      funext u
      by_cases hu : u < 0
      · rw [indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu)]
        simp only [signedKernel, rdKernel, rdReflected, Bool.false_eq_true, ↓reduceIte,
          ite_eq_left (neg_pos.mpr hu), g]
        rw [show -u = (-1 : ℝ) * u by ring, mul_pow]
        symm
        calc
          _ = ((-1 : ℝ)^j * (-1 : ℝ)^j) * (K (-1 * u)^q * u^j) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
      · rw [indicator_of_notMem (show u ∉ Iio (0 : ℝ) from hu)]
        simp [signedKernel, rdKernel, rdReflected, not_lt_of_ge (neg_nonpos.mpr (le_of_not_gt hu)),
          hq.ne']
    rw [hstep, integral_indicator measurableSet_Iio, integral_const_mul,
      ← integral_Iic_eq_integral_Iio, integral_comp_neg_Iic, neg_zero]
    rfl
  · have hstep : (fun u : ℝ => signedKernel K true u ^ q * u ^ j) =
        (Ici (0 : ℝ)).indicator (fun u => K u ^ q * u ^ j) := by
      funext u
      by_cases hu : 0 ≤ u
      · simp [signedKernel, rdKernel, rdReflected, hu]
      · simp [signedKernel, rdKernel, rdReflected, hu, hq.ne']
    rw [hstep, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    simp [rdSign, rdHalfMoment]

private theorem lpBasis_zero (u : ℝ) : lpBasis 1 u 0 = 1 := by
  norm_num [lpBasis]

private theorem lpBasis_one (u : ℝ) : lpBasis 1 u 1 = u := by
  norm_num [lpBasis]

private theorem rd_reflect_offset (right : Bool) (x c h : ℝ) :
    (rdReflected right x - rdReflected right c) / h =
      rdSign right * Ch19.kernelOffset c h x := by
  cases right <;> simp [rdSign, rdReflected, Ch19.kernelOffset, ← neg_div, sub_eq_add_neg, add_comm]

private theorem rd_sign_sq (right : Bool) : rdSign right ^ 2 = 1 := by
  cases right <;> norm_num [rdSign]

private theorem localGram_entries (X : ℕ → ℝ) (K : ℝ → ℝ) (c h : ℝ) (n : ℕ)
    (right : Bool) :
    let A := fun j => (((n : ℝ) * h)⁻¹) *
      Ch19.sampleDesignMoment (signedKernel K right) c h (fun i : Fin n => X i) j
    localGram X K c h n right = !![A 0, rdSign right * A 1; rdSign right * A 1, A 2] := by
  dsimp only
  ext i j
  simp only [localGram, lpMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hK (i : Fin n) :
      rdKernel K right ((rdReflected right (X i) - rdReflected right c) / h) =
        signedKernel K right (Ch19.kernelOffset c h (X i)) := by
    congr 1
    cases right <;> simp [rdReflected, Ch19.kernelOffset, ← neg_div, sub_eq_add_neg, add_comm]
  simp_rw [hK, rd_reflect_offset]
  fin_cases i <;> fin_cases j
  · simp [Ch19.sampleDesignMoment, lpBasis_zero]
  · norm_num [Ch19.sampleDesignMoment, lpBasis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · norm_num [Ch19.sampleDesignMoment, lpBasis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · norm_num [Ch19.sampleDesignMoment, lpBasis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, mul_pow, rd_sign_sq, one_mul]

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). The normalized Gram determinant uses the original signed running variable. -/
theorem rd_gram_det (X : ℕ → ℝ) (K : ℝ → ℝ) (c h : ℝ) (n : ℕ) (right : Bool) :
    let A := fun j => (((n : ℝ) * h)⁻¹) *
      Ch19.sampleDesignMoment (signedKernel K right) c h (fun i : Fin n => X i) j
    (localGram X K c h n right).det = A 0 * A 2 - A 1 ^ 2 := by
  rw [localGram_entries, Matrix.det_fin_two_of, ← sq, mul_pow, rd_sign_sq, one_mul]

private theorem rd_inverse_row (A : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    (A⁻¹.mulVec (lpBasis 1 u)) 0 = (A 1 1 - A 0 1 * u) / A.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp [lpBasis_zero, lpBasis_one, div_eq_mul_inv]
  ring

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). The local-polynomial intercept weights equal the explicit two-moment formula
with the signed kernel on the original running variable. -/
theorem rd_sideWeight (X : ℕ → ℝ) (K : ℝ → ℝ) (c : ℝ) {h : ℝ}
    (hh : 0 < h) (n : ℕ) (right : Bool) (i : Fin n) :
    sideWeight X K c h n right i =
      Ch19.llWeight (signedKernel K right) c h (fun j : Fin n => X j) i := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hscale : (n : ℝ) * h ≠ 0 := mul_ne_zero hn hh.ne'
  let u := Ch19.kernelOffset c h (X i)
  let S := Ch19.sampleDesignMoment (signedKernel K right) c h (fun j : Fin n => X j)
  let A := localGram X K c h n right
  have hA₁₁ : A 1 1 = ((n : ℝ) * h)⁻¹ * S 2 := by
    simp [A, S, localGram_entries]
  have hA₀₁ : A 0 1 = rdSign right * (((n : ℝ) * h)⁻¹ * S 1) := by
    simp [A, S, localGram_entries]
  have hdet : A.det = (((n : ℝ) * h)⁻¹)^2 * (S 0 * S 2 - S 1^2) := by
    dsimp only [A, S]
    rw [rd_gram_det]
    ring
  have hK : rdKernel K right ((rdReflected right (X i) - rdReflected right c) / h)
      = signedKernel K right u := by
    congr 1
    cases right <;> simp [u, rdReflected, Ch19.kernelOffset, ← neg_div, sub_eq_add_neg, add_comm]
  change ((n : ℝ) * h)⁻¹ *
      (A⁻¹.mulVec (lpBasis 1 ((rdReflected right (X i) - rdReflected right c) / h))) 0 *
      rdKernel K right ((rdReflected right (X i) - rdReflected right c) / h) =
    signedKernel K right u * (S 2 - u * S 1) / (S 0 * S 2 - S 1 ^ 2)
  rw [hK, rd_inverse_row, hA₁₁, hA₀₁, rd_reflect_offset, hdet]
  have hnum : ((n : ℝ) * h)⁻¹ * S 2 -
      rdSign right * (((n : ℝ) * h)⁻¹ * S 1) * (rdSign right * u) =
      ((n : ℝ) * h)⁻¹ * (S 2 - u * S 1) := by
    rw [show rdSign right * (((n : ℝ) * h)⁻¹ * S 1) * (rdSign right * u) =
      rdSign right ^ 2 * (((n : ℝ) * h)⁻¹ * S 1 * u) by ring, rd_sign_sq]
    ring
  rw [hnum]
  by_cases hd : S 0 * S 2 - S 1 ^ 2 = 0
  · simp [hd]
  · field_simp

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). A one-sided design weight sees only that side's regression or variance function. -/
theorem rd_sideWeight_bySide (X : ℕ → ℝ) (K : ℝ → ℝ) (c : ℝ) {h : ℝ}
    (hh : 0 < h) (n : ℕ) (right : Bool) (i : Fin n) (f : Bool → ℝ → ℝ) (q : ℕ)
    (hq : 0 < q) :
    sideWeight X K c h n right i ^ q * rdBySide f c (X i) =
      Ch19.llWeight (signedKernel K right) c h (fun j : Fin n => X j) i ^ q *
        f right (X i) := by
  rw [rd_sideWeight X K c hh]
  by_cases hu : signedKernel K right (Ch19.kernelOffset c h (X i)) = 0
  · simp [Ch19.llWeight, hu, hq.ne']
  · have hs := rd_signed_kernel_nonzero hu
    cases right
    · have hx : X i < c := by
        dsimp [Ch19.kernelOffset] at hs
        exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ hh).mp hs)
      simp [rdBySide, hx]
    · have hx : c ≤ X i := by
        dsimp [Ch19.kernelOffset] at hs
        exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hh).mp hs)
      simp [rdBySide, not_lt.mpr hx]

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). The population Gram determinant uses only the two first nonconstant moments. -/
def rdHalfDet (K : ℝ → ℝ) : ℝ :=
  rdHalfMoment K 1 0 * rdHalfMoment K 1 2 - rdHalfMoment K 1 1 ^ 2

theorem rd_integrable_moment {K : ℝ → ℝ} (hKm : Measurable K)
    {a B : ℝ} (ha : 0 ≤ a) (hB : ∀ u, ‖K u‖ ≤ B) (hs : ∀ u, a < |u| → K u = 0)
    {q : ℕ} (hq : 0 < q) (j : ℕ) :
    IntegrableOn (fun u => K u ^ q * u ^ j) (Ioi 0) := by
  obtain ⟨hm, hs, hb⟩ := rd_weighted_moment_bounds hKm ha hB hs hq j
  exact (Ch19.integrable_compact_weight hm hs hb).integrableOn

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). A nonnegative ordinary kernel of positive mass cannot concentrate on a
single design offset, so its one-sided population Gram is nonsingular. -/
theorem rd_half_det_pos {K : ℝ → ℝ} (hKm : Measurable K) (hKn : ∀ u, 0 ≤ K u)
    {a B : ℝ} (ha : 0 ≤ a) (hB : ∀ u, ‖K u‖ ≤ B) (hs : ∀ u, a < |u| → K u = 0)
    (hEven : Function.Even K) (hMass : (∫ u, K u) = 1) :
    0 < rdHalfDet K := by
  let ν := rdHalfMoment K 1
  have hν₀ : ν 0 = 1 / 2 := by
    have heven (u : ℝ) : K |u| = K u := by
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_neg hu, hEven]
    have hEq := integral_comp_abs (f := K)
    simp_rw [heven, hMass] at hEq
    change (∫ u in Ioi (0 : ℝ), K u ^ 1 * u ^ 0) = _
    simp only [pow_one, pow_zero, mul_one]
    linarith
  let c := ν 1 / ν 0
  let G := fun u => (u - c) ^ 2 * K u
  let F := fun j u => K u * u ^ (j : ℕ)
  have hm (j : ℕ) : IntegrableOn (F j) (Ioi 0) := by
    simpa only [F, pow_one] using rd_integrable_moment hKm ha hB hs (by decide : 0 < 1) j
  have hrepr : G = fun u => F 2 u - (2*c) * F 1 u + c^2 * F 0 u := by
    funext u
    dsimp only [G, F]
    ring
  have hGi : IntegrableOn G (Ioi 0) := by
    rw [hrepr]
    exact ((hm 2).sub ((hm 1).const_mul _)).add ((hm 0).const_mul _)
  have hGpos : 0 < ∫ u in Ioi (0 : ℝ), G u := by
    apply lt_of_le_of_ne (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (hKn u))
    intro hzero
    have hz := (integral_eq_zero_iff_of_nonneg (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (f := G) (fun u => mul_nonneg (sq_nonneg _) (hKn u)) hGi).mp hzero.symm
    have hne : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), u ≠ c := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton c
    have hKzero : K =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] 0 := by
      filter_upwards [hz, hne] with u hu huc
      exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr huc))
    have hcontra : ν 0 = 0 := by
      change (∫ u in Ioi (0 : ℝ), K u ^ 1 * u ^ 0) = 0
      simp only [pow_zero, pow_one, mul_one, integral_congr_ae hKzero, Pi.zero_apply, integral_zero]
    linarith
  have hI : (∫ u in Ioi (0 : ℝ), G u) = ν 2 - (2 * c) * ν 1 + c ^ 2 * ν 0 := by
    rw [hrepr]
    let f₁ := fun u => (2 * c) * F 1 u
    let f₀ := fun u => c ^ 2 * F 0 u
    have h₁ : IntegrableOn f₁ (Ioi 0) := (hm 1).const_mul _
    have h₀ : IntegrableOn f₀ (Ioi 0) := (hm 0).const_mul _
    calc
      _ = (∫ u in Ioi (0 : ℝ), (F 2 - f₁) u) + ∫ u in Ioi (0 : ℝ), f₀ u :=
        integral_add ((hm 2).sub h₁) h₀
      _ = ((∫ u in Ioi (0 : ℝ), F 2 u) - ∫ u in Ioi (0 : ℝ), f₁ u) +
          ∫ u in Ioi (0 : ℝ), f₀ u :=
        congrArg (· + ∫ u in Ioi (0 : ℝ), f₀ u) (integral_sub (hm 2) h₁)
      _ = _ := by
        dsimp only [f₁, f₀]
        rw [integral_const_mul, integral_const_mul]
        simp [ν, F, rdHalfMoment]
  rw [hI] at hGpos
  change 0 < ν 0 * ν 2 - ν 1 ^ 2
  rw [hν₀] at hGpos ⊢
  dsimp only [c] at hGpos
  rw [hν₀] at hGpos
  nlinarith

private theorem rd_halfGram_entries (K : ℝ → ℝ) :
    let ν := rdHalfMoment K 1
    halfGram K = !![ν 0, ν 1; ν 1, ν 2] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfGram, rdHalfMoment, lpBasis_zero, lpBasis_one, pow_two, mul_comm]

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). Scalar formula for the population equivalent kernel used in the bias and variance. -/
theorem rd_equivalent_kernel (K : ℝ → ℝ) (u : ℝ) :
    equivalentKernel K u = K u * (rdHalfMoment K 1 2 - rdHalfMoment K 1 1 * u) / rdHalfDet K := by
  rw [equivalentKernel, rd_inverse_row, rd_halfGram_entries, Matrix.det_fin_two_of]
  simp [rdHalfDet, div_eq_mul_inv]
  ring

theorem rd_curvature_formula {K : ℝ → ℝ} (hKm : Measurable K)
    {a B : ℝ} (ha : 0 ≤ a) (hB : ∀ u, ‖K u‖ ≤ B) (hs : ∀ u, a < |u| → K u = 0) :
    curvatureConstant K =
      (rdHalfMoment K 1 2 ^ 2 - rdHalfMoment K 1 1 * rdHalfMoment K 1 3) / rdHalfDet K := by
  let F := fun j u => K u ^ 1 * u ^ (j : ℕ)
  let ν := rdHalfMoment K 1
  have hi (j : ℕ) : IntegrableOn (F j) (Ioi 0) :=
    rd_integrable_moment hKm ha hB hs (by decide : 0 < 1) j
  rw [curvatureConstant]
  calc
    _ = ∫ u in Ioi (0 : ℝ), (ν 2 * F 2 u - ν 1 * F 3 u) * (rdHalfDet K)⁻¹ := by
      congr 1
      funext u
      rw [rd_equivalent_kernel]
      simp only [F, ν, pow_one, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_mul_const, integral_sub ((hi 2).const_mul _) ((hi 3).const_mul _),
        integral_const_mul, integral_const_mul]
      change _ = (ν 2 ^ 2 - ν 1 * ν 3) / rdHalfDet K
      rw [div_eq_mul_inv]
      congr 1
      rw [pow_two]
      rfl

theorem rd_variance_formula {K : ℝ → ℝ} (hKm : Measurable K)
    {a B : ℝ} (ha : 0 ≤ a) (hB : ∀ u, ‖K u‖ ≤ B) (hs : ∀ u, a < |u| → K u = 0) :
    let ν := rdHalfMoment K 1
    let V := rdHalfMoment K 2
    varianceConstant K =
      (ν 2 ^ 2 * V 0 - 2 * ν 2 * ν 1 * V 1 + ν 1 ^ 2 * V 2) / rdHalfDet K ^ 2 := by
  let F := fun j u => K u ^ 2 * u ^ (j : ℕ)
  let ν := rdHalfMoment K 1
  have hi (j : ℕ) : IntegrableOn (F j) (Ioi 0) :=
    rd_integrable_moment hKm ha hB hs (by decide : 0 < 2) j
  dsimp only
  rw [varianceConstant]
  calc
    _ = ∫ u in Ioi (0 : ℝ), (ν 2 ^ 2 * F 0 u - (2 * ν 2 * ν 1) * F 1 u +
        ν 1 ^ 2 * F 2 u) * (rdHalfDet K ^ 2)⁻¹ := by
      congr 1
      funext u
      rw [rd_equivalent_kernel, div_pow, div_eq_mul_inv]
      congr 1
      simp only [F, ν, pow_zero, pow_one]
      ring
    _ = _ := by
      let f₀ := fun u => ν 2 ^ 2 * F 0 u
      let f₁ := fun u => (2 * ν 2 * ν 1) * F 1 u
      let f₂ := fun u => ν 1 ^ 2 * F 2 u
      have h₀ : IntegrableOn f₀ (Ioi 0) := (hi 0).const_mul _
      have h₁ : IntegrableOn f₁ (Ioi 0) := (hi 1).const_mul _
      have h₂ : IntegrableOn f₂ (Ioi 0) := (hi 2).const_mul _
      have hi' : (∫ u in Ioi (0 : ℝ), (f₀ - f₁) u + f₂ u) =
          ((∫ u in Ioi (0 : ℝ), f₀ u) - ∫ u in Ioi (0 : ℝ), f₁ u) +
            ∫ u in Ioi (0 : ℝ), f₂ u := by
        rw [integral_add (h₀.sub h₁) h₂]
        exact congrArg (· + ∫ u in Ioi (0 : ℝ), f₂ u) (integral_sub h₀ h₁)
      rw [integral_mul_const]
      change (∫ u in Ioi (0 : ℝ), (f₀ - f₁) u + f₂ u) * _ = _
      rw [hi']
      dsimp only [f₀, f₁, f₂]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      rfl

end Hansen_METRICS.Ch21

