import Hansen_PSE.Ch09.Edgeworth.NormalizedSumLaw
import Hansen_PSE.Ch09.Edgeworth.ActualLowFrequency
import Hansen_PSE.Ch09.Edgeworth.DirectionalComplex
import Hansen_PSE.Ch09.Edgeworth.GaussianDiskSmoothing

noncomputable section

open Set Filter Complex MeasureTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_clipped_normalized_row_norm_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (x : E) :
    ‖edgeworthClippedNormalizedRow n x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ Real.sqrt (n : ℝ)
  · simp only [edgeworthClippedNormalizedRow, ite_eq_left hx, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hx (Real.sqrt_nonneg _)
  · simp [edgeworthClippedNormalizedRow,hx]

/-- PSE Theorem 9.11. The cutoff characteristic function extends to an entire function of
one complex direction. -/
theorem edgeworth_clipped_characteristic_entire_disk
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (n : ℕ) (t v : E) (hv : ‖v‖ ≤ 1) :
    Differentiable ℂ (fun z => edgeworthClippedDiskCharacteristic μ id n t v z) := by
  let Y := edgeworthClippedNormalizedRow (E := E) n
  let a := fun x : E => ⟪t,Y x⟫_ℝ
  let b := fun x : E => ⟪v,Y x⟫_ℝ
  have hY : Measurable Y := edgeworth_measurable_clipped_normalized_row n
  have hi (w : E) : Measurable (fun x => ⟪w,Y x⟫_ℝ) :=
    ((continuous_const.inner continuous_id : Continuous (fun y : E => ⟪w,y⟫_ℝ)).measurable).comp hY
  have hB : ∀ᵐ x ∂μ, |b x| ≤ 1 := Eventually.of_forall fun x =>
    (abs_real_inner_le_norm v (Y x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
        (edgeworth_clipped_normalized_row_norm_le_one n x))
  have hEq (z : ℂ) : edgeworthClippedDiskCharacteristic μ id n t v z =
      (∫ x, exp (((a x : ℂ)+z*(b x : ℂ))*I) ∂μ) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp [edgeworthClippedDiskCharacteristic,edgeworthComplexPhase]
    by_cases hx : ‖x‖ ≤ Real.sqrt (n : ℝ)
    · rw [indicator_of_mem (show x ∈ {x : E | ‖x‖ ≤ Real.sqrt (n : ℝ)} from hx)]
      simp only [a,b,Y,edgeworthClippedNormalizedRow,ite_eq_left hx,
        real_inner_smul_right,Complex.ofReal_mul]
      congr 1
      ring
    · rw [indicator_of_notMem (show x ∉ {x : E | ‖x‖ ≤ Real.sqrt (n : ℝ)} from hx)]
      simp [a,b,Y,edgeworthClippedNormalizedRow,hx]
  simp_rw [hEq]
  exact edgeworth_directional_characteristic_entire (μ := μ) (hi t) (hi v) hB

/-- PSE Theorem 9.11. Each complex projection moment is a polynomial in the complex
directional increment. This uses only the corresponding real norm moment. -/
theorem edgeworth_complex_moment_entire_disk
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (n j : ℕ) (t v : E) (hI : Integrable (fun x : E => ‖x‖^j) μ) :
    Differentiable ℂ (fun z => edgeworthComplexMoment μ id n t v z j) := by
  let s := (Real.sqrt (n : ℝ))⁻¹
  let A := fun x : E => (s : ℂ) * ((⟪t,x⟫_ℝ : ℂ) * I)
  let B := fun x : E => (s : ℂ) * ((⟪v,x⟫_ℝ : ℂ) * I)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hAbd (x : E) : ‖A x‖ ≤ (s*‖t‖)*‖x‖ := by
    simp only [A, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, norm_I, mul_one]
    rw [mul_assoc, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm t x) hs
  have hBbd (x : E) : ‖B x‖ ≤ (s*‖v‖)*‖x‖ := by
    simp only [B, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, norm_I, mul_one]
    rw [mul_assoc, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v x) hs
  have hInt (i : ℕ) (hi : i ≤ j) : Integrable (fun x => (A x)^i*(B x)^(j-i)) μ := by
    let C := (s*‖t‖)^i * (s*‖v‖)^(j-i)
    apply (hI.const_mul C).mono' (by fun_prop)
    apply Eventually.of_forall
    intro x
    rw [norm_mul,norm_pow,norm_pow]
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hAbd x) i
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hBbd x) (j-i)
    refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
    dsimp [C]
    rw [mul_pow,mul_pow]
    calc
      _ = (s*‖t‖)^i*(s*‖v‖)^(j-i)*(‖x‖^i * ‖x‖^(j-i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi, mul_pow s ‖t‖]
  let C := fun i : ℕ => ((j.choose i : ℂ)/(j.factorial : ℂ)) *
    ∫ x, (A x)^i*(B x)^(j-i) ∂μ
  have hEq (z : ℂ) : edgeworthComplexMoment μ id n t v z j =
      ∑ i ∈ Finset.range (j+1), z^(j-i)*C i := by
    have hPt (x : E) :
        ((s : ℂ)*edgeworthComplexPhase t v z x)^j/(j.factorial : ℂ) =
        ∑ i ∈ Finset.range (j+1), (z^(j-i)*((j.choose i : ℂ)/(j.factorial : ℂ))) *
          ((A x)^i*(B x)^(j-i)) := by
      have hLin : (s : ℂ)*edgeworthComplexPhase t v z x = A x + z*B x := by
        dsimp [edgeworthComplexPhase,A,B]
        ring
      rw [hLin, add_pow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow]
      simp only [div_eq_mul_inv]
      ring
    change (∫ x, ((s : ℂ)*edgeworthComplexPhase t v z x)^j/(j.factorial : ℂ) ∂μ) = _
    simp_rw [hPt]
    rw [integral_finsetSum]
    · simp only [integral_const_mul,C,mul_assoc]
    · exact fun i hi => (hInt i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).const_mul _
  simp_rw [hEq]
  exact Differentiable.fun_sum fun i _ => by fun_prop

theorem edgeworth_complex_comparator_entire_disk
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (n : ℕ) (t v : E)
    (hMom : ∀ j ≤ 4, Integrable (fun x : E => ‖x‖^j) μ) :
    Differentiable ℂ (fun z => edgeworthComplexTwoTerms μ id n t v z) := by
  have h₂ := edgeworth_complex_moment_entire_disk n 2 t v (hMom 2 (by decide))
  have h₃ := edgeworth_complex_moment_entire_disk n 3 t v (hMom 3 (by decide))
  have h₄ := edgeworth_complex_moment_entire_disk n 4 t v (hMom 4 le_rfl)
  dsimp [edgeworthComplexTwoTerms]
  fun_prop

theorem edgeworth_disk_phase_on_real_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t v x : E) (r : ℝ) :
    edgeworthComplexPhase (t+r • v) 0 0 x = edgeworthComplexPhase t v (r : ℂ) x := by
  simp [edgeworthComplexPhase, inner_add_left, real_inner_smul_left, Complex.ofReal_add,
    Complex.ofReal_mul]

theorem edgeworth_clipped_disk_on_real_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} (n : ℕ) (t v : E) (r : ℝ) :
    edgeworthClippedDiskCharacteristic μ id n (t+r • v) 0 0 =
      edgeworthClippedDiskCharacteristic μ id n t v (r : ℂ) := by
  simp_rw [edgeworthClippedDiskCharacteristic,edgeworth_disk_phase_on_real_line]

theorem edgeworth_comparator_disk_on_real_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} (n : ℕ) (t v : E) (r : ℝ) :
    edgeworthComplexTwoTerms μ id n (t+r • v) 0 0 =
      edgeworthComplexTwoTerms μ id n t v (r : ℂ) := by
  simp_rw [edgeworthComplexTwoTerms,edgeworthComplexMoment,edgeworth_disk_phase_on_real_line]

theorem edgeworth_gaussian_disk_on_real_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ r : ℝ) (t v : E) :
    edgeworthGaussianDiskSmoothing σ (t+r • v) 0 0 =
      edgeworthGaussianDiskSmoothing σ t v (r : ℂ) := by
  unfold edgeworthGaussianDiskSmoothing
  simp only [zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  congr 1
  push_cast
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
