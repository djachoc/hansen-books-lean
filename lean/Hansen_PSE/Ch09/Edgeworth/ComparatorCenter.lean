import Hansen_PSE.Ch09.Edgeworth.ActualLowFrequency

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A moment of the real frequency line before division by its factorial
and the powers of the sample normalization. -/
def edgeworthDirectedMoment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (j : ℕ) (t : E) : ℂ :=
  I^j * (∫ y, ⟪t,y⟫_ℝ^j ∂μ : ℝ)

theorem edgeworth_complex_moment_center_explicit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (n j : ℕ) (t : E) :
    edgeworthComplexMoment μ id n t 0 0 j =
      ((Real.sqrt (n : ℝ))⁻¹ : ℝ)^j * (edgeworthDirectedMoment μ j t / (j.factorial : ℂ)) := by
  let c : ℂ := (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)^j * I^j / (j.factorial : ℂ)
  have hp (y : E) : (((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
      edgeworthComplexPhase t 0 0 (id y))^j / (j.factorial : ℂ)) =
        c * ((⟪t,y⟫_ℝ^j : ℝ) : ℂ) := by
    simp only [edgeworthComplexPhase,id_eq,zero_mul,add_zero,c,mul_pow,Complex.ofReal_pow]
    ring
  simp only [edgeworthComplexMoment,hp,integral_const_mul,integral_complex_ofReal]
  dsimp [edgeworthDirectedMoment,c]
  ring

/-- PSE Theorem 9.11. At real frequencies the isotropic comparator is a Gaussian times
the homogeneous degree-three, degree-four, and degree-six corrections,
with the first and second orders in the sample size separated. -/
theorem edgeworth_complex_two_terms_center_explicit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E}
    (hInt : ∀ t v : E, Integrable (fun y => ⟪t,y⟫_ℝ * ⟪v,y⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ y, ⟪t,y⟫_ℝ * ⟪v,y⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (t : E) :
    let h := (Real.sqrt (n : ℝ))⁻¹
    edgeworthComplexTwoTerms μ id n t 0 0 =
      exp ((-(‖t‖^2/2) : ℝ) : ℂ) *
        (1 + (h : ℂ)*(edgeworthDirectedMoment μ 3 t/6) +
          (h : ℂ)^2*(edgeworthDirectedMoment μ 4 t/24 -
            ((‖t‖^2/2 : ℝ) : ℂ)^2/2 + (edgeworthDirectedMoment μ 3 t/6)^2/2)) := by
  dsimp only
  let h : ℂ := (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)
  let N : ℂ := (n : ℂ)
  let A : ℂ := ((‖t‖^2/2 : ℝ) : ℂ)
  let M := edgeworthComplexMoment μ id n t 0 0
  let m₃ := edgeworthDirectedMoment μ 3 t/6
  let m₄ := edgeworthDirectedMoment μ 4 t/24
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast hn.ne'
  have hScale : N*h^2 = 1 := by
    dsimp [N,h]
    rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt hnR.le]
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  have hM₂ : N*M 2 = -A := by
    dsimp only [N,M,A]
    simpa using edgeworth_isotropic_complex_moment_two (X := id)
      (by simpa only [id_eq] using hInt) (by simpa only [id_eq] using hIso)
      hn t (0 : E) (0 : ℂ)
  have hM₂' : M 2 = -(h^2*A) := by
    apply mul_left_cancel₀ hN
    rw [hM₂,mul_neg,← mul_assoc,hScale,one_mul]
  have h3 : M 3 = h^3*m₃ := by
    dsimp [M,m₃,h]
    rw [edgeworth_complex_moment_center_explicit]
    norm_num
  have h4 : M 4 = h^4*m₄ := by
    dsimp [M,m₄,h]
    rw [edgeworth_complex_moment_center_explicit]
    norm_num
  have hN3 : N*M 3 = h*m₃ := by
    rw [h3]
    calc
      _ = (N*h^2)*(h*m₃) := by ring
      _ = _ := by rw [hScale,one_mul]
  have hN4 : N*M 4 = h^2*m₄ := by
    rw [h4]
    calc
      _ = (N*h^2)*(h^2*m₄) := by ring
      _ = _ := by rw [hScale,one_mul]
  have hN2 : N*(M 2)^2 = h^2*A^2 := by
    rw [hM₂']
    calc
      _ = (N*h^2)*(h^2*A^2) := by ring
      _ = _ := by rw [hScale,one_mul]
  rw [Complex.ofReal_neg]
  change exp (N*M 2)*(1+N*M 3+N*(M 4-(M 2)^2/2)+(N*M 3)^2/2) =
    exp (-A)*(1+h*m₃+h^2*(m₄-A^2/2+m₃^2/2))
  rw [hM₂, mul_sub, ← mul_div_assoc,hN3,hN4,hN2]
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
