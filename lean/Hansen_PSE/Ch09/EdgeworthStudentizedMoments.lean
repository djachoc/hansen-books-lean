import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology ContDiff

namespace Hansen_PSE.Ch09

open Hansen_PSE.Common Hansen_PSE.Ch08

abbrev VechIndex (ℓ : ℕ) := Fin ℓ ⊕ {p : Fin ℓ × Fin ℓ // p.1 ≤ p.2}
abbrev VechSpace (ℓ : ℕ) := EuclideanSpace ℝ (VechIndex ℓ)

/-- PSE Theorem 9.12. Stack the sample coordinates and their distinct second-order products. -/
def vechAugment {ℓ : ℕ} (v : EuclideanSpace ℝ (Fin ℓ)) : VechSpace ℓ :=
  WithLp.toLp 2 fun idx =>
    match idx with
    | Sum.inl r => v r
    | Sum.inr ⟨(r, s), _⟩ => v r * v s

/-- PSE Theorem 9.12. The non-redundant moment map is measurable. -/
theorem measurable_vechAugment {ℓ : ℕ} : Measurable (@vechAugment ℓ) := by
  have hc : Continuous (@vechAugment ℓ) := by
    apply (PiLp.continuous_toLp 2 (fun _ : VechIndex ℓ => ℝ)).comp
    apply continuous_pi
    intro i
    rcases i with r | ⟨⟨r,s⟩,hrs⟩
    · exact PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) r
    · exact (PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) r).mul
        (PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) s)
  exact hc.measurable

/-- PSE Theorem 9.12. Fourth moments of the augmented data follow from eighth moments
of the original observations. -/
theorem vechAugment_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hY : MemLp Y 8 P) : MemLp (fun w => vechAugment (Y w)) 4 P := by
  apply MemLp.of_eval_piLp
  intro i
  rcases i with r | ⟨⟨r,s⟩,hrs⟩
  · exact (hY.eval_piLp r).mono_exponent (by norm_num)
  · let _ : ENNReal.HolderTriple 8 8 4 := ⟨by
      have h8 : (8 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
      have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
      apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨h8,h8⟩) h4).1
      rw [ENNReal.toReal_add h8 h8]
      norm_num⟩
    exact (hY.eval_piLp r).mul (hY.eval_piLp s)

private def vechFirst {ℓ : ℕ} : VechSpace ℓ →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
  (show VechSpace ℓ →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ) from
    { toFun := fun z => WithLp.toLp 2 (fun r => z (Sum.inl r))
      map_add' := by intro a b; ext r; rfl
      map_smul' := by intro c a; ext r; rfl }).toContinuousLinearMap

private theorem vechFirst_augment {ℓ : ℕ} (v : EuclideanSpace ℝ (Fin ℓ)) :
    vechFirst (vechAugment v) = v := by
  ext j
  rfl

private def vechSecond {ℓ : ℕ} (r s : Fin ℓ) : VechSpace ℓ →L[ℝ] ℝ :=
  if h : r ≤ s then PiLp.proj 2 (fun _ : VechIndex ℓ => ℝ) (Sum.inr ⟨(r,s),h⟩)
  else PiLp.proj 2 (fun _ : VechIndex ℓ => ℝ) (Sum.inr ⟨(s,r),le_of_not_ge h⟩)

private theorem vechSecond_augment {ℓ : ℕ} (r s : Fin ℓ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    vechSecond r s (vechAugment v) = v r * v s := by
  by_cases h : r ≤ s
  · simp only [vechSecond,dite_eq_left h]
    rfl
  · simp only [vechSecond,dite_eq_right h]
    exact mul_comm (v s) (v r)

private def vechCov {ℓ : ℕ} (z : VechSpace ℓ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of (fun r s => vechSecond r s z - vechFirst z r * vechFirst z s)

private theorem vechFirst_population {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℓ : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hY : Integrable (fun w => vechAugment (Y w)) P) :
    vechFirst (∫ w, vechAugment (Y w) ∂P) = ∫ w, Y w ∂P := by
  rw [← vechFirst.integral_comp_comm hY]
  simp only [vechFirst_augment]

private theorem vechCov_population {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hY8 : MemLp Y 8 P) : vechCov (∫ w, vechAugment (Y w) ∂P) = covMatrix Y P := by
  have hY : Integrable (fun w => vechAugment (Y w)) P :=
    (vechAugment_memLp_four hY8).integrable (by norm_num)
  have hY2 : MemLp Y 2 P := hY8.mono_exponent (by norm_num)
  ext r s
  simp only [vechCov,Matrix.of_apply,covMatrix,← (vechSecond r s).integral_comp_comm hY,
    vechSecond_augment,vechFirst_population hY]
  rw [covariance_eq_sub (hY2.eval_piLp r) (hY2.eval_piLp s)]
  rw [eval_integral_piLp (hY2.integrable (by norm_num)).eval_piLp r,
    eval_integral_piLp (hY2.integrable (by norm_num)).eval_piLp s]
  rfl

private theorem vechFirst_sample {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (w : Ω) :
    vechFirst ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vechAugment (g (X i w))) =
      pluginSampleMean g X n w := by
  simp only [map_smul,map_sum,vechFirst_augment,pluginSampleMean]

private theorem vechCov_sample {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) {n : ℕ} (hn : 0 < n) (w : Ω) :
    pluginSampleCov g X n w = ((n : ℝ) * ((n : ℝ) - 1)⁻¹) •
      vechCov ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vechAugment (g (X i w))) := by
  let θ := pluginSampleMean g X n w
  let Z : ℕ → EuclideanSpace ℝ (Fin ℓ) := fun i => g (X i w)
  have hN : (n : ℝ) ≠ 0 := by positivity
  have hSum (r : Fin ℓ) : ∑ i ∈ Finset.range n, Z i r = (n : ℝ) * θ r := by
    calc
      _ = (∑ i ∈ Finset.range n, Z i) r :=
        (map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin ℓ => ℝ) r) Z _).symm
      _ = _ := by
        change _ = (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z i) r)
        rw [← mul_assoc,mul_inv_cancel₀ hN,one_mul]
  ext r s
  simp only [vechCov,pluginSampleCov,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    map_smul,map_sum,vechSecond_augment]
  change ((n : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.range n, (Z i r - θ r) * (Z i s - θ s) =
    ((n : ℝ) * ((n : ℝ) - 1)⁻¹) *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i r * Z i s - θ r * θ s)
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,hSum]
  have hCancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN
  nlinarith only [congrArg (fun b : ℝ => b * ((n : ℝ) - 1)⁻¹ *
    (∑ i ∈ Finset.range n, Z i r * Z i s)) hCancel]

/-- PSE Theorem 9.12. The variance used in the studentizing map of the augmented
sample moments, before the divisor adjustment. -/
def vechStudentizingVariance {ℓ : ℕ}
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)) (z : VechSpace ℓ) : ℝ :=
  let A := clmToMatrix (fderiv ℝ h (vechFirst z))
  (A * vechCov z * Aᵀ) 0 0

/-- PSE Theorem 9.12. Smooth map of the augmented moments with denominator using divisor $n$. -/
def vechStudentizingMap {ℓ : ℕ}
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin ℓ)) (z : VechSpace ℓ) : ℝ :=
  (h (vechFirst z) 0 - h θ 0) / Real.sqrt (vechStudentizingVariance h z)

private theorem vechStudentizingVariance_eq_population {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m ℓ : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemLp (fun w => g (X 0 w)) 8 P)
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)) :
    vechStudentizingVariance h (∫ w, vechAugment (g (X 0 w)) ∂P) =
      asympCov g (fderiv ℝ h (∫ w, g (X 0 w) ∂P)) X P 0 0 := by
  simp only [vechStudentizingVariance,vechCov_population hY,
    vechFirst_population ((vechAugment_memLp_four hY).integrable (by norm_num)),asympCov]

private theorem vechStudentizingVariance_contDiffAt {ℓ : ℕ}
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)} {z : VechSpace ℓ}
    (hh : ContDiffAt ℝ 5 h (vechFirst z)) :
    ContDiffAt ℝ 4 (vechStudentizingVariance h) z := by
  have J (r : Fin ℓ) :
      ContDiffAt ℝ 4 (fun y : VechSpace ℓ => clmToMatrix (fderiv ℝ h (vechFirst y)) 0 r) z := by
    have hD : ContDiffAt ℝ 4 (fderiv ℝ h) (vechFirst z) := hh.fderiv_right (by norm_num)
    simp only [clmToMatrix_apply]
    exact (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contDiff.contDiffAt.comp z
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single r 1)).contDiff.contDiffAt.comp z
        (hD.comp z vechFirst.contDiff.contDiffAt))
  have V (r s : Fin ℓ) : ContDiffAt ℝ 4 (fun y : VechSpace ℓ => vechCov y r s) z := by
    change ContDiffAt ℝ 4 (fun y : VechSpace ℓ =>
      vechSecond r s y - vechFirst y r * vechFirst y s) z
    exact (vechSecond r s).contDiff.contDiffAt.sub
      (((PiLp.proj 2 (fun _ : Fin ℓ => ℝ) r).contDiff.contDiffAt.comp z
        vechFirst.contDiff.contDiffAt).mul
      ((PiLp.proj 2 (fun _ : Fin ℓ => ℝ) s).contDiff.contDiffAt.comp z
        vechFirst.contDiff.contDiffAt))
  change ContDiffAt ℝ 4 (fun y => vechStudentizingVariance h y) z
  simp only [vechStudentizingVariance,Matrix.mul_apply,Matrix.transpose_apply]
  apply ContDiffAt.sum
  intro s _
  apply ContDiffAt.mul _ (J s)
  apply ContDiffAt.sum
  intro r _
  exact (J r).mul (V r s)

private theorem vechStudentizingMap_at_center {ℓ : ℕ}
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)} {z : VechSpace ℓ}
    (hh : ContDiffAt ℝ 5 h (vechFirst z)) (hV : 0 < vechStudentizingVariance h z) :
    ContDiffAt ℝ 4 (vechStudentizingMap h (vechFirst z)) z ∧
      vechStudentizingMap h (vechFirst z) z = 0 ∧
      ∀ y : VechSpace ℓ,
        fderiv ℝ (vechStudentizingMap h (vechFirst z)) z y =
          fderiv ℝ h (vechFirst z) (vechFirst y) 0 / Real.sqrt (vechStudentizingVariance h z) := by
  let A : VechSpace ℓ → ℝ := fun y => h (vechFirst y) 0 - h (vechFirst z) 0
  let B : VechSpace ℓ → ℝ := fun y => Real.sqrt (vechStudentizingVariance h y)
  let q : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) 0
  have hA : ContDiffAt ℝ 4 A z :=
    (q.contDiff.contDiffAt.comp z
      ((hh.of_le (by norm_num)).comp z vechFirst.contDiff.contDiffAt)).sub contDiffAt_const
  have hB : ContDiffAt ℝ 4 B z := (vechStudentizingVariance_contDiffAt hh).sqrt hV.ne'
  have hB₀ : B z ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  refine ⟨hA.div hB hB₀, by simp [vechStudentizingMap], fun y => ?_⟩
  have hhDeriv := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hAD : HasFDerivAt A (q.comp ((fderiv ℝ h (vechFirst z)).comp vechFirst)) z :=
    (q.hasFDerivAt.comp z (hhDeriv.comp z vechFirst.hasFDerivAt)).sub_const _
  have hBD := (hB.differentiableAt (by norm_num)).hasFDerivAt
  have hFD := hAD.mul ((hasDerivAt_inv hB₀).comp_hasFDerivAt z hBD)
  have he : vechStudentizingMap h (vechFirst z) = A * ((fun t : ℝ => t⁻¹) ∘ B) := by
    funext t
    exact div_eq_mul_inv _ _
  rw [he,hFD.fderiv]
  simp [A,B,q,div_eq_mul_inv,mul_comm]

/-- PSE Theorem 9.12. The studentizing map is smooth at the augmented population
mean, vanishes there, and has a first derivative involving only the original coordinates. -/
theorem vechStudentizingMap_inputs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m ℓ : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemLp (fun w => g (X 0 w)) 8 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)}
    (hh : ContDiffAt ℝ 5 h (∫ w, g (X 0 w) ∂P))
    (hV : 0 < asympCov g (fderiv ℝ h (∫ w, g (X 0 w) ∂P)) X P 0 0) :
    let μ := ∫ w, vechAugment (g (X 0 w)) ∂P
    let θ := ∫ w, g (X 0 w) ∂P
    ContDiffAt ℝ 4 (vechStudentizingMap h θ) μ ∧ vechStudentizingMap h θ μ = 0 ∧
      ∀ w, fderiv ℝ (vechStudentizingMap h θ) μ (vechAugment (g (X 0 w)) - μ) =
        fderiv ℝ h θ (g (X 0 w) - θ) 0 /
          Real.sqrt (asympCov g (fderiv ℝ h θ) X P 0 0) := by
  intro μ θ
  have hμ : vechFirst μ = θ :=
    vechFirst_population ((vechAugment_memLp_four hY).integrable (by norm_num))
  have hv : vechStudentizingVariance h μ = asympCov g (fderiv ℝ h θ) X P 0 0 :=
    vechStudentizingVariance_eq_population hY h
  obtain ⟨hD,hZero,hDeriv⟩ := vechStudentizingMap_at_center
    (by rw [hμ]; exact hh) (by rw [hv]; exact hV)
  rw [hμ,hv] at hDeriv
  rw [hμ] at hD hZero
  refine ⟨hD,hZero,fun w => ?_⟩
  rw [hDeriv,map_sub,vechFirst_augment,hμ]

/-- PSE Theorem 9.12. The adjusted sample statistic equals the studentizing map of
the raw moments with the divisor correction, pointwise even for zero fitted variance. -/
theorem vechStudentizingMap_sample {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1))
    (θ : EuclideanSpace ℝ (Fin ℓ)) {n : ℕ} (hn : 1 < n) (w : Ω) :
    (Real.sqrt (n : ℝ) * vechStudentizingMap h θ
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vechAugment (g (X i w)))) /
      (Real.sqrt (1 - (n : ℝ)⁻¹))⁻¹ =
    Real.sqrt (n : ℝ) * (h (pluginSampleMean g X n w) 0 - h θ 0) /
      Real.sqrt (pluginAsympCov g h X n w 0 0) := by
  let z := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vechAugment (g (X i w))
  let b := (n : ℝ) * ((n : ℝ) - 1)⁻¹
  have hb : b = (1 - (n : ℝ)⁻¹)⁻¹ := by
    have hN : 1 < (n : ℝ) := by exact_mod_cast hn
    have hN₀ : (n : ℝ) ≠ 0 := by positivity
    have hN₁ : (n : ℝ) - 1 ≠ 0 := by linarith
    have hN₂ : 1 - (n : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)).ne'
    dsimp [b]
    field_simp
  have hV : pluginAsympCov g h X n w 0 0 = b * vechStudentizingVariance h z := by
    rw [pluginAsympCov,pluginTransposedJacobian,Matrix.transpose_transpose,
      vechCov_sample g X (by omega : 0 < n) w]
    let A := clmToMatrix (fderiv ℝ h (pluginSampleMean g X n w))
    change (A * (b • vechCov z) * Aᵀ) 0 0 = _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    simp only [Matrix.smul_apply,smul_eq_mul,vechStudentizingVariance,vechFirst_sample,
      z,A]
  change (Real.sqrt (n : ℝ) * vechStudentizingMap h θ z) /
    (Real.sqrt (1 - (n : ℝ)⁻¹))⁻¹ = _
  rw [hV,hb,Real.sqrt_mul (inv_nonneg.mpr (by
    have hN : 1 < (n : ℝ) := by exact_mod_cast hn
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)).le)),Real.sqrt_inv]
  dsimp only [vechStudentizingMap]
  rw [show vechFirst z = pluginSampleMean g X n w from vechFirst_sample g X n w]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

end Hansen_PSE.Ch09
