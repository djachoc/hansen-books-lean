import Hansen_METRICS.Ch16.JohansenAffineMixedTightness
import Hansen_METRICS.Ch16.JohansenObservedMeans
import Hansen_METRICS.Ch16.ADFLagTransfer

/-! The level offset leaves restricted-intercept mixed moments tight. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Adding a random fixed initial level to the walk leaves its stationary
mixed block tight when the stationary sample means are tight. -/
theorem johansen_fixed_shift_mixed_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s d : ℕ}
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (u : Ω → Fin d → ℝ) (hu : ∀ i, AEMeasurable (fun ω => u ω i) P)
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j))
    (hM : ∀ j, ADFBoundedInProb P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, W n ω t j)) :
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      let X' : Matrix (Fin n) (Fin d) ℝ := fun t k => X n ω t k+u ω k
      ((n:ℝ)⁻¹ • (X'ᵀ*W n ω)) i j) := by
  intro i j
  let v := (hu i).mk (fun ω => u ω i)
  have hv : ADFBoundedInProb P (fun (_ : ℕ) ω => v ω) :=
    adf_boundedInProb_fixed (hu i).measurable_mk
  have hU : ADFBoundedInProb P (fun (_ : ℕ) ω => u ω i) := by
    apply hv.mono
    apply Eventually.of_forall
    intro n
    filter_upwards [(hu i).ae_eq_mk] with ω hω
    rw [show u ω i = v ω from hω]
  apply ((hK i j).add (hU.mul (hM j))).mono
  apply Eventually.of_forall
  intro n
  apply ae_of_all
  intro ω
  apply le_of_eq
  apply congrArg abs
  change (n:ℝ)⁻¹*(∑ t : Fin n,(X n ω t i+u ω i)*W n ω t j) =
    (n:ℝ)⁻¹*(∑ t : Fin n,X n ω t i*W n ω t j)+u ω i*((n:ℝ)⁻¹*∑ t : Fin n,W n ω t j)
  simp only [add_mul,sum_add_distrib,← mul_sum]
  ring

/-- ECON Theorem 16.22. Appending the restricted intercept at its integrated scale preserves
vanishing of the normalized sample means at the Gram scale. -/
theorem johansen_restricted_intercept_gram_mean_negligible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} (e : VectorSeries Ω m)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    (A : Matrix (Fin d) (Fin m) ℝ) :
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ :=
      fun t j => (A *ᵥ (vectorPartialSum e t.val ω).ofLp) j
    let Z (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => Real.sqrt (n:ℝ)
    let Y (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ :=
      (Matrix.fromCols (X n ω) (Z n)).submatrix id finSumFinEquiv.symm
    ∀ i, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, Y n ω t i)
      atTop (fun _ => 0) := by
  intro X Z Y i
  let f : (Fin d ⊕ Fin 1) ≃ Fin (d+1) := finSumFinEquiv
  obtain ⟨i,rfl⟩ := f.surjective i
  cases i with
  | inl i =>
    have hY (n : ℕ) (ω : Ω) (t : Fin n) : Y n ω t (f (Sum.inl i)) = X n ω t i := by
      simp only [Y,Matrix.submatrix_apply,id_eq,f,Equiv.symm_apply_apply,Matrix.fromCols_apply_inl]
    simpa only [hY,X] using johansen_projected_walk_gram_mean_negligible e hF A i
  | inr i =>
    have hY (n : ℕ) (ω : Ω) (t : Fin n) : Y n ω t (f (Sum.inr i)) = Real.sqrt (n:ℝ) := by
      change (Matrix.fromCols (X n ω) (Z n)) t (f.symm (f (Sum.inr i))) = Real.sqrt (n:ℝ)
      rw [f.symm_apply_apply,Matrix.fromCols_apply_inr]
    have h : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt (n:ℝ))⁻¹) atTop (fun _ => 0) :=
      adf_tendstoInMeasure_seq_zero
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    apply adf_tendstoInMeasure_zero_of_abs_le h
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ae_of_all
    intro ω
    have hN : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [hY,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc,
      ← mul_assoc (n:ℝ)⁻¹ (n:ℝ),inv_mul_cancel₀ hN,one_mul,johansen_sqrt_scale,le_refl]

end Hansen_METRICS.Ch16
