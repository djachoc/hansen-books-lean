import Hansen_METRICS.Ch14.ARConsistency
import Hansen_METRICS.Ch14.OLSScoreLimit
import Hansen_METRICS.Ch14.MixingCLT

/-! # ECON Chapter 14: Autoregressive Projection under Strong Mixing -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open Hansen_PSE.Common
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace ENNReal Topology ProbabilityTheory
noncomputable section
namespace Hansen_METRICS.Ch14

private lemma half_moment_holder {r : ℝ} (hr : 0 < r) :
    ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r) (ENNReal.ofReal (r / 2)) := by
  constructor
  have hh : 0 < r / 2 := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_inv_of_pos hh,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hr.ne']
  norm_num

set_option maxHeartbeats 1300000 in
/-- ECON Theorem 14.32.
With strictly stationary ergodic outcomes and summable strong mixing
coefficients at the stated moment exponent, the autoregressive projection
has a Gaussian least-squares limit with the full long-run score covariance. -/
theorem theorem_14_32 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hErg : ErgodicProcess P Y) (hInnov : PositiveLinearInnovations P Y) (p : ℕ)
    {r : ℝ} (hr : 4 < r) (hY₀ : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l => alphaMix P Y l ^ (1 - 4 / r))) :
    let X := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let Q := Ch07.popGram P (X 0)
    let β := Ch07.projCoef P (Y 0) (X 0)
    let u := fun t ω => (Y t ω - ⟪X t ω, β⟫) • X t ω
    let Γ := fun l : ℤ => Matrix.of fun i j => cov[fun ω => u 0 ω i, fun ω => u l ω j; P]
    let V := Matrix.of fun i j => ∑' l : ℤ, Γ l i j
    (∀ i j, Summable (fun l : ℤ => |Γ l i j|)) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun n ω => Real.sqrt (n : ℝ) •
        (Ch07.olsEstimator (fun i : ℕ => Y i) (fun i : ℕ => X i) n ω - β))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (Q⁻¹ * V * Q⁻¹)) := by
  intro X Q β u Γ V
  let d := p + 1
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun v =>
    WithLp.toLp 2 (Fin.cons 1 (fun i : Fin p => v i.succ))
  have hφc : Continuous φ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => Fin.cases continuous_const (fun _ => continuous_apply _) j)
  have hφ := hφc.measurable
  let g := fun v : Fin d → ℝ => (v 0 - ⟪φ v, β⟫) • φ v
  have hg : Measurable g := ((measurable_pi_apply 0).sub (hφc.inner continuous_const).measurable).smul hφ
  let win := fun t ω (j : Fin d) => Y (t - (j : ℕ)) ω
  have hXwin (t : ℤ) (ω : Ω) : X t ω = φ (win t ω) := by
    ext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  have huwin (t : ℤ) (ω : Ω) : u t ω = g (win t ω) := by
    change (Y t ω - ⟪X t ω, β⟫) • X t ω = _
    rw [hXwin]
    simp only [g, win, Fin.val_zero, Nat.cast_zero, sub_zero]
  have hWin (t : ℤ) : Measurable (win t) := measurable_pi_iff.mpr fun j => hY.measurable _
  have hXm (t : ℤ) : Measurable (X t) := by
    rw [funext (hXwin t)]
    exact hφ.comp (hWin t)
  have hu (t : ℤ) : Measurable (u t) := by
    rw [funext (huwin t)]
    exact hg.comp (hWin t)
  have hus : StrictlyStationary P u := by
    let select : (ℕ → ℝ) → (Fin d → ℝ) := fun v j => v (j : ℕ)
    let f := g ∘ select
    have hsel : Measurable select := measurable_pi_iff.mpr fun (j : Fin d) => measurable_pi_apply (j : ℕ)
    have hf : Measurable f := hg.comp hsel
    have hEq : (fun t ω => f (fun j : ℕ => Y (t - j) ω)) = u := by
      funext t ω
      exact (huwin t ω).symm
    rw [← hEq]
    exact theorem_14_2 hY.measurable hErg.toMeasurePreserving hf
  have hra : 0 < 1 - 4 / r := by
    have h : 4 / r < 1 := (div_lt_one (by linarith : 0 < r)).mpr hr
    linarith
  have huMix : Summable (fun l => alphaMix P u l ^ (1 - 2 / (r / 2))) := by
    have hep : 1 - 2 / (r / 2) = 1 - 4 / r := by ring
    rw [hep]
    have h := (theorem_14_12 Y hg).2.1 _ hra hMix
    rwa [show (fun t ω => g (win t ω)) = u from funext fun t => funext fun ω => (huwin t ω).symm] at h
  have hYlp (t : ℤ) : MemLp (Y t) (ENNReal.ofReal r) P :=
    (strictlyStationary_identDistrib hY.measurable hErg.toMeasurePreserving t).memLp_iff.mpr hY₀
  have hXlp (t : ℤ) : MemLp (X t) (ENNReal.ofReal r) P := by
    apply memLp_piLp_iff.mpr
    intro j
    exact Fin.cases (memLp_const 1) (fun _ => hYlp _) j
  let _ := half_moment_holder (by linarith : 0 < r)
  have hUlp : MemLp (u 0) (ENNReal.ofReal (r / 2)) P :=
    ((hYlp 0).sub ((hXlp 0).inner_const β)).smul (hXlp 0)
  have hX₂ : MemLp (X 0) 2 P := (hXlp 0).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ r))
  have hQ : Q.PosDef := (theorem_14_27 hY hInnov p 0).1
  have hMean : (∫ ω, u 0 ω ∂P) = 0 := by
    have h := Ch07.popCross_obsError_eq_zero (Y := fun n : ℕ => Y n) (X := fun n : ℕ => X n)
      (hY.memLp 0) hX₂ hQ
    ext j
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 _ j
    have hU₁ := hUlp.integrable (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ r / 2))
    change L (∫ ω, u 0 ω ∂P) = 0
    rw [← L.integral_comp_comm hU₁]
    change (∫ ω, u 0 ω j ∂P) = 0
    simpa only [Ch07.popCross, Ch07.obsError, u, β, Int.natCast_zero, PiLp.smul_apply,
      PiLp.zero_apply, WithLp.ofLp_toLp, smul_eq_mul, mul_comm] using congrFun (congrArg WithLp.ofLp h) j
  have hCov := result_14_13_of_mixing hu hus (by linarith : 2 < r / 2) hUlp huMix
  have hV : V.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCov.2
    (Eventually.of_forall fun n =>
      covMatrix_posSemidef ((memLp_finsetSum (Finset.range n) (fun i _ =>
        ((strictlyStationary_identDistrib hu hus (i : ℤ)).memLp_iff.mpr hUlp).mono_exponent
          (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ r / 2)))).const_smul
          (Real.sqrt (n : ℝ))⁻¹))
  have hScore := theorem_14_15 hu hus hMean (by linarith : 2 < r / 2) hUlp huMix
  refine ⟨hScore.1, ols_limit_of_score_limit hY.measurable hXm β hQ hV
    (theorem_14_29 hY hErg hInnov p).1 hScore.2⟩

end Hansen_METRICS.Ch14
