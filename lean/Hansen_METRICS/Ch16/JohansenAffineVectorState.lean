import Hansen_METRICS.Ch16.JohansenAffineWeightedState
import Hansen_METRICS.Ch16.JohansenCausalHistoryStationarity
import Hansen_METRICS.Ch16.JohansenTransientMoments

/-! Affine score weights in the multivariate stationary design. -/

noncomputable section

open Matrix Finset MeasureTheory Filter ProbabilityTheory
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Every coordinate of the affine-weighted causal BN state is bounded
in probability at the square-root scale under second moments alone. -/
theorem johansen_affine_vector_bn_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (S : VectorSeries Ω d)
    (psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hpsi : Measurable psi)
    (hPsi₂ : ∀ t : ℤ, MemLp (fun ω => psi (fun k : ℕ => e (t-k) ω)) 2 P)
    (K : Matrix (Fin d) (Fin m) ℝ)
    (hBN : ∀ t : ℤ, ∀ᵐ ω ∂P,
      (S t ω).ofLp = K *ᵥ (e t ω).ofLp +
        (psi (fun k : ℕ => e (t-k) ω)).ofLp - (psi (fun k : ℕ => e (t-1-k) ω)).ofLp)
    (s : ℤ) (a b : ℝ) (j : Fin d) :
    ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ i ∈ range n, (a+b*((i:ℝ)/(n:ℝ)))*(S (s+i) ω).ofLp j) := by
  let A : Matrix (Fin 1) (Fin m) ℝ := fun _ i => K j i
  let ε (t : ℤ) (ω : Ω) := (K *ᵥ (e t ω).ofLp) j
  have he : (fun t ω => (Matrix.toEuclideanLin A).toContinuousLinearMap (e t ω)) =
      scalarAsVector ε := by
    funext t ω
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hε : StationaryErgodicMDS P (scalarAsVector ε) F := by
    rw [← he]
    exact johansen_linear_stationary_mds hM A
  let V (i : ℕ) (ω : Ω) := (psi (fun k : ℕ => e (s+(i:ℤ)-1-k) ω)).ofLp j
  have hV₂ (i : ℕ) : MemLp (V i) 2 P :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).comp_memLp' (hPsi₂ (s+(i:ℤ)-1))
  let V₀ (ω : Ω) := (psi (fun k : ℕ => e (0-(k:ℤ)) ω)).ofLp j
  have hV (i : ℕ) : (∫ ω, (V i ω)^2 ∂P) ≤ ∫ ω, (V₀ ω)^2 ∂P := by
    have h := johansen_causal_history_identDistrib e hM.measurable hM.ergodic psi hpsi (s+(i:ℤ)-1)
    have hF : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (x.ofLp j)^2) :=
      (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.pow_const 2
    exact (h.comp hF).integral_eq.le
  have hFormula (i : ℕ) :
      (fun ω => (S (s+i) ω).ofLp j) =ᵐ[P] fun ω => ε (s+i) ω+V (i+1) ω-V i ω := by
    filter_upwards [hBN (s+i)] with ω hw
    have heq : ∀ k : ℕ, s+((i+1:ℕ):ℤ)-1-k = s+(i:ℤ)-k := by intro k; push_cast; omega
    simpa only [ε,V,Pi.add_apply,Pi.sub_apply,heq] using congrFun hw j
  exact johansen_affine_bn_state_sum_bounded hε s (fun i ω => (S (s+i) ω).ofLp j) V hFormula hV₂ hV a b

/-- ECON Theorem 16.22. A forward summable L² error remains negligible for affine-weighted
stationary columns at the square-root scale. -/
theorem johansen_affine_transient_sum_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ} (R : ℕ → TimeSeriesL2 P d)
    (hR : Summable (fun i => ‖R i‖)) (a b : ℝ) (j : Fin d) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ i ∈ range n, (a+b*((i:ℝ)/(n:ℝ)))*(R i ω).ofLp j) atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply AEMeasurable.aestronglyMeasurable
    apply AEMeasurable.const_mul
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (R i)).aemeasurable).const_mul _
  · filter_upwards [granger_forward_transient_summable_ae R hR] with ω hω
    let c (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
    let C := (|a|+|b|)*(∑' i, ‖R i ω‖)
    have hc : Tendsto c atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hLt : Tendsto (fun n => c n*C) atTop (𝓝 0) := by
      simpa only [zero_mul] using hc.mul tendsto_const_nhds
    have hBound : ∀ᶠ n in atTop, |c n*∑ i ∈ range n, (a+b*((i:ℝ)/(n:ℝ)))*(R i ω).ofLp j| ≤ c n*C := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
      have hC : 0 ≤ c n := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have h_i (i : ℕ) (hi : i ∈ range n) : |a+b*((i:ℝ)/(n:ℝ))| ≤ |a|+|b| := by
        have hr : 0 ≤ (i:ℝ)/(n:ℝ) := div_nonneg (Nat.cast_nonneg _) hn'.le
        have hS : (i:ℝ)/(n:ℝ) ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr (mem_range.mp hi).le)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg hr]
        exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg b) hS) |a|
      rw [abs_mul,abs_of_nonneg hC]
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ ∑ i ∈ range n, |(a+b*((i:ℝ)/(n:ℝ)))*(R i ω).ofLp j| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le (range n)
            (fun i => (a+b*((i:ℝ)/(n:ℝ)))*(R i ω).ofLp j)
        _ ≤ ∑ i ∈ range n, (|a|+|b|)*‖R i ω‖ := by
          apply sum_le_sum
          intro i hi
          rw [abs_mul]
          exact mul_le_mul (h_i i hi) (PiLp.norm_apply_le (R i ω) j)
            (abs_nonneg _) (by positivity)
        _ ≤ C := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hω.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (by positivity)
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLt
      (.of_forall fun _ => norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hBound)

end Hansen_METRICS.Ch16
