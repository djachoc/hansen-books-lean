import Hansen_METRICS.Ch16.TimeSeriesModels
import Hansen_METRICS.Ch16.WoldRepresentation
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Sample consequences of summable forward L² transients. -/

noncomputable section

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A summable forward L² transient has absolutely summable sample paths
almost surely. -/
theorem granger_forward_transient_summable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (U : ℕ → TimeSeriesL2 P m) (hU : Summable (fun n => ‖U n‖)) :
    ∀ᵐ ω ∂P, Summable (fun n => ‖U n ω‖) := by
  have hN := tsum_enorm_ne_top_iff_summable_norm.mpr hU
  apply summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
  simpa only [Lp.enorm_def] using hN

/-- ECON Theorem 16.22. A summable forward L² transient makes no contribution to the
sample second moments per observation. -/
theorem granger_forward_transient_average_norm_sq_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (U : ℕ → TimeSeriesL2 P m) (hU : Summable (fun n => ‖U n‖)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, ‖U j ω‖^2) atTop (𝓝 0) := by
  filter_upwards [granger_forward_transient_summable_ae U hU] with ω hω
  let a (j : ℕ) := ‖U j ω‖
  let C := ∑' j, a j
  have hBound (j : ℕ) : a j ≤ C := hω.le_tsum j (fun _ _ => norm_nonneg _)
  have hPos (j : ℕ) : 0 ≤ a j := norm_nonneg _
  have hsq : Summable (fun j => a j ^ 2) := by
    apply (hω.mul_left C).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro j
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hBound j) (hPos j)
  let D := ∑' j, a j ^ 2
  have hSum (n : ℕ) : (∑ j ∈ range n, a j ^ 2) ≤ D :=
    hsq.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hT : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * D) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const D
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
  · exact fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ => sq_nonneg _)
  · exact fun n => mul_le_mul_of_nonneg_left (hSum n) (inv_nonneg.mpr (Nat.cast_nonneg n))

set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.22. A summable L² transient crossed with any uniformly L²-bounded sequence
makes no contribution to the per-observation sample cross moment. -/
theorem granger_forward_transient_cross_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} (U : ℕ → TimeSeriesL2 P m) (V : ℕ → TimeSeriesL2 P d)
    (hU : Summable (fun n => ‖U n‖)) {b : ℝ} (hb : 0 ≤ b) (hV : ∀ n, ‖V n‖ ≤ b) :
    ∀ᵐ ω ∂P, ∀ i : Fin m, ∀ j : Fin d,
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ range n,
        (U k ω).ofLp i * (V k ω).ofLp j) atTop (𝓝 0) := by
  let D (k : ℕ) (ω : Ω) := ‖U k ω‖ * ‖V k ω‖
  have hInt (k : ℕ) : Integrable (D k) P :=
    ((Lp.memLp (U k)).norm).integrable_mul ((Lp.memLp (V k)).norm)
  have hL2 {r : ℕ} (f : TimeSeriesL2 P r) :
      (∫ ω, ‖f ω‖ ^ (2:ℝ) ∂P) ^ (1/(2:ℝ)) = ‖f‖ := by
    rw [Lp.norm_def,toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)]
    norm_num [one_div]
  have hL (k : ℕ) : eLpNorm (D k) 1 P ≤ ENNReal.ofReal (‖U k‖ * b) := by
    have hH : (∫ ω, D k ω ∂P) ≤ ‖U k‖ * ‖V k‖ := by
      have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
      have hu : MemLp (fun ω => ‖U k ω‖) (ENNReal.ofReal (2:ℝ)) P := by
        simpa using ((Lp.memLp (U k)).norm)
      have hv : MemLp (fun ω => ‖V k ω‖) (ENNReal.ofReal (2:ℝ)) P := by
        simpa using ((Lp.memLp (V k)).norm)
      simpa only [D,Real.norm_of_nonneg (norm_nonneg _),hL2] using integral_mul_norm_le_Lp_mul_Lq hp hu hv
    rw [← ofReal_lpNorm ((memLp_one_iff_integrable).2 (hInt k)),
      lpNorm_one_eq_integral_norm (hInt k).aestronglyMeasurable]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ∫ ω, D k ω ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖U k‖ * ‖V k‖ := hH
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV k) (norm_nonneg _)
  have hS : ∀ᵐ ω ∂P, Summable (fun n => ‖D n ω‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hL)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (norm_nonneg _) hb)
      (hU.mul_right b)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hS] with ω hω i j
  let c := ∑' k, ‖D k ω‖
  have hc (n : ℕ) : (∑ k ∈ range n, ‖D k ω‖) ≤ c :=
    hω.sum_le_tsum _ fun _ _ => norm_nonneg _
  have hT : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * c) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const c
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ => norm_nonneg _)
  intro n
  have hn : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  change ‖(n:ℝ)⁻¹ * ∑ k ∈ range n, (U k ω).ofLp i * (V k ω).ofLp j‖ ≤ (n:ℝ)⁻¹*c
  rw [norm_mul,Real.norm_of_nonneg hn]
  apply mul_le_mul_of_nonneg_left _ hn
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun k (_ : k ∈ range n) => ?_).trans (hc n)
  simp only [D,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (PiLp.norm_apply_le (U k ω) i) (PiLp.norm_apply_le (V k ω) j)
    (norm_nonneg _) (norm_nonneg _)

end Hansen_METRICS.Ch16
