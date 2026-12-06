import Hansen_METRICS.Ch16.ADFProbabilityTools

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- The endpoint and level normalizations based on the two adjacent
sample sizes agree asymptotically. -/
theorem engleGranger_sample_ratio_tendsto_one :
    Tendsto (fun n : ℕ => (n:ℝ)*(((n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at h'
  refine h'.congr fun n => ?_
  have hn : (((n+1:ℕ):ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  change 1-(((n+1:ℕ):ℝ)⁻¹) = (n:ℝ)*(((n+1:ℕ):ℝ)⁻¹)
  field_simp [hn]
  push_cast
  ring

/-- The factor between the response variance's ADF row normalization and
the common whole-sample normalization tends to one. -/
theorem engleGranger_trimmed_sample_ratio_tendsto_one (q : ℕ → ℕ)
    (hQ : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ)/((n-q n:ℕ):ℝ))) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hTop : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.add hInv
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 1+(n:ℝ)⁻¹ = (((n+1:ℕ):ℝ)/(n:ℝ))
    rw [Nat.cast_add,Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hBot : Tendsto (fun n : ℕ => (((n-q n:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub hQ
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),hQ.eventually (Iio_mem_nhds zero_lt_one)] with n hn hqn
    have hLe : q n ≤ n := (Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hn)).mp
      (show (q n:ℝ)/n < 1 from hqn))).le
    change 1-(q n:ℝ)/n = (((n-q n:ℕ):ℝ)/(n:ℝ))
    rw [Nat.cast_sub hLe]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have h := hTop.div hBot one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (((n+1:ℕ):ℝ)/(n:ℝ))/(((n-q n:ℕ):ℝ)/(n:ℝ)) = ((n+1:ℕ):ℝ)/((n-q n:ℕ):ℝ)
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne') _ _

/-- The effective ADF sample size diverges as the lag fraction tends to zero. -/
theorem engleGranger_trimmed_sample_tendsto_atTop (q : ℕ → ℕ)
    (hQ : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n-q n) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop (2*K+1),hQ.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hN hq
  have hn : 0 < n := by omega
  have hlt := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp (show (q n:ℝ)/n<1/2 from hq)
  have he : 2*q n ≤ n := by
    exact_mod_cast (show (2:ℝ)*(q n:ℝ) ≤ (n:ℝ) by linarith)
  omega

/-- Multiplication by a deterministic factor tending to one preserves
a bounded-in-probability quantity up to a negligible error. -/
theorem engleGranger_tendstoInMeasure_one_scale_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1))
    (X : ℕ → Ω → ℝ) (hX : ADFBoundedInProb P X) :
    TendstoInMeasure P (fun n ω => a n*X n ω-X n ω) atTop (fun _ => 0) := by
  have h := ha.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [sub_self] at h
  have hA : TendstoInMeasure P (fun n (_ : Ω) => a n-1) atTop (fun _ => 0) := by
    rw [adf_tendstoInMeasure_zero_iff]
    intro ε hε η hη
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
    rw [Real.dist_eq,sub_zero] at hn
    have he : {ω : Ω | ε ≤ |a n-1|} = ∅ := by ext ω; simp [hn.not_ge]
    rw [he,measure_empty]
    exact bot_le
  have h' := adf_tendstoInMeasure_zero_mul hX hA
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl h'
  change X n ω*(a n-1) = a n*X n ω-X n ω
  ring

end Hansen_METRICS.Ch16
