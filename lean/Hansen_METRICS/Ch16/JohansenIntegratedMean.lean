import Hansen_METRICS.Ch16.ForwardSumExtensions
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Integrated sample means at the smaller Gram perturbation scale. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A path sequence with a weak limit has a negligible uniform norm
after multiplication by a deterministic vanishing positive factor. -/
theorem johansen_vanishing_scale_path_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (UnitPath d)} [IsProbabilityMeasure ν]
    {p : ℕ → Ω → UnitPath d} (hp : WeakConvergesOuter (fun _ => P) p ν)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => a n*‖p n ω‖) atTop (fun _ => 0) := by
  have hA : TendstoInMeasure P (fun n (_ : Ω) => a n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all P fun _ => ha)
  let embed (w : UnitPath d) := (w,(0:ℝ))
  let f (z : UnitPath d × ℝ) := z.2*‖z.1‖
  have hf : Continuous f := continuous_snd.mul continuous_fst.norm
  have h := (forward_append_inMeasure hp hA).continuous_comp hf
  change WeakConvergesOuter (fun _ => P) (fun n ω => a n*‖p n ω‖) ((ν.map embed).map f) at h
  have hEmbed : Measurable embed := measurable_id.prodMk measurable_const
  rw [Measure.map_map hf.measurable hEmbed,
    show f ∘ embed = fun _ => 0 by funext w; simp [f,embed],
    Measure.map_const,measure_univ,one_smul] at h
  exact forward_tendstoInMeasure_of_outer_dirac h

/-- ECON Theorem 16.22. The sum of the integrated design at scale n⁻² vanishes. This is the
scale at which an arbitrary initial level enters the integrated Gram. -/
theorem johansen_walk_gram_mean_negligible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (e : VectorSeries Ω m)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν) (i : Fin m) :
    TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i)
      atTop (fun _ => 0) := by
  let c (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  have hc : Tendsto c atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := johansen_vanishing_scale_path_norm hF hc
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply measure_mono
  intro ω hω
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hC : 0 ≤ c n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcc : c n*c n = (n:ℝ)⁻¹ := by
    rw [← pow_two,show c n = (Real.sqrt (n:ℝ))⁻¹ by rfl,inv_pow,Real.sq_sqrt hN.le]
  have he : ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i =
      c n*((n:ℝ)⁻¹ * ∑ t : Fin n, normalizedPartialSumPath e n ω (unitTimeGrid n t.castSucc,i)) := by
    simp only [normalizedPartialSumPath,seriesStepPath,seriesGridIndex_unitTimeGrid,
      Fin.val_castSucc,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
    change (n:ℝ)⁻¹ ^ 2 * ∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i =
      c n*((n:ℝ)⁻¹ * ∑ t : Fin n, c n*(vectorPartialSum e t.val ω).ofLp i)
    rw [← Finset.mul_sum,← hcc]
    ring
  simp only [Set.mem_ofPred_eq,dist_zero_right,Real.norm_eq_abs,he] at hω ⊢
  have hBound : |c n*((n:ℝ)⁻¹ * ∑ t : Fin n,
      normalizedPartialSumPath e n ω (unitTimeGrid n t.castSucc,i))| ≤
      c n*‖normalizedPartialSumPath e n ω‖ := by
    rw [abs_mul,abs_of_nonneg hC,abs_mul,abs_of_pos (inv_pos.mpr hN)]
    apply mul_le_mul_of_nonneg_left _ hC
    calc
      _ ≤ (n:ℝ)⁻¹ * ∑ t : Fin n,
          |normalizedPartialSumPath e n ω (unitTimeGrid n t.castSucc,i)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)
      _ ≤ (n:ℝ)⁻¹ * ∑ _ : Fin n, ‖normalizedPartialSumPath e n ω‖ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => by
          simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero
            (normalizedPartialSumPath e n ω) (unitTimeGrid n t.castSucc,i)) (inv_nonneg.mpr hN.le)
      _ = _ := by simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]
  exact hω.trans (hBound.trans (le_abs_self _))

end Hansen_METRICS.Ch16
