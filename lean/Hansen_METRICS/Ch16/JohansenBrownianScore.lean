import Hansen_METRICS.Ch16.VectorAutoregression
import Hansen_METRICS.Ch16.ForwardSumExtensions
import Hansen_METRICS.Ch16.PathGridReadout
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Filter Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Hansen_METRICS.Ch16

private def startTime : UnitTime := ⟨0, by norm_num [UnitTime]⟩

private def endTime : UnitTime := ⟨1, by norm_num [UnitTime]⟩

private def terminalIncrement {d : ℕ} (p : UnitPath d) (j : Fin d) : ℝ :=
  p (endTime, j) - p (startTime, j)

private def timeMean {d : ℕ} (p : UnitPath d) (j : Fin d) : ℝ :=
  (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j

private def centeredTimeGridScore {d : ℕ} (n : ℕ) (p : UnitPath d) (j : Fin d) : ℝ :=
  ∑ i : Fin n, ((unitTimeGrid n i.castSucc : ℝ) - 1 / 2) *
    (p (unitTimeGrid n i.succ, j) - p (unitTimeGrid n i.castSucc, j))

private def centeredTimeScore {d : ℕ} (p : UnitPath d) (j : Fin d) : ℝ :=
  (p (endTime, j) + p (startTime, j)) / 2 - timeMean p j

private theorem unitGrid_from_levelGrid (n : ℕ) (i : Fin (n+1)) :
    unitTimeGrid n i = levelGridTime n i.val := by
  apply Subtype.ext
  simp only [unitTimeGrid, levelGridTime, min_eq_right (Nat.le_of_lt_succ i.isLt)]

private theorem levelGrid_zero (n : ℕ) : levelGridTime n 0 = startTime := by
  apply Subtype.ext
  simp [levelGridTime, startTime]

private theorem levelGrid_final {n : ℕ} (hn : 0 < n) : levelGridTime n n = endTime := by
  apply Subtype.ext
  simpa [levelGridTime, endTime] using (div_self (ne_of_gt (Nat.cast_pos.mpr hn : 0 < (n : ℝ))))

private theorem grid_delta_sum {d n : ℕ} (hn : 0 < n) (p : UnitPath d) (j : Fin d) :
    (∑ i : Fin n, (p (unitTimeGrid n i.succ, j) - p (unitTimeGrid n i.castSucc, j))) =
      terminalIncrement p j := by
  simp only [unitGrid_from_levelGrid, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      p (levelGridTime n (k+1), j) - p (levelGridTime n k, j)),
    Finset.sum_range_sub (fun k => p (levelGridTime n k, j)) n,
    levelGrid_zero, levelGrid_final hn]
  rfl

private theorem sum_index_mul_delta (q : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ) * (q (i+1) - q i)) =
      (n : ℝ) * q n - ∑ i ∈ Finset.range n, q (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem centeredTimeGridScore_eq {d n : ℕ} (hn : 0 < n) (p : UnitPath d) (j : Fin d) :
    centeredTimeGridScore n p j =
      (p (endTime, j) + p (startTime, j)) / 2 -
        (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j := by
  let q (i : ℕ) := p (levelGridTime n i, j)
  have hN : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hterm := grid_delta_sum hn p j
  have hscope : (∑ i ∈ Finset.range n, (q (i+1) - q i)) = terminalIncrement p j := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => q (i+1) - q i)]
    simpa only [unitGrid_from_levelGrid, Fin.val_succ, Fin.val_castSucc, q] using hterm
  have hq : q n = p (endTime, j) := by simp only [q, levelGrid_final hn]
  have hGrid : (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, q (i.val+1) := by
    change (n : ℝ)⁻¹ * (∑ i : Fin n, 1 * q (0+i.val+1)) = _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [one_mul]
    exact congrArg q (by omega)
  rw [hGrid]
  unfold centeredTimeGridScore
  simp only [unitGrid_from_levelGrid, Fin.val_succ, Fin.val_castSucc]
  have htime (i : Fin n) : (levelGridTime n i.val : ℝ) = (i.val : ℝ) / n := by
    simp [levelGridTime]
  simp_rw [htime]
  change (∑ i : Fin n, (((i.val : ℝ) / n) - 1 / 2) * (q (i.val+1) - q i.val)) =
    (p (endTime, j) + p (startTime, j)) / 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, q (i.val+1)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) / n) - 1 / 2) * (q (i+1) - q i)),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => q (i+1))]
  have hrearrange (i : ℕ) :
      (((i : ℝ) / n) - 1 / 2) * (q (i+1) - q i) =
        (n : ℝ)⁻¹ * ((i : ℝ) * (q (i+1) - q i)) -
        (2 : ℝ)⁻¹ * (q (i+1) - q i) := by ring
  simp_rw [hrearrange, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_index_mul_delta,
    hscope, hq]
  unfold terminalIncrement
  change (n : ℝ)⁻¹ * ((n : ℝ) * p (endTime,j) - ∑ i ∈ Finset.range n, q (i+1)) -
      (2 : ℝ)⁻¹ * (p (endTime,j) - p (startTime,j)) =
    (p (endTime,j) + p (startTime,j)) * (2 : ℝ)⁻¹ -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, q (i+1)
  field_simp [hN]
  ring

private theorem centeredTimeGridScore_tendsto {d : ℕ} (p : UnitPath d)
    (hp : ∀ j : Fin d, Continuous (fun t : UnitTime => p (t,j))) (j : Fin d) :
    Tendsto (fun n => centeredTimeGridScore n p j) atTop (𝓝 (centeredTimeScore p j)) := by
  have hOne : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_self (ne_of_gt (Nat.cast_pos.mpr hn : 0 < (n : ℝ)))]
  have hR := weightedLevelGridReadout_tendsto (m := d) (w := fun _ => (1 : ℝ)) continuous_const
    (fun _ => 0) id id (fun _ => by simp)
    (show (0 : ℝ) ∈ UnitTime from startTime.property)
    (show (1 : ℝ) ∈ UnitTime from endTime.property)
    zero_le_one one_ne_zero (by simp)
    (by simpa using hOne) hOne p hp
  have hRj := ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d => ℝ) j).continuous.tendsto
    _).comp hR
  have hConv : Tendsto
      (fun n => (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j)
      atTop (𝓝 (timeMean p j)) := by simpa [timeMean, Function.comp_def] using hRj
  refine (tendsto_const_nhds.sub hConv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (centeredTimeGridScore_eq hn p j).symm

private def transformedGridScore {d : ℕ} (model : JohansenDeterministic) (drift : Bool)
    (p : UnitPath d) (base : Matrix (Fin d) (Fin d) ℝ) (linear : Fin d → ℝ) :
    Matrix (Fin (d + model.longColumns)) (Fin d) ℝ :=
  fun i j =>
    if hi : i.val < d then
      let row : Fin d := ⟨i.val, hi⟩
      match model with
      | .none | .restrictedIntercept => base row j
      | .intercept =>
        if drift && decide (i.val + 1 = d) then linear j
        else base row j - timeMean p row * terminalIncrement p j
      | .restrictedTrend => base row j - timeMean p row * terminalIncrement p j
    else
      match model with
      | .none | .intercept => 0
      | .restrictedIntercept => terminalIncrement p j
      | .restrictedTrend => linear j

private theorem forwardSum_demeaned_row {d n : ℕ} (hn : 0 < n) (p : UnitPath d)
    (i j : Fin d) :
    unitForwardSum n (demeanedBrownianPath p) p i j =
      unitForwardSum n p p i j - timeMean p i * terminalIncrement p j := by
  have hrow (t : UnitTime) : demeanedBrownianPath p (t,i) = p (t,i) - timeMean p i := by
    change p (t,i) - timeMean p i - (t : ℝ) * 0 = _
    ring
  simp only [unitForwardSum, hrow, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    grid_delta_sum hn p j]

/-- Coordinate formula for the Brownian regressors under each Johansen
deterministic specification. -/
theorem johansenLimitRegressor_apply {d : ℕ} (model : JohansenDeterministic) (drift : Bool)
    (p : UnitPath d) (t : UnitTime) (i : Fin (d + model.longColumns)) :
    johansenLimitRegressor model drift p (t,i) =
      if hi : i.val < d then
        match model with
        | .none | .restrictedIntercept => p (t, ⟨i.val, hi⟩)
        | .intercept =>
          if drift && decide (i.val + 1 = d) then (t : ℝ) - 1 / 2
          else demeanedBrownianPath p (t, ⟨i.val, hi⟩)
        | .restrictedTrend => demeanedBrownianPath p (t, ⟨i.val, hi⟩)
      else
        match model with
        | .none | .intercept => 0
        | .restrictedIntercept => 1
        | .restrictedTrend => (t : ℝ) - 1 / 2 := by cases model <;> rfl

private theorem johansen_forward_readout {d n : ℕ} (hn : 0 < n)
    (model : JohansenDeterministic) (drift : Bool) (p : UnitPath d) :
    unitForwardSum n (johansenLimitRegressor model drift p) p =
      transformedGridScore model drift p (unitForwardSum n p p) (centeredTimeGridScore n p) := by
  ext i j
  cases model <;>
    by_cases hi : i.val < d
  · simp only [unitForwardSum, johansenLimitRegressor_apply, transformedGridScore, dite_eq_left hi]
  · exact (hi i.isLt).elim
  · simp only [unitForwardSum, johansenLimitRegressor_apply, transformedGridScore, dite_eq_left hi]
  · simp only [transformedGridScore, dite_eq_right hi, ← grid_delta_sum hn p j,
      unitForwardSum, johansenLimitRegressor_apply, one_mul]
  · simp only [transformedGridScore, dite_eq_left hi]
    by_cases hd : (drift && decide (i.val + 1 = d)) = true
    · simp only [ite_eq_left hd, unitForwardSum, johansenLimitRegressor_apply, dite_eq_left hi,
        centeredTimeGridScore]
    · rw [ite_eq_right hd]
      rw [← forwardSum_demeaned_row hn p ⟨i.val, hi⟩ j]
      simp only [unitForwardSum, johansenLimitRegressor_apply, dite_eq_left hi, ite_eq_right hd]
  · exact (hi i.isLt).elim
  · simpa only [transformedGridScore, dite_eq_left hi, unitForwardSum, johansenLimitRegressor_apply]
      using forwardSum_demeaned_row hn p ⟨i.val, hi⟩ j
  · simp only [transformedGridScore, dite_eq_right hi, unitForwardSum, johansenLimitRegressor_apply,
      centeredTimeGridScore]

private theorem measurable_path_eval {d : ℕ} (t : UnitTime) (j : Fin d) :
    Measurable (fun p : UnitPath d => p (t,j)) :=
  (lp.evalCLM ℝ (fun _ : UnitTime × Fin d => ℝ) ∞ (t,j)).continuous.measurable

private theorem continuous_transformedGridScore {d : ℕ} (model : JohansenDeterministic)
    (drift : Bool) (p : UnitPath d) :
    Continuous (fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) =>
      transformedGridScore model drift p z.1 z.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hB (row : Fin d) :
      Continuous (fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => z.1 row j) :=
    (continuous_apply j).comp ((continuous_apply row).comp continuous_fst)
  have hC : Continuous (fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => z.2 j) :=
    (continuous_apply j).comp continuous_snd
  cases model <;> by_cases hi : i.val < d <;> simp only [transformedGridScore, hi, dite_true, dite_false]
  · exact hB _
  · exact continuous_const
  · exact hB _
  · exact continuous_const
  · by_cases hd : (drift && decide (i.val + 1 = d)) = true
    · simpa only [ite_eq_left hd] using hC
    · simp only [ite_eq_right hd]
      exact (hB ⟨i.val, hi⟩).sub continuous_const
  · exact continuous_const
  · exact (hB _).sub continuous_const
  · exact hC

set_option maxHeartbeats 950000 in
/-- All four Johansen left-grid scores converge in probability once the
untransformed Brownian forward sum does. The deterministic trend row is
handled by summation by parts and the time integral of the Brownian path. -/
theorem johansen_brownian_forward_limit {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (UnitPath d)} (hB : IsVectorBrownianPathLaw S ν)
    (model : JohansenDeterministic) (drift : Bool)
    {J : UnitPath d → Matrix (Fin d) (Fin d) ℝ} (hJ : AEMeasurable J ν)
    (hlim : TendstoInMeasure ν (fun n p => unitForwardSum n p p) atTop J) :
    ∃ K : UnitPath d → Matrix (Fin (d + model.longColumns)) (Fin d) ℝ,
      AEMeasurable K ν ∧
      TendstoInMeasure ν (fun n p => unitForwardSum n (johansenLimitRegressor model drift p) p)
        atTop K := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let K p := transformedGridScore model drift p (J p) (centeredTimeScore p)
  have hTerminal (j : Fin d) : Measurable (fun p : UnitPath d => terminalIncrement p j) :=
    (measurable_path_eval endTime j).sub (measurable_path_eval startTime j)
  have hMean (j : Fin d) : AEMeasurable (fun p : UnitPath d => timeMean p j) ν := by
    obtain ⟨G, ⟨L, hL⟩, hG⟩ := exists_continuous_unitPathIntegral_extension
      (m := d) (w := fun _ => (1 : ℝ)) measurable_const (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by simp)
    let eval := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j
    apply (((eval.continuous.comp hL.continuous).measurable).aemeasurable).congr
    filter_upwards [hB.continuous_paths] with p hp
    exact congrArg eval (hG (fun i => (hp i).measurable))
  have hCent (j : Fin d) : AEMeasurable (fun p : UnitPath d => centeredTimeScore p j) ν := by
    have hm : Measurable (fun p : UnitPath d => (p (endTime,j) + p (startTime,j)) / 2) :=
      ((measurable_path_eval endTime j).add (measurable_path_eval startTime j)).div_const 2
    exact hm.aemeasurable.sub (hMean j)
  have hCentN (n : ℕ) (j : Fin d) :
      Measurable (fun p : UnitPath d => centeredTimeGridScore n p j) := by
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_path_eval (unitTimeGrid n i.succ) j).sub
        (measurable_path_eval (unitTimeGrid n i.castSucc) j)).const_mul _
  have hSN (n : ℕ) : Measurable (fun p : UnitPath d => unitForwardSum n p p) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact Finset.measurable_sum _ fun t _ =>
      (measurable_path_eval (unitTimeGrid n t.castSucc) i).mul
        ((measurable_path_eval (unitTimeGrid n t.succ) j).sub
          (measurable_path_eval (unitTimeGrid n t.castSucc) j))
  have hm (B : UnitPath d → Matrix (Fin d) (Fin d) ℝ) (C : UnitPath d → Fin d → ℝ)
      (hBm : AEMeasurable B ν) (hCm : ∀ j, AEMeasurable (fun p => C p j) ν) :
      AEMeasurable (fun p => transformedGridScore model drift p (B p) (C p)) ν := by
    apply aemeasurable_pi_iff.mpr
    intro i
    apply aemeasurable_pi_iff.mpr
    intro j
    have hSub (row : Fin d) :=
      ((hBm.eval row).eval j).sub ((hMean row).mul (hTerminal j).aemeasurable)
    cases model <;> by_cases hi : i.val < d <;>
      simp only [transformedGridScore, hi, dite_true, dite_false]
    · exact (hBm.eval _).eval j
    · exact aemeasurable_const
    · exact (hBm.eval _).eval j
    · exact (hTerminal j).aemeasurable
    · by_cases hd : (drift && decide (i.val + 1 = d)) = true
      · simpa only [ite_eq_left hd] using hCm j
      · simp only [ite_eq_right hd]
        exact hSub ⟨i.val, hi⟩
    · exact aemeasurable_const
    · exact hSub _
    · exact hCm j
  let score (n : ℕ) (p : UnitPath d) := transformedGridScore model drift p (unitForwardSum n p p)
    (centeredTimeGridScore n p)
  have hMeasScore n : AEMeasurable (score n) ν :=
    hm _ _ (hSN n).aemeasurable (fun j => (hCentN n j).aemeasurable)
  have hScore : TendstoInMeasure ν score atTop K := by
    let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (d+model.longColumns)) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace
        (Fin (d+model.longColumns) → Fin d → ℝ))
    let _ : SecondCountableTopology (Matrix (Fin (d+model.longColumns)) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin (d+model.longColumns) → Fin d → ℝ))
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (hMeasScore n).aestronglyMeasurable)).mpr
    intro σ hσ
    obtain ⟨τ, hτ, hAE⟩ := (hlim.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨τ, hτ, ?_⟩
    filter_upwards [hAE, hB.continuous_paths] with p hp hpC
    have hc : Tendsto (fun n => centeredTimeGridScore (σ (τ n)) p) atTop
        (𝓝 (centeredTimeScore p)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      exact (centeredTimeGridScore_tendsto p hpC j).comp
        (hσ.tendsto_atTop.comp hτ.tendsto_atTop)
    exact (continuous_transformedGridScore model drift p).continuousAt.tendsto.comp
      (hp.prodMk_nhds hc)
  refine ⟨K, hm _ _ hJ hCent, ?_⟩
  intro ε hε
  apply (hScore ε hε).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply congrArg ν
  ext p
  change ε ≤ edist (score n p) (K p) ↔
    ε ≤ edist (unitForwardSum n (johansenLimitRegressor model drift p) p) (K p)
  rw [johansen_forward_readout hn model drift p]

end Hansen_METRICS.Ch16
