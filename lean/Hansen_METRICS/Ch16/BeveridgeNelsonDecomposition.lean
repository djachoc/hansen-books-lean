import Hansen_METRICS.Ch16.BeveridgeNelson
import Hansen_METRICS.Ch16.ARMALongRunCovariance
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal RealInnerProductSpace

namespace Hansen_METRICS.Ch16

private theorem lpCoordinate_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (X : TimeSeriesL2 P m) (i : Fin m) :
    AEMeasurable (fun ω => (X ω).ofLp i) P := by
  have h : Continuous (fun x : EuclideanSpace ℝ (Fin m) => x.ofLp i) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).continuous
  exact h.measurable.comp_aemeasurable (Lp.aestronglyMeasurable X).aemeasurable

theorem stationary_L2_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (e : ℤ → TimeSeriesL2 P m) (he : StrictStationaryL2 e) (t : ℤ) :
    IdentDistrib (⇑(e t)) (⇑(e 0)) P P := by
  let J (x : Fin 1 → Fin m → ℝ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (x 0)
  have hJc : Continuous J := (PiLp.continuous_toLp 2 (β := fun _ : Fin m => ℝ)).comp
    (continuous_apply (0 : Fin 1))
  have hJ : Measurable J := hJc.measurable
  let F (t : ℤ) (ω : Ω) (_ : Fin 1) (j : Fin m) := (e t ω).ofLp j
  have hF (t : ℤ) : AEMeasurable (F t) P :=
    AEMeasurable.of_eval fun _ => AEMeasurable.of_eval fun i => lpCoordinate_aemeasurable (e t) i
  have hEq : P.map (F t) = P.map (F 0) := by
    simpa only [zero_add] using he (fun _ : Fin 1 => 0) t
  have hp (s : ℤ) : (P.map (F s)).map J = P.map (⇑(e s)) := by
    rw [hJ.aemeasurable.map_map_of_aemeasurable (hF s)]
    rfl
  exact ⟨(Lp.aestronglyMeasurable (e t)).aemeasurable, (Lp.aestronglyMeasurable (e 0)).aemeasurable,
    by rw [← hp t, ← hp 0, hEq]⟩

private theorem stationary_L2_norm_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (e : ℤ → TimeSeriesL2 P m) (he : StrictStationaryL2 e) (t : ℤ) :
    ‖e t‖ = ‖e 0‖ := by
  simp only [Lp.norm_def, (stationary_L2_identDistrib e he t).eLpNorm_eq]

private theorem absolute_wold_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (e : ℤ → TimeSeriesL2 P m)
    (hA : Summable (fun j => ‖A j‖)) (he : StrictStationaryL2 e) (t : ℤ) :
    Summable (fun j : ℕ => ‖woldApply (A j) (e (t-j))‖) := by
  refine (hA.mul_right ‖e 0‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).norm_compLp_le (e (t-j))
  change ‖woldApply (A j) (e (t-j))‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)‖ * ‖e 0‖
  rwa [stationary_L2_norm_eq e he (t-j)] at h

private theorem filter_hasSum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (e U : ℤ → TimeSeriesL2 P m)
    (hA : Summable (fun j => ‖A j‖)) (he : StrictStationaryL2 e)
    (hU : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (A j) (e (t-j))) (U t)) (t : ℤ) :
    ∀ᵐ ω ∂P, HasSum (fun j : ℕ => Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) (e (t-j) ω)) (U t ω) := by
  have habs := (tsum_enorm_ne_top_iff_summable_norm).mpr (absolute_wold_norm A e hA he t)
  have hRep := Lp.hasSum_coeFn_tsum habs
  rw [(hU t).tsum_eq] at hRep
  have heq : ∀ᵐ ω ∂P, ∀ j : ℕ, woldApply (A j) (e (t-j)) ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) (e (t-j) ω) :=
    ae_all_iff.mpr fun j => (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).coeFn_compLp (e (t-j))
  filter_upwards [hRep, heq] with ω hω hEq
  simp_rw [← hEq]
  exact hω

private theorem filter_finite_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (e : ℤ → TimeSeriesL2 P m)
    (he : StrictStationaryL2 e) (t : Fin k → ℤ) (a : ℤ) (n : ℕ) :
    let F (t : Fin k → ℤ) (ω : Ω) (i : Fin k) (j : Fin m) :=
      ∑ r : Fin n, (A r *ᵥ (e (t i - r.val) ω).ofLp) j
    P.map (F (fun i => t i + a)) = P.map (F t) := by
  intro F
  let times (i : Fin (k*n)) : ℤ := t (finProdFinEquiv.symm i).1 - (finProdFinEquiv.symm i).2.val
  let X (b : ℤ) (ω : Ω) (i : Fin (k*n)) (j : Fin m) := (e (times i+b) ω).ofLp j
  let G (x : Fin (k*n) → Fin m → ℝ) (i : Fin k) (j : Fin m) :=
    ∑ r : Fin n, (A r *ᵥ x (finProdFinEquiv (i,r))) j
  have hG : Measurable G := by
    simp only [G, Matrix.mulVec, dotProduct]
    fun_prop
  have hX (b : ℤ) : AEMeasurable (X b) P :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
      lpCoordinate_aemeasurable (e (times i+b)) j
  have hEq : P.map (X a) = P.map (X 0) := by simpa only [X, add_zero] using he times a
  have hF (b : ℤ) : F (fun i => t i + b) = G ∘ X b := by
    funext ω i j
    change (∑ r : Fin n, (A r *ᵥ (e (t i+b-r.val) ω).ofLp) j) =
      ∑ r : Fin n, (A r *ᵥ (e (times (finProdFinEquiv (i,r))+b) ω).ofLp) j
    apply Finset.sum_congr rfl
    intro r _
    simp only [times, Equiv.symm_apply_apply]
    rw [show t i + b - (r.val : ℤ) = t i - r.val + b from by ring]
  rw [hF a, ← hG.aemeasurable.map_map_of_aemeasurable (hX a), hEq,
    hG.aemeasurable.map_map_of_aemeasurable (hX 0), ← hF 0]
  simp

/-- Absolute summability gives a strictly stationary moving-average filter in L². -/
theorem strictlyStationary_wold_filter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (e U : ℤ → TimeSeriesL2 P m)
    (hA : Summable (fun j => ‖A j‖)) (he : StrictStationaryL2 e)
    (hU : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (A j) (e (t-j))) (U t)) :
    StrictStationaryL2 U := by
  intro k t a
  let F (t : Fin k → ℤ) (n : ℕ) (ω : Ω) (i : Fin k) (j : Fin m) :=
    ∑ r : Fin n, (A r *ᵥ (e (t i - r.val) ω).ofLp) j
  let G (t : Fin k → ℤ) (ω : Ω) (i : Fin k) (j : Fin m) := (U (t i) ω).ofLp j
  have hF (t : Fin k → ℤ) (n : ℕ) : AEMeasurable (F t n) P := by
    refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
    simp only [F, Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum _ fun (r : Fin n) _ => Finset.aemeasurable_fun_sum _ fun (z : Fin m) _ =>
      aemeasurable_const.mul (lpCoordinate_aemeasurable (e (t i-r.val)) z)
  have hG (t : Fin k → ℤ) : AEMeasurable (G t) P :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
      lpCoordinate_aemeasurable (U (t i)) j
  have hlim (t : Fin k → ℤ) : TendstoInDistribution (F t) atTop (G t) (fun _ => P) P := by
    apply tendstoInDistribution_of_ae_tendsto (hF t) (hG t)
    filter_upwards [ae_all_iff.mpr fun i => filter_hasSum_ae A e U hA he hU (t i)] with ω hω
    apply tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    let proj := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) j
    have hsum := (hω i).mapL proj
    have hseq := hsum.tendsto_sum_nat
    change Tendsto (fun n => F t n ω i j) atTop (𝓝 (G t ω i j))
    simp only [F, G]
    have hSeqEq (n : ℕ) : (∑ r : Fin n, (A r *ᵥ (e (t i - r.val) ω).ofLp) j) =
        ∑ r ∈ Finset.range n, (A r *ᵥ (e (t i - r) ω).ofLp) j :=
      Fin.sum_univ_eq_sum_range (fun r : ℕ => (A r *ᵥ (e (t i - r) ω).ofLp) j) n
    simp_rw [hSeqEq]
    simpa only [proj, PiLp.proj_apply, Matrix.ofLp_toEuclideanCLM] using hseq
  let ta (i : Fin k) := t i + a
  have hShift : TendstoInDistribution (F ta) atTop (G t) (fun _ => P) P := by
    refine ⟨hF ta, hG t, ?_⟩
    have hSeq : (fun n => (⟨P.map (F ta n), inferInstance⟩ :
        ProbabilityMeasure (Fin k → Fin m → ℝ))) =
        (fun n => ⟨P.map (F t n), inferInstance⟩) := by
      funext n
      exact Subtype.ext (filter_finite_stationary A e he t a n)
    rw [hSeq]
    exact (hlim t).tendsto
  exact tendstoInDistribution_unique (F ta) (hlim ta) hShift


/-- ECON Theorem 16.2. Beveridge-Nelson decomposition of a process with
stationary differences into a permanent sum, a stationary transitory
component and an initial condition. -/
theorem theorem_16_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y D e : ℤ → TimeSeriesL2 P m)
    {θ : ℕ → Matrix (Fin m) (Fin m) ℝ} (h : Assumption16_1 D e θ)
    (hDiff : ∀ t, D t = Y t - Y (t-1)) :
    let T := ∑' j, θ j
    let θs := beveridgeNelsonCoefficient θ
    let xi (t : ℤ) := woldApply T (e t)
    let innovationCov := innovationCrossMoment (e 0) (e 0)
    θ 0 = T + θs 0 ∧ (∀ j, θ (j+1) = θs (j+1) - θs j) ∧
      Summable (fun j => ‖θs j‖) ∧
      ∃ U : ℤ → TimeSeriesL2 P m, StrictStationaryL2 U ∧
        (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (θs j) (e (t-j))) (U t)) ∧
        (∀ t, D t = xi t + U t - U (t-1)) ∧
        (∀ t s, innovationCrossMoment (xi t) (xi s) =
          if t = s then T * innovationCov * Tᵀ else 0) ∧
        (∀ n : ℕ, Y n = (∑ i : Fin n, xi ((i : ℕ)+1)) + U n + (Y 0 - U 0)) := by
  intro T θs xi innovationCov
  have hcoef := beveridgeNelson_coefficient_identity h.coefficient_series
  have ha := beveridgeNelson_coefficient_summable h.tail_norm_series
  obtain ⟨U, hU, hD⟩ := beveridgeNelson_transitory_L2 D e h
    (fun t => (stationary_L2_norm_eq e h.innovations_stationary t).le)
  refine ⟨hcoef.1, hcoef.2, ha, U, strictlyStationary_wold_filter θs e U ha h.innovations_stationary hU,
    hU, hD, ?_, ?_⟩
  · intro t s
    change innovationCrossMoment (woldApply T (e t)) (woldApply T (e s)) = _
    rw [innovationCrossMoment_woldApply, h.white_noise]
    split <;> simp [innovationCov]
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : Y ((n : ℤ)+1) - Y n = xi ((n : ℤ)+1) + U ((n : ℤ)+1) - U n := by
        simpa [hDiff, xi] using hD ((n : ℤ)+1)
      simp only [Nat.cast_succ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [sub_eq_iff_eq_add.mp hn, ih]
      abel

end Hansen_METRICS.Ch16


