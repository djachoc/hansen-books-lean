import Hansen_METRICS.Ch16.CointegratingGridMoments
import Hansen_METRICS.Ch16.ForwardMeshLimits
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator ENNReal NNReal

namespace Hansen_METRICS.Ch16

def timeZero : UnitTime := ⟨0, by norm_num [UnitTime]⟩

def timeOne : UnitTime := ⟨1, by norm_num [UnitTime]⟩

/-- ECON Theorem 16.19. The normalized sum of innovations along the path. -/
def cointegratingEndpointIncrement {m : ℕ} (p : UnitPath m) (i : Fin m) :=
  p (timeOne,i)-p (timeZero,i)

/-- ECON Theorem 16.19. Evaluation at a fixed time is continuous in the uniform path norm. -/
theorem continuous_cointegrating_path_value {m : ℕ} (t : UnitTime) (i : Fin m) :
    Continuous (fun p : UnitPath m => p (t,i)) :=
  (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (t,i)).continuous

/-- ECON Theorem 16.19. The whole-path increment is a continuous linear readout. -/
theorem continuous_cointegratingEndpointIncrement {m : ℕ} (i : Fin m) :
    Continuous (fun p : UnitPath m => cointegratingEndpointIncrement p i) :=
  (continuous_cointegrating_path_value timeOne i).sub (continuous_cointegrating_path_value timeZero i)

/-- ECON Theorem 16.19. Summation by parts for the linear time column, on the left grid. -/
def cointegratingGridTimeScore {m : ℕ} (n : ℕ) (p : UnitPath m) (j : Fin m) :=
  p (timeOne,j) - (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j

/-- ECON Theorem 16.19. The continuous time-weighted integral, given by summation by parts. -/
def cointegratingPathTimeScore {m : ℕ} (p : UnitPath m) (j : Fin m) :=
  p (timeOne,j) - (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j

/-- ECON Theorem 16.19. The time-weighted forward score converges to its integral along convergent paths. -/
theorem cointegrating_grid_time_score_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : UnitPath m} {q : ℕ → UnitPath m} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin m) :
    Tendsto (fun i => cointegratingGridTimeScore (k i) (q i) j) atTop
      (𝓝 (cointegratingPathTimeScore p j)) := by
  have hMean := cointegrating_grid_mean_tendsto hk hq hp (w := fun _ => 1) continuous_const
    (W := 1) (by simp)
  exact ((continuous_cointegrating_path_value timeOne j).continuousAt.tendsto.comp hq).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp hMean)

/-- ECON Theorem 16.19. Shifting the weighted forward sum to the right grid adds the endpoint increment divided by n. -/
theorem cointegrating_right_grid_time_sum {m n : ℕ} (hn : 0 < n) (p : UnitPath m) (j : Fin m) :
    (∑ t : Fin n, (cointegratingGridTime n t : ℝ) *
      (p (unitTimeGrid n t.succ,j)-p (unitTimeGrid n t.castSucc,j))) =
      cointegratingGridTimeScore n p j + (n:ℝ)⁻¹ * cointegratingEndpointIncrement p j := by
  have ht (t : Fin n) : (cointegratingGridTime n t : ℝ) =
      (unitTimeGrid n t.castSucc : ℝ) + (n : ℝ)⁻¹ := by
    rw [cointegratingGridTime_val]
    change ((t.val + 1 : ℕ) : ℝ)/n = (t.val : ℝ)/n + (n:ℝ)⁻¹
    rw [Nat.cast_add,Nat.cast_one,add_div,one_div]
  simp_rw [ht,add_mul,Finset.sum_add_distrib,← Finset.mul_sum (Finset.univ) (fun t : Fin n =>
    p (unitTimeGrid n t.succ,j)-p (unitTimeGrid n t.castSucc,j))]
  rw [forward_grid_time_summation_by_parts p hn j,forward_grid_constant_summation p hn j]
  rfl

/-- ECON Theorem 16.19. The fitted-regressor right-endpoint score
expressed by the left-endpoint score, the time-zero covariance, and the fitted affine terms. -/
def cointegratingGridScore {m : ℕ} (n : ℕ) (trend : Bool) (p : UnitPath (m+1))
    (L C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) : Fin m → ℝ :=
  fun i =>
    let a := cointegratingGridAffine n trend p 0 i.succ
    let b := cointegratingGridAffine n trend p 1 i.succ
    (L i.succ 0+C i.succ 0) - a*cointegratingEndpointIncrement p 0 -
      b*(cointegratingGridTimeScore n p 0 + (n:ℝ)⁻¹*cointegratingEndpointIncrement p 0)

/-- ECON Theorem 16.19. The integral for the affine-residualized Brownian regressor. -/
def cointegratingProjectedBrownianScore {m : ℕ} (trend : Bool) (p : UnitPath (m+1))
    (L : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) : Matrix (Fin m) (Fin 1) ℝ :=
  fun i _ =>
    let a := cointegratingPathAffine trend p 0 i.succ
    let b := cointegratingPathAffine trend p 1 i.succ
    L i.succ 0 - a*cointegratingEndpointIncrement p 0 - b*cointegratingPathTimeScore p 0

/-- ECON Theorem 16.19. The projected sample score converges jointly with the supplied forward product. -/
theorem cointegrating_grid_score_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : UnitPath (m+1)} {q : ℕ → UnitPath (m+1)} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool)
    {L C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {L' C' : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hL : Tendsto L' atTop (𝓝 L)) (hC : Tendsto C' atTop (𝓝 C)) :
    Tendsto (fun x => cointegratingGridScore (k x) trend (q x) (L' x) (C' x)) atTop
      (𝓝 (fun i => cointegratingProjectedBrownianScore trend p L i 0 + C i.succ 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hF := cointegrating_grid_affine_tendsto hk hq hp trend
  have ha (l : Fin 2) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF l) i.succ)
  have hd := (continuous_cointegratingEndpointIncrement (0 : Fin (m+1))).continuousAt.tendsto.comp hq
  have ht := cointegrating_grid_time_score_tendsto hk hq hp 0
  have hInv : Tendsto (fun x => (k x : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk)
  have h := (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL i.succ) 0).add
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC i.succ) 0)).sub ((ha 0).mul hd)).sub
    ((ha 1).mul (ht.add (hInv.mul hd)))
  have he : L i.succ 0 + C i.succ 0 - cointegratingPathAffine trend p 0 i.succ * cointegratingEndpointIncrement p 0 -
      cointegratingPathAffine trend p 1 i.succ * (cointegratingPathTimeScore p 0 + 0 * cointegratingEndpointIncrement p 0) =
      cointegratingProjectedBrownianScore trend p L i 0 + C i.succ 0 := by
    simp only [zero_mul,add_zero,cointegratingProjectedBrownianScore]
    ring
  rw [he] at h
  exact h

private theorem cointegrating_projected_left_sum {m n : ℕ} (hn : 0 < n) (trend : Bool)
    (p : UnitPath (m+1)) (i : Fin m) (j : Fin 1) :
    unitForwardSum n (cointegratingLimitPath trend p) (selectPathCoordinates (fun _ : Fin 1 => 0) p) i j =
      unitForwardSum n p p i.succ 0 -
        cointegratingPathAffine trend p 0 i.succ * cointegratingEndpointIncrement p 0 -
        cointegratingPathAffine trend p 1 i.succ * cointegratingGridTimeScore n p 0 := by
  rw [cointegratingLimitPath_eq_affine]
  simp only [unitForwardSum,selectPathCoordinates,removeAffinePath]
  simp_rw [sub_mul,Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h (t : Fin n) :
      (unitTimeGrid n t.castSucc : ℝ) * cointegratingPathAffine trend p 1 i.succ *
          (p (unitTimeGrid n t.succ,0) - p (unitTimeGrid n t.castSucc,0)) =
        cointegratingPathAffine trend p 1 i.succ * ((unitTimeGrid n t.castSucc : ℝ) *
          (p (unitTimeGrid n t.succ,0) - p (unitTimeGrid n t.castSucc,0))) := by ring
  rw [show (∑ t : Fin n, (unitTimeGrid n t.castSucc : ℝ) * cointegratingPathAffine trend p 1 i.succ *
      (p (unitTimeGrid n t.succ,0)-p (unitTimeGrid n t.castSucc,0))) =
      ∑ t : Fin n, cointegratingPathAffine trend p 1 i.succ * ((unitTimeGrid n t.castSucc : ℝ) *
        (p (unitTimeGrid n t.succ,0)-p (unitTimeGrid n t.castSucc,0))) from Finset.sum_congr rfl (fun t _ => h t)]
  rw [← Finset.mul_sum,forward_grid_constant_summation p hn 0,
    forward_grid_time_summation_by_parts p hn 0]
  rfl

/-- ECON Theorem 16.19. The weighted path integrals are measurable almost everywhere on the continuous-path law. -/
theorem aemeasurable_cointegratingPathRows {m : ℕ} {ν : Measure (UnitPath m)}
    (hν : ∀ᵐ p ∂ν, ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    {w : ℝ → ℝ} (hw : Continuous w) {W : ℝ≥0} (hW : ∀ x ∈ UnitTime, ‖w x‖ ≤ (W : ℝ)) :
    AEMeasurable (unitPathIntegral w 0 1) ν := by
  obtain ⟨g,⟨L,hL⟩,hg⟩ := exists_continuous_unitPathIntegral_extension (m := m) (w := w)
    hw.measurable (a := 0) (b := 1) (W := W) zero_le_one W.property hW
  apply hL.continuous.measurable.aemeasurable.congr
  filter_upwards [hν] with p hp
  exact hg (fun j => (hp j).measurable)

/-- ECON Theorem 16.19. The continuous time-weighted forward score is measurable almost everywhere. -/
theorem aemeasurable_cointegratingPathTimeScore {m : ℕ} {ν : Measure (UnitPath m)}
    (hν : ∀ᵐ p ∂ν, ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin m) :
    AEMeasurable (fun p => cointegratingPathTimeScore p j) ν := by
  have h := aemeasurable_cointegratingPathRows hν (w := fun _ => 1) continuous_const (W := 1) (by simp)
  exact (continuous_cointegrating_path_value timeOne j).measurable.aemeasurable.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable h)
/-- ECON Theorem 16.19. Both population affine projections are measurable almost everywhere. -/
theorem aemeasurable_cointegratingPathAffine {m : ℕ} {ν : Measure (UnitPath m)}
    (hν : ∀ᵐ p ∂ν, ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool) :
    AEMeasurable (cointegratingPathAffine trend) ν := by
  have hA := aemeasurable_cointegratingPathRows hν (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have hB := aemeasurable_cointegratingPathRows hν (w := id) continuous_id (W := 1)
    (by intro x hx; simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  apply aemeasurable_pi_iff.mpr
  intro i
  apply aemeasurable_pi_iff.mpr
  intro j
  let f1 (p : UnitPath m) := (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j
  let f2 (p : UnitPath m) := (unitPathIntegral id 0 1 p).ofLp j
  have h1 : AEMeasurable f1 ν := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable hA
  have h2 : AEMeasurable f2 ν := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable hB
  cases trend
  · by_cases hi : i = 0
    · simpa [cointegratingPathAffine,cointegratingCoefRows,hi] using h1
    · simp [cointegratingPathAffine,cointegratingCoefRows,hi]
  · by_cases hi : i = 0
    · have hm : AEMeasurable (fun p => 4 * f1 p - 6 * f2 p) ν :=
        (h1.const_mul 4).sub (h2.const_mul 6)
      simpa [cointegratingPathAffine,brownianTrendCoefficient,hi,f1,f2] using hm
    · have hm : AEMeasurable (fun p => -6 * f1 p + 12 * f2 p) ν :=
        (h1.const_mul (-6)).add (h2.const_mul 12)
      simpa [cointegratingPathAffine,brownianTrendCoefficient,hi,f1,f2] using hm
/-- ECON Theorem 16.19. The projected Brownian integral is measurable almost everywhere. -/
theorem aemeasurable_cointegratingProjectedBrownianScore {m : ℕ} {ν : Measure (UnitPath (m+1))}
    (hν : ∀ᵐ p ∂ν, ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool)
    {J : UnitPath (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (hJ : AEMeasurable J ν) :
    AEMeasurable (fun p => cointegratingProjectedBrownianScore trend p (J p)) ν := by
  have hA := aemeasurable_cointegratingPathAffine hν trend
  have hMean := aemeasurable_cointegratingPathRows hν (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have ht : AEMeasurable (fun p : UnitPath (m+1) => cointegratingPathTimeScore p 0) ν :=
    (continuous_cointegrating_path_value timeOne 0).measurable.aemeasurable.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp_aemeasurable hMean)
  apply aemeasurable_pi_iff.mpr
  intro i
  apply aemeasurable_pi_iff.mpr
  intro j
  exact (((hJ.eval i.succ).eval 0).sub (((hA.eval 0).eval i.succ).mul
    ((continuous_cointegratingEndpointIncrement (0 : Fin (m+1))).measurable.aemeasurable))).sub
      (((hA.eval 1).eval i.succ).mul ht)

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.19. Affine residualization of the Brownian integrand
adds precisely the endpoint and time-score corrections to the base integral. -/
theorem cointegrating_projected_brownian_forward_limit {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (trend : Bool)
    {J : UnitPath (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (_hJ : AEMeasurable J ν)
    (hF : TendstoInMeasure ν (fun n p => unitForwardSum n p p) atTop J) :
    TendstoInMeasure ν
      (fun n p => unitForwardSum n (cointegratingLimitPath trend p)
        (selectPathCoordinates (fun _ : Fin 1 => 0) p))
      atTop (fun p => cointegratingProjectedBrownianScore trend p (J p)) := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let _ : SecondCountableTopology (Matrix (Fin m) (Fin 1) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin 1 → ℝ))
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin m) (Fin 1) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin m → Fin 1 → ℝ))
  have ha := aemeasurable_cointegratingPathAffine hB.continuous_paths trend
  have hm n : AEMeasurable (fun p => unitForwardSum n (cointegratingLimitPath trend p)
      (selectPathCoordinates (fun _ : Fin 1 => 0) p)) ν := by
    have hM : AEMeasurable (cointegratingLimitPath trend) ν := by
      change AEMeasurable (fun p => cointegratingLimitPath trend p) ν
      simp_rw [cointegratingLimitPath_eq_affine]
      exact (continuous_cointegratingSelectedPath Fin.succ).measurable.comp_aemeasurable
        (continuous_cointegrating_removeAffine.measurable.comp_aemeasurable
          (aemeasurable_id.prodMk ((ha.eval 0).prodMk (ha.eval 1))))
    have h2 : AEMeasurable (selectPathCoordinates (fun _ : Fin 1 => (0 : Fin (m+1)))) ν :=
      (continuous_cointegratingSelectedPath _).measurable.aemeasurable
    have h := (measurable_unitForwardSum n).comp_aemeasurable (hM.prodMk h2)
    exact h
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hm n).aestronglyMeasurable)).mpr
  intro σ hσ
  obtain ⟨τ,hτ,hAE⟩ := (hF.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hAE,hB.continuous_paths] with p hp hpC
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hk := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have ht := cointegrating_grid_time_score_tendsto hk tendsto_const_nhds hpC 0
  refine (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp i.succ) 0).sub tendsto_const_nhds).sub
    (tendsto_const_nhds.mul ht)).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  exact (cointegrating_projected_left_sum hn trend p i j).symm

end Hansen_METRICS.Ch16
