import Hansen_METRICS.Ch16.CointegratingProjectedScore
import Hansen_METRICS.Ch16.CointegratingSampleResidual
import Hansen_METRICS.Ch16.CointegratingCovariance
import Hansen_METRICS.Ch16.ForwardSumExtensions

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

private theorem cointegrating_sum_step {Ω : Type*} {m : ℕ}
    (u : VectorSeries Ω m) (ω : Ω) (t : ℕ) (j : Fin m) :
    (vectorPartialSum u (t+1) ω).ofLp j - (vectorPartialSum u t ω).ofLp j =
      (u ((t:ℤ)+1) ω).ofLp j := by
  have he : vectorPartialSum u (t+1) ω - vectorPartialSum u t ω = u ((t:ℤ)+1) ω := by
    simp only [vectorPartialSum,Fin.sum_univ_eq_sum_range (fun a : ℕ => u ((a:ℤ)+1) ω)]
    rw [Finset.sum_range_succ,add_sub_cancel_left]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp j) he

private theorem cointegrating_grid_step {Ω : Type*} {m n : ℕ}
    (u : VectorSeries Ω m) (ω : Ω) (t : Fin n) (j : Fin m) :
    normalizedPartialSumPath u n ω (unitTimeGrid n t.succ,j) -
      normalizedPartialSumPath u n ω (unitTimeGrid n t.castSucc,j) =
      (Real.sqrt n)⁻¹ * (u ((t.val:ℤ)+1) ω).ofLp j := by
  simp only [normalizedPartialSumPath,seriesStepPath,seriesGridIndex_unitTimeGrid,Fin.val_succ,Fin.val_castSucc]
  change (Real.sqrt n)⁻¹ * (vectorPartialSum u (t.val+1) ω).ofLp j -
    (Real.sqrt n)⁻¹ * (vectorPartialSum u t.val ω).ofLp j = _
  rw [← mul_sub,cointegrating_sum_step]

private theorem cointegrating_grid_base_score {Ω : Type*} {m n : ℕ} (hn : 0 < n)
    (u : VectorSeries Ω m) (ω : Ω) (i j : Fin m) :
    (∑ t : Fin n, normalizedPartialSumPath u n ω (cointegratingGridTime n t,i) *
      (normalizedPartialSumPath u n ω (unitTimeGrid n t.succ,j) -
        normalizedPartialSumPath u n ω (unitTimeGrid n t.castSucc,j))) =
      mixingForwardProduct u n ω i j + cointegratingContemporaryProduct u n ω i j := by
  have hSquare : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
    rw [← mul_inv,← pow_two,Real.sq_sqrt (by positivity)]
  simp only [cointegratingGridTime_eq_unitTimeGrid,cointegrating_grid_step,mixingForwardProduct,
    cointegratingContemporaryProduct,← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [normalizedPartialSumPath,seriesStepPath,seriesGridIndex_unitTimeGrid,Fin.val_succ]
  change ((Real.sqrt n)⁻¹ * (vectorPartialSum u (t.val+1) ω).ofLp i) *
     ((Real.sqrt n)⁻¹ * (u ((t.val:ℤ)+1) ω).ofLp j) = _
  have he : (vectorPartialSum u (t.val+1) ω).ofLp i =
      (vectorPartialSum u t.val ω).ofLp i + (u ((t.val:ℤ)+1) ω).ofLp i := by
    have hx := cointegrating_sum_step u ω t.val i
    linarith only [hx]
  rw [he,← hSquare]
  ring

/-- ECON Theorem 16.19. The residualized score is the normalized sample
right-grid forward sum, with the exact time-zero and affine corrections. -/
theorem cointegrating_sample_score_eq {Ω : Type*} {m n : ℕ} (hn : 2 ≤ n) (trend : Bool)
    (Y u : VectorSeries Ω (m+1)) (drift2 : Fin m → ℝ) (ω : Ω)
    (hDrift : trend = false → drift2 = 0)
    (hCommon : ∀ (t : ℕ) (j : Fin m),
      (Y (t:ℤ) ω).ofLp j.succ = (Y 0 ω).ofLp j.succ + (t:ℝ)*drift2 j +
        (vectorPartialSum u t ω).ofLp j.succ) :
    let D := cointegratingDeterministicDesign n trend
    let X := cointegratingStochasticDesign n (fun t => Y t ω)
    let R := Ch03.annih D * X
    let e := fun t : Fin n => (u ((t.val:ℤ)+1) ω).ofLp 0
    (n:ℝ)⁻¹ • (Rᵀ *ᵥ e) =
      cointegratingGridScore n trend (normalizedPartialSumPath u n ω)
        (mixingForwardProduct u n ω) (cointegratingContemporaryProduct u n ω) := by
  intro D X R e
  let p := normalizedPartialSumPath u n ω
  let d (t : Fin n) := p (unitTimeGrid n t.succ,0)-p (unitTimeGrid n t.castSucc,0)
  have hR : R = (Real.sqrt n) • (fun t j =>
      cointegratingGridPath n trend p (cointegratingGridTime n t,j) : Matrix (Fin n) (Fin m) ℝ) :=
    cointegrating_sample_residual_eq hn trend Y u drift2 ω hDrift hCommon
  funext i
  have he : ((n:ℝ)⁻¹ • (Rᵀ *ᵥ e)) i =
      ∑ t : Fin n, cointegratingGridPath n trend p (cointegratingGridTime n t,i)*d t := by
    rw [hR]
    simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (n:ℝ)⁻¹ * ((Real.sqrt n * cointegratingGridPath n trend p (cointegratingGridTime n t,i))*e t) = _
    have hz : Real.sqrt (n:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega)))
    have hf : (n:ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
      calc
        _ = ((Real.sqrt n)^2)⁻¹ * Real.sqrt n := by rw [Real.sq_sqrt (by positivity)]
        _ = _ := by field_simp
    rw [show d t = (Real.sqrt n)⁻¹ * e t from cointegrating_grid_step u ω t 0]
    calc
      _ = ((n:ℝ)⁻¹ * Real.sqrt n) * (cointegratingGridPath n trend p (cointegratingGridTime n t,i)*e t) := by ring
      _ = _ := by rw [hf]; ring
  rw [he]
  have hPoint (t : Fin n) :
      cointegratingGridPath n trend p (cointegratingGridTime n t,i)*d t =
      p (cointegratingGridTime n t,i.succ)*d t -
        cointegratingGridAffine n trend p 0 i.succ*d t -
        cointegratingGridAffine n trend p 1 i.succ*((cointegratingGridTime n t:ℝ)*d t) := by
    change (p (cointegratingGridTime n t,i.succ) - cointegratingGridAffine n trend p 0 i.succ -
      (cointegratingGridTime n t:ℝ)*cointegratingGridAffine n trend p 1 i.succ)*d t = _
    ring
  simp_rw [hPoint,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [cointegrating_grid_base_score (by omega) u ω i.succ 0,forward_grid_constant_summation p (by omega) 0,
    cointegrating_right_grid_time_sum (by omega) p 0]
  rfl

end Hansen_METRICS.Ch16
