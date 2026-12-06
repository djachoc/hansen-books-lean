import Hansen_METRICS.Ch16.SpuriousMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open Set MeasureTheory

namespace Hansen_METRICS.Ch16

/-- The deterministic fits used by the residual cointegrating regression. -/
def engleGrangerAffinePathIntercept {m : ℕ} (trend : Bool) (p : UnitPath m) (j : Fin m) : ℝ :=
  if trend then brownianTrendCoefficient p 0 j else (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j

def engleGrangerAffinePathSlope {m : ℕ} (trend : Bool) (p : UnitPath m) (j : Fin m) : ℝ :=
  if trend then brownianTrendCoefficient p 1 j else 0

def engleGrangerAffineResidualPath {m : ℕ} (trend : Bool) (p : UnitPath m) : UnitPath m :=
  removeAffinePath p (engleGrangerAffinePathIntercept trend p) (engleGrangerAffinePathSlope trend p)

theorem engleGranger_affine_residual_path_eq {m : ℕ} (trend : Bool) (p : UnitPath m) :
    engleGrangerAffineResidualPath trend p =
      if trend then detrendedBrownianPath p else demeanedBrownianPath p := by
  cases trend <;> rfl

theorem engleGranger_affine_residual_path_continuous_time {m : ℕ} (trend : Bool) {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin m) :
    Continuous (fun t : UnitTime => engleGrangerAffineResidualPath trend p (t,j)) := by
  change Continuous (fun t : UnitTime => p (t,j)-engleGrangerAffinePathIntercept trend p j-
    (t:ℝ)*engleGrangerAffinePathSlope trend p j)
  exact ((hp j).sub continuous_const).sub (continuous_subtype_val.mul continuous_const)

/-- The continuous demeaning and detrending residuals have zero cross
moments against the deterministic columns that have been fitted. -/
theorem engleGranger_affine_residual_normal_moments {m : ℕ} (trend : Bool) {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin m) :
    let v := engleGrangerAffineResidualPath trend p
    (∫ t in (0:ℝ)..1, unitPathCoordinate v j t) = 0 ∧
    (trend = true → (∫ t in (0:ℝ)..1, t*unitPathCoordinate v j t) = 0) := by
  intro v
  let f := unitPathCoordinate p j
  let a := engleGrangerAffinePathIntercept trend p j
  let b := engleGrangerAffinePathSlope trend p j
  let M := ∫ t in (0:ℝ)..1, f t
  let W := ∫ t in (0:ℝ)..1, t*f t
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := interval_unitPathCoordinate_continuousOn hp j
  have hfI : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hfW : IntervalIntegrable (fun t => t*f t) volume 0 1 :=
    (continuous_id.continuousOn.mul hf).intervalIntegrable_of_Icc zero_le_one
  have hbI : IntervalIntegrable (fun t : ℝ => t*b) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have haI : IntervalIntegrable (fun t : ℝ => t*a) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hbW : IntervalIntegrable (fun t : ℝ => t^2*b) volume 0 1 :=
    ((continuous_id.pow 2).mul continuous_const).intervalIntegrable _ _
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : unitPathCoordinate v j t = f t-a-t*b := by
    simp only [unitPathCoordinate,dite_eq_left ht,f]
    rfl
  have hId : (∫ t in (0:ℝ)..1, t) = 1/2 := by rw [integral_id]; norm_num
  have hSq : (∫ t in (0:ℝ)..1, t^2) = 1/3 := by rw [integral_pow]; norm_num
  have hMean : (∫ t in (0:ℝ)..1, unitPathCoordinate v j t) = M-a-b/2 := by
    calc
      _ = ∫ t in (0:ℝ)..1, f t-a-t*b :=
        intervalIntegral.integral_congr fun t ht => he t (by rwa [uIcc_of_le zero_le_one] at ht)
      _ = _ := by
        rw [intervalIntegral.integral_sub (hfI.sub intervalIntegrable_const) hbI,
          intervalIntegral.integral_sub hfI intervalIntegrable_const,intervalIntegral.integral_mul_const,hId,
          intervalIntegral.integral_const]
        change M-((1:ℝ)-0)*a-(1/2)*b = _
        ring
  have hTrend : (∫ t in (0:ℝ)..1, t*unitPathCoordinate v j t) = W-a/2-b/3 := by
    calc
      _ = ∫ t in (0:ℝ)..1, t*f t-t*a-t^2*b := by
        apply intervalIntegral.integral_congr
        intro t ht
        change t*unitPathCoordinate v j t = t*f t-t*a-t^2*b
        rw [he t (by rwa [uIcc_of_le zero_le_one] at ht)]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hfW.sub haI) hbW,
          intervalIntegral.integral_sub hfW haI,intervalIntegral.integral_mul_const,
          intervalIntegral.integral_mul_const,hId,hSq]
        change W-(1/2)*a-(1/3)*b = _
        ring
  have hM : (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j = M := by
    change (∫ t in (0:ℝ)..1, 1*f t) = _
    simp only [one_mul,M]
  have hW : (unitPathIntegral id 0 1 p).ofLp j = W := rfl
  have ha : a = if trend then 4*M-6*W else M := by
    simp only [a,engleGrangerAffinePathIntercept,brownianTrendCoefficient,ite_true,hM,hW]
  have hb : b = if trend then -6*M+12*W else 0 := by
    simp only [b,engleGrangerAffinePathSlope,brownianTrendCoefficient,(show (1:Fin 2) ≠ 0 from by decide),ite_false,hM,hW]
  constructor
  · rw [hMean,ha,hb]
    cases trend <;> simp <;> ring
  · intro h
    rw [hTrend,ha,hb,h]
    simp
    ring

end Hansen_METRICS.Ch16
