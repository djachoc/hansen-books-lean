import Hansen_METRICS.Ch16.DickeyFullerDeterministicLimits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Brownian projection algebra for Dickey-Fuller regressions with deterministic columns. -/

noncomputable section

open Matrix Set MeasureTheory
open scoped Matrix Interval

namespace Hansen_METRICS.Ch16

/-- The normalized Gram as a function of the quadratic and linear level
moments, the time-weighted level moment, and the reciprocal sample size. -/
def dickeyFullerAffineGram (d : DFDeterministic) (q m h r : ℝ) :
    Matrix (Fin (1+0+d.columns)) (Fin (1+0+d.columns)) ℝ :=
  match d with
  | .none => !![q]
  | .intercept => !![q, m; m, 1]
  | .trend => !![q, m, h+r*m/2; m, 1, (1+r)/2; h+r*m/2, (1+r)/2, (2+3*r+r^2)/6]

/-- The normalized design score as a function of the path endpoints and
squared-increment mean, by summation by parts. -/
def dickeyFullerAffineScore (d : DFDeterministic) (l u m D : ℝ) : Fin (1+0+d.columns) → ℝ :=
  match d with
  | .none => ![(u^2-l^2-D)/2]
  | .intercept => ![(u^2-l^2-D)/2, u-l]
  | .trend => ![(u^2-l^2-D)/2, u-l, u-m]

def dickeyFullerAffineSchur (d : DFDeterministic) (q m h : ℝ) : ℝ :=
  match d with
  | .none => q
  | .intercept => q-m^2
  | .trend => q - (4*m-6*h)*m - (-6*m+12*h)*h

def dickeyFullerAffineScoreLimit (d : DFDeterministic) (m h u : ℝ) : ℝ :=
  match d with
  | .none => (u^2-1)/2
  | .intercept => (u^2-1)/2 - m*u
  | .trend => (u^2-1)/2 - (4*m-6*h)*u - (-6*m+12*h)*(u-m)

private theorem inverse_row_from_vecMul {J : Type*} [Fintype J] [DecidableEq J]
    (G : Matrix J J ℝ) (hG : IsUnit G.det) (a : J → ℝ) (j : J) (D : ℝ) (hD : D ≠ 0)
    (ha : a ᵥ* G = D • Pi.single j 1) :
    G⁻¹ j = fun i => a i / D := by
  have h := congrArg (· ᵥ* G⁻¹) ha
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one,
    Matrix.smul_vecMul, Matrix.single_one_vecMul] at h
  funext i
  have hi := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul] at hi
  rw [hi, mul_comm D, mul_div_cancel_right₀ _ hD]
  rfl

/-- The first row of the inverse limiting Gram computes the residualized
Brownian score, and its diagonal entry is the reciprocal residual energy. -/
theorem dickeyFuller_affine_limit_inverse (d : DFDeterministic) (hd : d = .intercept ∨ d = .trend)
    (q m h u : ℝ) (hD : 0 < dickeyFullerAffineSchur d q m h) :
    let G := dickeyFullerAffineGram d q m h 0
    let D := dickeyFullerAffineSchur d q m h
    IsUnit G.det ∧ G⁻¹ 0 0 = D⁻¹ ∧
      (G⁻¹ *ᵥ dickeyFullerAffineScore d 0 u m 1) 0 = dickeyFullerAffineScoreLimit d m h u / D := by
  intro G D
  rcases hd with rfl | rfl
  · have hG₂ : (G : Matrix (Fin 2) (Fin 2) ℝ) = !![q, m; m, 1] := rfl
    have hDet : G.det = D := by
      change Matrix.det (n := Fin 2) G = q - m^2
      rw [hG₂, Matrix.det_fin_two_of, pow_two, mul_one]
    have hUnit : IsUnit G.det := by rw [hDet]; exact isUnit_iff_ne_zero.2 hD.ne'
    have hProduct : ![1, -m] ᵥ* G = D • Pi.single 0 1 := by
      change (![(1:ℝ),-m] : Fin 2 → ℝ) ᵥ* (G : Matrix (Fin 2) (Fin 2) ℝ) =
        (q-m^2) • Pi.single (0 : Fin 2) 1
      rw [hG₂]
      funext i
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · change 1*q + (-m)*m = (q-m^2) * 1
        ring
      · change 1*m + (-m)*1 = (q-m^2) * 0
        ring
    have hRow := inverse_row_from_vecMul G hUnit ![1,-m] 0 D hD.ne' hProduct
    refine ⟨hUnit, ?_, ?_⟩
    · rw [hRow]
      simp [one_div]
    · simp only [Matrix.mulVec, hRow, dickeyFullerAffineScore, dickeyFullerAffineScoreLimit]
      change (∑ j : Fin 2, (![(1:ℝ), -m] j / D) * ![(u^2 - (0:ℝ)^2 - 1)/2, u-0] j) = _
      rw [Fin.sum_univ_two]
      simp
      ring
  · let a := 4*m-6*h
    let b := -6*m+12*h
    have hG₃ : (G : Matrix (Fin 3) (Fin 3) ℝ) = !![q,m,h; m,1,1/2; h,1/2,1/3] := by
      norm_num [G, dickeyFullerAffineGram, DFDeterministic.columns]
      rfl
    have hDet : G.det = D / 12 := by
      change Matrix.det (n := Fin 3) G = (q - (4*m-6*h)*m - (-6*m+12*h)*h)/12
      rw [hG₃, Matrix.det_fin_three]
      simp
      ring
    have hUnit : IsUnit G.det := by
      rw [hDet]
      exact isUnit_iff_ne_zero.2 (div_ne_zero hD.ne' (by norm_num))
    have hProduct : ![1,-a,-b] ᵥ* G = D • Pi.single 0 1 := by
      change (![(1:ℝ),-a,-b] : Fin 3 → ℝ) ᵥ* (G : Matrix (Fin 3) (Fin 3) ℝ) =
        (q - (4*m-6*h)*m - (-6*m+12*h)*h) • Pi.single (0 : Fin 3) 1
      rw [hG₃]
      funext i
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      fin_cases i
      · change 1*q + (-a)*m + (-b)*h = (q-a*m-b*h) * 1
        ring
      · change 1*m + (-a)*1 + (-b)*(1/2) = (q-a*m-b*h) * 0
        dsimp [a,b]
        ring
      · change 1*h + (-a)*(1/2) + (-b)*(1/3) = (q-a*m-b*h) * 0
        dsimp [a,b]
        ring
    have hRow := inverse_row_from_vecMul G hUnit ![1,-a,-b] 0 D hD.ne' hProduct
    refine ⟨hUnit, ?_, ?_⟩
    · rw [hRow]
      simp [one_div]
    · simp only [Matrix.mulVec, hRow, dickeyFullerAffineScore, dickeyFullerAffineScoreLimit]
      change (∑ j : Fin 3, (![(1:ℝ), -a, -b] j / D) * ![(u^2 - (0:ℝ)^2 - 1)/2, u-0, u-m] j) = _
      rw [Fin.sum_univ_three]
      simp [a,b]
      ring

/-- Projection on the intercept or on the intercept and linear trend
reduces the quadratic path integral by the corresponding Gram quadratic form. -/
theorem dickeyFuller_affineSchur_eq {d : DFDeterministic} (hd : d = .intercept ∨ d = .trend)
    (p : UnitPath 1) (hp : Continuous (fun t : UnitTime => p (t,0))) :
    dickeyFullerAffineSchur d (scalarPathSquareIntegral p)
      ((unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0) ((unitPathIntegral id 0 1 p).ofLp 0) =
      scalarPathSquareIntegral (dfLimitPath d p) := by
  let v := unitPathCoordinate p 0
  let m := ∫ t in (0:ℝ)..1, v t
  let h := ∫ t in (0:ℝ)..1, t * v t
  let q := scalarPathSquareIntegral p
  have hm : (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0 = m := by
    change (∫ t in (0:ℝ)..1, 1 * v t) = _
    simp only [one_mul, m]
  have hh : (unitPathIntegral id 0 1 p).ofLp 0 = h := rfl
  rw [hm, hh]
  have hv : ContinuousOn v (Icc (0:ℝ) 1) := by
    apply (hp.comp continuous_projIcc).continuousOn.congr
    intro t ht
    change unitPathCoordinate p 0 t = p (projIcc 0 1 zero_le_one t,0)
    simp only [unitPathCoordinate, dite_eq_left ht, projIcc_of_mem zero_le_one ht]
  have hExpand a b :
      scalarPathSquareIntegral (removeAffinePath p (fun _ => a) (fun _ => b)) =
        q - 2*a*m - 2*b*h + a^2 + a*b + b^2/3 := by
    let V (t : ℝ) := v t^2
    let A (t : ℝ) := (-2*a)*v t
    let B (t : ℝ) := (-2*b)*(t*v t)
    let C (_ : ℝ) := a^2
    let D (t : ℝ) := (2*a*b)*t
    let E (t : ℝ) := b^2*t^2
    have hV : IntervalIntegrable V volume 0 1 := (hv.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hA : IntervalIntegrable A volume 0 1 :=
      (continuousOn_const.mul hv).intervalIntegrable_of_Icc zero_le_one
    have hB : IntervalIntegrable B volume 0 1 :=
      (continuousOn_const.mul (continuous_id.continuousOn.mul hv)).intervalIntegrable_of_Icc zero_le_one
    have hC : IntervalIntegrable C volume 0 1 := intervalIntegrable_const
    have hDt : Continuous D := continuous_const.mul continuous_id
    have hEt : Continuous E := continuous_const.mul (continuous_id.pow 2)
    unfold scalarPathSquareIntegral
    calc
      _ = ∫ t in (0:ℝ)..1, (V+A+B+C+D+E) t := by
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [uIcc_of_le zero_le_one] at ht
        have hq : unitPathCoordinate (removeAffinePath p (fun _ => a) (fun _ => b)) 0 t =
            v t - a - t*b := by
          simp only [v, unitPathCoordinate, dite_eq_left ht]
          rfl
        rw [hq]
        simp only [Pi.add_apply, V, A, B, C, D, E]
        ring
      _ = _ := by
        simp only [Pi.add_apply]
        rw [intervalIntegral.integral_add ((((hV.add hA).add hB).add hC).add (hDt.intervalIntegrable 0 1))
            (hEt.intervalIntegrable 0 1),
          intervalIntegral.integral_add (((hV.add hA).add hB).add hC) (hDt.intervalIntegrable 0 1),
          intervalIntegral.integral_add ((hV.add hA).add hB) hC,
          intervalIntegral.integral_add (hV.add hA) hB, intervalIntegral.integral_add hV hA]
        have hDval : (∫ t in (0:ℝ)..1, D t) = a*b := by
          change (∫ t in (0:ℝ)..1, (2*a*b)*t) = _
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
        rw [hDval]
        simp [V, A, B, C, E, q, m, h, scalarPathSquareIntegral, v, intervalIntegral.integral_const_mul,
          integral_pow]
        ring
  rcases hd with rfl | rfl
  · have hmFun : (unitPathIntegral (fun _ => 1) 0 1 p).ofLp = fun _ => m := by
      funext j
      rw [Subsingleton.elim j 0, hm]
    simp only [dfLimitPath, demeanedBrownianPath, dickeyFullerAffineSchur, hmFun]
    rw [show (0 : Fin 1 → ℝ) = (fun _ => 0) from rfl, hExpand]
    change q - m^2 = _
    ring
  · have ha : brownianTrendCoefficient p 0 = fun _ => 4*m-6*h := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [brownianTrendCoefficient, hm, hh]
    have hb : brownianTrendCoefficient p 1 = fun _ => -6*m+12*h := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [brownianTrendCoefficient, hm, hh]
    simp only [dfLimitPath, detrendedBrownianPath, dickeyFullerAffineSchur, ha, hb]
    rw [hExpand]
    change q - (4*m-6*h)*m - (-6*m+12*h)*h = _
    ring

end Hansen_METRICS.Ch16

