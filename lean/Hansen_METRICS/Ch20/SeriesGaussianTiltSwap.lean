import StatLean.AsymptoticStatistics.ForMathlib.GaussianMGF
import StatLean.HypothesisTesting.ForMathlib.NoncentralChiSquared
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-
Ported from StatLean (Apache-2.0), pinned revision f3547e2b6d52fa7a3d1b2fc0c5347a6cca4ccba5.
Source: StatLean/HypothesisTesting/ForMathlib/MultivariateBerryEsseen.lean.
This file extracts the Gaussian tilt remainder and the single smoothed swap
for the quantitative coupling used by Hansen's Econometrics Result 20.21.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Real

namespace Hansen_METRICS.Ch20

variable {k : ℕ}

private lemma stdGaussian_map_inner_unit (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) :
    Measure.map (fun y => ⟪u, y⟫_ℝ) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1)
      = gaussianReal 0 1 := by
  rw [multivariateGaussian_map_inner_eq_gaussianReal u Matrix.PosSemidef.one]
  congr 1
  have hstar : star u.ofLp = u.ofLp := by ext i; simp
  have huu : u.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec u.ofLp = 1 := by
    rw [Matrix.one_mulVec]
    calc u.ofLp ⬝ᵥ u.ofLp
        = u.ofLp ⬝ᵥ star u.ofLp := by rw [hstar]
      _ = ⟪u, u⟫_ℝ := (EuclideanSpace.inner_eq_star_dotProduct u u).symm
      _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
      _ = 1 := by rw [hu]; norm_num
  rw [huu, Real.toNNReal_one]

private lemma abs_exp_sub_taylor_two_le (x : ℝ) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * Real.exp |x| / 2 := by
  set G : ℝ → ℝ := fun u => ((x - u) ^ 2 / 2 + (x - u) + 1) * Real.exp u with hG
  have hderiv : ∀ u : ℝ, HasDerivAt G ((x - u) ^ 2 / 2 * Real.exp u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => (x - u) ^ 2 / 2 + (x - u) + 1)
        (-(x - u) - 1) u := by
      have hsub : HasDerivAt (fun u : ℝ => x - u) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub x
      have hsq : HasDerivAt (fun u : ℝ => (x - u) ^ 2) (2 * (x - u) * (-1)) u := by
        simpa using! hsub.pow 2
      have := ((hsq.div_const 2).add hsub).add_const (1 : ℝ)
      convert! this using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp u) u := Real.hasDerivAt_exp u
    have := h1.mul h2
    convert! this using 1
    ring
  have hint : ∫ u in (0 : ℝ)..x, (x - u) ^ 2 / 2 * Real.exp u = G x - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hGx : G x = Real.exp x := by simp [hG]
  have hG0 : G 0 = 1 + x + x ^ 2 / 2 := by simp [hG]; ring
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) x,
      ‖(x - u) ^ 2 / 2 * Real.exp u‖ ≤ x ^ 2 / 2 * Real.exp |x| := by
    intro u hu
    have hu' : |u| ≤ |x| := by
      rcases le_total (0 : ℝ) x with hx | hx
      · rw [Set.uIoc_of_le hx] at hu
        rw [abs_of_nonneg hu.1.le, abs_of_nonneg hx]
        exact hu.2
      · rw [Set.uIoc_of_ge hx] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hx]
        linarith [hu.1]
    have hxu : |x - u| ≤ |x| := by
      rcases le_total (0 : ℝ) x with hx | hx
      · rw [Set.uIoc_of_le hx] at hu
        rw [abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ x - u), abs_of_nonneg hx]
        linarith [hu.1]
      · rw [Set.uIoc_of_ge hx] at hu
        rw [abs_of_nonpos (by linarith [hu.1] : x - u ≤ 0), abs_of_nonpos hx]
        linarith [hu.2]
    have hsq : (x - u) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs (x - u), ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hxu 2
    have hexp : Real.exp u ≤ Real.exp |x| := Real.exp_le_exp.2 (le_trans (le_abs_self u) hu')
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x - u) ^ 2 / 2),
      abs_of_pos (Real.exp_pos u)]
    exact mul_le_mul (by linarith) hexp (Real.exp_pos u).le (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hint, hGx, hG0, Real.norm_eq_abs] at hle
  refine hle.trans ?_
  have hz : |x - 0| = |x| := by ring_nf
  rw [hz, show x ^ 2 = |x| ^ 2 from (sq_abs x).symm]
  nlinarith [abs_nonneg x, Real.exp_pos |x|]

private lemma self_le_exp (y : ℝ) : y ≤ Real.exp y := by
  have := Real.add_one_le_exp y
  linarith

private lemma abs_le_exp_add_exp (t : ℝ) : |t| ≤ Real.exp t + Real.exp (-t) := by
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [self_le_exp t, Real.exp_pos (-t)]
  · rw [h]; linarith [self_le_exp (-t), Real.exp_pos t]

private lemma exp_abs_le_exp_add_exp (t : ℝ) :
    Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [Real.exp_pos (-t)]
  · rw [h]; linarith [Real.exp_pos t]

private lemma sq_le_exp_add_exp (t : ℝ) : t ^ 2 ≤ 4 * (Real.exp t + Real.exp (-t)) := by
  have hkey : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ 4 * Real.exp y := by
    intro y hy
    have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp _
    have h2 : (0 : ℝ) ≤ y / 2 + 1 := by linarith
    have h3 : (y / 2 + 1) ^ 2 ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith
  have habs : |t| ^ 2 ≤ 4 * Real.exp |t| := hkey _ (abs_nonneg t)
  have hex := exp_abs_le_exp_add_exp t
  nlinarith [sq_abs t]

private lemma cube_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 3 ≤ 27 * Real.exp y := by
  have h1 : y / 3 + 1 ≤ Real.exp (y / 3) := Real.add_one_le_exp _
  have h2 : (0 : ℝ) ≤ y / 3 + 1 := by linarith
  have h3 : (y / 3 + 1) ^ 3 ≤ Real.exp (y / 3) ^ 3 := pow_le_pow_left₀ h2 h1 3
  have h4 : Real.exp (y / 3) ^ 3 = Real.exp y := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  nlinarith

private lemma integrable_exp_mul_gauss (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (a * t)) (gaussianReal 0 1) :=
  integrable_exp_mul_gaussianReal a

private lemma integral_exp_mul_gauss (a : ℝ) :
    (∫ t, Real.exp (a * t) ∂(gaussianReal 0 1)) = Real.exp (a ^ 2 / 2) := by
  rw [integral_exp_mul_gaussianReal 0 1 a]
  norm_num

private lemma exp_neg_mul_eq (a : ℝ) :
    (fun t : ℝ => Real.exp (-a * t)) = fun t : ℝ => Real.exp (-(a * t)) := by
  funext t; congr 1; ring

private lemma integrable_cosh (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (a * t) + Real.exp (-(a * t))) (gaussianReal 0 1) := by
  have h2 := integrable_exp_mul_gauss (-a)
  rw [exp_neg_mul_eq a] at h2
  exact (integrable_exp_mul_gauss a).add h2

private lemma integral_cosh (a : ℝ) :
    (∫ t, (Real.exp (a * t) + Real.exp (-(a * t))) ∂(gaussianReal 0 1))
      = 2 * Real.exp (a ^ 2 / 2) := by
  have h2 := integrable_exp_mul_gauss (-a)
  rw [exp_neg_mul_eq a] at h2
  rw [integral_add (integrable_exp_mul_gauss a) h2, ← exp_neg_mul_eq a,
    integral_exp_mul_gauss a, integral_exp_mul_gauss (-a), show (-a) ^ 2 = a ^ 2 by ring]
  ring

private lemma integrable_cosh_one :
    Integrable (fun t : ℝ => Real.exp t + Real.exp (-t)) (gaussianReal 0 1) := by
  have h := integrable_cosh 1
  simp only [one_mul] at h
  exact h

private lemma integral_cosh_one :
    (∫ t, (Real.exp t + Real.exp (-t)) ∂(gaussianReal 0 1)) = 2 * Real.exp (1 / 2) := by
  have h := integral_cosh 1
  simp only [one_mul] at h
  rw [h]
  norm_num

private lemma integral_cosh_two :
    (∫ t, (Real.exp (2 * t) + Real.exp (-(2 * t))) ∂(gaussianReal 0 1)) = 2 * Real.exp 2 := by
  rw [integral_cosh 2]
  norm_num

private lemma integrable_id_gauss : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := by
  refine Integrable.mono' integrable_cosh_one (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact abs_le_exp_add_exp t

private lemma integrable_sq_gauss : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
  refine Integrable.mono' (integrable_cosh_one.const_mul 4) (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  exact sq_le_exp_add_exp t

private noncomputable def tiltRemainder (s t : ℝ) : ℝ :=
  Real.exp (s * t - s ^ 2 / 2) - (1 + s * t + s ^ 2 * (t ^ 2 - 1) / 2)

private lemma integrable_exp_tilt (s : ℝ) :
    Integrable (fun t : ℝ => Real.exp (s * t - s ^ 2 / 2)) (gaussianReal 0 1) := by
  have hre : (fun t : ℝ => Real.exp (s * t - s ^ 2 / 2))
      = fun t : ℝ => Real.exp (-(s ^ 2 / 2)) * Real.exp (s * t) := by
    funext t; rw [← Real.exp_add]; congr 1; ring
  rw [hre]
  exact (integrable_exp_mul_gauss s).const_mul _

private lemma integral_exp_tilt (s : ℝ) :
    (∫ t, Real.exp (s * t - s ^ 2 / 2) ∂(gaussianReal 0 1)) = 1 := by
  have hre : (fun t : ℝ => Real.exp (s * t - s ^ 2 / 2))
      = fun t : ℝ => Real.exp (-(s ^ 2 / 2)) * Real.exp (s * t) := by
    funext t; rw [← Real.exp_add]; congr 1; ring
  rw [hre, integral_const_mul, integral_exp_mul_gauss s, ← Real.exp_add]
  norm_num

private lemma integrable_tiltRemainder (s : ℝ) :
    Integrable (fun t => tiltRemainder s t) (gaussianReal 0 1) :=
  (integrable_exp_tilt s).sub
    (((integrable_const (1 : ℝ)).add (integrable_id_gauss.const_mul s)).add
      (((integrable_sq_gauss.sub (integrable_const (1 : ℝ))).const_mul (s ^ 2)).div_const 2))

private lemma continuous_tiltRemainder (s : ℝ) : Continuous (fun t => tiltRemainder s t) := by
  unfold tiltRemainder
  fun_prop

private noncomputable def tiltEnvSmall (t : ℝ) : ℝ :=
  27 / 2 * Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t)))
    + ((Real.exp t + Real.exp (-t)) / 2 + 1 / 8)

private lemma integrable_tiltEnvSmall : Integrable tiltEnvSmall (gaussianReal 0 1) :=
  ((integrable_cosh 2).const_mul _).add
    ((integrable_cosh_one.div_const 2).add (integrable_const _))

private lemma integral_tiltEnvSmall_le :
    (∫ t, tiltEnvSmall t ∂(gaussianReal 0 1)) ≤ 30 * Real.exp 3 + 3 := by
  have hA : Integrable (fun t : ℝ =>
      27 / 2 * Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t)))) (gaussianReal 0 1) :=
    (integrable_cosh 2).const_mul _
  have hB : Integrable (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) (gaussianReal 0 1) :=
    integrable_cosh_one.div_const 2
  have hC : Integrable (fun _ : ℝ => (1 / 8 : ℝ)) (gaussianReal 0 1) := integrable_const _
  have hBC : Integrable (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2 + 1 / 8)
      (gaussianReal 0 1) := hB.add hC
  have hval : (∫ t, tiltEnvSmall t ∂(gaussianReal 0 1))
      = 27 / 2 * Real.exp 1 * (2 * Real.exp 2) + ((2 * Real.exp (1 / 2)) / 2 + 1 / 8) := by
    simp only [tiltEnvSmall]
    rw [integral_add hA hBC, integral_add hB hC, integral_const_mul, integral_div,
      integral_cosh_two, integral_cosh_one, integral_const]
    simp
  rw [hval]
  have he3 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hhalf : Real.exp (1 / 2) ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have hE31 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (2 : ℝ)]

private noncomputable def tiltEnvLarge (t : ℝ) : ℝ :=
  4 * (Real.exp t + Real.exp (-t)) + 1

private lemma integrable_tiltEnvLarge : Integrable tiltEnvLarge (gaussianReal 0 1) :=
  (integrable_cosh_one.const_mul 4).add (integrable_const _)

private lemma integral_tiltEnvLarge :
    (∫ t, tiltEnvLarge t ∂(gaussianReal 0 1)) = 4 * (2 * Real.exp (1 / 2)) + 1 := by
  simp only [tiltEnvLarge]
  rw [integral_add (integrable_cosh_one.const_mul 4) (integrable_const _), integral_const_mul,
    integral_cosh_one, integral_const]
  simp

private lemma abs_tiltRemainder_le_envSmall {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    |tiltRemainder s t| ≤ s ^ 3 * tiltEnvSmall t := by
  set x : ℝ := s * t - s ^ 2 / 2 with hx
  have hsplit : tiltRemainder s t
      = (Real.exp x - (1 + x + x ^ 2 / 2)) + (-(s ^ 3 * t / 2) + s ^ 4 / 8) := by
    simp only [tiltRemainder, hx]; ring
  have hxabs : |x| ≤ s * (|t| + 1 / 2) := by
    have h1 : |x| ≤ s * |t| + s ^ 2 / 2 := by
      rw [hx]
      calc |s * t - s ^ 2 / 2| ≤ |s * t| + |s ^ 2 / 2| := abs_sub _ _
        _ = s * |t| + s ^ 2 / 2 := by
            rw [abs_mul, abs_of_nonneg hs,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)]
    nlinarith
  have hcube : |x| ^ 3 ≤ s ^ 3 * (|t| + 1 / 2) ^ 3 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hxabs 3
    calc |x| ^ 3 ≤ (s * (|t| + 1 / 2)) ^ 3 := h
      _ = s ^ 3 * (|t| + 1 / 2) ^ 3 := by ring
  have hexpx : Real.exp |x| ≤ Real.exp (|t| + 1 / 2) := by
    refine Real.exp_le_exp.2 (hxabs.trans ?_)
    nlinarith [abs_nonneg t]
  have hbig : (|t| + 1 / 2) ^ 3 ≤ 27 * Real.exp (|t| + 1 / 2) := cube_le_exp (by positivity)
  have hexpabs : Real.exp (|t| + 1 / 2) * Real.exp (|t| + 1 / 2)
      = Real.exp 1 * Real.exp (2 * |t|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcosh2 : Real.exp (2 * |t|) ≤ Real.exp (2 * t) + Real.exp (-(2 * t)) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-(2 * t))]
    · rw [h]
      have he : Real.exp (2 * -t) = Real.exp (-(2 * t)) := by congr 1; ring
      rw [he]; linarith [Real.exp_pos (2 * t)]
  have hT := abs_exp_sub_taylor_two_le x
  have hterm1 : |x| ^ 3 * Real.exp |x| / 2
      ≤ s ^ 3 * (27 / 2 * Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t)))) := by
    have e1 : |x| ^ 3 * Real.exp |x|
        ≤ (s ^ 3 * (|t| + 1 / 2) ^ 3) * Real.exp (|t| + 1 / 2) :=
      mul_le_mul hcube hexpx (Real.exp_pos _).le (by positivity)
    have e2 : (s ^ 3 * (|t| + 1 / 2) ^ 3) * Real.exp (|t| + 1 / 2)
        ≤ (s ^ 3 * (27 * Real.exp (|t| + 1 / 2))) * Real.exp (|t| + 1 / 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ s ^ 3))
        (Real.exp_pos _).le
    have e3 : (s ^ 3 * (27 * Real.exp (|t| + 1 / 2))) * Real.exp (|t| + 1 / 2)
        = s ^ 3 * 27 * (Real.exp 1 * Real.exp (2 * |t|)) := by
      rw [mul_assoc (s ^ 3) _ _, mul_assoc, hexpabs]; ring
    have e5 : s ^ 3 * 27 * (Real.exp 1 * Real.exp (2 * |t|))
        ≤ s ^ 3 * 27 * (Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcosh2 (Real.exp_pos 1).le) (by positivity)
    have e6 : s ^ 3 * 27 * (Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t))))
        = 2 * (s ^ 3 * (27 / 2 * Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t))))) := by
      ring
    have hnn : (0 : ℝ) ≤ s ^ 3 * (27 / 2 * Real.exp 1
        * (Real.exp (2 * t) + Real.exp (-(2 * t)))) := by positivity
    linarith [e1, e2, e5]
  have hterm2 : |(-(s ^ 3 * t / 2) + s ^ 4 / 8)|
      ≤ s ^ 3 * ((Real.exp t + Real.exp (-t)) / 2) + s ^ 3 * (1 / 8 : ℝ) := by
    have hAdd := abs_add_le (-(s ^ 3 * t / 2)) (s ^ 4 / 8)
    have e1 : |(-(s ^ 3 * t / 2))| = s ^ 3 / 2 * |t| := by
      rw [abs_neg, show s ^ 3 * t / 2 = s ^ 3 / 2 * t by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 3 / 2)]
    have e2 : |s ^ 4 / 8| = s ^ 4 / 8 := abs_of_nonneg (by positivity)
    rw [e1, e2] at hAdd
    have h2 : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_nonneg hs 3]
    nlinarith [abs_le_exp_add_exp t, pow_nonneg hs 3]
  have hexpand : s ^ 3 * tiltEnvSmall t
      = s ^ 3 * (27 / 2 * Real.exp 1 * (Real.exp (2 * t) + Real.exp (-(2 * t))))
        + (s ^ 3 * ((Real.exp t + Real.exp (-t)) / 2) + s ^ 3 * (1 / 8 : ℝ)) := by
    simp only [tiltEnvSmall]; ring
  rw [hsplit, hexpand]
  calc |(Real.exp x - (1 + x + x ^ 2 / 2)) + (-(s ^ 3 * t / 2) + s ^ 4 / 8)|
      ≤ |Real.exp x - (1 + x + x ^ 2 / 2)| + |(-(s ^ 3 * t / 2) + s ^ 4 / 8)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith [hT, hterm1, hterm2]

private lemma integral_abs_tiltRemainder_le_of_le_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t, |tiltRemainder s t| ∂(gaussianReal 0 1)) ≤ (30 * Real.exp 3 + 3) * s ^ 3 := by
  refine (integral_mono (integrable_tiltRemainder s).abs
    (integrable_tiltEnvSmall.const_mul (s ^ 3)) (abs_tiltRemainder_le_envSmall hs hs1)).trans ?_
  rw [integral_const_mul]
  nlinarith [integral_tiltEnvSmall_le, pow_nonneg hs 3]

private lemma integral_abs_tiltRemainder_le_of_one_le {s : ℝ} (hs1 : 1 ≤ s) :
    (∫ t, |tiltRemainder s t| ∂(gaussianReal 0 1)) ≤ (30 * Real.exp 3 + 3) * s ^ 3 := by
  have hs : (0 : ℝ) ≤ s := by linarith
  have hA : Integrable (fun t : ℝ => Real.exp (s * t - s ^ 2 / 2)) (gaussianReal 0 1) :=
    integrable_exp_tilt s
  have hW : Integrable
      (fun t : ℝ => 1 + s * (Real.exp t + Real.exp (-t)) + s ^ 2 * tiltEnvLarge t / 2)
      (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).add (integrable_cosh_one.const_mul s)).add
      ((integrable_tiltEnvLarge.const_mul (s ^ 2)).div_const 2)
  have hpt : ∀ t : ℝ, |tiltRemainder s t|
      ≤ Real.exp (s * t - s ^ 2 / 2)
        + (1 + s * (Real.exp t + Real.exp (-t)) + s ^ 2 * tiltEnvLarge t / 2) := by
    intro t
    have ha := abs_le_exp_add_exp t
    have hb := sq_le_exp_add_exp t
    have hc : |1 + s * t + s ^ 2 * (t ^ 2 - 1) / 2|
        ≤ 1 + s * |t| + s ^ 2 * (t ^ 2 + 1) / 2 := by
      have e1 : |1 + s * t| ≤ 1 + s * |t| := by
        calc |1 + s * t| ≤ |(1 : ℝ)| + |s * t| := abs_add_le _ _
          _ = 1 + s * |t| := by rw [abs_one, abs_mul, abs_of_nonneg hs]
      have e2 : |s ^ 2 * (t ^ 2 - 1) / 2| ≤ s ^ 2 * (t ^ 2 + 1) / 2 := by
        rw [show s ^ 2 * (t ^ 2 - 1) / 2 = s ^ 2 / 2 * (t ^ 2 - 1) by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)]
        have habs : |t ^ 2 - 1| ≤ t ^ 2 + 1 := by
          rcases abs_cases (t ^ 2 - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg t]
        nlinarith [sq_nonneg s]
      calc |1 + s * t + s ^ 2 * (t ^ 2 - 1) / 2|
          ≤ |1 + s * t| + |s ^ 2 * (t ^ 2 - 1) / 2| := abs_add_le _ _
        _ ≤ (1 + s * |t|) + s ^ 2 * (t ^ 2 + 1) / 2 := by linarith
        _ = 1 + s * |t| + s ^ 2 * (t ^ 2 + 1) / 2 := by ring
    have h0 : |tiltRemainder s t|
        ≤ Real.exp (s * t - s ^ 2 / 2) + |1 + s * t + s ^ 2 * (t ^ 2 - 1) / 2| := by
      simp only [tiltRemainder]
      calc |Real.exp (s * t - s ^ 2 / 2) - (1 + s * t + s ^ 2 * (t ^ 2 - 1) / 2)|
          ≤ |Real.exp (s * t - s ^ 2 / 2)| + |1 + s * t + s ^ 2 * (t ^ 2 - 1) / 2| :=
            abs_sub _ _
        _ = _ := by rw [abs_of_pos (Real.exp_pos _)]
    simp only [tiltEnvLarge]
    nlinarith [sq_nonneg s, Real.exp_pos t, Real.exp_pos (-t)]
  have h1s : Integrable (fun t : ℝ => 1 + s * (Real.exp t + Real.exp (-t)))
      (gaussianReal 0 1) := (integrable_const (1 : ℝ)).add (integrable_cosh_one.const_mul s)
  have h2s : Integrable (fun t : ℝ => s ^ 2 * tiltEnvLarge t / 2) (gaussianReal 0 1) :=
    (integrable_tiltEnvLarge.const_mul (s ^ 2)).div_const 2
  have hWval : (∫ t, (1 + s * (Real.exp t + Real.exp (-t)) + s ^ 2 * tiltEnvLarge t / 2)
      ∂(gaussianReal 0 1))
      = 1 + s * (2 * Real.exp (1 / 2)) + s ^ 2 * (4 * (2 * Real.exp (1 / 2)) + 1) / 2 := by
    rw [integral_add h1s h2s,
      integral_add (integrable_const (1 : ℝ)) (integrable_cosh_one.const_mul s),
      integral_const, integral_const_mul, integral_cosh_one, integral_div, integral_const_mul,
      integral_tiltEnvLarge]
    simp
  refine (integral_mono (integrable_tiltRemainder s).abs (hA.add hW)
    (fun t => by simpa using hpt t)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hA hW, integral_exp_tilt s, hWval]
  have hhalf : Real.exp (1 / 2) ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have hE31 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hcube1 : s ≤ s ^ 3 := by nlinarith
  have hsq1 : s ^ 2 ≤ s ^ 3 := by nlinarith
  have hone : (1 : ℝ) ≤ s ^ 3 := by nlinarith
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

private lemma exists_tiltRemainder_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫ t, |tiltRemainder s t| ∂(gaussianReal 0 1)) ≤ C * s ^ 3 := by
  refine ⟨30 * Real.exp 3 + 3, by positivity, fun s hs => ?_⟩
  rcases le_total s 1 with h | h
  · exact integral_abs_tiltRemainder_le_of_le_one hs h
  · exact integral_abs_tiltRemainder_le_of_one_le h

private noncomputable def vecTiltRemainder (w z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.exp (⟪w, z⟫_ℝ - ‖w‖ ^ 2 / 2)
    - (1 + ⟪w, z⟫_ℝ + (⟪w, z⟫_ℝ ^ 2 - ‖w‖ ^ 2) / 2)

private lemma stdGaussian_map_inner_unit_eq {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    Measure.map (fun y : EuclideanSpace ℝ (Fin k) => ⟪u, y⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) = gaussianReal 0 1 := by
  have h := stdGaussian_map_inner_unit u hu
  rwa [multivariateGaussian_zero_one] at h

private lemma integral_comp_inner_unit_eq {φ : ℝ → ℝ} (hφ : Continuous φ)
    {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    (∫ z, φ (⟪u, z⟫_ℝ) ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
      = ∫ t, φ t ∂(gaussianReal 0 1) := by
  rw [← stdGaussian_map_inner_unit_eq hu, integral_map (by fun_prop) hφ.aestronglyMeasurable]

private lemma exists_unit_vecTiltRemainder_eq {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
      ∀ z, vecTiltRemainder w z = tiltRemainder ‖w‖ (⟪u, z⟫_ℝ) := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨u, hunit, hwu⟩ : ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧ w = ‖w‖ • u :=
    ⟨‖w‖⁻¹ • w, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw)]
      field_simp, by rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]⟩
  refine ⟨u, hunit, fun z => ?_⟩
  have hinner : ⟪w, z⟫_ℝ = ‖w‖ * ⟪u, z⟫_ℝ := by
    conv_lhs => rw [hwu]
    rw [real_inner_smul_left]
  simp only [vecTiltRemainder, tiltRemainder, hinner]
  ring

private lemma integral_abs_vecTiltRemainder_le {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → (∫ t, |tiltRemainder s t| ∂(gaussianReal 0 1)) ≤ C * s ^ 3)
    (w : EuclideanSpace ℝ (Fin k)) :
    (∫ z, |vecTiltRemainder w z| ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
      ≤ C * ‖w‖ ^ 3 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [vecTiltRemainder]
  · obtain ⟨u, hu, hrw⟩ := exists_unit_vecTiltRemainder_eq hw
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    simp_rw [hrw]
    rw [integral_comp_inner_unit_eq (φ := fun t => |tiltRemainder ‖w‖ t|)
      (continuous_tiltRemainder ‖w‖).abs hu]
    exact hC ‖w‖ hnw.le

private lemma integral_gaussian_shift_eq_tilt {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : Continuous g) (a : EuclideanSpace ℝ (Fin k)) :
    (∫ z, g (z + a) ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
      = ∫ z, g z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have hmapint : (∫ z, g (z + a) ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
      = ∫ z, g z ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun y => y + a)) := by
    rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
  rw [hmapint, ← stdGaussian_withDensity_exp_shift a,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

private lemma memLp_norm_gauss (p : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) => ‖z‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have hL : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      ((p : ℕ) : ℝ≥0∞) (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    IsGaussian.memLp_id _ _ (by simp)
  simpa using hL.integrable_norm_pow'

private lemma integrable_norm_gauss :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) => ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have := memLp_norm_gauss (k := k) 1
  simpa using this

private lemma integrable_exp_inner_gauss (a : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) => Real.exp ⟪a, z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_inner_stdGaussian a]
  exact (Real.exp_pos _).ne'

private lemma integrable_mul_exp_tilt_gauss {G : EuclideanSpace ℝ (Fin k) → ℝ}
    (hG : Continuous G) (hGb : ∀ x, |G x| ≤ 1) (a : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun z => G z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have hre : (fun z : EuclideanSpace ℝ (Fin k) => G z * Real.exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2))
      = fun z => Real.exp (-(‖a‖ ^ 2 / 2)) * (G z * Real.exp ⟪a, z⟫_ℝ) := by
    funext z
    rw [show ⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2 = -(‖a‖ ^ 2 / 2) + ⟪a, z⟫_ℝ by ring, Real.exp_add]
    ring
  rw [hre]
  refine Integrable.const_mul ?_ _
  refine Integrable.mono' (integrable_exp_inner_gauss a) (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [hGb z, Real.exp_pos ⟪a, z⟫_ℝ, abs_nonneg (G z)]

private lemma integrable_mul_tiltPoly_gauss {G : EuclideanSpace ℝ (Fin k) → ℝ}
    (hG : Continuous G) (hGb : ∀ x, |G x| ≤ 1) (a : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun z => G z * (1 + ⟪a, z⟫_ℝ + (⟪a, z⟫_ℝ ^ 2 - ‖a‖ ^ 2) / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin k) => ⟪a, z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    refine Integrable.mono' (integrable_norm_gauss.const_mul ‖a‖) (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm a z
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin k) => ⟪a, z⟫_ℝ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    refine Integrable.mono' ((memLp_norm_gauss (k := k) 2).const_mul (‖a‖ ^ 2)) (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := abs_real_inner_le_norm a z
    nlinarith [abs_nonneg (⟪a, z⟫_ℝ), sq_abs (⟪a, z⟫_ℝ), norm_nonneg a, norm_nonneg z]
  have hpoly : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) => 1 + ⟪a, z⟫_ℝ + (⟪a, z⟫_ℝ ^ 2 - ‖a‖ ^ 2) / 2)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    ((integrable_const (1 : ℝ)).add h1).add ((h2.sub (integrable_const _)).div_const 2)
  refine Integrable.mono' hpoly.abs (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [hGb z, abs_nonneg (G z),
    abs_nonneg (1 + ⟪a, z⟫_ℝ + (⟪a, z⟫_ℝ ^ 2 - ‖a‖ ^ 2) / 2)]

private lemma integrable_vecTiltRemainder (a : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun z => vecTiltRemainder a z)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have h1 := integrable_mul_exp_tilt_gauss (G := fun _ : EuclideanSpace ℝ (Fin k) => (1 : ℝ))
    continuous_const (fun _ => by norm_num) a
  have h2 := integrable_mul_tiltPoly_gauss (G := fun _ : EuclideanSpace ℝ (Fin k) => (1 : ℝ))
    continuous_const (fun _ => by norm_num) a
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, one_mul, vecTiltRemainder]

private lemma tiltPoly_fubini {τ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure τ]
    (hmean : ∀ u : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ ∂τ) = 0)
    (hcov : ∀ u v : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂τ) = ⟪u, v⟫_ℝ)
    (hτ1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖) τ)
    (hτ2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) τ)
    (hdim : (∫ y, ‖y‖ ^ 2 ∂τ) = (k : ℝ))
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hGb : ∀ x, |G x| ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun y => ∫ z, G z * (1 + ⟪lam • y, z⟫_ℝ
        + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) τ
      ∧ (∫ y, (∫ z, G z * (1 + ⟪lam • y, z⟫_ℝ
          + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ)
        = ∫ z, G z * (1 + lam ^ 2 * (‖z‖ ^ 2 - (k : ℝ)) / 2)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  classical
  set γ : Measure (EuclideanSpace ℝ (Fin k)) := stdGaussian (EuclideanSpace ℝ (Fin k)) with hγ
  have hsmul : ∀ (y z : EuclideanSpace ℝ (Fin k)),
      ⟪lam • y, z⟫_ℝ = lam * ⟪y, z⟫_ℝ := fun y z => real_inner_smul_left _ _ _
  have hnsmul : ∀ y : EuclideanSpace ℝ (Fin k), ‖lam • y‖ ^ 2 = lam ^ 2 * ‖y‖ ^ 2 := by
    intro y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam, mul_pow]
  -- the product-integrability of the polynomial integrand
  have henv : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      1 + lam * (‖p.1‖ * ‖p.2‖)
        + (lam ^ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) + lam ^ 2 * ‖p.1‖ ^ 2) / 2) (τ.prod γ) := by
    have e1 : Integrable (fun _ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        (1 : ℝ)) (τ.prod γ) := integrable_const _
    have e2 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        lam * (‖p.1‖ * ‖p.2‖)) (τ.prod γ) :=
      (hτ1.mul_prod integrable_norm_gauss).const_mul lam
    have e3 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        lam ^ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)) (τ.prod γ) :=
      (hτ2.mul_prod (memLp_norm_gauss (k := k) 2)).const_mul (lam ^ 2)
    have e4 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        lam ^ 2 * ‖p.1‖ ^ 2) (τ.prod γ) := (hτ2.comp_fst γ).const_mul (lam ^ 2)
    have e34 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        lam ^ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) + lam ^ 2 * ‖p.1‖ ^ 2) (τ.prod γ) := e3.add e4
    exact (e1.add e2).add (e34.div_const 2)
  have hprod : Integrable (Function.uncurry fun (y z : EuclideanSpace ℝ (Fin k)) =>
      G z * (1 + ⟪lam • y, z⟫_ℝ + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2)) (τ.prod γ) := by
    refine Integrable.mono' henv (by fun_prop) ?_
    filter_upwards with p
    obtain ⟨y, z⟩ := p
    set ip : ℝ := ⟪y, z⟫_ℝ with hip
    have hin : |ip| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm _ _
    have hsq : ip ^ 2 ≤ ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
      calc ip ^ 2 = |ip| ^ 2 := (sq_abs _).symm
        _ ≤ (‖y‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hin 2
        _ = ‖y‖ ^ 2 * ‖z‖ ^ 2 := by ring
    have hval : (Function.uncurry fun (y z : EuclideanSpace ℝ (Fin k)) =>
        G z * (1 + ⟪lam • y, z⟫_ℝ + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2)) (y, z)
        = G z * (1 + lam * ip + (lam ^ 2 * ip ^ 2 - lam ^ 2 * ‖y‖ ^ 2) / 2) := by
      simp only [Function.uncurry, hsmul, hnsmul, hip]
      ring
    rw [Real.norm_eq_abs, hval]
    have p1 : lam * ip ≤ lam * (‖y‖ * ‖z‖) := by nlinarith [hlam, hin, le_abs_self ip]
    have p2 : -(lam * (‖y‖ * ‖z‖)) ≤ lam * ip := by nlinarith [hlam, hin, neg_abs_le ip]
    have p3 : lam ^ 2 * ip ^ 2 ≤ lam ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
    have p4 : (0 : ℝ) ≤ lam ^ 2 * ‖y‖ ^ 2 := by positivity
    have p5 : (0 : ℝ) ≤ lam ^ 2 * ip ^ 2 := by positivity
    have hpabs : |1 + lam * ip + (lam ^ 2 * ip ^ 2 - lam ^ 2 * ‖y‖ ^ 2) / 2|
        ≤ 1 + lam * (‖y‖ * ‖z‖)
          + (lam ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2) + lam ^ 2 * ‖y‖ ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hnn : (0 : ℝ) ≤ 1 + lam * (‖y‖ * ‖z‖)
        + (lam ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2) + lam ^ 2 * ‖y‖ ^ 2) / 2 := by
      have : (0 : ℝ) ≤ lam * (‖y‖ * ‖z‖) := by positivity
      have h2 : (0 : ℝ) ≤ lam ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2) := by positivity
      linarith
    calc |G z * (1 + lam * ip + (lam ^ 2 * ip ^ 2 - lam ^ 2 * ‖y‖ ^ 2) / 2)|
        = |G z| * |1 + lam * ip + (lam ^ 2 * ip ^ 2 - lam ^ 2 * ‖y‖ ^ 2) / 2| := abs_mul _ _
      _ ≤ 1 * (1 + lam * (‖y‖ * ‖z‖)
            + (lam ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2) + lam ^ 2 * ‖y‖ ^ 2) / 2) :=
          mul_le_mul (hGb z) hpabs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  -- the inner `τ`-integral
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ⟪y, z⟫_ℝ) τ := by
    refine Integrable.mono' (hτ1.mul_const ‖z‖) (by fun_prop) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm y z
  have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ⟪y, z⟫_ℝ ^ 2) τ := by
    refine Integrable.mono' (hτ2.mul_const (‖z‖ ^ 2)) (by fun_prop) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_real_inner_le_norm y z, abs_nonneg (⟪y, z⟫_ℝ), sq_abs (⟪y, z⟫_ℝ),
      norm_nonneg y, norm_nonneg z]
  have hmeanz : (∫ y, ⟪y, z⟫_ℝ ∂τ) = 0 := by
    have h := hmean z
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (real_inner_comm y z).symm)
  have hcovz : (∫ y, ⟪y, z⟫_ℝ ^ 2 ∂τ) = ‖z‖ ^ 2 := by
    have h := hcov z z
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [sq, ← real_inner_comm y z])
  have hinner : (∫ y, G z * (1 + ⟪lam • y, z⟫_ℝ
      + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2) ∂τ)
      = G z * (1 + lam ^ 2 * (‖z‖ ^ 2 - (k : ℝ)) / 2) := by
    have hrwf : (fun y : EuclideanSpace ℝ (Fin k) => G z * (1 + ⟪lam • y, z⟫_ℝ
        + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2))
        = fun y => G z * ((1 + lam * ⟪y, z⟫_ℝ)
          + (lam ^ 2 * ⟪y, z⟫_ℝ ^ 2 - lam ^ 2 * ‖y‖ ^ 2) / 2) := by
      funext y
      rw [hsmul y z, hnsmul y]
      ring
    rw [hrwf, integral_const_mul]
    congr 1
    have i1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => 1 + lam * ⟪y, z⟫_ℝ) τ :=
      (integrable_const (1 : ℝ)).add (h1.const_mul lam)
    have i2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) =>
        (lam ^ 2 * ⟪y, z⟫_ℝ ^ 2 - lam ^ 2 * ‖y‖ ^ 2) / 2) τ :=
      ((h2.const_mul (lam ^ 2)).sub (hτ2.const_mul (lam ^ 2))).div_const 2
    rw [integral_add i1 i2,
      integral_add (integrable_const (1 : ℝ)) (h1.const_mul lam), integral_const,
      integral_const_mul, hmeanz, integral_div,
      integral_sub (h2.const_mul (lam ^ 2)) (hτ2.const_mul (lam ^ 2)),
      integral_const_mul, integral_const_mul, hcovz, hdim]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    ring
  simpa using hinner

private lemma integral_gaussian_smoothed_sub_common_eq
    {τ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure τ]
    (hmean : ∀ u : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ ∂τ) = 0)
    (hcov : ∀ u v : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂τ) = ⟪u, v⟫_ℝ)
    (hτ1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖) τ)
    (hτ2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) τ)
    (hdim : (∫ y, ‖y‖ ^ 2 ∂τ) = (k : ℝ))
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hF : Continuous F) (hFb : ∀ x, |F x| ≤ 1)
    (v : EuclideanSpace ℝ (Fin k)) {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) :
    Integrable (fun y => ∫ z, F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) τ
      ∧ (∫ y, (∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ)
          - ∫ z, F (v + σ • z) * (1 + (c / σ) ^ 2 * (‖z‖ ^ 2 - (k : ℝ)) / 2)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))
        = ∫ y, (∫ z, F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ := by
  classical
  set lam : ℝ := c / σ with hlamdef
  have hlam : (0 : ℝ) ≤ lam := div_nonneg hc hσ.le
  have hsc : σ * lam = c := by rw [hlamdef]; field_simp
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun z => F (v + σ • z) with hGdef
  have hGcont : Continuous G := by rw [hGdef]; fun_prop
  have hGb : ∀ x, |G x| ≤ 1 := fun x => hFb _
  have hGRint : ∀ a : EuclideanSpace ℝ (Fin k),
      Integrable (fun z => G z * vecTiltRemainder a z)
        (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    intro a
    refine ((integrable_mul_exp_tilt_gauss hGcont hGb a).sub
      (integrable_mul_tiltPoly_gauss hGcont hGb a)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, vecTiltRemainder]
    ring
  -- (i) each inner integral is a Cameron-Martin tilt integral
  have hshift : ∀ y : EuclideanSpace ℝ (Fin k),
      (∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
        = ∫ z, G z * Real.exp (⟪lam • y, z⟫_ℝ - ‖lam • y‖ ^ 2 / 2)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    intro y
    have hpt : ∀ z : EuclideanSpace ℝ (Fin k),
        F (v + σ • z + c • y) = G (z + lam • y) := by
      intro z
      have harg : v + σ • (z + lam • y) = v + σ • z + c • y := by
        rw [smul_add, smul_smul, hsc, ← add_assoc]
      simp only [hGdef]
      rw [harg]
    simp_rw [hpt]
    exact integral_gaussian_shift_eq_tilt hGcont (lam • y)
  -- (ii) split the tilt into its quadratic Taylor part and the remainder
  have hsplit : ∀ y : EuclideanSpace ℝ (Fin k),
      (∫ z, G z * Real.exp (⟪lam • y, z⟫_ℝ - ‖lam • y‖ ^ 2 / 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
        = (∫ z, G z * (1 + ⟪lam • y, z⟫_ℝ
            + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k))))
          + ∫ z, G z * vecTiltRemainder (lam • y) z
              ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    intro y
    rw [← integral_add (integrable_mul_tiltPoly_gauss hGcont hGb (lam • y)) (hGRint (lam • y))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [vecTiltRemainder]
    ring
  -- integrability of the two `y`-integrands
  have hΦcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) =>
      ∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) := by
    refine continuous_of_dominated (fun y => (hF.comp (by fun_prop)).aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall fun z => ?_) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun z => by fun_prop)
    rw [Real.norm_eq_abs]
    exact hFb _
  have hΦint : Integrable (fun y : EuclideanSpace ℝ (Fin k) =>
      ∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) τ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hΦcont.aestronglyMeasurable ?_
    filter_upwards with y
    have h := norm_integral_le_of_norm_le_const
      (μ := stdGaussian (EuclideanSpace ℝ (Fin k))) (C := (1 : ℝ))
      (f := fun z => F (v + σ • z + c • y))
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hFb _)
    simpa using h
  obtain ⟨hQint, hQval⟩ := tiltPoly_fubini hmean hcov hτ1 hτ2 hdim hGcont hGb hlam
  have hRint : Integrable (fun y : EuclideanSpace ℝ (Fin k) =>
      ∫ z, G z * vecTiltRemainder (lam • y) z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) τ := by
    refine (hΦint.sub hQint).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, hshift y, hsplit y]
    ring
  have hsum : (∫ y, (∫ z, F (v + σ • z + c • y)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ)
      = (∫ y, (∫ z, G z * (1 + ⟪lam • y, z⟫_ℝ
          + (⟪lam • y, z⟫_ℝ ^ 2 - ‖lam • y‖ ^ 2) / 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ)
        + ∫ y, (∫ z, G z * vecTiltRemainder (lam • y) z
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ := by
    rw [← integral_add hQint hRint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hshift y, hsplit y]
  refine ⟨by simpa only [hGdef] using hRint, ?_⟩
  rw [hsum, hQval, hGdef, add_sub_cancel_left]

private lemma abs_integral_gaussian_smoothed_sub_common_le {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → (∫ t, |tiltRemainder s t| ∂(gaussianReal 0 1)) ≤ C * s ^ 3)
    {τ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure τ]
    (hmean : ∀ u : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ ∂τ) = 0)
    (hcov : ∀ u v : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂τ) = ⟪u, v⟫_ℝ)
    (hτ1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖) τ)
    (hτ2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) τ)
    (hτ3 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 3) τ)
    (hdim : (∫ y, ‖y‖ ^ 2 ∂τ) = (k : ℝ))
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hF : Continuous F) (hFb : ∀ x, |F x| ≤ 1)
    (v : EuclideanSpace ℝ (Fin k)) {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) :
    |(∫ y, (∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ)
        - ∫ z, F (v + σ • z) * (1 + (c / σ) ^ 2 * (‖z‖ ^ 2 - (k : ℝ)) / 2)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))|
      ≤ C * (c / σ) ^ 3 * ∫ y, ‖y‖ ^ 3 ∂τ := by
  classical
  obtain ⟨hRint, heq⟩ := integral_gaussian_smoothed_sub_common_eq hmean hcov hτ1 hτ2 hdim
    hF hFb v hσ hc
  rw [heq]
  have hlam : (0 : ℝ) ≤ c / σ := div_nonneg hc hσ.le
  have hGcont : Continuous (fun z : EuclideanSpace ℝ (Fin k) => F (v + σ • z)) := by fun_prop
  have hGb : ∀ x : EuclideanSpace ℝ (Fin k), |F (v + σ • x)| ≤ 1 := fun x => hFb _
  have hGRint : ∀ a : EuclideanSpace ℝ (Fin k),
      Integrable (fun z => F (v + σ • z) * vecTiltRemainder a z)
        (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    intro a
    refine ((integrable_mul_exp_tilt_gauss hGcont hGb a).sub
      (integrable_mul_tiltPoly_gauss hGcont hGb a)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, vecTiltRemainder]
    ring
  -- the remainder bound
  have hbnd : ∀ y : EuclideanSpace ℝ (Fin k),
      |∫ z, F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))| ≤ C * (c / σ) ^ 3 * ‖y‖ ^ 3 := by
    intro y
    calc |∫ z, F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))|
        ≤ ∫ z, |F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z|
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := abs_integral_le_integral_abs
      _ ≤ ∫ z, |vecTiltRemainder ((c / σ) • y) z|
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
          refine integral_mono (hGRint _).abs (integrable_vecTiltRemainder _).abs fun z => ?_
          rw [abs_mul]
          nlinarith [hGb z, abs_nonneg (F (v + σ • z)),
            abs_nonneg (vecTiltRemainder ((c / σ) • y) z)]
      _ ≤ C * ‖(c / σ) • y‖ ^ 3 := integral_abs_vecTiltRemainder_le hC _
      _ = C * (c / σ) ^ 3 * ‖y‖ ^ 3 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam, mul_pow]
          ring
  calc |∫ y, (∫ z, F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂τ|
      ≤ ∫ y, |∫ z, F (v + σ • z) * vecTiltRemainder ((c / σ) • y) z
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))| ∂τ := abs_integral_le_integral_abs
    _ ≤ ∫ y, C * (c / σ) ^ 3 * ‖y‖ ^ 3 ∂τ :=
        integral_mono hRint.abs (hτ3.const_mul _) hbnd
    _ = C * (c / σ) ^ 3 * ∫ y, ‖y‖ ^ 3 ∂τ := integral_const_mul _ _

private lemma abs_integral_gaussian_smoothed_swap_le {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → (∫ t, |tiltRemainder s t| ∂(gaussianReal 0 1)) ≤ C * s ^ 3)
    {ν ρ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hmeanν : ∀ u : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ ∂ν) = 0)
    (hcovν : ∀ u v : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂ν) = ⟪u, v⟫_ℝ)
    (hν1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖) ν)
    (hν2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) ν)
    (hν3 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 3) ν)
    (hνdim : (∫ y, ‖y‖ ^ 2 ∂ν) = (k : ℝ))
    (hmeanρ : ∀ u : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ ∂ρ) = 0)
    (hcovρ : ∀ u v : EuclideanSpace ℝ (Fin k), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂ρ) = ⟪u, v⟫_ℝ)
    (hρ1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖) ρ)
    (hρ2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) ρ)
    (hρ3 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 3) ρ)
    (hρdim : (∫ y, ‖y‖ ^ 2 ∂ρ) = (k : ℝ))
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hF : Continuous F) (hFb : ∀ x, |F x| ≤ 1)
    (v : EuclideanSpace ℝ (Fin k)) {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) :
    |(∫ y, (∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂ν)
        - (∫ y, (∫ z, F (v + σ • z + c • y)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂ρ)|
      ≤ C * (c / σ) ^ 3 * ((∫ y, ‖y‖ ^ 3 ∂ν) + (∫ y, ‖y‖ ^ 3 ∂ρ)) := by
  have hν := abs_integral_gaussian_smoothed_sub_common_le hC hmeanν hcovν hν1 hν2 hν3 hνdim
    hF hFb v hσ hc
  have hρ := abs_integral_gaussian_smoothed_sub_common_le hC hmeanρ hcovρ hρ1 hρ2 hρ3 hρdim
    hF hFb v hσ hc
  set A : ℝ := ∫ y, (∫ z, F (v + σ • z + c • y)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂ν with hA
  set B : ℝ := ∫ y, (∫ z, F (v + σ • z + c • y)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))) ∂ρ with hB
  set D : ℝ := ∫ z, F (v + σ • z) * (1 + (c / σ) ^ 2 * (‖z‖ ^ 2 - (k : ℝ)) / 2)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) with hD
  have htri : |A - B| ≤ |A - D| + |B - D| := by
    have h := abs_sub (A - D) (B - D)
    calc |A - B| = |(A - D) - (B - D)| := by ring_nf
      _ ≤ |A - D| + |B - D| := abs_sub _ _
  have hexp : C * (c / σ) ^ 3 * ((∫ y, ‖y‖ ^ 3 ∂ν) + (∫ y, ‖y‖ ^ 3 ∂ρ))
      = C * (c / σ) ^ 3 * (∫ y, ‖y‖ ^ 3 ∂ν) + C * (c / σ) ^ 3 * (∫ y, ‖y‖ ^ 3 ∂ρ) := by ring
  rw [hexp]
  linarith [htri, hν, hρ]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A single Gaussian-smoothed Lindeberg replacement has a cubic error with
one constant for every finite dimension. -/
theorem series_exists_uniform_gaussian_smoothed_swap :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}
    {ν ρ : Measure (EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (_hmeanν : ∀ u : EuclideanSpace ℝ (Fin q), (∫ y, ⟪u, y⟫_ℝ ∂ν) = 0)
    (_hcovν : ∀ u v : EuclideanSpace ℝ (Fin q), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂ν) = ⟪u, v⟫_ℝ)
    (_hν1 : Integrable (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖) ν)
    (_hν2 : Integrable (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖ ^ 2) ν)
    (_hν3 : Integrable (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖ ^ 3) ν)
    (_hνdim : (∫ y, ‖y‖ ^ 2 ∂ν) = (q : ℝ))
    (_hmeanρ : ∀ u : EuclideanSpace ℝ (Fin q), (∫ y, ⟪u, y⟫_ℝ ∂ρ) = 0)
    (_hcovρ : ∀ u v : EuclideanSpace ℝ (Fin q), (∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂ρ) = ⟪u, v⟫_ℝ)
    (_hρ1 : Integrable (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖) ρ)
    (_hρ2 : Integrable (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖ ^ 2) ρ)
    (_hρ3 : Integrable (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖ ^ 3) ρ)
    (_hρdim : (∫ y, ‖y‖ ^ 2 ∂ρ) = (q : ℝ))
    {F : EuclideanSpace ℝ (Fin q) → ℝ} (_hF : Continuous F) (_hFb : ∀ x, |F x| ≤ 1)
    (v : EuclideanSpace ℝ (Fin q)) {σ c : ℝ} (_hσ : 0 < σ) (_hc : 0 ≤ c),
    |(∫ y, (∫ z, F (v + σ • z + c • y) ∂(stdGaussian (EuclideanSpace ℝ (Fin q)))) ∂ν)
        - (∫ y, (∫ z, F (v + σ • z + c • y)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin q)))) ∂ρ)|
      ≤ C * (c / σ) ^ 3 * ((∫ y, ‖y‖ ^ 3 ∂ν) + (∫ y, ‖y‖ ^ 3 ∂ρ)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_tiltRemainder_bound
  refine ⟨C, hC₀, ?_⟩
  intro q ν ρ hν hρ hmeanν hcovν hν1 hν2 hν3 hνdim hmeanρ hcovρ hρ1 hρ2 hρ3 hρdim F hF hFb v σ c hσ hc
  exact abs_integral_gaussian_smoothed_swap_le hC hmeanν hcovν hν1 hν2 hν3 hνdim
    hmeanρ hcovρ hρ1 hρ2 hρ3 hρdim hF hFb v hσ hc

end Hansen_METRICS.Ch20
