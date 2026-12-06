import Hansen_METRICS.Ch20.SeriesJacksonExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped Topology Polynomial Interval NNReal

namespace Hansen_METRICS.Ch20

private theorem circleConvolution_shift {g k : ℝ → ℝ}
    (hg : Function.Periodic g (2*Real.pi)) (hk : Function.Periodic k (2*Real.pi)) (θ : ℝ) :
    seriesCircleConvolution g k θ = ∫ t in -Real.pi..Real.pi, g (θ-t) * k t := by
  let F (u : ℝ) := g u * k (θ-u)
  have hF : Function.Periodic F (2*Real.pi) := by
    intro u
    dsimp only [F]
    rw [hg u, show θ-(u+2*Real.pi) = θ-u-2*Real.pi by ring]
    have h := hk (θ-u-2*Real.pi)
    rw [sub_add_cancel] at h
    rw [← h]
  have hPeriod : (∫ u in θ-Real.pi..θ+Real.pi, F u) = ∫ u in -Real.pi..Real.pi, F u := by
    have h := hF.intervalIntegral_add_eq (θ-Real.pi) (-Real.pi)
    rw [show θ-Real.pi+2*Real.pi = θ+Real.pi by ring,
      show -Real.pi+2*Real.pi = Real.pi by ring] at h
    exact h
  have hShift := intervalIntegral.integral_comp_sub_left (f := F) (a := -Real.pi) (b := Real.pi) θ
  rw [sub_neg_eq_add, hPeriod] at hShift
  exact hShift.symm.trans (by simp only [F, sub_sub_cancel])

private theorem jackson_convolution_error {q : ℕ} (hq : 0 < q) {g : ℝ → ℝ}
    (hG : Continuous g) (hPeriod : Function.Periodic g (2*Real.pi))
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y : ℝ, |g x-g y| ≤ L * |x-y|) (θ : ℝ) :
    let S := ∫ t in -Real.pi..Real.pi, seriesJacksonKernel q t
    |g θ - seriesCircleConvolution g (seriesJacksonKernel q) θ / S| ≤
      L * (32*(1+Real.pi^4)) / (q : ℝ) := by
  intro S
  let K := seriesJacksonKernel q
  obtain ⟨hK, _, hK0⟩ := seriesJacksonKernel_properties q
  have hQ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hMass : (q : ℝ)^3/32 ≤ S := seriesJacksonKernel_mass_lower hq
  have hS : 0 < S := (by positivity : 0 < (q : ℝ)^3/32).trans_le hMass
  have hOrd : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let Δ (t : ℝ) := (g θ - g (θ-t)) * K t
  have hShift : Continuous (fun t : ℝ => θ-t) := continuous_const.sub continuous_id
  have hΔ : Continuous Δ := (continuous_const.sub (hG.comp hShift)).mul hK
  have hMoment : Continuous (fun t : ℝ => L * (|t| * K t)) := continuous_const.mul (continuous_abs.mul hK)
  have hN : g θ - seriesCircleConvolution g K θ / S = (∫ t in -Real.pi..Real.pi, Δ t) / S := by
    rw [circleConvolution_shift hPeriod (seriesJacksonKernel_periodic q)]
    have ha : IntervalIntegrable (fun t => g θ * K t) volume (-Real.pi) Real.pi :=
      (continuous_const.mul hK).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun t => g (θ-t) * K t) volume (-Real.pi) Real.pi :=
      ((hG.comp hShift).mul hK).intervalIntegrable _ _
    simp only [Δ, sub_mul, intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul]
    change _ = (g θ * S - _)/S
    field_simp [hS.ne']
    rfl
  have hAbs : |∫ t in -Real.pi..Real.pi, Δ t| ≤ L * ((1+Real.pi^4)*(q : ℝ)^2) := by
    calc
      _ ≤ ∫ t in -Real.pi..Real.pi, |Δ t| := intervalIntegral.abs_integral_le_integral_abs hOrd
      _ ≤ ∫ t in -Real.pi..Real.pi, L * (|t| * K t) := by
        apply intervalIntegral.integral_mono_on hOrd (hΔ.abs.intervalIntegrable _ _) (hMoment.intervalIntegrable _ _)
        intro t _
        change |(g θ - g (θ-t)) * K t| ≤ L * (|t| * K t)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ K t from hK0 t), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hK0 t)
        simpa only [sub_sub_cancel] using hLip θ (θ-t)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (seriesJacksonKernel_first_moment hq) hL
  rw [hN, abs_div, abs_of_pos hS]
  calc
    _ ≤ (L * ((1+Real.pi^4)*(q : ℝ)^2))/S := div_le_div_of_nonneg_right hAbs hS.le
    _ ≤ (L * ((1+Real.pi^4)*(q : ℝ)^2))/((q : ℝ)^3/32) :=
      div_le_div_of_nonneg_left (mul_nonneg hL (by positivity)) (by positivity) hMass
    _ = _ := by field_simp [hQ.ne']

/-- ECON Theorem 20.1. A fixed first-order bound for polynomial approximation
on a compact interval. -/
def seriesJacksonConstant (a b : ℝ) := 128*(1+Real.pi^4)*((b-a)/2)

/-- ECON Theorem 20.1. The first-order Jackson estimate on a compact interval,
using only a Lipschitz bound on that interval. -/
theorem series_polynomial_jackson {a b : ℝ} (hab : a < b) (m : ℝ → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |m x-m y| ≤ L*|x-y|)
    {N : ℕ} (hN : 0 < N) :
    ∃ p : ℝ[X], p.natDegree < N ∧ ∀ x ∈ Icc a b,
      |m x-p.eval x| ≤ seriesJacksonConstant a b * L / (N : ℝ) := by
  let c := (a+b)/2
  let r := (b-a)/2
  have hr : 0 < r := div_pos (sub_pos.mpr hab) two_pos
  let Xcoord (θ : ℝ) := c+r*Real.cos θ
  let g (θ : ℝ) := m (Xcoord θ)
  have hX (θ : ℝ) : Xcoord θ ∈ Icc a b := by
    have hLo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hr.le
    have hHi := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr.le
    constructor <;> dsimp only [Xcoord, c, r] at * <;> linarith
  have hGLip (x y : ℝ) : |g x-g y| ≤ (L*r)*|x-y| := by
    calc
      _ ≤ L * |Xcoord x-Xcoord y| := hLip _ (hX x) _ (hX y)
      _ = L * (r * |Real.cos x-Real.cos y|) := by
        rw [show Xcoord x-Xcoord y = r*(Real.cos x-Real.cos y) by dsimp only [Xcoord]; ring,
          abs_mul, abs_of_pos hr]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y) hr.le) hL
  have hGL : LipschitzWith ⟨L*r,mul_nonneg hL hr.le⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (g x) (g y) ≤ (L*r)*dist x y
    simpa only [Real.dist_eq] using hGLip x y
  have hEven : Function.Even g := by intro θ; simp only [g, Xcoord, Real.cos_neg]
  have hPeriod : Function.Periodic g (2*Real.pi) := by intro θ; simp only [g, Xcoord, Real.cos_add_two_pi]
  let q := (N-1)/4+1
  have hQ : 0 < q := by dsimp only [q]; omega
  have hQN : 4*(q-1)<N := by dsimp only [q]; omega
  have hNQ : N≤4*q := by dsimp only [q]; omega
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hQ
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let S := ∫ t in -Real.pi..Real.pi, seriesJacksonKernel q t
  obtain ⟨p,hp,hEval⟩ := seriesJackson_polynomial_convolution hGL.continuous hEven q
  let A : ℝ[X] := (X - C c) * C r⁻¹
  have hA : A.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_C, add_zero] using Polynomial.natDegree_X_sub_C_le c)
  let P := C S⁻¹ * p.comp A
  have hP : P.natDegree ≤ 4*(q-1) := Polynomial.natDegree_mul_le.trans (by
    simp only [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hp hA).trans (by simp)))
  refine ⟨P,hP.trans_lt hQN,fun x hx => ?_⟩
  let z := (x-c)/r
  have hLo : -1 ≤ z := (le_div_iff₀ hr).mpr (by dsimp only [c,r]; linarith [hx.1])
  have hHi : z ≤ 1 := (div_le_iff₀ hr).mpr (by dsimp only [c,r]; linarith [hx.2])
  let θ := Real.arccos z
  have hCos : Real.cos θ = z := Real.cos_arccos hLo hHi
  have hXval : Xcoord θ = x := by
    have hz : r*z = x-c := by dsimp only [z]; field_simp [hr.ne']
    dsimp only [Xcoord]
    rw [hCos, hz]
    ring
  have hPval : P.eval x = seriesCircleConvolution g (seriesJacksonKernel q) θ / S := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    have hAz : A.eval x = Real.cos θ := by simp only [A, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, hCos, z, div_eq_mul_inv]
    rw [hAz, hEval, div_eq_inv_mul]
  have hInv : (q : ℝ)⁻¹ ≤ 4/(N : ℝ) := by
    rw [← one_div]
    apply (div_le_div_iff₀ hqR hNR).mpr
    simpa only [one_mul] using (show (N : ℝ) ≤ 4*(q : ℝ) by exact_mod_cast hNQ)
  calc
    _ = |g θ - seriesCircleConvolution g (seriesJacksonKernel q) θ / S| := by
      rw [hPval, show g θ = m x from congrArg m hXval]
    _ ≤ (L*r) * (32*(1+Real.pi^4)) / (q : ℝ) :=
      jackson_convolution_error hQ hGL.continuous hPeriod (mul_nonneg hL hr.le) hGLip θ
    _ ≤ ((L*r) * (32*(1+Real.pi^4))) * (4/(N : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by unfold seriesJacksonConstant; ring

end Hansen_METRICS.Ch20
