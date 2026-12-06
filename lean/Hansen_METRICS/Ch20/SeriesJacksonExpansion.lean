import Hansen_METRICS.Ch20.SeriesJacksonKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped Topology Polynomial Interval

namespace Hansen_METRICS.Ch20

private def cosineFrequency (n : ℤ) (θ : ℝ) := Real.cos ((n : ℝ) * θ)

private def cosineGenerators (d : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ n : ℤ, n.natAbs ≤ d ∧ f = cosineFrequency n}

private def cosineSpan (d : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (cosineGenerators d)

private theorem cosine_mem {n : ℤ} {d : ℕ} (h : n.natAbs ≤ d) : cosineFrequency n ∈ cosineSpan d :=
  Submodule.subset_span ⟨n,h,rfl⟩

private theorem cosineSpan_continuous {d : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosineSpan d) : Continuous f := by
  refine Submodule.span_induction (p := fun g _ => Continuous g) ?_ continuous_const ?_ ?_ hf
  · rintro _ ⟨n,_,rfl⟩
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  · intro _ _ _ _ h₁ h₂
    exact h₁.add h₂
  · intro a _ _ h
    exact continuous_const.smul h

private theorem cosineSpan_periodic {d : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosineSpan d) :
    Function.Periodic f (2 * Real.pi) := by
  refine Submodule.span_induction (p := fun g _ => Function.Periodic g (2 * Real.pi)) ?_ (fun _ => rfl) ?_ ?_ hf
  · rintro _ ⟨n,_,rfl⟩ θ
    dsimp only [cosineFrequency]
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  · intro _ _ _ _ h₁ h₂ θ
    simp only [Pi.add_apply, h₁ θ, h₂ θ]
  · intro _ _ _ h θ
    simp only [Pi.smul_apply, h θ]

private theorem cosineSpan_mul {d e : ℕ} {f g : ℝ → ℝ}
    (hf : f ∈ cosineSpan d) (hg : g ∈ cosineSpan e) : f * g ∈ cosineSpan (d+e) := by
  refine Submodule.span_induction₂ (p := fun u v _ _ => u*v ∈ cosineSpan (d+e)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    have h : cosineFrequency i * cosineFrequency j =
        (1/2 : ℝ) • (cosineFrequency (i+j) + cosineFrequency (i-j)) := by
      funext θ
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cosineFrequency,
        Int.cast_add, Int.cast_sub, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
      ring
    rw [h]
    exact (cosineSpan (d+e)).smul_mem _ ((cosineSpan (d+e)).add_mem
      (cosine_mem ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hi hj)))
      (cosine_mem ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add hi hj))))
  · intro _ _
    simp only [zero_mul, Submodule.zero_mem]
  · intro _ _
    simp only [mul_zero, Submodule.zero_mem]
  · intro _ _ _ _ _ _ h₁ h₂
    rw [add_mul]
    exact (cosineSpan _).add_mem h₁ h₂
  · intro _ _ _ _ _ _ h₁ h₂
    rw [mul_add]
    exact (cosineSpan _).add_mem h₁ h₂
  · intro a _ _ _ _ h
    rw [smul_mul_assoc]
    exact (cosineSpan _).smul_mem a h
  · intro a _ _ _ _ h
    rw [mul_smul_comm]
    exact (cosineSpan _).smul_mem a h

private theorem jacksonKernel_cosineSpan (q : ℕ) : seriesJacksonKernel q ∈ cosineSpan (4*(q-1)) := by
  have hS : seriesJacksonCosSum q ∈ cosineSpan (q-1) := by
    have hSum : seriesJacksonCosSum q = ∑ k ∈ Finset.range q, cosineFrequency (k : ℤ) := by
      funext θ
      simp [seriesJacksonCosSum, cosineFrequency, Finset.sum_apply]
    rw [hSum]
    apply Submodule.sum_mem
    intro k hk
    apply cosine_mem
    have := Finset.mem_range.mp hk
    simpa only [Int.natAbs_natCast] using (show k ≤ q-1 by omega)
  have hProd := cosineSpan_mul (cosineSpan_mul hS hS) (cosineSpan_mul hS hS)
  have hEq : seriesJacksonKernel q =
      (seriesJacksonCosSum q * seriesJacksonCosSum q) * (seriesJacksonCosSum q * seriesJacksonCosSum q) := by
    funext θ
    simp only [seriesJacksonKernel, Pi.mul_apply]
    ring
  rw [hEq]
  have hDegree : (q-1+(q-1))+(q-1+(q-1)) = 4*(q-1) := by omega
  exact hDegree ▸ hProd

/-- ECON Theorem 20.1. The kernel inherits the period of the integer cosine
frequencies. -/
theorem seriesJacksonKernel_periodic (q : ℕ) : Function.Periodic (seriesJacksonKernel q) (2*Real.pi) :=
  cosineSpan_periodic (jacksonKernel_cosineSpan q)

/-- ECON Theorem 20.1. Integrate a function on the circle against a translated
kernel. -/
def seriesCircleConvolution (g k : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ u in -Real.pi..Real.pi, g u * k (θ-u)

private theorem cosine_convolution_eq {g : ℝ → ℝ} (hg : Continuous g) (hEven : Function.Even g)
    (n : ℤ) (θ : ℝ) :
    seriesCircleConvolution g (cosineFrequency n) θ =
      (∫ u in -Real.pi..Real.pi, g u * cosineFrequency n u) * cosineFrequency n θ := by
  let A (u : ℝ) := g u * cosineFrequency n u
  let B (u : ℝ) := g u * Real.sin ((n : ℝ)*u)
  have hA : Continuous A := hg.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hB : Continuous B := hg.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hOdd (u : ℝ) : B (-u) = -B u := by
    simp only [B, hEven u, mul_neg, Real.sin_neg]
  have hZero : (∫ u in -Real.pi..Real.pi, B u) = 0 := by
    have h := intervalIntegral.integral_comp_neg (f := B) (a := -Real.pi) (b := Real.pi)
    simp only [hOdd, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have hSplit (u : ℝ) : g u * cosineFrequency n (θ-u) =
      cosineFrequency n θ * A u + Real.sin ((n : ℝ)*θ) * B u := by
    simp only [A, B, cosineFrequency, mul_sub, Real.cos_sub]
    ring
  unfold seriesCircleConvolution
  simp only [hSplit, intervalIntegral.integral_add (hA.intervalIntegrable _ _ |>.const_mul _)
    (hB.intervalIntegrable _ _ |>.const_mul _), intervalIntegral.integral_const_mul, hZero, mul_zero, add_zero]
  exact mul_comm _ _

private theorem cosineSpan_convolution_polynomial {g k : ℝ → ℝ} (hg : Continuous g)
    (hEven : Function.Even g) {d : ℕ} (hK : k ∈ cosineSpan d) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ θ, p.eval (Real.cos θ) = seriesCircleConvolution g k θ := by
  refine Submodule.span_induction (p := fun k _ => ∃ p : ℝ[X], p.natDegree ≤ d ∧
    ∀ θ, p.eval (Real.cos θ) = seriesCircleConvolution g k θ) ?_ ?_ ?_ ?_ hK
  · rintro _ ⟨n,hn,rfl⟩
    let c := ∫ u in -Real.pi..Real.pi, g u * cosineFrequency n u
    let p := C c * Polynomial.Chebyshev.T ℝ n
    refine ⟨p, ?_, fun θ => ?_⟩
    · exact Polynomial.natDegree_mul_le.trans (by
        simpa only [Polynomial.natDegree_C, Polynomial.Chebyshev.natDegree_T, zero_add] using hn)
    · rw [cosine_convolution_eq hg hEven]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos, cosineFrequency, c]
  · exact ⟨0, by simp, fun θ => by simp [seriesCircleConvolution]⟩
  · intro f h hf hh h₁ h₂
    obtain ⟨p,hp,hpe⟩ := h₁
    obtain ⟨q,hq,hqe⟩ := h₂
    refine ⟨p+q, Polynomial.natDegree_add_le_of_degree_le hp hq, fun θ => ?_⟩
    have hShift : Continuous (fun t : ℝ => θ-t) := continuous_const.sub continuous_id
    have hF : Continuous (fun u : ℝ => g u * f (θ-u)) := hg.mul ((cosineSpan_continuous hf).comp hShift)
    have hH : Continuous (fun u : ℝ => g u * h (θ-u)) := hg.mul ((cosineSpan_continuous hh).comp hShift)
    rw [Polynomial.eval_add, hpe, hqe]
    unfold seriesCircleConvolution
    simp only [Pi.add_apply, mul_add]
    exact (intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hH.intervalIntegrable _ _)).symm
  · intro c f hf h₁
    obtain ⟨p,hp,hpe⟩ := h₁
    refine ⟨C c * p, Polynomial.natDegree_mul_le.trans (by simpa using hp), fun θ => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, hpe]
    unfold seriesCircleConvolution
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (g _), intervalIntegral.integral_const_mul]

/-- ECON Theorem 20.1. The convolution of an even continuous function with
the fourth-power cosine kernel is a polynomial in the cosine of the argument. -/
theorem seriesJackson_polynomial_convolution {g : ℝ → ℝ} (hg : Continuous g) (hEven : Function.Even g) (q : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ 4*(q-1) ∧
      ∀ θ, p.eval (Real.cos θ) = seriesCircleConvolution g (seriesJacksonKernel q) θ :=
  cosineSpan_convolution_polynomial hg hEven (jacksonKernel_cosineSpan q)

end Hansen_METRICS.Ch20
