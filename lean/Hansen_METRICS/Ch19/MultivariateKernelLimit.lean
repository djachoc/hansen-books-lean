import Hansen_METRICS.Ch19.ProductKernelMoments
import Hansen_METRICS.Ch19.MultivariateKernelLocalLinear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real

/-! ECON Proposition 19.1: the multivariate product-kernel Nadaraya-Watson and local linear
limits. The estimators are rewritten as ratios of normalized kernel sums and as the intercept
of the normalized `(d+1)`-dimensional local linear system. The limits are proved in
`MultivariateKernelSteps` and `MultivariateKernelLocalLinear`. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal Matrix

namespace Hansen_METRICS.Ch19

abbrev Regressor (d : ℕ) := EuclideanSpace ℝ (Fin d)

def multivariateNW {d n : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) (x : Regressor d)
    (X : Fin n → Regressor d) (Y : Fin n → ℝ) : ℝ :=
  (∑ i, productKernel19 K h (fun j => x j) (fun j => X i j) * Y i) /
    ∑ i, productKernel19 K h (fun j => x j) (fun j => X i j)

def multivariateLL {d n : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) (x : Regressor d)
    (X : Fin n → Regressor d) (Y : Fin n → ℝ) : ℝ :=
  let D : Matrix (Fin n) (Option (Fin d)) ℝ := Matrix.of fun i j =>
    match j with
    | none => 1
    | some j => (X i j - x j) / h j
  let W := Matrix.diagonal fun i : Fin n => productKernel19 K h (fun j => x j) (fun j => X i j)
  (((Dᵀ * W * D)⁻¹ * Dᵀ * W) *ᵥ Y) none

private theorem weighted_ls_scale {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (D : Matrix ι κ ℝ) (w Y : ι → ℝ) (G : Matrix κ κ ℝ) (S : κ → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hG : Dᵀ * Matrix.diagonal w * D = c • G)
    (hS : (Dᵀ * Matrix.diagonal w) *ᵥ Y = c • S) :
    ((Dᵀ * Matrix.diagonal w * D)⁻¹ * Dᵀ * Matrix.diagonal w) *ᵥ Y = G⁻¹ *ᵥ S := by
  rw [Matrix.mul_assoc (Dᵀ * Matrix.diagonal w * D)⁻¹, ← Matrix.mulVec_mulVec, hS, hG]
  by_cases hu : IsUnit G.det
  · have hinv : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.nonsing_inv_mul _ hu, one_smul]
    rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  · have hu' : ¬ IsUnit (c • G).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at hu
      simp [hu]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu', Matrix.nonsing_inv_apply_not_isUnit _ hu]
    simp

section Identities

variable {Ω : Type*} {d : ℕ} {Z : ℕ → Ω → Regressor d × ℝ} {x : Regressor d} {K : ℝ → ℝ}
  {h : ℕ → Fin d → ℝ}

private theorem nw_identity (hh : ∀ n j, 0 < h n j) (n : ℕ) (ω : Ω) :
    multivariateNW K (h n) x (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) =
      normalizedKernelSum Z (fun n => ∏ j, h n j)
          (fun n z => piKernel K (mvOffset (h n) x z.1) * z.2) n ω /
        normalizedKernelSum Z (fun n => ∏ j, h n j)
          (fun n z => piKernel K (mvOffset (h n) x z.1)) n ω := by
  have hk : ∀ i : Fin n, productKernel19 K (h n) (fun j => x j) (fun j => (Z i ω).1 j) =
      piKernel K (mvOffset (h n) x (Z i ω).1) / ∏ j, h n j := fun i =>
    productKernel19_eq K (h n) x (Z i ω).1
  simp only [multivariateNW, normalizedKernelSum, hk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hH : (∏ j, h n j) ≠ 0 := (Finset.prod_pos fun j _ => hh n j).ne'
    have hc : ((n : ℝ) * ∏ j, h n j)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hH)
    rw [mul_div_mul_left _ _ hc]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_div_div_cancel_right₀ hH _ _

private theorem ll_identity (hh : ∀ n j, 0 < h n j) (n : ℕ) (ω : Ω) :
    multivariateLL K (h n) x (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) =
      ((mvGram Z K h x n ω)⁻¹ *ᵥ mvScore Z K h x n ω) none := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [multivariateLL, mvScore, normalizedKernelSum, Matrix.mulVec, dotProduct]
  have hH : (∏ j, h n j) ≠ 0 := (Finset.prod_pos fun j _ => hh n j).ne'
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc' : ((n : ℝ) * ∏ j, h n j) ≠ 0 := mul_ne_zero hc hH
  have hhn : ∀ j, h n j ≠ 0 := fun j => (hh n j).ne'
  simp only [multivariateLL]
  rw [weighted_ls_scale _ _ _ (mvGram Z K h x n ω) (mvScore Z K h x n ω) (n : ℝ) hc]
  · ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      mvGram, Matrix.of_apply, normalizedKernelSum]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [productKernel19_eq]
    cases k <;> cases l <;> simp only [mvCoord, mvOffset] <;> (field_simp; try ring)
  · ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, mvScore, normalizedKernelSum, Matrix.of_apply]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [productKernel19_eq]
    cases k <;> simp only [mvCoord, mvOffset] <;> (field_simp; try ring)

end Identities

/-- ECON Proposition 19.1. The anisotropic product-kernel regression limit with
the stated bandwidth restriction, diagonal bias and scalar Gaussian variance. -/
theorem proposition_19_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (_hd : 0 < d) {Z : ℕ → Ω → Regressor d × ℝ} {f m σ₂ : Regressor d → ℝ}
    {N : Set (Regressor d)} {x : Regressor d} {K : ℝ → ℝ} {r B : ℝ} {h : ℕ → Fin d → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z P) (hLaw : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hm : Measurable m) (hσ : Measurable σ₂) (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v)
    (hN : IsOpen N) (hx : x ∈ N) (hfx : 0 < f x)
    (hDensity : (P.map (Prod.fst ∘ Z 0)).restrict N =
      (volume.withDensity (fun v => ENNReal.ofReal (f v))).restrict N)
    (hY : MemLp (Prod.snd ∘ Z 0) 2 P)
    (hCef : P[Prod.snd ∘ Z 0 | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]
      =ᵐ[P] m ∘ Prod.fst ∘ Z 0)
    (hVar : P[(fun ω => ((Z 0 ω).2 - m (Z 0 ω).1) ^ 2) |
      MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] =ᵐ[P] σ₂ ∘ Prod.fst ∘ Z 0)
    (hm₂ : ContDiffOn ℝ 2 m N) (hf₁ : ContDiffOn ℝ 1 f N) (hσc : ContinuousAt σ₂ x)
    (hMoment : ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, 0 ≤ C ∧
      let R := fun ω => N.indicator (fun _ => |(Z 0 ω).2 - m (Z 0 ω).1| ^ p) (Z 0 ω).1
      Integrable R P ∧ ∀ᵐ ω ∂P, (P[R | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω ≤ C)
    (hK : Kernel19 K r B) (hh : ∀ n j, 0 < h n j)
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0))
    (hMass : Tendsto (fun n : ℕ => (n : ℝ) * ∏ j, h n j) atTop atTop)
    (hRate : (fun n : ℕ => (n : ℝ) * (∏ j, h n j) * (∑ j, h n j ^ 2) ^ 2) =O[atTop]
      (fun _ : ℕ => (1 : ℝ))) :
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let Bll := fun j => (fderiv ℝ (fderiv ℝ m) x (e j) (e j)) / 2
    let Bnw := fun j => Bll j + fderiv ℝ f x (e j) * fderiv ℝ m x (e j) / f x
    let Q := gaussianReal 0 ((kernelRoughness K) ^ d * σ₂ x / f x).toNNReal
    (TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
       (multivariateNW K (h n) x (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) - m x -
         ∑ j, h n j ^ 2 * Bnw j)) atTop (id : ℝ → ℝ) (fun _ => P) Q) ∧
    (TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
       (multivariateLL K (h n) x (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) - m x -
         ∑ j, h n j ^ 2 * Bll j)) atTop (id : ℝ → ℝ) (fun _ => P) Q) := by
  intro e Bll Bnw Q
  have hS : MvSample19 P Z f m σ₂ N :=
    ⟨hZ, hInd, hLaw, hf, hf₀, hN, hDensity, hm, hσ, hY, hCef, hVar⟩
  have hT : MvSetting19 P Z f m σ₂ N x K r B h :=
    ⟨hS, hx, hfx, hm₂, hf₁, hσc, hMoment, hK, hh, h0, hMass, hRate⟩
  constructor
  · refine hT.nw_limit.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    dsimp only
    rw [nw_identity hh n ω]
  · refine hT.ll_limit.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    dsimp only
    rw [ll_identity hh n ω]

end Hansen_METRICS.Ch19
