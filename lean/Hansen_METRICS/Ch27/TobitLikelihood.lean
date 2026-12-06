import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

noncomputable section

open Set
open Hansen_PSE.Ch05

namespace Hansen_METRICS.Ch27

private theorem concaveOn_logNormalCDF :
    ConcaveOn ℝ univ (fun t => Real.log (stdNormalCDF t)) := by
  have hlog (t : ℝ) : HasDerivAt (fun x => Real.log (stdNormalCDF x)) (invMills t) t :=
    (hasDerivAt_stdNormalCDF t).log (stdNormalCDF_pos t).ne'
  apply StrictConcaveOn.concaveOn
  apply strictConcaveOn_univ_of_deriv2_neg
    (continuous_iff_continuousAt.mpr fun t => (hlog t).continuousAt)
  have hd : deriv (fun t => Real.log (stdNormalCDF t)) = invMills :=
    funext fun t => (hlog t).deriv
  intro t
  change deriv (deriv (fun t => Real.log (stdNormalCDF t))) t < 0
  rw [hd, (hasDerivAt_invMills t).deriv]
  exact (theorem_5_7.2.2.2.2.2.2.1 t).2.2

private theorem concaveOn_negHalfSquare : ConcaveOn ℝ univ (fun t : ℝ => -t ^ 2 / 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hEq : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      (a * b) * (x - y) ^ 2 := by
    linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
  have hnonneg := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  simp only [smul_eq_mul]
  linarith

def tobitTerms {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ι → E →ₗ[ℝ] ℝ) (Y : ι → ℝ) (i : ι) (p : E × ℝ) : ℝ :=
  if Y i = 0 then Real.log (stdNormalCDF (-(X i p.1)))
  else Real.log p.2 - Real.log (2 * Real.pi) / 2 - (Y i * p.2 - X i p.1) ^ 2 / 2

/-- ECON Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood).
The sample criterion is concave as a function of the scaled coefficient and the
positive reciprocal standard deviation. -/
theorem result_27_5_olsen_global_concavity_reparameterized {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (X : ι → E →ₗ[ℝ] ℝ) (Y : ι → ℝ) :
    ConcaveOn ℝ (univ ×ˢ Ioi (0 : ℝ)) (fun p => ∑ i, tobitTerms X Y i p) := by
  let s : Set (E × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hs : Convex ℝ s := convex_univ.prod (convex_Ioi 0)
  have hterm (i : ι) : ConcaveOn ℝ s (tobitTerms X Y i) := by
    by_cases hi : Y i = 0
    · have he : tobitTerms X Y i = (fun p => Real.log (stdNormalCDF (-(X i p.1)))) := by
        funext p
        simp [tobitTerms, hi]
      rw [he]
      let z : E × ℝ →ₗ[ℝ] ℝ := (-X i).comp (LinearMap.fst ℝ E ℝ)
      have h := (concaveOn_logNormalCDF.comp_linearMap z).subset
        (fun _ _ => mem_univ _) hs
      exact h
    · have he : tobitTerms X Y i =
          (fun p => Real.log p.2 - Real.log (2 * Real.pi) / 2 - (Y i * p.2 - X i p.1) ^ 2 / 2) := by
        funext p
        simp [tobitTerms, hi]
      rw [he]
      let z : E × ℝ →ₗ[ℝ] ℝ :=
        (Y i) • LinearMap.snd ℝ E ℝ - (X i).comp (LinearMap.fst ℝ E ℝ)
      have ht : ConcaveOn ℝ s (fun p : E × ℝ => Real.log p.2) :=
        (strictConcaveOn_log_Ioi.concaveOn.comp_linearMap (LinearMap.snd ℝ E ℝ)).subset
          (fun _ hp => hp.2) hs
      have hsq := (concaveOn_negHalfSquare.comp_linearMap z).subset
        (fun _ _ => mem_univ _) hs
      convert (ht.add hsq).add_const (-Real.log (2 * Real.pi) / 2) using 1
      funext p
      simp [z]
      ring
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hterm i).2 hx hy ha hb hab

end Hansen_METRICS.Ch27
