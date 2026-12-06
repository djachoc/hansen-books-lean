import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.CDF

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Hansen_METRICS.Ch26

/-- ECON Result (26.10 ordered response marginal effects). Interval and tail
probabilities under the common error law, together with the derivatives of
the interior probabilities and of the cumulative response probability. -/
theorem result_26_10_ordered_response_marginal_effects {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (β x : E) (a b : ℝ) (hab : a ≤ b)
    {g : ℝ → ℝ}
    (ha : HasDerivAt (cdf μ) (g (a - ⟪β, x⟫_ℝ)) (a - ⟪β, x⟫_ℝ))
    (hb : HasDerivAt (cdf μ) (g (b - ⟪β, x⟫_ℝ)) (b - ⟪β, x⟫_ℝ)) :
    μ.real (Ioc (a - ⟪β, x⟫_ℝ) (b - ⟪β, x⟫_ℝ)) =
        cdf μ (b - ⟪β, x⟫_ℝ) - cdf μ (a - ⟪β, x⟫_ℝ) ∧
    μ.real (Iic (b - ⟪β, x⟫_ℝ)) = cdf μ (b - ⟪β, x⟫_ℝ) ∧
    μ.real (Ioi (a - ⟪β, x⟫_ℝ)) = 1 - cdf μ (a - ⟪β, x⟫_ℝ) ∧
    HasFDerivAt (fun z => cdf μ (b - ⟪β, z⟫_ℝ) - cdf μ (a - ⟪β, z⟫_ℝ))
      ((g (a - ⟪β, x⟫_ℝ) - g (b - ⟪β, x⟫_ℝ)) • innerSL ℝ β) x ∧
    HasFDerivAt (fun z => cdf μ (b - ⟪β, z⟫_ℝ))
      ((-g (b - ⟪β, x⟫_ℝ)) • innerSL ℝ β) x := by
  have hlin (c : ℝ) : HasFDerivAt (fun z => c - ⟪β, z⟫_ℝ) (-innerSL ℝ β) x :=
    (innerSL ℝ β).hasFDerivAt.const_sub c
  have hda := ha.comp_hasFDerivAt x (hlin a)
  have hdb := hb.comp_hasFDerivAt x (hlin b)
  refine ⟨?_, (cdf_eq_real μ _).symm, ?_, ?_, ?_⟩
  · have h := (cdf μ).measure_Ioc (a - ⟪β, x⟫_ℝ) (b - ⟪β, x⟫_ℝ)
    rw [measure_cdf μ] at h
    rw [measureReal_def, h]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ (sub_le_sub_right hab _)))
  · rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, measureReal_def, measure_univ, ENNReal.toReal_one]
  · change HasFDerivAt
      ((fun z => cdf μ (b - ⟪β, z⟫_ℝ)) - (fun z => cdf μ (a - ⟪β, z⟫_ℝ))) _ x
    simpa only [Function.comp_def, smul_neg, ← neg_smul, ← sub_smul, sub_neg_eq_add, neg_add_eq_sub]
      using hdb.sub hda
  · simpa only [Function.comp_def, smul_neg, ← neg_smul] using hdb

def poissonContribution (y : ℕ) (t : ℝ) : ℝ :=
  (y : ℝ) * t - Real.exp t - Real.log (Nat.factorial y)

private theorem poissonContribution_strictConcave (y : ℕ) :
    StrictConcaveOn ℝ univ (poissonContribution y) := by
  have hlin : ConcaveOn ℝ univ (fun t : ℝ => (y : ℝ) * t - Real.log (Nat.factorial y)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ z _ a b _ _ hab
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination -Real.log (Nat.factorial y) * hab
  convert strictConvexOn_exp.neg.add_concaveOn hlin using 1
  funext t
  simp [poissonContribution]
  ring

/-- ECON Result (26.11 global concavity of Poisson log-likelihood). Finite-sample
Poisson log likelihood as a function of the regression coefficient. -/
def poissonLogLikelihood {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (X : ι → E →ₗ[ℝ] ℝ) (Y : ι → ℕ) (β : E) : ℝ :=
  ∑ i, poissonContribution (Y i) (X i β)

/-- ECON Result (26.11 global concavity of Poisson log-likelihood). The finite-sample
criterion is concave and is strictly concave exactly when the design is injective. -/
theorem result_26_11_global_concavity_poisson_log {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] (X : ι → E →ₗ[ℝ] ℝ) (Y : ι → ℕ) :
    ConcaveOn ℝ univ (poissonLogLikelihood X Y) ∧
    (StrictConcaveOn ℝ univ (poissonLogLikelihood X Y) ↔
      Function.Injective (fun β i => X i β)) := by
  classical
  have hweak (i : ι) {u v : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a • poissonContribution (Y i) (X i u) + b • poissonContribution (Y i) (X i v) ≤
        poissonContribution (Y i) (X i (a • u + b • v)) := by
    rw [map_add, map_smul, map_smul]
    exact ((poissonContribution_strictConcave (Y i)).concaveOn).2
      trivial trivial ha hb hab
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro u _ v _ a b ha hb hab
    simp only [poissonLogLikelihood, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hweak i ha hb hab
  · constructor
    · intro h u v huv
      by_contra hne
      have hii : ∀ i, X i u = X i v := fun i => congrFun huv i
      have hsame : poissonLogLikelihood X Y u = poissonLogLikelihood X Y v := by
        unfold poissonLogLikelihood
        exact Finset.sum_congr rfl fun i _ => congrArg _ (hii i)
      have hmid : poissonLogLikelihood X Y ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
          poissonLogLikelihood X Y v := by
        unfold poissonLogLikelihood
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        rw [map_add, map_smul, map_smul, hii]
        change 1 / 2 * X i v + 1 / 2 * X i v = X i v
        ring
      have hlt :
          (1 / 2 : ℝ) • poissonLogLikelihood X Y u +
            (1 / 2 : ℝ) • poissonLogLikelihood X Y v <
            poissonLogLikelihood X Y ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) :=
        h.2 trivial trivial hne (by norm_num) (by norm_num) (by norm_num)
      rw [hsame, hmid] at hlt
      simp only [smul_eq_mul] at hlt
      linarith
    · intro h
      refine ⟨convex_univ, ?_⟩
      intro u _ v _ hne a b ha hb hab
      have hex : ∃ i, X i u ≠ X i v := by
        by_contra! hn
        exact hne (h (funext hn))
      obtain ⟨j, hj⟩ := hex
      simp only [poissonLogLikelihood, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun i _ => hweak i ha.le hb.le hab)
        ⟨j, Finset.mem_univ j, ?_⟩
      rw [map_add, map_smul, map_smul]
      exact (poissonContribution_strictConcave (Y j)).2 trivial trivial hj ha hb hab

end Hansen_METRICS.Ch26
