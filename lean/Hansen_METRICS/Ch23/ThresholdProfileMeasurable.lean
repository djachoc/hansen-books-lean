import Hansen_METRICS.Ch23.ThresholdProfileDesign
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section

open Set TopologicalSpace
open scoped BigOperators

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Sample threshold loss remains measurable after profiling over both
finite-dimensional coefficient blocks, including at a measurable cutoff. -/
theorem measurable_profiledThresholdLoss {Ξ : Type*} [MeasurableSpace Ξ] {k₁ k₂ : ℕ}
    (n : ℕ) (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂])
    (q y : ℕ → Ξ → ℝ) (γ : Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (hy : ∀ i, Measurable (y i)) (hγ : Measurable γ) :
    Measurable (fun ξ => profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
      (fun i => q i ξ) (fun i => y i ξ) (γ ξ)) := by
  let B := E[k₁] × E[k₂]
  let v (ξ : Ξ) (b : B) := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (y i ξ - thresholdFit b.1 b.2 (x₁ i ξ) (x₂ i ξ) (q i ξ) (γ ξ))^2
  have h₀ (ξ : Ξ) (b : B) : 0 ≤ v ξ b := by unfold v; positivity
  have hmeas (b : B) : Measurable (fun ξ => v ξ b) := by
    unfold v
    refine (Finset.measurable_sum _ (fun i _ => ?_)).const_mul _
    have hreg₁ : Measurable (fun ξ => inner ℝ b.1 (x₁ i ξ)) :=
      (innerSL ℝ b.1).continuous.measurable.comp (hx₁ i)
    have hreg₂ : Measurable (fun ξ => inner ℝ b.2 (x₂ i ξ)) :=
      (innerSL ℝ b.2).continuous.measurable.comp (hx₂ i)
    have hfit : Measurable (fun ξ => thresholdFit b.1 b.2 (x₁ i ξ) (x₂ i ξ) (q i ξ) (γ ξ)) :=
      hreg₁.add (hreg₂.piecewise (measurableSet_le hγ (hq i)) measurable_const)
    exact ((hy i).sub hfit).pow_const _
  have hcont (ξ : Ξ) : Continuous (v ξ) := by
    unfold v
    apply continuous_const.mul
    refine continuous_finsetSum _ (fun i _ => ?_)
    unfold thresholdFit
    by_cases h : γ ξ ≤ q i ξ
    · simp only [ite_eq_left h]
      fun_prop
    · simp only [ite_eq_right h]
      fun_prop
  let coord : ℕ → B := denseSeq B
  have hDense : DenseRange coord := denseRange_denseSeq _
  have hbr (ξ : Ξ) : BddBelow (range (v ξ)) := ⟨0, forall_mem_range.2 (h₀ ξ)⟩
  have hbn (ξ : Ξ) : BddBelow (range (fun i => v ξ (coord i))) :=
    ⟨0, forall_mem_range.2 fun i => h₀ ξ (coord i)⟩
  have heq (ξ : Ξ) : profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
      (fun i => q i ξ) (fun i => y i ξ) (γ ξ) = ⨅ i : ℕ, v ξ (coord i) := by
    change (⨅ b : B, v ξ b) = _
    apply le_antisymm
    · exact le_ciInf fun i => ciInf_le (hbr ξ) (coord i)
    · let k := ⨅ i : ℕ, v ξ (coord i)
      let S := {b : B | k ≤ v ξ b}
      have hS : IsClosed S := isClosed_le continuous_const (hcont ξ)
      have hRange : range coord ⊆ S := by
        rintro b ⟨i, hi⟩
        subst b
        exact ciInf_le (hbn ξ) i
      have hSub : closure (range coord) ⊆ S := hS.closure_subset_iff.2 hRange
      rw [hDense.closure_range] at hSub
      exact le_ciInf fun b => hSub (mem_univ b)
  simp_rw [heq]
  exact Measurable.iInf fun i => hmeas (coord i)

end Hansen_METRICS.Ch23
