import Hansen_METRICS.Ch29.HonestForestAdaptedSplits
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A coordinate selected with conditional probability at least p has a finite-sample
lower-tail bound for its number of appearances along an adapted split sequence. -/
theorem forest_adapted_split_count_lower_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (A : ℕ → Set Ω) (hA : ∀ i, @MeasurableSet Ω (F (i+1)) (A i))
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1)
    (hProb : ∀ i, ∀ᵐ ω ∂μ,
      p ≤ μ[(A i).indicator (fun _ => (1 : ℝ)) | F i] ω) (n k : ℕ) :
    μ.real {ω | ((Finset.range n).filter fun i => ω ∈ A i).card ≤ k} ≤
      (1 - (1-q) * p)^n / q^k := by
  classical
  let X (i : ℕ) (ω : Ω) := (A i).indicator (fun _ => (1 : ℝ)) ω
  let W (ω : Ω) := ∏ i ∈ Finset.range n, (1 - (1-q)*X i ω)
  let K (ω : Ω) := ((Finset.range n).filter fun i => ω ∈ A i).card
  have hX (i : ℕ) : StronglyMeasurable[F (i+1)] (X i) :=
    stronglyMeasurable_const.indicator (hA i)
  have hXint (i : ℕ) (ω : Ω) : X i ω ∈ Icc (0 : ℝ) 1 := by
    by_cases h : ω ∈ A i <;> simp [X, h]
  have hm : (∫ ω, W ω ∂μ) ≤ (1 - (1-q)*p)^n :=
    forest_adapted_split_product_moment F X hX hXint hp ⟨hq.1.le,hq.2⟩ hProb n
  have hPow (ω : Ω) : W ω = q ^ K ω := by
    have hE (i : ℕ) : (1 - (1-q)*X i ω) = if ω ∈ A i then q else 1 := by
      by_cases h : ω ∈ A i <;> simp [X, h]
    simp only [W, hE, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, K]
  have hSm : StronglyMeasurable W := by
    have h : StronglyMeasurable (∏ i ∈ Finset.range n, fun ω => 1 - (1-q)*X i ω) :=
      Finset.stronglyMeasurable_prod (Finset.range n) fun i _ =>
        stronglyMeasurable_const.sub (((hX i).mono (F.le _)).const_mul _)
    convert h using 1
    funext ω
    simp only [W, Finset.prod_apply]
  have hNonneg : 0 ≤ᵐ[μ] W := ae_of_all _ fun ω => by
    change 0 ≤ W ω
    rw [hPow]
    exact pow_nonneg hq.1.le _
  have hWInt : Integrable W μ := (integrable_const (1 : ℝ)).mono'
    hSm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [hPow, Real.norm_of_nonneg (pow_nonneg hq.1.le _)]
      exact pow_le_one₀ hq.1.le hq.2)
  have hSub : {ω | K ω ≤ k} ⊆ {ω | q^k ≤ W ω} := by
    intro ω h
    change q^k ≤ W ω
    rw [hPow]
    exact pow_le_pow_of_le_one hq.1.le hq.2 h
  have hmark := mul_meas_ge_le_integral_of_nonneg hNonneg hWInt (q^k)
  apply (le_div_iff₀ (pow_pos hq.1 _)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _))
    (pow_nonneg hq.1.le _)).trans (hmark.trans hm)

end Hansen_METRICS.Ch29
