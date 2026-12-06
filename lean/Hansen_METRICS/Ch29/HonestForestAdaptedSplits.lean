import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A lower bound on conditional split probabilities controls the exponential moment
of the split count even when successive choices depend on the path history. -/
theorem forest_adapted_split_product_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, StronglyMeasurable[F (n+1)] (X n))
    (hUnit : ∀ n, ∀ ω, X n ω ∈ Icc (0 : ℝ) 1)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hProb : ∀ n, ∀ᵐ ω ∂μ, p ≤ μ[X n | F n] ω) (n : ℕ) :
    (∫ ω, ∏ i ∈ Finset.range n, (1 - (1-q) * X i ω) ∂μ) ≤ (1 - (1-q)*p)^n := by
  classical
  let B (i : ℕ) (ω : Ω) := 1-(1-q)*X i ω
  let W (j : ℕ) (ω : Ω) := ∏ i ∈ Finset.range j, B i ω
  have hBsm (i : ℕ) : StronglyMeasurable[F (i+1)] (B i) :=
    stronglyMeasurable_const.sub ((hX i).const_mul (1-q))
  have hWsm (j : ℕ) : StronglyMeasurable[F j] (W j) := by
    have H : StronglyMeasurable[F j] (∏ i ∈ Finset.range j, B i) :=
      Finset.stronglyMeasurable_prod (Finset.range j) fun i hi =>
        (hBsm i).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    convert H using 1
    funext ω
    simp only [W, Finset.prod_apply]
  have hB (i : ℕ) (ω : Ω) : B i ω ∈ Icc (0 : ℝ) 1 := by
    have hb := mul_nonneg (sub_nonneg.mpr hq.2) (hUnit i ω).1
    have hb' := mul_le_of_le_one_right (sub_nonneg.mpr hq.2) (hUnit i ω).2
    constructor <;> dsimp [B] <;> linarith only [hb,hb',hq.1]
  have hWb (j : ℕ) (ω : Ω) : W j ω ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.prod_nonneg (fun i _ => (hB i ω).1), ?_⟩
    exact (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun i _ => (hB i ω).1)
      (fun i _ => (hB i ω).2)).trans_eq (Finset.prod_const_one)
  have hIntX (i : ℕ) : Integrable (X i) μ := (integrable_const (1 : ℝ)).mono'
    (((hX i).mono (F.le _)).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hUnit i ω).1]
      exact (hUnit i ω).2)
  have hIntB (i : ℕ) : Integrable (B i) μ :=
    (integrable_const (1 : ℝ)).sub ((hIntX i).const_mul _)
  have hμW (j : ℕ) : Integrable (W j) μ := (integrable_const (1 : ℝ)).mono'
    (((hWsm j).mono (F.le _)).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hWb j ω).1]
      exact (hWb j ω).2)
  have hc : 0 ≤ 1 - (1-q)*p := by
    have hb := mul_le_of_le_one_right (sub_nonneg.mpr hq.2) hp.2
    linarith only [hb,hq.1]
  have hstep (j : ℕ) : (∫ ω, W (j+1) ω ∂μ) ≤ (1-(1-q)*p) * ∫ ω, W j ω ∂μ := by
    have hNext : W (j+1) = W j * B j := by
      funext ω
      exact Finset.prod_range_succ (fun i => B i ω) j
    have hProd : Integrable (W j * B j) μ := hNext ▸ hμW (j+1)
    let : IsFiniteMeasure (μ.trim (F.le j)) := isFiniteMeasure_trim (F.le j)
    have hCond := condExp_mul_of_stronglyMeasurable_left (hWsm j) hProd (hIntB j)
    have hbMean : μ[B j | F j] =ᵐ[μ] fun ω => 1-(1-q)*μ[X j | F j] ω := by
      have hScaled : Integrable ((1-q) • X j) μ := (hIntX j).smul _
      have hSub := condExp_sub (integrable_const (1 : ℝ)) hScaled (F j)
      have hMul := condExp_smul (μ := μ) (1-q) (X j) (F j)
      filter_upwards [hSub, hMul] with ω h₁ h₂
      change μ[(fun _ : Ω => (1 : ℝ)) - (1-q) • X j | F j] ω = _
      rw [h₁, Pi.sub_apply, condExp_const (F.le j), h₂, Pi.smul_apply, smul_eq_mul]
    have hI : Integrable (W j * μ[B j | F j]) μ := integrable_condExp.congr hCond
    calc
      _ = ∫ ω, (W j * B j) ω ∂μ := by rw [hNext]
      _ = ∫ ω, μ[W j * B j | F j] ω ∂μ := (integral_condExp (F.le j)).symm
      _ = ∫ ω, (W j * μ[B j | F j]) ω ∂μ := integral_congr_ae hCond
      _ ≤ ∫ ω, (1-(1-q)*p) * W j ω ∂μ :=
        integral_mono_ae hI ((hμW j).const_mul _) (by
          filter_upwards [hbMean, hProb j] with ω hw hpω
          change W j ω * μ[B j | F j] ω ≤ (1-(1-q)*p) * W j ω
          rw [hw, mul_comm (1-(1-q)*p)]
          refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (hWb j ω).1
          exact mul_le_mul_of_nonneg_left hpω (sub_nonneg.mpr hq.2))
      _ = _ := integral_const_mul _ _
  change (∫ ω, W n ω ∂μ) ≤ _
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [pow_succ']
    exact (hstep n).trans (mul_le_mul_of_nonneg_left ih hc)

end Hansen_METRICS.Ch29
