import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch17

/-- ECON Result (17.38 consistency of Anderson-Hsiao IV estimator).
The lagged level instruments the first-differenced lag, and the ratio of
sample moments converges to the AR coefficient. -/
theorem result_17_38_consistency_anderson_hsiao_iv {Ω Ζ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ζ] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : ℕ → Ω → Ζ) (hm : ∀ i, Measurable (Z i))
    (hIndep : iIndepFun Z P) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (Y₁ Y₂ Y₃ e₂ e₃ : Ζ → ℝ) (α : ℝ)
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hY₃ : Measurable Y₃)
    (h₁ : MemLp (Y₁ ∘ Z 0) 2 P) (h₂ : MemLp (Y₂ ∘ Z 0) 2 P)
    (h₃ : MemLp (Y₃ ∘ Z 0) 2 P) (he₂ : MemLp (e₂ ∘ Z 0) 2 P)
    (he₃ : MemLp (e₃ ∘ Z 0) 2 P)
    (hDiff : ∀ z, Y₃ z - Y₂ z = α * (Y₂ z - Y₁ z) + (e₃ z - e₂ z))
    (he0₂ : (∫ ω, Y₁ (Z 0 ω) * e₂ (Z 0 ω) ∂P) = 0)
    (he0₃ : (∫ ω, Y₁ (Z 0 ω) * e₃ (Z 0 ω) ∂P) = 0)
    (hNonzero : (∫ ω, Y₁ (Z 0 ω) * (Y₂ (Z 0 ω) - Y₁ (Z 0 ω)) ∂P) ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (∑ i ∈ Finset.range n, Y₁ (Z i ω) * (Y₃ (Z i ω) - Y₂ (Z i ω))) /
        (∑ i ∈ Finset.range n, Y₁ (Z i ω) * (Y₂ (Z i ω) - Y₁ (Z i ω))))
        atTop (fun _ => α) := by
  let A := fun z => Y₁ z * (Y₃ z - Y₂ z)
  let B := fun z => Y₁ z * (Y₂ z - Y₁ z)
  have hAm : Measurable A := hY₁.mul (hY₃.sub hY₂)
  have hBm : Measurable B := hY₁.mul (hY₂.sub hY₁)
  have hAi : Integrable (A ∘ Z 0) P := h₁.integrable_mul (h₃.sub h₂)
  have hBi : Integrable (B ∘ Z 0) P := h₁.integrable_mul (h₂.sub h₁)
  have hL (g : Ζ → ℝ) (hg : Measurable g) (hi : Integrable (g ∘ Z 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (Z i ω)) / n) atTop
        (𝓝 (∫ ω, g (Z 0 ω) ∂P)) :=
    strong_law_ae_real (fun i => g ∘ Z i) hi
      (fun _ _ hij => (hIndep.indepFun hij).comp hg hg) (fun i => (hIdent i).comp hg)
  have hErr₂ : Integrable (fun ω => Y₁ (Z 0 ω) * e₂ (Z 0 ω)) P := h₁.integrable_mul he₂
  have hErr₃ : Integrable (fun ω => Y₁ (Z 0 ω) * e₃ (Z 0 ω)) P := h₁.integrable_mul he₃
  have hB' : Integrable (fun ω => B (Z 0 ω)) P := hBi
  have hMean : (∫ ω, A (Z 0 ω) ∂P) = α * ∫ ω, B (Z 0 ω) ∂P := by
    calc
      _ = ∫ ω, α * B (Z 0 ω) +
          (Y₁ (Z 0 ω) * e₃ (Z 0 ω) - Y₁ (Z 0 ω) * e₂ (Z 0 ω)) ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by dsimp [A, B]; rw [hDiff]; ring
      _ = _ := by
        have ha := integral_add (hB'.const_mul α) (hErr₃.sub hErr₂)
        simp only [Pi.sub_apply] at ha
        rw [ha, integral_const_mul, integral_sub hErr₃ hErr₂,
          he0₃, he0₂, sub_self, add_zero]
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact ((Finset.measurable_sum _ fun i _ => hAm.comp (hm i)).div
      (Finset.measurable_sum _ fun i _ => hBm.comp (hm i))).aestronglyMeasurable
  filter_upwards [hL A hAm hAi, hL B hBm hBi] with ω hA hB
  have hDiv := hA.div hB hNonzero
  rw [hMean, mul_div_cancel_right₀ _ hNonzero] at hDiv
  refine hDiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change ((∑ i ∈ Finset.range n, A (Z i ω)) / n) /
    ((∑ i ∈ Finset.range n, B (Z i ω)) / n) = _
  rw [div_div_div_cancel_right₀ hn']

/-- ECON Result (17.40 weak-instrument reduced-form coefficient in Anderson-Hsiao Eq. 17.97).
The stationary second moments give the first-stage population projection slope. -/
theorem result_17_40_weak_instrument_reduced_form {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y ΔY u e : Ω → ℝ) {α v η : ℝ}
    (hα : |α| < 1) (hv : 0 < v) (hη : 0 ≤ η)
    (hY : MemLp Y 2 P) (hu : MemLp u 2 P) (he : MemLp e 2 P)
    (hEq : ∀ᵐ ω ∂P, ΔY ω = (α - 1) * Y ω + u ω + e ω)
    (hYu : (∫ ω, Y ω * u ω ∂P) = η / (1 - α))
    (hYe : (∫ ω, Y ω * e ω ∂P) = 0)
    (hYY : (∫ ω, Y ω ^ 2 ∂P) = η / (1 - α) ^ 2 + v / (1 - α ^ 2)) :
    let k := (1 - α) / (1 + α)
    (∫ ω, Y ω * ΔY ω ∂P) / (∫ ω, Y ω ^ 2 ∂P) = (α - 1) * (k / (k + η / v)) := by
  intro k
  have hal := abs_lt.mp hα
  have hαl : 0 < 1 - α := by linarith
  have hαr : 0 < 1 + α := by linarith
  have hαsq : 0 < 1 - α ^ 2 := by
    have h := mul_pos hαl hαr
    nlinarith
  have hμ : 0 < η / (1 - α) ^ 2 + v / (1 - α ^ 2) :=
    add_pos_of_nonneg_of_pos (div_nonneg hη (sq_nonneg _)) (div_pos hv hαsq)
  have hK : 0 < k := div_pos hαl hαr
  have hSum : 0 < k + η / v := add_pos_of_pos_of_nonneg hK (div_nonneg hη hv.le)
  have hintYu : Integrable (fun ω => Y ω * u ω) P := hY.integrable_mul hu
  have hintYe : Integrable (fun ω => Y ω * e ω) P := hY.integrable_mul he
  have hprod : (∫ ω, Y ω * ΔY ω ∂P) =
      (α - 1) * (∫ ω, Y ω ^ 2 ∂P) + (∫ ω, Y ω * u ω ∂P) := by
    calc
      _ = ∫ ω, ((α - 1) * Y ω ^ 2 + Y ω * u ω) + Y ω * e ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hEq] with ω h
        rw [h]
        ring
      _ = _ := by
        have ha := integral_add ((hY.integrable_sq.const_mul (α - 1)).add hintYu) hintYe
        have hb := integral_add (hY.integrable_sq.const_mul (α - 1)) hintYu
        simp only [Pi.add_apply] at ha
        rw [ha, hb, integral_const_mul, hYe, add_zero]
  rw [hprod, hYu, hYY]
  dsimp [k] at hSum ⊢
  field_simp [hαr.ne', hαl.ne', hαsq.ne', hv.ne', hμ.ne', hSum.ne']
  ring

/-- ECON Result (17.42 Blundell-Bond initial-condition orthogonality for level equation).
Under mean-stationary initialization, each first difference is orthogonal
to the unit effect. Index zero represents the initial observed period. -/
theorem result_17_42_blundell_bond_initial_condition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) (Y e : ℕ → Ω → ℝ) (u : Ω → ℝ)
    {α : ℝ} (hα : α ≠ 1) (hu : MemLp u 2 P)
    (hY : ∀ t ≤ T, MemLp (Y t) 2 P) (he : ∀ t < T, MemLp (e (t + 1)) 2 P)
    (hStep : ∀ t < T, ∀ᵐ ω ∂P, Y (t + 1) ω = α * Y t ω + u ω + e (t + 1) ω)
    (hOrth : ∀ t < T, (∫ ω, e (t + 1) ω * u ω ∂P) = 0)
    (hInit : (∫ ω, (Y 0 ω - u ω / (1 - α)) * u ω ∂P) = 0) :
    ∀ t < T, (∫ ω, (Y (t + 1) ω - Y t ω) * u ω ∂P) = 0 := by
  have hDen : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  let L := (∫ ω, u ω ^ 2 ∂P) / (1 - α)
  have hL : α * L + (∫ ω, u ω ^ 2 ∂P) = L := by
    dsimp [L]
    field_simp
    ring
  have hYu (t : ℕ) (ht : t ≤ T) : Integrable (fun ω => Y t ω * u ω) P :=
    (hY t ht).integrable_mul hu
  have hEu (t : ℕ) (ht : t < T) : Integrable (fun ω => e (t + 1) ω * u ω) P :=
    (he t ht).integrable_mul hu
  have hStart : (∫ ω, Y 0 ω * u ω ∂P) = L := by
    have hs := hInit
    have hType : (fun ω => (Y 0 ω - u ω / (1 - α)) * u ω) =
        (fun ω => Y 0 ω * u ω - (1 - α)⁻¹ * u ω ^ 2) := by
      ext ω
      rw [div_eq_mul_inv]
      ring
    rw [hType, integral_sub (hYu 0 (Nat.zero_le T))
      (hu.integrable_sq.const_mul ((1 - α)⁻¹)), integral_const_mul] at hs
    exact (sub_eq_zero.mp hs).trans (by show _ = _ / _; rw [div_eq_inv_mul])
  have hAll (t : ℕ) (ht : t ≤ T) : (∫ ω, Y t ω * u ω ∂P) = L := by
    induction t with
    | zero => exact hStart
    | succ t ih =>
      have ht' : t < T := ht
      calc
        _ = ∫ ω, (α * (Y t ω * u ω) + u ω ^ 2) + e (t + 1) ω * u ω ∂P := by
          apply integral_congr_ae
          filter_upwards [hStep t ht'] with ω h
          rw [h]
          ring
        _ = L := by
          have ha := integral_add (((hYu t ht'.le).const_mul α).add hu.integrable_sq) (hEu t ht')
          have hb := integral_add ((hYu t ht'.le).const_mul α) hu.integrable_sq
          simp only [Pi.add_apply] at ha
          rw [ha, hb, integral_const_mul, ih ht'.le, hOrth t ht', add_zero, hL]
  intro t ht
  simp_rw [sub_mul]
  rw [integral_sub (hYu (t + 1) ht) (hYu t ht.le), hAll (t + 1) ht, hAll t ht.le, sub_self]

end Hansen_METRICS.Ch17
