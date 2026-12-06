import StatLean.ComputationalStatistics.Partitioning.KFold
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

noncomputable section

open MeasureTheory ProbabilityTheory
open StatLean.ComputationalStatistics

namespace Hansen_METRICS.Ch19

private theorem residual_cross_integral_zero {D : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure D] {e : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (he : Integrable e D) (hg : Measurable g)
    (hei : Integrable (fun z => e z * g z.1) D)
    (hcef : D[e | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[D] 0) :
    (∫ z, e z * g z.1 ∂D) = 0 := by
  have hproj : @Measurable (ℝ × ℝ) ℝ (MeasurableSpace.comap Prod.fst inferInstance)
      inferInstance Prod.fst := measurable_iff_comap_le.mpr le_rfl
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    (show Measurable (Prod.fst : ℝ × ℝ → ℝ) from measurable_fst).comap_le
  let v := fun z : ℝ × ℝ => g z.1
  have hv : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] v :=
    (hg.comp hproj).stronglyMeasurable
  have hpull : D[e * v | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[D] 0 :=
    (condExp_mul_of_stronglyMeasurable_right hv hei he).trans (hcef.mono fun z hz => by
      change D[e | MeasurableSpace.comap Prod.fst inferInstance] z * v z = 0
      rw [hz]
      exact zero_mul (v z))
  change (∫ z, (e * v) z ∂D) = 0
  rw [← integral_condExp hm (f := e * v), integral_congr_ae hpull]
  exact integral_zero _ _

/-- ECON Theorem 19.7. The expected leave-one-out criterion on `n + 1`
independent observations equals the integrated residual variance plus the
integrated mean squared error of the rule trained on `n` observations. -/
theorem theorem_19_7 {n : ℕ} (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D]
    (m w : ℝ → ℝ) (hm : Measurable m) (hwm : Measurable w) (hw : ∀ x, 0 ≤ w x)
    (A : (Fin n → ℝ × ℝ) → ℝ → ℝ) (hA : Measurable (Function.uncurry A))
    (he : Integrable (fun z => z.2 - m z.1) D)
    (hCEF : D[fun z => z.2 - m z.1 |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[D] 0)
    (hnoise : Integrable (fun z => (z.2 - m z.1) ^ 2 * w z.1) D)
    (hloss : Integrable (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
      (p.2.2 - A p.1 p.2.1) ^ 2 * w p.2.1) ((Measure.pi fun _ : Fin n => D).prod D)) :
    (∫ s, looEstimate (fun (f : ℝ → ℝ) (z : ℝ × ℝ) => (z.2 - f z.1) ^ 2 * w z.1) A s
        ∂(Measure.pi fun _ : Fin (n + 1) => D)) =
      (∫ z, (z.2 - m z.1) ^ 2 * w z.1 ∂D) +
      ∫ s, (∫ z, (A s z.1 - m z.1) ^ 2 * w z.1 ∂D) ∂(Measure.pi fun _ : Fin n => D) := by
  let μ := Measure.pi fun _ : Fin n => D
  let ℓ := fun (f : ℝ → ℝ) (z : ℝ × ℝ) => (z.2 - f z.1) ^ 2 * w z.1
  let noise := fun z : ℝ × ℝ => (z.2 - m z.1) ^ 2 * w z.1
  let err := fun z : ℝ × ℝ => z.2 - m z.1
  let imse := fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
    (A p.1 p.2.1 - m p.2.1) ^ 2 * w p.2.1
  have hL : Integrable (fun p => ℓ (A p.1) p.2) (μ.prod D) := hloss
  have hApp : Integrable imse (μ.prod D) := by
    have hAM : Measurable fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => A p.1 p.2.1 :=
      hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hIM : Measurable imse :=
      ((hAM.sub (hm.comp (measurable_fst.comp measurable_snd))).pow_const 2).mul
        (hwm.comp (measurable_fst.comp measurable_snd))
    refine ((hL.add (hnoise.comp_snd μ)).const_mul 2).mono' hIM.aestronglyMeasurable
      (.of_forall fun p => ?_)
    change ‖(A p.1 p.2.1 - m p.2.1) ^ 2 * w p.2.1‖ ≤
      2 * ((p.2.2 - A p.1 p.2.1) ^ 2 * w p.2.1 + (p.2.2 - m p.2.1) ^ 2 * w p.2.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw _))]
    nlinarith [mul_nonneg (hw p.2.1)
      (sq_nonneg ((p.2.2 - A p.1 p.2.1) + (p.2.2 - m p.2.1)))]
  change (∫ s, looEstimate ℓ A s ∂(Measure.pi fun _ : Fin (n + 1) => D)) = _
  rw [loo_unbiased A hL]
  have hRisk : ∀ᵐ s ∂μ,
      predictionRisk D ℓ (A s) =
        (∫ z, noise z ∂D) + ∫ z, imse (s, z) ∂D := by
    filter_upwards [hL.prod_right_ae, hApp.prod_right_ae] with s hsL hsA
    let g := fun x => (m x - A s x) * w x
    have hAs : Measurable (A s) := hA.comp (measurable_const.prodMk measurable_id)
    have hgm : Measurable g := (hm.sub hAs).mul hwm
    have hcross : Integrable (fun z => err z * g z.1) D := by
      have hEq : (fun z => err z * g z.1) =
          fun z => (2 : ℝ)⁻¹ * (ℓ (A s) z - noise z - imse (s, z)) := by
        funext z
        dsimp only [err, g, ℓ, noise, imse]
        ring
      rw [hEq]
      exact ((hsL.sub hnoise).sub hsA).const_mul (2 : ℝ)⁻¹
    have hz := residual_cross_integral_zero he hgm hcross hCEF
    have hEq : ℓ (A s) = fun z => noise z + imse (s, z) + 2 * (err z * g z.1) := by
      funext z
      dsimp only [err, g, ℓ, noise, imse]
      ring
    unfold predictionRisk
    rw [hEq]
    calc
      _ = (∫ z, (noise + fun y => imse (s, y)) z ∂D) +
          ∫ z, (2 : ℝ) * (err z * g z.1) ∂D :=
        integral_add (hnoise.add hsA) (hcross.const_mul 2)
      _ = _ := by
        have hni : Integrable noise D := hnoise
        change (∫ z, noise z + imse (s, z) ∂D) +
          (∫ z, (2 : ℝ) * ((z.2 - m z.1) * g z.1) ∂D) = _
        rw [integral_add hni hsA, integral_const_mul, hz, mul_zero, add_zero]
  change (∫ s, predictionRisk D ℓ (A s) ∂μ) =
    (∫ z, noise z ∂D) + ∫ s, ∫ z, imse (s, z) ∂D ∂μ
  rw [integral_congr_ae hRisk, integral_add (integrable_const _) hApp.integral_prod_left]
  simp [integral_const]

end Hansen_METRICS.Ch19
