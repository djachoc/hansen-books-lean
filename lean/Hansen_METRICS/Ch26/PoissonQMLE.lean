import Hansen_METRICS.Ch22.MEstimators
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Hansen_METRICS.Ch26

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (26.11 Poisson QMLE under CEF specification). The linear predictor
in the exponential conditional-mean model. -/
def poissonLinearIndex {k : ℕ} (x β : E[k]) : ℝ := ∑ j : Fin k, x j * β j

/-- ECON Result (26.11 Poisson QMLE under CEF specification). Negative Poisson
quasi-log-likelihood with the parameter-independent term omitted. -/
def poissonQMLELoss {k : ℕ} (z : ℝ × E[k]) (β : E[k]) : ℝ :=
  Real.exp (poissonLinearIndex z.2 β) - z.1 * poissonLinearIndex z.2 β

private def poissonIndexMap {k : ℕ} (x : E[k]) : E[k] →ₗ[ℝ] ℝ where
  toFun := poissonLinearIndex x
  map_add' a b := by
    simp only [poissonLinearIndex, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [poissonLinearIndex, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem poissonIndex_observation_continuous {k : ℕ} (β : E[k]) :
    Continuous (fun x : E[k] => poissonLinearIndex x β) := by
  unfold poissonLinearIndex
  exact continuous_finsetSum _ fun j _ => (PiLp.continuous_apply 2 _ j).mul continuous_const

private theorem poissonLoss_continuous {k : ℕ} (z : ℝ × E[k]) :
    Continuous (poissonQMLELoss z) := by
  have hx := (poissonIndexMap z.2).continuous_of_finiteDimensional
  exact (Real.continuous_exp.comp hx).sub (continuous_const.mul hx)

private theorem poissonLoss_measurable {k : ℕ} (β : E[k]) :
    Measurable (fun z : ℝ × E[k] => poissonQMLELoss z β) := by
  have h : Measurable (fun z : ℝ × E[k] => poissonLinearIndex z.2 β) :=
    (poissonIndex_observation_continuous β).measurable.comp measurable_snd
  exact (Real.measurable_exp.comp h).sub (measurable_fst.mul h)

private theorem poissonLoss_convex {k : ℕ} (z : ℝ × E[k]) :
    ConvexOn ℝ univ (poissonQMLELoss z) := by
  have hexp : ConvexOn ℝ univ (fun β => Real.exp (poissonIndexMap z.2 β)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ s t hs ht hst
    let I := poissonIndexMap z.2
    change Real.exp (I (s • a + t • b)) ≤ s * Real.exp (I a) + t * Real.exp (I b)
    rw [map_add, map_smul, map_smul]
    exact convexOn_exp.2 (mem_univ (I a)) (mem_univ (I b)) hs ht hst
  have hlinear := ((-z.1) • poissonIndexMap z.2).convexOn (convex_univ : Convex ℝ (univ : Set E[k]))
  have heq : poissonQMLELoss z =
    (fun β => Real.exp (poissonIndexMap z.2 β)) + ⇑((-z.1) • poissonIndexMap z.2) := by
    funext β
    change Real.exp (poissonLinearIndex z.2 β) - z.1 * poissonLinearIndex z.2 β =
      Real.exp (poissonLinearIndex z.2 β) + (-z.1) * poissonLinearIndex z.2 β
    ring
  rw [heq]
  exact hexp.add hlinear

private theorem poissonLinear_term_integrable {k : ℕ} {P : Measure (ℝ × E[k])}
    (hYindex : ∀ β : E[k], Integrable (fun z => z.1 * |poissonLinearIndex z.2 β|) P)
    (β : E[k]) :
    Integrable (fun z => z.1 * poissonLinearIndex z.2 β) P := by
  have hm : Measurable (fun z : ℝ × E[k] => poissonLinearIndex z.2 β) :=
    (poissonIndex_observation_continuous β).measurable.comp measurable_snd
  refine (hYindex β).norm.mono' (measurable_fst.mul hm).aestronglyMeasurable
    (.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, le_rfl]

private theorem poissonCEF_moment {k : ℕ} {P : Measure (ℝ × E[k])}
    [IsProbabilityMeasure P] (β₀ β : E[k]) (hY : Integrable Prod.fst P)
    (hYindex : ∀ β : E[k], Integrable (fun z => z.1 * |poissonLinearIndex z.2 β|) P)
    (hCEF : P[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
      =ᵐ[P] (fun z => Real.exp (poissonLinearIndex z.2 β₀))) :
    Integrable (fun z => Real.exp (poissonLinearIndex z.2 β₀) * poissonLinearIndex z.2 β) P ∧
      (∫ z, z.1 * poissonLinearIndex z.2 β ∂P) =
        ∫ z, Real.exp (poissonLinearIndex z.2 β₀) * poissonLinearIndex z.2 β ∂P := by
  let g := fun z : ℝ × E[k] => poissonLinearIndex z.2 β
  have hsub : MeasurableSpace.comap (Prod.snd : ℝ × E[k] → E[k]) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × E[k])) :=
    (show Measurable (Prod.snd : ℝ × E[k] → E[k]) from measurable_snd).comap_le
  have hproj : @Measurable (ℝ × E[k]) E[k] (MeasurableSpace.comap Prod.snd inferInstance)
      inferInstance Prod.snd := measurable_iff_comap_le.mpr le_rfl
  have hgm : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] g :=
    ((poissonIndex_observation_continuous β).measurable.comp hproj).stronglyMeasurable
  have hprod : Integrable (Prod.fst * g) P := poissonLinear_term_integrable hYindex β
  have hpull :
      P[Prod.fst * g | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
        (fun z => Real.exp (poissonLinearIndex z.2 β₀) * g z) :=
    (condExp_mul_of_stronglyMeasurable_right hgm hprod hY).trans
      (hCEF.mono fun z hz => by
        change P[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] z * g z =
          Real.exp (poissonLinearIndex z.2 β₀) * g z
        rw [hz])
  exact ⟨integrable_condExp.congr hpull, (integral_condExp hsub).symm.trans (integral_congr_ae hpull)⟩

private theorem poissonQMLE_identified {k : ℕ} {P : Measure (ℝ × E[k])}
    [IsProbabilityMeasure P] (β₀ : E[k]) (hY : Integrable Prod.fst P)
    (hYindex : ∀ β : E[k], Integrable (fun z => z.1 * |poissonLinearIndex z.2 β|) P)
    (hExp : ∀ β : E[k], Integrable (fun z => Real.exp (poissonLinearIndex z.2 β)) P)
    (hCEF : P[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
      =ᵐ[P] (fun z => Real.exp (poissonLinearIndex z.2 β₀)))
    (hDesign : ∀ d : E[k], d ≠ 0 → P {z | poissonLinearIndex z.2 d ≠ 0} ≠ 0) :
    ∀ β : E[k], β ≠ β₀ →
      Hansen_METRICS.Ch22.populationCriterion P poissonQMLELoss β₀ <
        Hansen_METRICS.Ch22.populationCriterion P poissonQMLELoss β := by
  intro β hβ
  obtain ⟨hi, he⟩ := poissonCEF_moment β₀ β hY hYindex hCEF
  obtain ⟨hi₀, he₀⟩ := poissonCEF_moment β₀ β₀ hY hYindex hCEF
  let f (z : ℝ × E[k]) :=
    (Real.exp (poissonLinearIndex z.2 β) - Real.exp (poissonLinearIndex z.2 β₀)
      * poissonLinearIndex z.2 β) -
    (Real.exp (poissonLinearIndex z.2 β₀) - Real.exp (poissonLinearIndex z.2 β₀)
      * poissonLinearIndex z.2 β₀)
  have hI : Integrable f P := ((hExp β).sub hi).sub ((hExp β₀).sub hi₀)
  have hf z : f z =
      Real.exp (poissonLinearIndex z.2 β₀) *
        (Real.exp (poissonLinearIndex z.2 (β - β₀)) - 1 - poissonLinearIndex z.2 (β - β₀)) := by
    have hlinear : poissonLinearIndex z.2 (β - β₀) =
        poissonLinearIndex z.2 β - poissonLinearIndex z.2 β₀ :=
      map_sub (poissonIndexMap z.2) β β₀
    have hx : Real.exp (poissonLinearIndex z.2 β₀) *
        Real.exp (poissonLinearIndex z.2 β - poissonLinearIndex z.2 β₀) =
          Real.exp (poissonLinearIndex z.2 β) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [f]
    rw [hlinear, mul_sub, mul_sub, hx]
    ring
  have hpos : 0 < ∫ z, f z ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun z => ?_) hI]
    · refine pos_iff_ne_zero.mpr (fun hz => hDesign (β - β₀) (sub_ne_zero.mpr hβ) ?_)
      refine measure_mono_null ?_ hz
      intro z hz
      rw [Function.mem_support, hf]
      exact (mul_pos (Real.exp_pos _) (by linarith [Real.add_one_lt_exp hz])).ne'
    · rw [hf]
      have h := Real.add_one_le_exp (poissonLinearIndex z.2 (β - β₀))
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  let u (z : ℝ × E[k]) :=
    Real.exp (poissonLinearIndex z.2 β) - Real.exp (poissonLinearIndex z.2 β₀) *
      poissonLinearIndex z.2 β
  let v (z : ℝ × E[k]) :=
    Real.exp (poissonLinearIndex z.2 β₀) - Real.exp (poissonLinearIndex z.2 β₀) *
      poissonLinearIndex z.2 β₀
  have hu : Integrable u P := (hExp β).sub hi
  have hv : Integrable v P := (hExp β₀).sub hi₀
  change 0 < ∫ z, u z - v z ∂P at hpos
  rw [integral_sub hu hv] at hpos
  unfold u v at hpos
  rw [integral_sub (hExp β) hi, integral_sub (hExp β₀) hi₀, ← he, ← he₀] at hpos
  unfold Hansen_METRICS.Ch22.populationCriterion poissonQMLELoss
  rw [integral_sub (hExp β) (poissonLinear_term_integrable hYindex β),
      integral_sub (hExp β₀) (poissonLinear_term_integrable hYindex β₀)]
  linarith

private def poissonBoxCorner {k : ℕ} (r : ℝ) (s : Fin k → Bool) : E[k] :=
  WithLp.toLp 2 (fun j => if s j then r else -r)

private theorem poissonLoss_envelope {k : ℕ} {P : Measure (ℝ × E[k])}
    (hYindex : ∀ β : E[k], Integrable (fun z => z.1 * |poissonLinearIndex z.2 β|) P)
    (hExp : ∀ β : E[k], Integrable (fun z => Real.exp (poissonLinearIndex z.2 β)) P)
    (β₀ : E[k]) :
    ∃ G : ℝ × E[k] → ℝ, Integrable G P ∧
      ∀ z, ∀ β ∈ Metric.closedBall β₀ 1, |poissonQMLELoss z β| ≤ G z := by
  classical
  let r := ‖β₀‖ + 1
  let G (z : ℝ × E[k]) :=
    (∑ s : Fin k → Bool, Real.exp (poissonLinearIndex z.2 (poissonBoxCorner r s))) +
      ∑ j : Fin k, (|z.1| * |z.2 j|) * r
  refine ⟨G, ?_, ?_⟩
  · refine (integrable_finsetSum Finset.univ fun s _ => hExp (poissonBoxCorner r s)).add
      (integrable_finsetSum Finset.univ fun j _ => ?_)
    have h := (hYindex (PiLp.single 2 j (1 : ℝ))).norm.mul_const r
    have hIndex (x : E[k]) : poissonLinearIndex x (PiLp.single 2 j (1 : ℝ)) = x j := by
      simp [poissonLinearIndex, PiLp.single_apply, mul_ite]
    simpa only [hIndex, Real.norm_eq_abs, abs_mul, abs_abs] using h
  · intro z β hβ
    have hβnorm : ‖β‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hβ
      exact (norm_le_norm_sub_add β β₀).trans (by dsimp only [r]; linarith)
    have hβabs j : |β j| ≤ r := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le β j).trans hβnorm
    have hprod : |z.1 * poissonLinearIndex z.2 β| ≤ ∑ j : Fin k, (|z.1| * |z.2 j|) * r := by
      rw [abs_mul, poissonLinearIndex]
      calc
        _ ≤ |z.1| * ∑ j : Fin k, |z.2 j * β j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hβabs j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    let s : Fin k → Bool := fun j => decide (0 ≤ z.2 j)
    have hcorner j : z.2 j * poissonBoxCorner r s j = |z.2 j| * r := by
      by_cases hj : 0 ≤ z.2 j
      · simp [s, hj, poissonBoxCorner, abs_of_nonneg hj]
      · simp [s, hj, poissonBoxCorner, abs_of_neg (lt_of_not_ge hj), neg_mul, mul_neg]
    have hdomexp : Real.exp (poissonLinearIndex z.2 β) ≤
        ∑ s : Fin k → Bool, Real.exp (poissonLinearIndex z.2 (poissonBoxCorner r s)) := by
      refine (Real.exp_le_exp.mpr ?_).trans (Finset.single_le_sum
        (fun s _ => (Real.exp_pos (poissonLinearIndex z.2 (poissonBoxCorner r s))).le)
        (Finset.mem_univ s))
      unfold poissonLinearIndex
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hcorner]
      calc z.2 j * β j ≤ |z.2 j * β j| := le_abs_self _
           _ = |z.2 j| * |β j| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hβabs j) (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add
      (by simpa only [abs_of_nonneg (Real.exp_pos _).le] using hdomexp) hprod)

private theorem convex_sample_comparison {k : ℕ} {Ξ : Type*}
    (Z : ℕ → Ξ → ℝ × E[k]) (n : ℕ) (ξ : Ξ) (a b : E[k]) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ ((1 - t) • a + t • b) ≤
      (1 - t) * Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ a +
        t * Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ b := by
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    (poissonLoss_convex (Z i ξ)).2 (mem_univ a) (mem_univ b)
      (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  unfold Hansen_METRICS.Ch22.sampleCriterion
  simp only [smul_eq_mul] at hsum ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  calc
    _ ≤ (n : ℝ)⁻¹ *
          ((1 - t) * ∑ i ∈ Finset.range n, poissonQMLELoss (Z i ξ) a +
            t * ∑ i ∈ Finset.range n, poissonQMLELoss (Z i ξ) b) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- ECON Result (26.11 Poisson QMLE under CEF specification). The exponential
conditional mean and nonsingular design uniquely identify the population optimum.
In iid samples, near-minimizers of the negative quasi-log-likelihood over the
whole Euclidean parameter space converge in probability to that optimum. -/
theorem result_26_11_poisson_qmle_cef_specification {Ξ : Type*}
    [MeasurableSpace Ξ] {k : ℕ} (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (P : Measure (ℝ × E[k])) [IsProbabilityMeasure P]
    (Z : ℕ → Ξ → ℝ × E[k]) (hindep : iIndepFun Z μ)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hlaw : μ.map (Z 0) = P)
    (β₀ : E[k]) (hY : Integrable Prod.fst P)
    (hYindex : ∀ β : E[k], Integrable (fun z => z.1 * |poissonLinearIndex z.2 β|) P)
    (hExp : ∀ β : E[k], Integrable (fun z => Real.exp (poissonLinearIndex z.2 β)) P)
    (hCEF : P[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]
      =ᵐ[P] (fun z => Real.exp (poissonLinearIndex z.2 β₀)))
    (hDesign : ∀ d : E[k], d ≠ 0 → P {z | poissonLinearIndex z.2 d ≠ 0} ≠ 0)
    (βhat : ℕ → Ξ → E[k]) (R : ℕ → Ξ → ℝ)
    (hNear : ∀ n, ∀ᵐ ξ ∂μ,
      Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ (βhat n ξ) ≤
        Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ β₀ + R n ξ)
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    (∀ β : E[k], β ≠ β₀ →
        Hansen_METRICS.Ch22.populationCriterion P poissonQMLELoss β₀ <
          Hansen_METRICS.Ch22.populationCriterion P poissonQMLELoss β) ∧
      TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
  have huniq := poissonQMLE_identified β₀ hY hYindex hExp hCEF hDesign
  refine ⟨huniq, ?_⟩
  obtain ⟨G, hGI, hGdom⟩ := poissonLoss_envelope hYindex hExp β₀
  let q (n : ℕ) (ξ : Ξ) := (max 1 ‖βhat n ξ - β₀‖)⁻¹
  have hqpos n ξ : 0 < q n ξ := inv_pos.mpr (one_pos.trans_le (le_max_left _ _))
  have hqle n ξ : q n ξ ≤ 1 := (inv_le_one₀
    (one_pos.trans_le (le_max_left (1 : ℝ) ‖βhat n ξ - β₀‖))).mpr (le_max_left _ _)
  let clip (n : ℕ) (ξ : Ξ) := β₀ + q n ξ • (βhat n ξ - β₀)
  have hclipDist n ξ : dist (clip n ξ) β₀ = min 1 (dist (βhat n ξ) β₀) := by
    rw [dist_eq_norm, dist_eq_norm]
    unfold clip
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hqpos n ξ).le]
    unfold q
    by_cases h : ‖βhat n ξ - β₀‖ ≤ 1
    · simp [max_eq_left h, min_eq_right h]
    · rw [max_eq_right (le_of_not_ge h), min_eq_left (le_of_not_ge h)]
      exact inv_mul_cancel₀ (by linarith)
  have hclipMem (n : ℕ) ξ : clip n ξ ∈ Metric.closedBall β₀ 1 := by
    rw [Metric.mem_closedBall, hclipDist]
    exact min_le_left _ _
  have hNearClip n : ∀ᵐ ξ ∂μ,
      Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ (clip n ξ) ≤
        Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ β₀ + |R n ξ| := by
    filter_upwards [hNear n] with ξ hξ
    let S := Hansen_METRICS.Ch22.sampleCriterion Z poissonQMLELoss n ξ
    let t := q n ξ
    have hc : clip n ξ = (1 - t) • β₀ + t • βhat n ξ := by
      dsimp only [clip, t]
      module
    have ht : 0 ≤ t := (hqpos n ξ).le
    have ht' : t ≤ 1 := hqle n ξ
    change S (clip n ξ) ≤ S β₀ + |R n ξ|
    rw [hc]
    have hξ' : S (βhat n ξ) ≤ S β₀ + R n ξ := hξ
    calc
      _ ≤ (1 - t) * S β₀ + t * S (βhat n ξ) :=
        convex_sample_comparison Z n ξ β₀ (βhat n ξ) ht ht'
      _ ≤ (1 - t) * S β₀ + t * (S β₀ + R n ξ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hξ' ht) _
      _ = S β₀ + t * R n ξ := by ring
      _ ≤ _ := add_le_add_right (calc
        t * R n ξ ≤ t * |R n ξ| := mul_le_mul_of_nonneg_left (le_abs_self _) ht
        _ ≤ 1 * |R n ξ| := mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
        _ = |R n ξ| := one_mul _) _
  have hAbs : TendstoInMeasure μ (fun n ξ => |R n ξ|) atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hR ⊢
    simpa only [sub_zero, Real.norm_eq_abs, abs_abs] using hR
  have hClip := Hansen_METRICS.Ch22.theorem_22_3 μ P hindep hident hlaw
    (isCompact_closedBall β₀ 1) poissonQMLELoss (fun β _ => poissonLoss_measurable β)
    (.of_forall fun z => (poissonLoss_continuous z).continuousOn)
    hGI (.of_forall hGdom) (Metric.mem_closedBall_self zero_le_one)
    (fun β _ hβ => huniq β hβ) (fun n => .of_forall (hclipMem n)) hNearClip hAbs
  rw [tendstoInMeasure_iff_dist] at hClip ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hClip (min 1 ε) (lt_min one_pos hε)) (.of_forall fun _ => zero_le) (.of_forall fun n => ?_)
  apply measure_mono
  intro ξ hξ
  change min 1 ε ≤ dist (clip n ξ) β₀
  rw [hclipDist]
  exact min_le_min le_rfl hξ

/-- ECON Result (26.11 Poisson QMLE under CEF specification). Necessity of the design
condition: if `β₀` is the unique minimizer of the population Poisson quasi-loss, then
`P(X'd ≠ 0) > 0` for every `d ≠ 0`. With `result_26_11_poisson_qmle_cef_specification`
this gives the identification "if and only if". -/
theorem result_26_11_poisson_qmle_cef_specification_design_necessary {k : ℕ}
    (P : Measure (ℝ × EuclideanSpace ℝ (Fin k))) (β₀ : EuclideanSpace ℝ (Fin k))
    (huniq : ∀ β : EuclideanSpace ℝ (Fin k), β ≠ β₀ →
      Hansen_METRICS.Ch22.populationCriterion P poissonQMLELoss β₀ <
        Hansen_METRICS.Ch22.populationCriterion P poissonQMLELoss β) :
    ∀ d : EuclideanSpace ℝ (Fin k), d ≠ 0 → P {z | poissonLinearIndex z.2 d ≠ 0} ≠ 0 := by
  intro d hd h0
  have hne : β₀ + d ≠ β₀ := by simpa using hd
  have hae : ∀ᵐ z ∂P, poissonQMLELoss z (β₀ + d) = poissonQMLELoss z β₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) h0
    simp only [mem_ofPred_eq] at hz ⊢
    intro hd0
    apply hz
    have hlin : poissonLinearIndex z.2 (β₀ + d) =
        poissonLinearIndex z.2 β₀ + poissonLinearIndex z.2 d := by
      simp only [poissonLinearIndex, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [poissonQMLELoss, hlin, hd0, add_zero]
  have hlt := huniq (β₀ + d) hne
  unfold Hansen_METRICS.Ch22.populationCriterion at hlt
  rw [integral_congr_ae hae] at hlt
  exact lt_irrefl _ hlt

end Hansen_METRICS.Ch26
