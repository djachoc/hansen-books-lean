import Hansen_METRICS.Ch24.QuantileRegression
import StatLean.AsymptoticStatistics.MEstimator.AsymptoticNormality
import StatLean.AsymptoticStatistics.Consistency.UniformConsistency
import Hansen_PSE.Common.UniformLLN
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.CStarAlgebra.Matrix

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix RealInnerProductSpace

namespace Hansen_METRICS.Ch24

noncomputable section

open StatLean.RobustStatistics (checkLoss)
open AsymptoticStatistics

private theorem checkLoss_max_neg (τ u : ℝ) :
    checkLoss τ u = τ * u + max (-u) 0 := by
  rcases le_or_gt 0 u with hu | hu
  · have h₁ : (τ - 1) * u ≤ τ * u := by linarith
    rw [checkLoss, max_eq_left h₁, max_eq_right (neg_nonpos.mpr hu), add_zero]
  · have h₁ : τ * u ≤ (τ - 1) * u := by linarith
    rw [checkLoss, max_eq_right h₁, max_eq_left (neg_nonneg.mpr hu.le)]
    ring

private theorem checkLoss_lipschitz {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (u v : ℝ) :
    |checkLoss τ u - checkLoss τ v| ≤ |u - v| := by
  have hlin (c : ℝ) (hc : |c| ≤ 1) (x y : ℝ) : c * x ≤ c * y + |x - y| := by
    have h : c * (x - y) ≤ |x - y| := calc
      c * (x - y) ≤ |c * (x - y)| := le_abs_self _
      _ = |c| * |x - y| := abs_mul _ _
      _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = |x - y| := one_mul _
    linarith
  have hstep (x y : ℝ) : checkLoss τ x ≤ checkLoss τ y + |x - y| := by
    unfold checkLoss
    apply max_le
    · exact (hlin τ (by rw [abs_of_nonneg hτ₀]; exact hτ₁) x y).trans
        (add_le_add_left (le_max_left _ _) _)
    · have h : |τ - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
      exact (hlin (τ - 1) h x y).trans (add_le_add_left (le_max_right _ _) _)
  have h₁ := hstep u v
  have h₂ := hstep v u
  rw [abs_sub_comm v u] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

private noncomputable def triangle (t u : ℝ) : ℝ :=
  if 0 ≤ t then (Ioc 0 t).indicator (fun x => t - x) u
  else (Ioc t 0).indicator (fun x => x - t) u

private theorem checkLoss_remainder (τ t u : ℝ) (hu : u ≠ 0) :
    checkLoss τ (u - t) - checkLoss τ u + t * (τ - if u < 0 then 1 else 0) = triangle t u := by
  classical
  rw [checkLoss_max_neg, checkLoss_max_neg]
  have hᵣ : -(u - t) = t - u := by ring
  rw [hᵣ]
  by_cases ht : 0 ≤ t
  · by_cases hneg : u < 0
    · have hut : u ≤ t := hneg.le.trans ht
      simp [triangle, ht, hneg, max_eq_left (sub_nonneg.mpr hut),
        max_eq_left (neg_nonneg.mpr hneg.le), not_lt_of_ge hneg.le]
      ring
    · have hpos : 0 < u := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hu)
      by_cases hut : u ≤ t
      · simp [triangle, ht, hneg, hpos, hut,
          max_eq_right (neg_nonpos.mpr hpos.le)]
        ring
      · simp [triangle, ht, hneg, hpos, hut,
          max_eq_right (sub_nonpos.mpr (le_of_not_ge hut)), max_eq_right (neg_nonpos.mpr hpos.le)]
        ring
  · by_cases hneg : u < 0
    · by_cases htu : t < u
      · simp [triangle, ht, hneg, htu, hneg.le,
          max_eq_right (sub_nonpos.mpr htu.le)]
        ring
      · simp [triangle, ht, hneg, htu,
          max_eq_left (sub_nonneg.mpr (le_of_not_gt htu)), max_eq_left (neg_nonneg.mpr hneg.le)]
        ring
    · have hpos : 0 < u := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hu)
      have htu : t ≤ u := (le_of_not_ge ht).trans hpos.le
      simp [triangle, ht, hneg, not_le_of_gt hpos,
        max_eq_right (sub_nonpos.mpr htu), max_eq_right (neg_nonpos.mpr hpos.le)]
      ring

private theorem triangle_nonneg (t u : ℝ) : 0 ≤ triangle t u := by
  classical
  by_cases ht : 0 ≤ t
  · by_cases hu : u ∈ Ioc 0 t
    · simpa [triangle, ht, hu] using sub_nonneg.mpr hu.2
    · simp [triangle, ht, hu]
  · by_cases hu : u ∈ Ioc t 0
    · simpa [triangle, ht, hu] using sub_nonneg.mpr hu.1.le
    · simp [triangle, ht, hu]


private theorem triangle_integral (t : ℝ) :
    (∫ u, triangle t u) = t ^ 2 / 2 := by
  classical
  unfold triangle
  split_ifs with ht
  · have hc : IntervalIntegrable (fun _ : ℝ => t) volume 0 t := intervalIntegrable_const
    have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 t := continuous_id.intervalIntegrable 0 t
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    ring
  · have ht' := (lt_of_not_ge ht).le
    have hc : IntervalIntegrable (fun _ : ℝ => t) volume t 0 := intervalIntegrable_const
    have hi : IntervalIntegrable (fun x : ℝ => x) volume t 0 := continuous_id.intervalIntegrable t 0
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht',
      intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const, integral_id]
    simp only [zero_sub, smul_eq_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    ring

private theorem triangle_measurable (t : ℝ) : Measurable (triangle t) := by
  unfold triangle
  split_ifs
  · exact (measurable_const.sub measurable_id).indicator measurableSet_Ioc
  · exact (measurable_id.sub measurable_const).indicator measurableSet_Ioc

private theorem triangle_integrable (t : ℝ) : Integrable (triangle t) volume := by
  unfold triangle
  split_ifs with ht
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_of_not_ge ht).le).1
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)

private theorem abs_le_of_triangle_ne_zero {t u : ℝ} (h : triangle t u ≠ 0) :
    |u| ≤ |t| := by
  by_cases ht : 0 ≤ t
  · have hu : u ∈ Ioc 0 t := by
      by_contra hc
      exact h (by simp [triangle, ht, hc])
    rw [abs_of_nonneg ht, abs_of_pos hu.1]
    exact hu.2
  · have hu : u ∈ Ioc t 0 := by
      by_contra hc
      exact h (by simp [triangle, ht, hc])
    rw [abs_of_nonpos (lt_of_not_ge ht).le, abs_of_nonpos hu.2]
    exact neg_le_neg hu.1.le

private theorem triangle_mul_integrable (t : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    {D : ℝ} (hD : ∀ u, |g u| ≤ D) :
    Integrable (fun u => triangle t u * g u) volume := by
  apply ((triangle_integrable t).const_mul D).mono' ((triangle_measurable t).mul hg).aestronglyMeasurable
  filter_upwards with u
  change |triangle t u * g u| ≤ _
  rw [abs_mul, abs_of_nonneg (triangle_nonneg t u)]
  rw [mul_comm (triangle t u) |g u|]
  exact mul_le_mul_of_nonneg_right (hD u) (triangle_nonneg t u)

private theorem triangle_mul_error (t : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    {D E : ℝ} (hD : ∀ u, |g u| ≤ D)
    (hNear : ∀ u, |u| ≤ |t| → |g u - g 0| ≤ E) :
    |(∫ u, triangle t u * g u) - g 0 * t^2 / 2| ≤ E * t^2 / 2 := by
  have hi := triangle_mul_integrable t hg hD
  have hconst := (triangle_integrable t).mul_const (g 0)
  rw [show g 0 * t^2 / 2 = (∫ u, triangle t u * g 0) by
    rw [integral_mul_const, triangle_integral]
    ring, ← integral_sub hi hconst]
  calc
    |∫ u, triangle t u * g u - triangle t u * g 0| ≤
        ∫ u, |triangle t u * g u - triangle t u * g 0| := abs_integral_le_integral_abs
    _ ≤ ∫ u, E * triangle t u := by
      apply integral_mono (hi.sub hconst).abs ((triangle_integrable t).const_mul E)
      intro u
      change |triangle t u * g u - triangle t u * g 0| ≤ E * triangle t u
      by_cases hn : triangle t u = 0
      · rw [hn]
        simp
      · rw [← mul_sub, abs_mul, abs_of_nonneg (triangle_nonneg t u)]
        exact (mul_le_mul_of_nonneg_left
          (hNear u (abs_le_of_triangle_ne_zero hn)) (triangle_nonneg t u)).trans_eq (mul_comm _ _)
    _ = E * t^2 / 2 := by rw [integral_const_mul, triangle_integral]; ring

private theorem triangle_joint_measurable {A : Type*} [MeasurableSpace A]
    {t u : A → ℝ} (ht : Measurable t) (hu : Measurable u) :
    Measurable (fun x => triangle (t x) (u x)) := by
  classical
  simp only [triangle, indicator_apply, mem_Ioc]
  exact Measurable.ite (measurableSet_le measurable_const ht)
    (Measurable.ite ((measurableSet_lt measurable_const hu).inter (measurableSet_le hu ht))
      (ht.sub hu) measurable_const)
    (Measurable.ite ((measurableSet_lt ht hu).inter (measurableSet_le hu measurable_const))
      (hu.sub ht) measurable_const)

private theorem triangle_upper (t u : ℝ) : triangle t u ≤ |t| := by
  by_cases ht : 0 ≤ t
  · by_cases hu : u ∈ Ioc 0 t
    · rw [triangle, ite_eq_left ht, indicator_of_mem hu, abs_of_nonneg ht]
      exact sub_le_self _ hu.1.le
    · simp [triangle, ht, hu]
  · by_cases hu : u ∈ Ioc t 0
    · rw [triangle, ite_eq_right ht, indicator_of_mem hu, abs_of_nonpos (lt_of_not_ge ht).le]
      linarith [hu.2]
    · simp [triangle, ht, hu]

private theorem integratedTriangle_littleO {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {ν : Measure A}
    (a : A → E → ℝ) (b : A → ℝ) (g : A → ℝ → ℝ)
    (hm : ∀ h, Measurable (fun z : A × ℝ => triangle (a z.1 h) z.2))
    (hg : Measurable (Function.uncurry g))
    (hB : Integrable (fun x => (b x)^2) ν) (hb : ∀ x, 0 ≤ b x)
    (hAB : ∀ x h, |a x h| ≤ b x * ‖h‖)
    {D : ℝ} (hD : ∀ x u, |g x u| ≤ D)
    (hCont : ∀ᵐ x ∂ν, ContinuousAt (g x) 0) :
    Asymptotics.IsLittleO (𝓝 (0 : E))
      (fun h => ∫ x, (∫ u, triangle (a x h) u * g x u) - (g x 0) * (a x h)^2 / 2 ∂ν)
      (fun h => ‖h‖^2) := by
  let F := fun (h : E) (x : A) =>
    ((∫ u, triangle (a x h) u * g x u) - (g x 0) * (a x h)^2 / 2) / ‖h‖^2
  have ha₀ (x : A) : a x 0 = 0 := by
    have hz := hAB x 0
    simpa only [norm_zero, mul_zero, abs_nonpos_iff] using hz
  have htr₀ (u : ℝ) : triangle 0 u = 0 := by simp [triangle]
  have hg' (x : A) : Measurable (g x) := hg.comp measurable_prodMk_left
  have hAbs (x : A) (h : E) :
      |(∫ u, triangle (a x h) u * g x u) - (g x 0) * (a x h)^2 / 2| ≤
        (2 * D) * (a x h)^2 / 2 := by
    apply triangle_mul_error (a x h) (hg' x) (hD x)
    intro u _
    have := abs_sub (g x u) (g x 0)
    linarith [hD x u, hD x 0]
  have hDom (x : A) (h : E) : ‖F h x‖ ≤ D * (b x)^2 := by
    have hD₀ := (abs_nonneg (g x 0)).trans (hD x 0)
    by_cases hn : h = 0
    · simp only [F, hn, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, norm_zero]
      exact mul_nonneg hD₀ (sq_nonneg _)
    · have hn' : 0 < ‖h‖^2 := sq_pos_of_pos (norm_pos_iff.2 hn)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hn'.le]
      apply (div_le_iff₀ hn').2
      have hs : (a x h)^2 ≤ (b x * ‖h‖)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAB x h) 2
      calc
        |(∫ u, triangle (a x h) u * g x u) - g x 0 * (a x h)^2 / 2| ≤
            (2 * D) * (a x h)^2 / 2 := hAbs x h
        _ = D * (a x h)^2 := by ring
        _ ≤ D * (b x * ‖h‖)^2 := mul_le_mul_of_nonneg_left hs hD₀
        _ = D * (b x)^2 * ‖h‖^2 := by ring
  have hLim : ∀ᵐ x ∂ν, Tendsto (fun h => F h x) (𝓝 0) (𝓝 0) := by
    filter_upwards [hCont] with x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / ((b x)^2 + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousAt_iff.1 hx) η hη
    have hR : 0 < δ / (b x + 1) := div_pos hδ (by linarith [hb x])
    filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with h hh
    change dist h 0 < _ at hh
    rw [dist_zero_right] at hh
    rw [Real.dist_eq, sub_zero]
    by_cases hh₀ : h = 0
    · simp [F, hh₀, hε]
    · have habδ : |a x h| < δ := by
        apply (hAB x h).trans_lt
        have hh' := (lt_div_iff₀ (show 0 < b x + 1 by linarith [hb x])).1 hh
        nlinarith [norm_nonneg h]
      have herror := triangle_mul_error (a x h) (hg' x) (hD x) (E := η) (fun u hu => by
        have ht : dist u 0 < δ := by rw [Real.dist_eq, sub_zero]; exact hu.trans_lt habδ
        exact (by simpa only [Real.dist_eq] using (hδ' ht).le))
      have hn' : 0 < ‖h‖^2 := sq_pos_of_pos (norm_pos_iff.2 hh₀)
      dsimp only [F]
      rw [abs_div, abs_of_nonneg hn'.le]
      apply (div_lt_iff₀ hn').2
      have hs : (a x h)^2 ≤ (b x * ‖h‖)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAB x h) 2
      have hxbound : η * (b x)^2 / 2 < ε := by
        dsimp [η]
        have hd : 0 < (b x)^2 + 1 := by positivity
        rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hε (show 0 < (b x)^2 + 2 by positivity)]
      calc
        |(∫ u, triangle (a x h) u * g x u) - g x 0 * (a x h)^2 / 2| ≤
            η * (a x h)^2 / 2 := herror
        _ ≤ η * (b x * ‖h‖)^2 / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hη.le) (by norm_num)
        _ = (η * (b x)^2 / 2) * ‖h‖^2 := by ring
        _ < ε * ‖h‖^2 := mul_lt_mul_of_pos_right hxbound hn'
  have hMeas (h : E) : AEStronglyMeasurable (F h) ν := by
    have htri : Measurable (fun z : A × ℝ => triangle (a z.1 h) z.2 * g z.1 z.2) :=
      (hm h).mul hg
    apply Measurable.aestronglyMeasurable
    refine Measurable.div_const (Measurable.sub ?_ ?_) _
    · exact (htri.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    · -- The quadratic term is recovered by integrating the unweighted triangle.
      have hm' := ((hm h).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      simp_rw [triangle_integral] at hm'
      have hg₀ : Measurable (fun x => g x 0) := hg.comp (measurable_id.prodMk measurable_const)
      have hprod : Measurable (fun x => g x 0 * ((a x h)^2 / 2)) := hg₀.mul hm'
      simpa only [← mul_div_assoc] using hprod
  have hconv := tendsto_integral_filter_of_dominated_convergence (fun x => D * (b x)^2)
    (Eventually.of_forall hMeas) (Eventually.of_forall fun h => ae_of_all ν (fun x => hDom x h))
    (hB.const_mul D) hLim
  have hz (h : E) (hn : ‖h‖ ^ 2 = 0) :
      ∫ x, (∫ u, triangle (a x h) u * g x u) - g x 0 * (a x h)^2 / 2 ∂ν = 0 := by
    have hn' : h = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hn)
    subst h
    simp [ha₀, htr₀]
  apply Asymptotics.isLittleO_of_tendsto hz
  simpa only [F, integral_div, integral_zero] using hconv


private theorem integratedTriangle_eq_density {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (a : A → ℝ) (ha : Measurable a) (hi : Integrable (fun ω => a (X ω)) P)
    (f : A → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hftop : ∀ x u, f x u ≠ ∞)
    (hD : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (f x)) :
    (∫ ω, triangle (a (X ω)) (Y ω) ∂P) =
      ∫ x, (∫ u, triangle (a x) u * (f x u).toReal) ∂(P.map X) := by
  let g := fun z : A × ℝ => triangle (a z.1) z.2
  have hg : Measurable g := triangle_joint_measurable (ha.comp measurable_fst) measurable_snd
  have hI : Integrable (fun ω => g (X ω, Y ω)) P := by
    refine hi.abs.mono' (hg.comp (hX.prodMk hY)).aestronglyMeasurable ?_
    exact ae_of_all P fun ω => by
      dsimp [g]
      rw [abs_of_nonneg (triangle_nonneg _ _)]
      exact triangle_upper _ _
  have htrim : IsFiniteMeasure (P.trim hX.comap_le) := isFiniteMeasure_trim _
  have hce := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hg.stronglyMeasurable hI
  have hm : AEStronglyMeasurable
      (fun x => ∫ u, g (x,u) ∂condDistrib Y X P x) (P.map X) :=
    hg.stronglyMeasurable.integral_condDistrib.aestronglyMeasurable
  calc
    (∫ ω, triangle (a (X ω)) (Y ω) ∂P) =
        ∫ ω, P[(fun ω => g (X ω, Y ω)) | MeasurableSpace.comap X inferInstance] ω ∂P :=
      (integral_condExp hX.comap_le).symm
    _ = ∫ ω, ∫ u, g (X ω,u) ∂condDistrib Y X P (X ω) ∂P := integral_congr_ae hce
    _ = ∫ x, ∫ u, g (x,u) ∂condDistrib Y X P x ∂(P.map X) := (integral_map hX.aemeasurable hm).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hD] with x hx
      have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
      rw [hx, integral_withDensity_eq_integral_toReal_smul hfx
        (ae_of_all volume (fun u => lt_top_iff_ne_top.2 (hftop x u)))]
      simp only [smul_eq_mul, g, mul_comm]

private theorem density_residual_ae_ne_zero {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (f : A → ℝ → ℝ≥0∞)
    (hD : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (f x)) :
    ∀ᵐ ω ∂P, Y ω ≠ 0 := by
  have hmass : ∀ᵐ x ∂P.map X, condDistrib Y X P x {0} = 0 := by
    filter_upwards [hD] with x hx
    rw [hx, withDensity_apply (f x) (measurableSet_singleton (0 : ℝ))]
    simp
  have h := congrArg (fun ν : Measure ℝ => ν {0}) (condDistrib_comp_map (μ := P) hX.aemeasurable hY.aemeasurable)
  rw [Measure.bind_apply (measurableSet_singleton (0 : ℝ)) (Kernel.measurable _).aemeasurable,
    lintegral_congr_ae hmass, lintegral_zero,
    Measure.map_apply hY (measurableSet_singleton (0 : ℝ))] at h
  rw [ae_iff]
  simp only [not_not]
  exact h.symm

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private def pinballRisk {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (X : Ω → Euc k) (Y : Ω → ℝ) (τ : ℝ) (β : Euc k) : ℝ :=
  ∫ ω, checkLoss τ (Y ω - ⟪X ω, β⟫) ∂P

private def qScore (τ e : ℝ) : ℝ := τ - if e < 0 then 1 else 0

private theorem qScore_bound {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (e : ℝ) : |qScore τ e| ≤ 1 := by
  unfold qScore
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem qScore_measurable (τ : ℝ) : Measurable (qScore τ) :=
  measurable_const.sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem pinballIntegrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (h : Integrable Z P) (τ : ℝ) : Integrable (fun ω => checkLoss τ (Z ω)) P :=
  (h.const_mul τ).sup (h.const_mul (τ - 1))

private theorem qScoreExpectation_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Ω → Euc k} (hX₂ : MemLp X 2 P)
    (f : (Fin k → ℝ) → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    {D : ℝ} (hD : ∀ x u, f x u ≤ ENNReal.ofReal D) (h : Euc k) :
    (∫ ω, (f (X ω).ofLp 0).toReal * ⟪X ω, h⟫ ^ 2 ∂P) =
      ⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) (quantileHessian P (fun ω => (X ω).ofLp) f) h⟫ := by
  let g := fun ω => (f (X ω).ofLp 0).toReal
  let c := fun (i j : Fin k) (ω : Ω) => (X ω).ofLp i * (X ω).ofLp j * g ω
  have hG (ω : Ω) : |g ω| ≤ max D 0 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD _ _)).trans_eq ENNReal.toReal_ofReal'
  have hgmeas : Measurable (fun x : Fin k → ℝ => (f x 0).toReal) :=
    (hf.comp (measurable_id.prodMk measurable_const)).ennreal_toReal
  have hg : AEMeasurable g P := hgmeas.comp_aemeasurable
    ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp_aemeasurable hX₂.aemeasurable)
  have hInt (i j : Fin k) : Integrable (c i j) P := by
    have hXX := (hX₂.eval_piLp i).integrable_mul (hX₂.eval_piLp j)
    refine (hXX.norm.const_mul (max D 0)).mono' ?_ ?_
    · exact (hXX.aemeasurable.mul hg).aestronglyMeasurable
    · filter_upwards with ω
      change |(X ω).ofLp i * (X ω).ofLp j * g ω| ≤ (max D 0) * |(X ω).ofLp i * (X ω).ofLp j|
      rw [abs_mul, mul_comm _ |g ω|]
      exact mul_le_mul_of_nonneg_right (hG ω) (abs_nonneg _)
  have hEq (ω : Ω) : g ω * ⟪X ω, h⟫ ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, h.ofLp i * c i j ω * h.ofLp j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [c]
    ring
  have hC (i j : Fin k) : Integrable (fun ω => h.ofLp i * c i j ω * h.ofLp j) P :=
    ((hInt i j).const_mul _).mul_const _
  change (∫ ω, g ω * ⟪X ω, h⟫ ^ 2 ∂P) = _
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hC i j)),
    Matrix.inner_toEuclideanCLM]
  simp_rw [integral_finsetSum _ (fun j _ => hC _ j), integral_mul_const, integral_const_mul]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, quantileHessian, c, g]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)

private theorem quantileRisk_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ}
    (X : Ω → Euc k) (Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hX₂ : MemLp X 2 P) (hY₁ : Integrable Y P) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (β : Euc k) (f : (Fin k → ℝ) → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    {D : ℝ} (hD : ∀ x u, f x u ≤ ENNReal.ofReal D)
    (hLaw : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp),
      condDistrib (fun ω => Y ω - ⟪X ω, β⟫) (fun ω => (X ω).ofLp) P x =
        volume.withDensity (f x))
    (hCont : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp), ContinuousAt (fun u => (f x u).toReal) 0)
    (hMin : IsMinOn (pinballRisk P X Y τ) univ β) :
    let Qτ := quantileHessian P (fun ω => (X ω).ofLp) f
    let e := fun ω => Y ω - ⟪X ω, β⟫
    (∫ ω, (qScore τ (e ω)) • X ω ∂P) = 0 ∧
    Asymptotics.IsLittleO (𝓝 (0 : Euc k))
      (fun h => pinballRisk P X Y τ (β+h) - pinballRisk P X Y τ β -
        (1/2) * ⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Qτ h⟫)
      (fun h => ‖h‖^2) := by
  let Q := quantileHessian P (fun ω => (X ω).ofLp) f
  let e := fun ω => Y ω - ⟪X ω, β⟫
  let S := fun ω => qScore τ (e ω) • X ω
  let M := pinballRisk P X Y τ
  let E := fun x : Fin k → ℝ => WithLp.toLp 2 x
  let W := fun ω => (X ω).ofLp
  let a := fun (x : Fin k → ℝ) (h : Euc k) => ⟪E x,h⟫
  let b := fun x => ‖E x‖
  let g := fun x u => (f x u).toReal
  let Qf := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Q
  have hW : Measurable W := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp hX
  have hE : Measurable E := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable
  have he : Measurable e := hY.sub (hX.inner measurable_const)
  have hg : Measurable (Function.uncurry g) := hf.ennreal_toReal
  have hX₁ : Integrable X P := hX₂.integrable (by norm_num)
  have haₘ (h : Euc k) : Measurable (fun x => a x h) := hE.inner measurable_const
  have ha_i (h : Euc k) : Integrable (fun ω => a (W ω) h) P := by
    refine (hX₁.norm.mul_const ‖h‖).mono' ((haₘ h).comp hW).aestronglyMeasurable ?_
    exact ae_of_all P (fun ω => abs_real_inner_le_norm (X ω) h)
  have hXnorm2 : Integrable (fun ω => ‖X ω‖^2) P := by
    simp only [pow_two]
    change Integrable ((fun ω => ‖X ω‖) * (fun ω => ‖X ω‖)) P
    exact hX₂.norm.integrable_mul hX₂.norm
  have hb : Integrable (fun x => (b x)^2) (P.map W) :=
    (integrable_map_measure ((hE.norm).pow_const _).aestronglyMeasurable hW.aemeasurable).2 hXnorm2
  have hDg (x : Fin k → ℝ) (u : ℝ) : |g x u| ≤ max D 0 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD x u)).trans_eq ENNReal.toReal_ofReal'
  have hftop (x : Fin k → ℝ) (u : ℝ) : f x u ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD x u)
  have hTriangle := integratedTriangle_littleO a b g
    (fun h => triangle_joint_measurable ((haₘ h).comp measurable_fst) measurable_snd) hg hb
    (fun x => norm_nonneg (E x)) (fun x h => abs_real_inner_le_norm (E x) h) hDg hCont
  have hSD : Integrable S P := by
    refine hX₁.norm.mono' (((qScore_measurable τ).comp he).smul hX).aestronglyMeasurable ?_
    exact ae_of_all P (fun ω => by
      dsimp [S]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (qScore_bound hτ₀.le hτ₁.le _))
  have hlin (h : Euc k) :
      (∫ ω, a (W ω) h * qScore τ (e ω) ∂P) = ⟪∫ ω, S ω ∂P, h⟫ := by
    calc
      _ = ∫ ω, (innerSL ℝ h) (S ω) ∂P := by
        congr 1
        funext ω
        simp [S, a, E, W, innerSL_apply_apply,
          real_inner_comm (X ω) h, mul_comm]
      _ = _ := by
        rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ h) hSD, innerSL_apply_apply,
          real_inner_comm]
  have hMInt (v : Euc k) : Integrable (fun ω => checkLoss τ (Y ω - ⟪X ω, v⟫)) P :=
    pinballIntegrable (hY₁.sub (ha_i v)) τ
  have he₀ := density_residual_ae_ne_zero hW he f hLaw
  have hMstep (h : Euc k) :
      M (β+h) - M β + ⟪∫ ω, S ω ∂P, h⟫ =
        ∫ ω, triangle (a (W ω) h) (e ω) ∂P := by
    have hSI (h : Euc k) : Integrable (fun ω => a (W ω) h * qScore τ (e ω)) P := by
      have hmeas : Measurable (fun ω => a (W ω) h * qScore τ (e ω)) :=
        ((haₘ h).comp hW).mul ((qScore_measurable τ).comp he)
      refine (ha_i h).norm.mono' hmeas.aestronglyMeasurable ?_
      exact ae_of_all P (fun ω => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (qScore_bound hτ₀.le hτ₁.le _))
    unfold M pinballRisk
    have hdiff : Integrable (fun ω =>
        checkLoss τ (Y ω - ⟪X ω, β+h⟫) - checkLoss τ (Y ω - ⟪X ω, β⟫)) P :=
      (hMInt _).sub (hMInt _)
    rw [← hlin, ← integral_sub (hMInt _) (hMInt _), ← integral_add hdiff (hSI _)]
    apply integral_congr_ae
    filter_upwards [he₀] with ω hω
    have hsub : Y ω - ⟪X ω, β + h⟫ = e ω - a (W ω) h := by
      simp only [e, a, W, E, WithLp.toLp_ofLp, inner_add_right]
      ring
    rw [hsub]
    exact checkLoss_remainder τ (a (W ω) h) (e ω) hω
  have hQuad (h : Euc k) :
      (∫ x, g x 0 * (a x h)^2 / 2 ∂(P.map W)) = (1/2) * ⟪h, Qf h⟫ := by
    have hm : AEStronglyMeasurable (fun x => g x 0 * (a x h)^2 / 2) (P.map W) :=
      (((hg.comp (measurable_id.prodMk measurable_const)).mul
        ((haₘ h).pow_const 2)).div_const 2).aestronglyMeasurable
    rw [integral_map hW.aemeasurable hm, integral_div]
    have hq := qScoreExpectation_quad hX₂ f hf hD h
    change (∫ ω, (f (X ω).ofLp 0).toReal * ⟪X ω, h⟫ ^ 2 ∂P) / 2 =
      (1/2) * ⟪h, Qf h⟫
    rw [hq]
    ring
  have hfirst : Asymptotics.IsLittleO (𝓝 (0 : Euc k))
      (fun h => M (β+h) - M β + ⟪∫ ω, S ω ∂P, h⟫ - (1/2) * ⟪h, Qf h⟫)
      (fun h => ‖h‖^2) := by
    apply hTriangle.congr_left
    intro h
    have hI := integratedTriangle_eq_density hW he (fun x => a x h) (haₘ h) (ha_i h)
      f hf hftop hLaw
    have hquadI : Integrable (fun x => g x 0 * (a x h)^2 / 2) (P.map W) := by
      refine (hb.const_mul (max D 0 * ‖h‖^2 / 2)).mono' ?_ ?_
      · have hmeas : Measurable (fun x => g x 0 * (a x h)^2) :=
          (hg.comp (measurable_id.prodMk measurable_const)).mul ((haₘ h).pow_const 2)
        exact (hmeas.div_const 2).aestronglyMeasurable
      · refine ae_of_all _ fun x => ?_
        have hs : (a x h)^2 ≤ (b x * ‖h‖)^2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (E x) h) 2
        simp only [Real.norm_eq_abs, abs_div, abs_two, abs_mul, abs_of_nonneg (sq_nonneg (a x h))]
        calc |g x 0| * (a x h) ^ 2 / 2 ≤ max D 0 * (a x h)^2 / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDg _ _) (sq_nonneg _)) (by norm_num)
            _ ≤ max D 0 * (b x * ‖h‖)^2 / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (le_max_right _ _)) (by norm_num)
            _ = max D 0 * ‖h‖ ^ 2 / 2 * b x ^ 2 := by ring
    have htriI : Integrable (fun x => ∫ u, triangle (a x h) u * g x u) (P.map W) := by
      let r := fun z : (Fin k → ℝ) × ℝ => triangle (a z.1 h) z.2
      have hR : Measurable r :=
        triangle_joint_measurable ((haₘ h).comp measurable_fst) measurable_snd
      have hRI : Integrable (fun ω => r (W ω,e ω)) P := by
        refine (ha_i h).abs.mono' (hR.comp (hW.prodMk he)).aestronglyMeasurable ?_
        exact ae_of_all _ (fun ω => by
          change |triangle (a (W ω) h) (e ω)| ≤ |a (W ω) h|
          rw [abs_of_nonneg (triangle_nonneg _ _)]
          exact triangle_upper _ _)
      have hMapI := (integrable_map_measure hR.aestronglyMeasurable
        (hW.prodMk he).aemeasurable).2 hRI
      refine (hMapI.integral_condDistrib_map hW.aemeasurable he.aemeasurable).congr ?_
      filter_upwards [hLaw] with x hx
      have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
      rw [hx, integral_withDensity_eq_integral_toReal_smul hfx
        (ae_of_all volume (fun u => lt_top_iff_ne_top.2 (hftop x u)))]
      simp only [r, g, smul_eq_mul, mul_comm]
    rw [integral_sub htriI hquadI, hQuad, hMstep, hI]
  have hQB : Asymptotics.IsBigO (𝓝 (0 : Euc k))
        (fun h => (1/2) * ⟪h, Qf h⟫) (fun h => ‖h‖^2) := by
    refine .of_bound (‖Qf‖ / 2) <| Eventually.of_forall fun h => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_two, abs_of_nonneg (sq_nonneg ‖h‖)]
    calc (1 / 2) * |⟪h, Qf h⟫| ≤ (1 / 2) * (‖h‖ * ‖Qf h‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ (1 / 2) * (‖h‖ * (‖Qf‖ * ‖h‖)) := by
          gcongr
          exact Qf.le_opNorm h
      _ = ‖Qf‖ / 2 * ‖h‖^2 := by ring
  have hderiv : HasFDerivAt M (-(innerSL ℝ (∫ ω, S ω ∂P))) β := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hO : Asymptotics.IsBigO (𝓝 (0 : Euc k))
        (fun h => M (β+h) - M β + ⟪∫ ω, S ω ∂P, h⟫) (fun h => ‖h‖^2) := by
      apply (hfirst.isBigO.add hQB).congr_left
      intro h
      ring
    have ho := hO.trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_norm_pow (E' := Euc k) (m := 1) (n := 2) (by decide))
    rw [← Asymptotics.isLittleO_norm_right]
    simpa only [pow_one, neg_apply, innerSL_apply_apply, sub_neg_eq_add] using ho
  have hz := (hMin.isLocalMin univ_mem).hasFDerivAt_eq_zero hderiv
  have hs : (∫ ω, S ω ∂P) = 0 := by
    have hh := congrArg (fun F : Euc k →L[ℝ] ℝ => F (∫ ω, S ω ∂P)) hz
    simp only [neg_apply, innerSL_apply_apply, zero_apply,
      neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hh
    exact hh
  refine ⟨hs, ?_⟩
  simpa only [hs, inner_zero_left, add_zero] using hfirst

private theorem posDef_quadratic_lower {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ z : Euc k, c * ‖z‖^2 ≤ ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Q z⟫ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, by norm_num, fun z => ?_⟩
    have hz : z = 0 := Subsingleton.elim _ _
    simp [hz]
  · let q := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Q
    let v := fun z : Euc k => ⟪z, q z⟫
    have hcont : Continuous v := continuous_id.inner q.continuous
    let sphere := Metric.sphere (0 : Euc k) 1
    have hne : sphere.Nonempty := ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp [sphere]⟩
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont.continuousOn
    have hun : ‖u‖ = 1 := by simpa only [sphere, Metric.mem_sphere, dist_zero_right] using hu
    have hu0 : u.ofLp ≠ 0 := by
      intro hzero
      have : u = 0 := WithLp.ofLp_injective 2 hzero
      rw [this, norm_zero] at hun
      norm_num at hun
    have hvpos : 0 < v u := by
      simpa only [v, q, Matrix.inner_toEuclideanCLM, star_trivial] using hQ.dotProduct_mulVec_pos hu0
    refine ⟨v u, hvpos, fun z => ?_⟩
    by_cases hzero : z = 0
    · simp [hzero]
    · have hp := norm_pos_iff.2 hzero
      let w := ‖z‖⁻¹ • z
      have hw : w ∈ sphere := by
        simp [sphere, w, norm_smul, inv_mul_cancel₀ hp.ne']
      have hle := (isMinOn_iff.1 hmin) _ hw
      have hq : v w = (‖z‖^2)⁻¹ * v z := by
        dsimp [v, w]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← inv_pow]
        ring
      rw [hq] at hle
      have hscale := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖z‖)
      calc v u * ‖z‖^2 ≤ (‖z‖^2)⁻¹ * v z * ‖z‖^2 := hscale
        _ = v z := by field_simp

private theorem pinballRisk_convex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Euc k} {Y : Ω → ℝ}
    (hX : Measurable X) (hX₁ : Integrable X P) (hY₁ : Integrable Y P) (τ : ℝ) :
    ConvexOn ℝ univ (pinballRisk P X Y τ) := by
  have hI (v : Euc k) : Integrable (fun ω => checkLoss τ (Y ω - ⟪X ω, v⟫)) P := by
    apply pinballIntegrable _ τ
    apply hY₁.sub
    refine (hX₁.norm.mul_const ‖v‖).mono' (hX.inner measurable_const).aestronglyMeasurable ?_
    exact ae_of_all P (fun ω => abs_real_inner_le_norm (X ω) v)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (∫ ω, checkLoss τ (Y ω - ⟪X ω, a • x + b • y⟫) ∂P) ≤
    a * (∫ ω, checkLoss τ (Y ω - ⟪X ω, x⟫) ∂P) +
      b * (∫ ω, checkLoss τ (Y ω - ⟪X ω, y⟫) ∂P)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hI _).const_mul _) ((hI _).const_mul _)]
  apply integral_mono (hI _) (((hI _).const_mul _).add ((hI _).const_mul _))
  intro ω
  have hlin : Y ω - ⟪X ω, a • x + b • y⟫ =
      a * (Y ω - ⟪X ω, x⟫) + b * (Y ω - ⟪X ω, y⟫) := by
    simp only [inner_add_right, real_inner_smul_right]
    nlinarith only [congrArg (fun t : ℝ => t * Y ω) hab]
  change checkLoss τ (Y ω - ⟪X ω, a • x + b • y⟫) ≤ _
  rw [hlin]
  exact (StatLean.RobustStatistics.checkLoss_convex τ).2
    (mem_univ _) (mem_univ _) ha hb hab

private theorem unique_min_of_positive_curvature {k : ℕ} {M : Euc k → ℝ} {β : Euc k}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosDef) (hC : ConvexOn ℝ univ M)
    (hTaylor : Asymptotics.IsLittleO (𝓝 (0 : Euc k))
      (fun h => M (β+h) - M β - (1/2) * ⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Q h⟫)
      (fun h => ‖h‖^2)) :
    ∀ x, x ≠ β → M β < M x := by
  obtain ⟨c, hc₀, hc⟩ := posDef_quadratic_lower hQ
  intro x hne
  let d := x - β
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hEc := hTaylor.def (show 0 < c / 4 by positivity)
  have hsd : Tendsto (fun t : ℝ => t • d) (𝓝[>] 0) (𝓝 (0 : Euc k)) := by
    have hC : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
    have hC' : ContinuousAt (fun t : ℝ => t • d) 0 := hC.continuousAt
    simpa only [zero_smul] using hC'.tendsto.mono_left nhdsWithin_le_nhds
  have hEvent := hsd.eventually hEc
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, htaylor⟩ := (hI.and hEvent).exists
  have hs : 0 < ‖t • d‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact sq_pos_of_pos (mul_pos ht.1 (norm_pos_iff.2 hd))
  have hLb := hc (t • d)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖t • d‖)] at htaylor
  have hv := (abs_le.mp htaylor).1
  have hpos : M β < M (β + t • d) := by
    nlinarith only [hLb, hv, mul_pos hc₀ hs]
  have hconv := hC.2 (mem_univ β) (mem_univ x)
    (show 0 ≤ 1-t by linarith [ht.2]) ht.1.le (show 1-t+t=1 by ring)
  have heq : (1 - t) • β + t • x = β + t • d := by
    dsimp [d]
    rw [sub_smul, smul_sub, one_smul]
    abel
  rw [heq, smul_eq_mul, smul_eq_mul] at hconv
  by_contra! hw
  nlinarith only [hconv, hpos, mul_nonneg ht.1.le (sub_nonneg.mpr hw)]

private def pinballCriterion {Ω : Type*} {k : ℕ}
    (X : Ω → Euc k) (Y : Ω → ℝ) (τ : ℝ) (ω : Ω) (β : Euc k) : ℝ :=
  checkLoss τ (Y ω - ⟪X ω, β⟫)

private theorem pinballCriterion_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {X : Ω → Euc k} {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (τ : ℝ) (β : Euc k) : Measurable (fun ω => pinballCriterion X Y τ ω β) := by
  have h : Measurable (fun ω => Y ω - ⟪X ω, β⟫) := hY.sub (hX.inner measurable_const)
  unfold pinballCriterion checkLoss
  exact (h.const_mul τ).max (h.const_mul (τ - 1))

private theorem pinballCriterion_continuous {Ω : Type*} {k : ℕ}
    (X : Ω → Euc k) (Y : Ω → ℝ) (τ : ℝ) (ω : Ω) :
    Continuous (pinballCriterion X Y τ ω) := by
  have h : Continuous (fun β => Y ω - ⟪X ω, β⟫) :=
    continuous_const.sub (continuous_const.inner continuous_id)
  unfold pinballCriterion checkLoss
  exact (h.const_mul τ).max (h.const_mul (τ - 1))

private theorem compact_pinball_consistency {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ} {X : Ω → Euc k} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hX₁ : Integrable X P) (hY₁ : Integrable Y P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hi : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hW₀ : μ.map (W 0) = P)
    {β₀ : Euc k} {B : Set (Euc k)} (hB : IsCompact B) (hβ₀ : β₀ ∈ B)
    (hUnique : ∀ b, b ≠ β₀ → pinballRisk P X Y τ β₀ < pinballRisk P X Y τ b)
    (βhat : ℕ → Ξ → Euc k) (R : ℕ → Ξ → ℝ)
    (hNear : ∀ n, ∀ᵐ ξ ∂μ, βhat n ξ ∈ B ∧ ∀ b ∈ B,
      (n : ℝ)⁻¹ * (∑ i : Fin n, pinballCriterion X Y τ (W i ξ) (βhat n ξ)) ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, pinballCriterion X Y τ (W i ξ) b) + R n ξ)
    (hRate : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
  classical
  let m := pinballCriterion X Y τ
  let M := pinballRisk P X Y τ
  let Mn (n : ℕ) (ξ : Ξ) (β : Euc k) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, m (W i ξ) β
  let U (n : ℕ) (ξ : Ξ) : ℝ := ⨆ b : B, ‖Mn n ξ b - M b‖
  obtain ⟨C, hC, hCB⟩ := hB.isBounded.exists_pos_norm_le
  let env : Ω → ℝ := fun ω => |Y ω| + C * ‖X ω‖
  have hE : Integrable env P := hY₁.abs.add (hX₁.norm.const_mul C)
  have hE₀ : Integrable (fun ξ => env (W 0 ξ)) μ := by
    have hm : AEStronglyMeasurable env (μ.map (W 0)) := hW₀ ▸ hE.aestronglyMeasurable
    apply (integrable_map_measure hm (hW 0).aemeasurable).1
    rwa [hW₀]
  have hm (β : Euc k) : Measurable (fun ω => m ω β) :=
    pinballCriterion_measurable hX hY _ _
  have hcont (ω : Ω) : Continuous (m ω) := pinballCriterion_continuous X Y τ ω
  have hBnd (ω : Ω) (β : Euc k) (hβ : β ∈ B) : ‖m ω β‖ ≤ env ω := by
    have hL := checkLoss_lipschitz hτ₀.le hτ₁.le (Y ω - ⟪X ω, β⟫) 0
    simp only [show checkLoss τ 0 = 0 by simp [checkLoss], sub_zero] at hL
    change |m ω β| ≤ _
    calc
      |m ω β| ≤ |Y ω - ⟪X ω, β⟫| := hL
      _ ≤ |Y ω| + |⟪X ω, β⟫| := abs_sub _ _
      _ ≤ |Y ω| + ‖X ω‖ * ‖β‖ := by linarith only [abs_real_inner_le_norm (X ω) β]
      _ ≤ env ω := by
        dsimp [env]
        rw [mul_comm C]
        linarith only [mul_le_mul_of_nonneg_left (hCB β hβ) (norm_nonneg (X ω))]
  have hM0 (β : Euc k) : (∫ ξ, m (W 0 ξ) β ∂μ) = M β := by
    rw [← integral_map (hW 0).aemeasurable (hm β).aestronglyMeasurable, hW₀]
    rfl
  have hMcont : ContinuousOn M B := by
    have h := Hansen_PSE.Common.continuousOn_expected_moment (hW 0).aemeasurable
      (fun b _ => hm b) hE₀ (Eventually.of_forall (fun ξ => hBnd (W 0 ξ)))
      (Eventually.of_forall fun ξ => (hcont (W 0 ξ)).continuousOn)
    simpa only [hM0] using h
  have hU : TendstoInMeasure μ U atTop (fun _ => (0 : ℝ)) := by
    have h := (Hansen_PSE.Common.uniform_lln_compact hi hid hB (fun β _ => hm β) hE₀
      (Eventually.of_forall hBnd) (Eventually.of_forall fun ω => (hcont ω).continuousOn)).2.2
    simpa only [hM0, U, Mn, smul_eq_mul] using h
  have hDom (n : ℕ) (ξ : Ξ) (β : Euc k) (hβ : β ∈ B) : ‖Mn n ξ β - M β‖ ≤ U n ξ := by
    have hMn : Continuous (Mn n ξ) :=
      (continuous_finsetSum (Finset.range n) fun i _ => hcont (W i ξ)).const_mul _
    have hDev := (hMn.continuousOn.sub hMcont).norm
    have hBdd : BddAbove (range fun z : B => ‖Mn n ξ z - M z‖) := by
      refine (hB.image_of_continuousOn hDev).bddAbove.mono ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    exact le_ciSup hBdd ⟨β, hβ⟩
  have hGapCont : ContinuousOn (fun β => M β - M β₀) B := hMcont.sub continuousOn_const
  have hGapEq (β : Euc k) (_ : β ∈ B) (hzero : M β - M β₀ = 0) : β = β₀ := by
    by_contra hne
    linarith only [hUnique β hne, hzero]
  have hGap := Hansen_PSE.Common.well_separated_of_unique_zero_compact hB hGapCont hβ₀
    (sub_self _) hGapEq
  have hError : TendstoInMeasure μ (fun n ξ => 2 * U n ξ + R n ξ) atTop (fun _ => 0) := by
    simpa only [mul_zero, add_zero] using AsymptoticStatistics.tendstoInMeasure_add
      (AsymptoticStatistics.tendstoInMeasure_const_mul 2 hU) hRate
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  obtain ⟨η, hη, hSep⟩ := hGap ε hε
  have hSub (n : ℕ) : {ξ | ε ≤ dist (βhat n ξ) β₀} ≤ᵐ[μ]
      {ξ | η ≤ ‖(2 * U n ξ + R n ξ) - 0‖} := by
    filter_upwards [hNear n] with ξ hξ
    intro hFar
    change ε ≤ dist (βhat n ξ) β₀ at hFar
    have hBound := hSep (βhat n ξ) hξ.1 hFar
    have hWeak : M β₀ ≤ M (βhat n ξ) := by
      by_cases heq : βhat n ξ = β₀
      · rw [heq]
      · exact (hUnique _ heq).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hWeak)] at hBound
    have hDom₀ := abs_le.mp (hDom n ξ β₀ hβ₀)
    have hDomHat := abs_le.mp (hDom n ξ (βhat n ξ) hξ.1)
    have havg (b : Euc k) : Mn n ξ b =
        (n : ℝ)⁻¹ * ∑ i : Fin n, m (W i ξ) b := by
      unfold Mn
      exact congrArg ((n : ℝ)⁻¹ * ·) (Fin.sum_univ_eq_sum_range (f := fun i : ℕ => m (W i ξ) b) n).symm
    have hCompare : Mn n ξ (βhat n ξ) ≤ Mn n ξ β₀ + R n ξ := by
      rw [havg, havg]
      exact hξ.2 β₀ hβ₀
    rw [sub_zero, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    linarith only [hBound, hDom₀.2, hDomHat.1, hCompare]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_norm.mp hError η hη)
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => measure_mono_ae (hSub n))

/-- ECON Theorem 24.3. Consistency of measurable near-minimizers of quantile loss under
the conditional density and positive curvature assumptions. -/
theorem theorem_24_3
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ} (Y : Ω → ℝ) (X : Ω → EuclideanSpace ℝ (Fin k))
    (hY : Measurable Y) (hX : Measurable X) (hY₁ : Integrable Y P) (hX₂ : MemLp X 2 P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (β₀ : EuclideanSpace ℝ (Fin k)) (B : Set (EuclideanSpace ℝ (Fin k)))
    (hB : IsCompact B)
    (f : (Fin k → ℝ) → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (D : ℝ) (hD : ∀ x u, f x u ≤ ENNReal.ofReal D)
    (hDensity : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp),
      condDistrib (fun ω => Y ω - ⟪X ω, β₀⟫) (fun ω => (X ω).ofLp) P x =
        volume.withDensity (f x))
    (hCont : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp), ContinuousAt (fun u => (f x u).toReal) 0)
    (hβIn : β₀ ∈ B)
    (hQ : (quantileHessian P (fun ω => (X ω).ofLp) f).PosDef)
    (hβ₀ : IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ⟪X ω, b⟫) ∂P) univ β₀)
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hi : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hW₀ : μ.map (W 0) = P)
    (βhat : ℕ → Ξ → EuclideanSpace ℝ (Fin k))
    (hβB : ∀ n ξ, βhat n ξ ∈ B)
    (R : ℕ → Ξ → ℝ)
    (hNear : ∀ (n : ℕ) ξ b, b ∈ B →
      (n : ℝ)⁻¹ * (∑ i : Fin n, checkLoss τ (Y (W i ξ) - ⟪X (W i ξ), βhat n ξ⟫)) ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, checkLoss τ (Y (W i ξ) - ⟪X (W i ξ), b⟫)) + R n ξ)
    (hRate : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
  have hTaylor := (quantileRisk_expansion X Y hX hY hX₂ hY₁ hτ₀ hτ₁
    β₀ f hf hD hDensity hCont hβ₀).2
  have hX₁ : Integrable X P := hX₂.integrable (by norm_num)
  have hUnique := unique_min_of_positive_curvature hQ (pinballRisk_convex hX hX₁ hY₁ τ) hTaylor
  apply compact_pinball_consistency hX hY hX₁ hY₁ hτ₀ hτ₁ W hW hi hid hW₀ hB hβIn
    hUnique βhat R ?_ hRate
  intro n
  exact ae_of_all μ (fun ξ => ⟨hβB n ξ, hNear n ξ⟩)

private theorem tendstoInProbZero_of_tendstoInMeasure_zero {Ω F : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup F] {μ : Measure Ω}
    {f : ℕ → Ω → F} (hf : TendstoInMeasure μ f atTop (fun _ => 0)) :
    AsymptoticStatistics.TendstoInProbZero (fun _ => μ) f := by
  intro ε hε
  have h := tendstoInMeasure_iff_norm.mp hf ε hε
  have hReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  simpa only [Function.comp_def, sub_zero, measureReal_def, ENNReal.toReal_zero] using hReal

private theorem unscale_nearMin_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : ℕ → Ω → ℝ}
    (h : TendstoInMeasure μ (fun (n : ℕ) ξ => (n : ℝ) * R n ξ) atTop (fun _ => 0)) :
    TendstoInMeasure μ R atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply measure_mono
  intro ξ hξ
  change ε ≤ ‖R n ξ - 0‖ at hξ
  change ε ≤ ‖(n : ℝ) * R n ξ - 0‖
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [sub_zero, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] at hξ ⊢
  exact hξ.trans (le_mul_of_one_le_left (abs_nonneg _) hn')

private theorem compact_constraint_nearGlobal {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ} {X : Ω → Euc k} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hX₁ : Integrable X P) (hY₁ : Integrable Y P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hi : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hW₀ : μ.map (W 0) = P)
    {β₀ : Euc k} {B : Set (Euc k)} (hB : IsCompact B) (hβ₀ : β₀ ∈ interior B)
    (hUnique : ∀ b, b ≠ β₀ → pinballRisk P X Y τ β₀ < pinballRisk P X Y τ b)
    (βhat : ℕ → Ξ → Euc k) (R : ℕ → Ξ → ℝ)
    (hR₀ : ∀ n ξ, 0 ≤ R n ξ)
    (hNear : ∀ (n : ℕ) ξ b, b ∈ B →
      (n : ℝ)⁻¹ * (∑ i : Fin n, pinballCriterion X Y τ (W i ξ) (βhat n ξ)) ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, pinballCriterion X Y τ (W i ξ) b) + R n ξ)
    (hRate : TendstoInMeasure μ (fun (n : ℕ) ξ => (n : ℝ) * R n ξ) atTop (fun _ => 0)) :
    AsymptoticStatistics.TendstoInProbZero (fun _ => μ) (fun n ξ =>
      (n : ℝ) * max 0 ((⨆ β : Euc k,
        EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω β) n
          (fun i : Fin n => W i ξ))
      - EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω (βhat n ξ)) n
          (fun i : Fin n => W i ξ))) := by
  classical
  let A (n : ℕ) (ξ : Ξ) (β : Euc k) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, pinballCriterion X Y τ (W i ξ) β
  have hCont (n : ℕ) (ξ : Ξ) : Continuous (A n ξ) :=
    (continuous_finsetSum (Finset.univ : Finset (Fin n))
      (fun i _ => pinballCriterion_continuous X Y τ (W i ξ))).const_mul _
  have hCvx (n : ℕ) (ξ : Ξ) : ConvexOn ℝ univ (A n ξ) := by
    refine ⟨convex_univ, fun β _ γ _ a b ha hb hab => ?_⟩
    have hScale : 0 ≤ (n : ℝ)⁻¹ := by positivity
    have hCompare (i : Fin n) :
        pinballCriterion X Y τ (W i ξ) (a • β + b • γ) ≤
          a * pinballCriterion X Y τ (W i ξ) β + b * pinballCriterion X Y τ (W i ξ) γ := by
      have hlin : Y (W i ξ) - ⟪X (W i ξ), a • β + b • γ⟫ =
          a * (Y (W i ξ) - ⟪X (W i ξ), β⟫) +
          b * (Y (W i ξ) - ⟪X (W i ξ), γ⟫) := by
        simp only [inner_add_right, real_inner_smul_right]
        nlinarith only [congrArg (fun t : ℝ => t * Y (W i ξ)) hab]
      unfold pinballCriterion
      rw [hlin]
      exact (StatLean.RobustStatistics.checkLoss_convex τ).2 (mem_univ _) (mem_univ _) ha hb hab
    have hs := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hCompare i) hScale
    simpa only [A, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      left_distrib, mul_left_comm (n : ℝ)⁻¹] using hs
  have hbIn : β₀ ∈ B := interior_subset hβ₀
  have hx (n : ℕ) (ξ : Ξ) : ∃ b ∈ B, IsMinOn (A n ξ) B b :=
    hB.exists_isMinOn ⟨β₀, hbIn⟩ (hCont n ξ).continuousOn
  let βstar (n : ℕ) (ξ : Ξ) := (hx n ξ).choose
  have hs (n : ℕ) (ξ : Ξ) : βstar n ξ ∈ B ∧ IsMinOn (A n ξ) B (βstar n ξ) :=
    (hx n ξ).choose_spec
  have hCons : TendstoInMeasure μ βstar atTop (fun _ => β₀) := by
    have hz : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ξ) => (0 : ℝ)) atTop (fun _ => 0) :=
      tendstoInMeasure_const 0
    apply compact_pinball_consistency hX hY hX₁ hY₁ hτ₀ hτ₁ W hW hi hid hW₀ hB hbIn
      hUnique βstar (fun _ _ => 0) _ hz
    intro n
    exact ae_of_all μ fun ξ => ⟨(hs n ξ).1, fun b hb => by
      rw [add_zero]
      exact (isMinOn_iff.1 (hs n ξ).2) b hb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior β₀ hβ₀
  have hBad : Tendsto (fun n => μ {ξ | βstar n ξ ∉ interior B}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp hCons δ hδ) (Eventually.of_forall fun _ => zero_le) ?_
    exact Eventually.of_forall fun n => measure_mono (fun ξ hξ => by
      change δ ≤ dist (βstar n ξ) β₀
      exact le_of_not_gt (fun h => hξ (hball h)))
  have hAvg (n : ℕ) (ξ : Ξ) (β : Euc k) :
      EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω β) n
        (fun i : Fin n => W i ξ) = -A n ξ β := by
    simp [EmpiricalProcess.empiricalAvg, A]
  have hGood (n : ℕ) (ξ : Ξ) (hg : βstar n ξ ∈ interior B) :
      (n : ℝ) * max 0 ((⨆ β : Euc k,
        EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω β) n
          (fun i : Fin n => W i ξ))
      - EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω (βhat n ξ)) n
          (fun i : Fin n => W i ξ)) ≤ (n : ℝ) * R n ξ := by
    have hlocal := ((hs n ξ).2).isLocalMin (mem_interior_iff_mem_nhds.1 hg)
    have hglobal := IsMinOn.of_isLocalMin_of_convex_univ hlocal (hCvx n ξ)
    simp_rw [hAvg]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply max_le (hR₀ _ _)
    have hsup : (⨆ β : Euc k, -A n ξ β) ≤ -A n ξ (βstar n ξ) :=
      ciSup_le (fun b => neg_le_neg (hglobal b))
    linarith only [hsup, hNear n ξ (βstar n ξ) (hs n ξ).1]
  apply tendstoInProbZero_of_tendstoInMeasure_zero
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hR := tendstoInMeasure_iff_norm.mp hRate ε hε
  have hAdd : Tendsto (fun n => μ {ξ | βstar n ξ ∉ interior B} +
      μ {ξ | ε ≤ ‖(n : ℝ) * R n ξ - 0‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using hBad.add hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAdd
    (Eventually.of_forall fun _ => zero_le) ?_
  exact Eventually.of_forall fun n => by
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ξ hξ
    by_cases hg : βstar n ξ ∈ interior B
    · apply Or.inr
      have hpos : 0 ≤ (n : ℝ) * max 0 ((⨆ β : Euc k,
        EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω β) n
          (fun i : Fin n => W i ξ))
      - EmpiricalProcess.empiricalAvg (fun ω => -pinballCriterion X Y τ ω (βhat n ξ)) n
          (fun i : Fin n => W i ξ)) := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hpos] at hξ
      change ε ≤ ‖(n : ℝ) * R n ξ - 0‖
      rw [sub_zero, Real.norm_eq_abs]
      exact hξ.trans ((hGood n ξ hg).trans (le_abs_self _))
    · exact Or.inl hg

private theorem negPinball_hasFDerivAt {k : ℕ} (x β : Euc k) (y τ : ℝ)
    (he : y - ⟪x, β⟫ ≠ 0) :
    HasFDerivAt (fun b => -checkLoss τ (y - ⟪x, b⟫))
      (innerSL ℝ (qScore τ (y - ⟪x, β⟫) • x)) β := by
  let L := innerSL ℝ x
  let e : Euc k → ℝ := (fun _ => y) - (L : Euc k → ℝ)
  have hd : HasFDerivAt e (-L) β := by
    simpa only [e, zero_sub] using (hasFDerivAt_const y β).sub L.hasFDerivAt
  have hc : ContinuousAt e β := hd.continuousAt
  rcases lt_or_gt_of_ne he with hn | hp
  · have hEv : ∀ᶠ b in 𝓝 β, e b < 0 := hc.tendsto.eventually (Iio_mem_nhds hn)
    have h' := hd.const_mul (-(τ - 1))
    have hder : -(τ - 1) • (-L) = innerSL ℝ (qScore τ (y - ⟪x, β⟫) • x) := by
      ext u
      simp [L, qScore, hn, innerSL_apply_apply]
      ring
    rw [hder] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [hEv] with b hb
    have hm : τ * e b ≤ (τ - 1) * e b := by linarith
    change -(checkLoss τ (e b)) = _
    rw [checkLoss, max_eq_right hm]
    ring
  · have hEv : ∀ᶠ b in 𝓝 β, 0 < e b := hc.tendsto.eventually (Ioi_mem_nhds hp)
    have h' := hd.const_mul (-τ)
    have hder : (-τ) • (-L) = innerSL ℝ (qScore τ (y - ⟪x, β⟫) • x) := by
      ext u
      simp [L, qScore, not_lt_of_ge hp.le, innerSL_apply_apply]
    rw [hder] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [hEv] with b hb
    have hm : (τ - 1) * e b ≤ τ * e b := by linarith
    change -(checkLoss τ (e b)) = _
    rw [checkLoss, max_eq_left hm]
    ring

/-- ECON Theorem 24.4. Quantile regression has a Gaussian limit with the sandwich
covariance based on the conditional density and the quantile score. -/
theorem theorem_24_4
    {Ω : Type*} {Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ} (Y : Ω → ℝ) (X : Ω → EuclideanSpace ℝ (Fin k))
    (hY : Measurable Y) (hX : Measurable X) (hY₁ : Integrable Y P) (hX₂ : MemLp X 2 P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (β₀ : EuclideanSpace ℝ (Fin k)) (B : Set (EuclideanSpace ℝ (Fin k)))
    (hB : IsCompact B)
    (f : (Fin k → ℝ) → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (D : ℝ) (hD : ∀ x u, f x u ≤ ENNReal.ofReal D)
    (hDensity : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp),
      condDistrib (fun ω => Y ω - ⟪X ω, β₀⟫) (fun ω => (X ω).ofLp) P x =
        volume.withDensity (f x))
    (hCont : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp), Continuous (fun u => (f x u).toReal))
    (hβIn : β₀ ∈ interior B)
    (hQ : (quantileHessian P (fun ω => (X ω).ofLp) f).PosDef)
    (hβ₀ : IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ⟪X ω, b⟫) ∂P) univ β₀)
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hi : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hW₀ : μ.map (W 0) = P)
    (estimate : ∀ n, (Fin n → Ω) → EuclideanSpace ℝ (Fin k))
    (hβhat : ∀ n, Measurable (fun ξ : Ξ => estimate n (fun i : Fin n => W i ξ)))
    (hβB : ∀ n ξ, estimate n (fun i : Fin n => W i ξ) ∈ B)
    (R : ℕ → Ξ → ℝ) (hR₀ : ∀ n ξ, 0 ≤ R n ξ)
    (hNear : ∀ (n : ℕ) ξ b, b ∈ B →
      (n : ℝ)⁻¹ * (∑ i : Fin n, checkLoss τ (Y (W i ξ) - ⟪X (W i ξ), estimate n (fun i : Fin n => W i ξ)⟫)) ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, checkLoss τ (Y (W i ξ) - ⟪X (W i ξ), b⟫)) + R n ξ)
    (hRate : TendstoInMeasure μ (fun (n : ℕ) ξ => (n : ℝ) * R n ξ) atTop (fun _ => 0)) :
    let Qτ := quantileHessian P (fun ω => (X ω).ofLp) f
    let Ωτ := quantileOmega P (fun ω => (X ω).ofLp) (fun ω => Y ω - ⟪X ω, β₀⟫) τ
    AsymptoticStatistics.WeakConverges
      (fun n => μ.map (fun ξ => Real.sqrt n • (estimate n (fun i : Fin n => W i ξ) - β₀)))
      (multivariateGaussian 0 (Qτ⁻¹ * Ωτ * Qτ⁻¹)) := by
  classical
  let Q := quantileHessian P (fun ω => (X ω).ofLp) f
  let e := fun ω => Y ω - ⟪X ω, β₀⟫
  let Ωτ := quantileOmega P (fun ω => (X ω).ofLp) e τ
  let M := pinballRisk P X Y τ
  let m (b : Euc k) (ω : Ω) := -pinballCriterion X Y τ ω b
  let mdot (i : Fin k) (ω : Ω) := (X ω).ofLp i * qScore τ (e ω)
  let βhat (n : ℕ) (ξ : Ξ) := estimate n (fun i : Fin n => W i ξ)
  have hX₁ : Integrable X P := hX₂.integrable (by norm_num)
  have hCont₀ : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp), ContinuousAt (fun u => (f x u).toReal) 0 :=
    hCont.mono (fun _ hx => hx.continuousAt)
  have hTaylor₀ := (quantileRisk_expansion X Y hX hY hX₂ hY₁ hτ₀ hτ₁ β₀ f hf hD
    hDensity hCont₀ hβ₀).2
  have hUnique := unique_min_of_positive_curvature hQ
    (pinballRisk_convex hX hX₁ hY₁ τ) hTaylor₀
  have hNearGlobal := compact_constraint_nearGlobal hX hY hX₁ hY₁ hτ₀ hτ₁ W hW hi hid hW₀
    hB hβIn hUnique βhat R hR₀ hNear hRate
  have hConsistent : TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
    apply compact_pinball_consistency hX hY hX₁ hY₁ hτ₀ hτ₁ W hW hi hid hW₀ hB
      (interior_subset hβIn) hUnique βhat R ?_ (unscale_nearMin_error hRate)
    intro n
    exact ae_of_all μ (fun ξ => ⟨hβB n ξ, hNear n ξ⟩)
  have hCons := tendstoInProbZero_of_tendstoInMeasure_zero
    (show TendstoInMeasure μ (fun n ξ => βhat n ξ - β₀) atTop (fun _ => 0) from by
      rw [tendstoInMeasure_iff_norm] at hConsistent ⊢
      simpa only [sub_zero] using hConsistent)
  have hm_meas (b : Euc k) : Measurable (m b) := (pinballCriterion_measurable hX hY τ b).neg
  have he : Measurable e := hY.sub (hX.inner measurable_const)
  have hmdot_meas (i : Fin k) : Measurable (mdot i) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hX).mul ((qScore_measurable τ).comp he)
  have hXofLp : Measurable (fun ω => (X ω).ofLp) :=
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp hX
  have he₀ := density_residual_ae_ne_zero hXofLp he f hDensity
  have hderiv : ∀ᵐ ω ∂P, HasFDerivAt (fun b => m b ω)
      (innerSL ℝ (AsymptoticStatistics.EmpiricalProcess.psiVec (fun _ => mdot) β₀ ω)) β₀ := by
    filter_upwards [he₀] with ω hω
    have hψ : AsymptoticStatistics.EmpiricalProcess.psiVec (fun _ => mdot) β₀ ω =
        qScore τ (e ω) • X ω := by
      apply WithLp.ofLp_injective 2
      funext i
      change (X ω).ofLp i * qScore τ (e ω) = qScore τ (e ω) * (X ω).ofLp i
      exact mul_comm _ _
    rw [hψ]
    exact negPinball_hasFDerivAt (X ω) β₀ (Y ω) τ hω
  obtain ⟨c, hc, hLower⟩ := posDef_quadratic_lower hQ
  have hVsymm : (-Q).IsHermitian := hQ.isHermitian.neg
  have hVneg (z : Euc k) : ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) (-Q) z⟫ ≤
      -c * ‖z‖ ^ 2 := by
    rw [map_neg, neg_apply, inner_neg_right, neg_mul]
    exact neg_le_neg (hLower z)
  have hLip (b₁ : Euc k) (_ : b₁ ∈ Metric.closedBall β₀ 1)
      (b₂ : Euc k) (_ : b₂ ∈ Metric.closedBall β₀ 1) (ω : Ω) :
      |m b₁ ω - m b₂ ω| ≤ ‖X ω‖ * ‖b₁ - b₂‖ := by
    have hval :
        (Y ω - ⟪X ω, b₁⟫) - (Y ω - ⟪X ω, b₂⟫) = -⟪X ω, b₁ - b₂⟫ := by
      rw [inner_sub_right]
      ring
    unfold m pinballCriterion
    rw [neg_sub_neg, abs_sub_comm]
    exact (checkLoss_lipschitz hτ₀.le hτ₁.le _ _).trans (by
      rw [hval, abs_neg]
      exact abs_real_inner_le_norm _ _)
  have hMInt (v : Euc k) : Integrable (fun ω => pinballCriterion X Y τ ω v) P := by
    apply pinballIntegrable _ τ
    apply hY₁.sub
    refine (hX₁.norm.mul_const ‖v‖).mono' (hX.inner measurable_const).aestronglyMeasurable ?_
    exact ae_of_all P (fun ω => abs_real_inner_le_norm (X ω) v)
  have hIntM (v : Euc k) : (∫ ω, (m v ω - m β₀ ω) ∂P) = -(M v - M β₀) := by
    have hi (b : Euc k) : Integrable (m b) P := (hMInt b).neg
    rw [integral_sub (hi v) (hi β₀)]
    simp only [m, integral_neg, M, pinballRisk, pinballCriterion]
    ring
  have hTaylor : Asymptotics.IsLittleO (𝓝 β₀)
      (fun b => (∫ ω, (m b ω - m β₀ ω) ∂P) -
        (1/2) * ⟪b - β₀, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) (-Q) (b - β₀)⟫)
      (fun b => ‖b - β₀‖ ^ 2) := by
    have hTrans : Tendsto (fun b : Euc k => b - β₀) (𝓝 β₀) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr tendsto_id
    apply (hTaylor₀.comp_tendsto hTrans).neg_left.congr_left
    intro b
    rw [hIntM, map_neg, neg_apply, inner_neg_right]
    change -(M (β₀ + (b-β₀)) - M β₀ - (1/2) *
      ⟪b-β₀, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Q (b-β₀)⟫) = _
    have hb : β₀ + (b-β₀) = b := by abel
    rw [hb]
    ring
  have hBdd (n : ℕ) (ξ : Ξ) : BddAbove (range (fun b : Euc k =>
      EmpiricalProcess.empiricalAvg (m b) n (fun i : Fin n => W i ξ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, rfl⟩
    unfold EmpiricalProcess.empiricalAvg
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact Finset.sum_nonpos (fun i _ =>
      neg_nonpos.mpr (StatLean.RobustStatistics.checkLoss_nonneg hτ₀.le hτ₁.le _))
  have hCLT := (AsymptoticStatistics.MEstimator.m_estimator_normality P m mdot β₀ (-Q)
    hVsymm hc hVneg hm_meas hmdot_meas hderiv (fun ω => ‖X ω‖) hX₂.norm hX.norm
    1 zero_lt_one hLip hTaylor estimate μ W hW hi hid hW₀ hβhat hNearGlobal hCons hBdd).2
  have hCov : AsymptoticStatistics.EmpiricalProcess.psiCov P (fun _ => mdot) β₀ = Ωτ := by
    ext i j
    apply integral_congr_ae
    exact ae_of_all P (fun ω => by
      change (X ω).ofLp i * qScore τ (e ω) * ((X ω).ofLp j * qScore τ (e ω)) =
        (X ω).ofLp i * (X ω).ofLp j * (qScore τ (e ω))^2
      ring)
  have hinv : (-Q)⁻¹ = -Q⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit)]
  have hQt : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hh := hQ.inv.isHermitian.eq
    ext i j
    have heq := congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A i j) hh
    exact heq
  rw [hCov, hinv, Matrix.transpose_neg, hQt, Matrix.neg_mul, neg_mul_neg] at hCLT
  exact hCLT

/-- ECON Theorem 24.4 with the conditional error density continuous only at `u = 0` (as in
Theorem 24.3) instead of on all of `ℝ`. The proof of `theorem_24_4` uses continuity only at
`0`. -/
theorem theorem_24_4_continuousAt
    {Ω : Type*} {Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ} (Y : Ω → ℝ) (X : Ω → EuclideanSpace ℝ (Fin k))
    (hY : Measurable Y) (hX : Measurable X) (hY₁ : Integrable Y P) (hX₂ : MemLp X 2 P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (β₀ : EuclideanSpace ℝ (Fin k)) (B : Set (EuclideanSpace ℝ (Fin k)))
    (hB : IsCompact B)
    (f : (Fin k → ℝ) → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (D : ℝ) (hD : ∀ x u, f x u ≤ ENNReal.ofReal D)
    (hDensity : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp),
      condDistrib (fun ω => Y ω - ⟪X ω, β₀⟫) (fun ω => (X ω).ofLp) P x =
        volume.withDensity (f x))
    (hCont₀ : ∀ᵐ x ∂P.map (fun ω => (X ω).ofLp), ContinuousAt (fun u => (f x u).toReal) 0)
    (hβIn : β₀ ∈ interior B)
    (hQ : (quantileHessian P (fun ω => (X ω).ofLp) f).PosDef)
    (hβ₀ : IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ⟪X ω, b⟫) ∂P) univ β₀)
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hi : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hW₀ : μ.map (W 0) = P)
    (estimate : ∀ n, (Fin n → Ω) → EuclideanSpace ℝ (Fin k))
    (hβhat : ∀ n, Measurable (fun ξ : Ξ => estimate n (fun i : Fin n => W i ξ)))
    (hβB : ∀ n ξ, estimate n (fun i : Fin n => W i ξ) ∈ B)
    (R : ℕ → Ξ → ℝ) (hR₀ : ∀ n ξ, 0 ≤ R n ξ)
    (hNear : ∀ (n : ℕ) ξ b, b ∈ B →
      (n : ℝ)⁻¹ * (∑ i : Fin n, checkLoss τ (Y (W i ξ) - ⟪X (W i ξ), estimate n (fun i : Fin n => W i ξ)⟫)) ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, checkLoss τ (Y (W i ξ) - ⟪X (W i ξ), b⟫)) + R n ξ)
    (hRate : TendstoInMeasure μ (fun (n : ℕ) ξ => (n : ℝ) * R n ξ) atTop (fun _ => 0)) :
    let Qτ := quantileHessian P (fun ω => (X ω).ofLp) f
    let Ωτ := quantileOmega P (fun ω => (X ω).ofLp) (fun ω => Y ω - ⟪X ω, β₀⟫) τ
    AsymptoticStatistics.WeakConverges
      (fun n => μ.map (fun ξ => Real.sqrt n • (estimate n (fun i : Fin n => W i ξ) - β₀)))
      (multivariateGaussian 0 (Qτ⁻¹ * Ωτ * Qτ⁻¹)) := by
  classical
  let Q := quantileHessian P (fun ω => (X ω).ofLp) f
  let e := fun ω => Y ω - ⟪X ω, β₀⟫
  let Ωτ := quantileOmega P (fun ω => (X ω).ofLp) e τ
  let M := pinballRisk P X Y τ
  let m (b : Euc k) (ω : Ω) := -pinballCriterion X Y τ ω b
  let mdot (i : Fin k) (ω : Ω) := (X ω).ofLp i * qScore τ (e ω)
  let βhat (n : ℕ) (ξ : Ξ) := estimate n (fun i : Fin n => W i ξ)
  have hX₁ : Integrable X P := hX₂.integrable (by norm_num)
  have hTaylor₀ := (quantileRisk_expansion X Y hX hY hX₂ hY₁ hτ₀ hτ₁ β₀ f hf hD
    hDensity hCont₀ hβ₀).2
  have hUnique := unique_min_of_positive_curvature hQ
    (pinballRisk_convex hX hX₁ hY₁ τ) hTaylor₀
  have hNearGlobal := compact_constraint_nearGlobal hX hY hX₁ hY₁ hτ₀ hτ₁ W hW hi hid hW₀
    hB hβIn hUnique βhat R hR₀ hNear hRate
  have hConsistent : TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
    apply compact_pinball_consistency hX hY hX₁ hY₁ hτ₀ hτ₁ W hW hi hid hW₀ hB
      (interior_subset hβIn) hUnique βhat R ?_ (unscale_nearMin_error hRate)
    intro n
    exact ae_of_all μ (fun ξ => ⟨hβB n ξ, hNear n ξ⟩)
  have hCons := tendstoInProbZero_of_tendstoInMeasure_zero
    (show TendstoInMeasure μ (fun n ξ => βhat n ξ - β₀) atTop (fun _ => 0) from by
      rw [tendstoInMeasure_iff_norm] at hConsistent ⊢
      simpa only [sub_zero] using hConsistent)
  have hm_meas (b : Euc k) : Measurable (m b) := (pinballCriterion_measurable hX hY τ b).neg
  have he : Measurable e := hY.sub (hX.inner measurable_const)
  have hmdot_meas (i : Fin k) : Measurable (mdot i) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hX).mul ((qScore_measurable τ).comp he)
  have hXofLp : Measurable (fun ω => (X ω).ofLp) :=
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable.comp hX
  have he₀ := density_residual_ae_ne_zero hXofLp he f hDensity
  have hderiv : ∀ᵐ ω ∂P, HasFDerivAt (fun b => m b ω)
      (innerSL ℝ (AsymptoticStatistics.EmpiricalProcess.psiVec (fun _ => mdot) β₀ ω)) β₀ := by
    filter_upwards [he₀] with ω hω
    have hψ : AsymptoticStatistics.EmpiricalProcess.psiVec (fun _ => mdot) β₀ ω =
        qScore τ (e ω) • X ω := by
      apply WithLp.ofLp_injective 2
      funext i
      change (X ω).ofLp i * qScore τ (e ω) = qScore τ (e ω) * (X ω).ofLp i
      exact mul_comm _ _
    rw [hψ]
    exact negPinball_hasFDerivAt (X ω) β₀ (Y ω) τ hω
  obtain ⟨c, hc, hLower⟩ := posDef_quadratic_lower hQ
  have hVsymm : (-Q).IsHermitian := hQ.isHermitian.neg
  have hVneg (z : Euc k) : ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) (-Q) z⟫ ≤
      -c * ‖z‖ ^ 2 := by
    rw [map_neg, neg_apply, inner_neg_right, neg_mul]
    exact neg_le_neg (hLower z)
  have hLip (b₁ : Euc k) (_ : b₁ ∈ Metric.closedBall β₀ 1)
      (b₂ : Euc k) (_ : b₂ ∈ Metric.closedBall β₀ 1) (ω : Ω) :
      |m b₁ ω - m b₂ ω| ≤ ‖X ω‖ * ‖b₁ - b₂‖ := by
    have hval :
        (Y ω - ⟪X ω, b₁⟫) - (Y ω - ⟪X ω, b₂⟫) = -⟪X ω, b₁ - b₂⟫ := by
      rw [inner_sub_right]
      ring
    unfold m pinballCriterion
    rw [neg_sub_neg, abs_sub_comm]
    exact (checkLoss_lipschitz hτ₀.le hτ₁.le _ _).trans (by
      rw [hval, abs_neg]
      exact abs_real_inner_le_norm _ _)
  have hMInt (v : Euc k) : Integrable (fun ω => pinballCriterion X Y τ ω v) P := by
    apply pinballIntegrable _ τ
    apply hY₁.sub
    refine (hX₁.norm.mul_const ‖v‖).mono' (hX.inner measurable_const).aestronglyMeasurable ?_
    exact ae_of_all P (fun ω => abs_real_inner_le_norm (X ω) v)
  have hIntM (v : Euc k) : (∫ ω, (m v ω - m β₀ ω) ∂P) = -(M v - M β₀) := by
    have hi (b : Euc k) : Integrable (m b) P := (hMInt b).neg
    rw [integral_sub (hi v) (hi β₀)]
    simp only [m, integral_neg, M, pinballRisk, pinballCriterion]
    ring
  have hTaylor : Asymptotics.IsLittleO (𝓝 β₀)
      (fun b => (∫ ω, (m b ω - m β₀ ω) ∂P) -
        (1/2) * ⟪b - β₀, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) (-Q) (b - β₀)⟫)
      (fun b => ‖b - β₀‖ ^ 2) := by
    have hTrans : Tendsto (fun b : Euc k => b - β₀) (𝓝 β₀) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr tendsto_id
    apply (hTaylor₀.comp_tendsto hTrans).neg_left.congr_left
    intro b
    rw [hIntM, map_neg, neg_apply, inner_neg_right]
    change -(M (β₀ + (b-β₀)) - M β₀ - (1/2) *
      ⟪b-β₀, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k) Q (b-β₀)⟫) = _
    have hb : β₀ + (b-β₀) = b := by abel
    rw [hb]
    ring
  have hBdd (n : ℕ) (ξ : Ξ) : BddAbove (range (fun b : Euc k =>
      EmpiricalProcess.empiricalAvg (m b) n (fun i : Fin n => W i ξ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, rfl⟩
    unfold EmpiricalProcess.empiricalAvg
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact Finset.sum_nonpos (fun i _ =>
      neg_nonpos.mpr (StatLean.RobustStatistics.checkLoss_nonneg hτ₀.le hτ₁.le _))
  have hCLT := (AsymptoticStatistics.MEstimator.m_estimator_normality P m mdot β₀ (-Q)
    hVsymm hc hVneg hm_meas hmdot_meas hderiv (fun ω => ‖X ω‖) hX₂.norm hX.norm
    1 zero_lt_one hLip hTaylor estimate μ W hW hi hid hW₀ hβhat hNearGlobal hCons hBdd).2
  have hCov : AsymptoticStatistics.EmpiricalProcess.psiCov P (fun _ => mdot) β₀ = Ωτ := by
    ext i j
    apply integral_congr_ae
    exact ae_of_all P (fun ω => by
      change (X ω).ofLp i * qScore τ (e ω) * ((X ω).ofLp j * qScore τ (e ω)) =
        (X ω).ofLp i * (X ω).ofLp j * (qScore τ (e ω))^2
      ring)
  have hinv : (-Q)⁻¹ = -Q⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit)]
  have hQt : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hh := hQ.inv.isHermitian.eq
    ext i j
    have heq := congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A i j) hh
    exact heq
  rw [hCov, hinv, Matrix.transpose_neg, hQt, Matrix.neg_mul, neg_mul_neg] at hCLT
  exact hCLT

end

end Hansen_METRICS.Ch24

