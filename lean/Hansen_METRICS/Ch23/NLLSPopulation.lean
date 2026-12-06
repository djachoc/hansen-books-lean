import Hansen_METRICS.Ch23.NLLSLocalScore
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

namespace NLLSLocalScore

variable {X : Type*} [MeasurableSpace X] {k : ℕ}
  {P : Measure (ℝ × X)} {Θ : Set E[k]} {t₀ : E[k]}
  {m : X → E[k] → ℝ} (S : NLLSLocalScore P Θ t₀ m)

theorem mem_ball_center : t₀ ∈ Metric.ball t₀ S.r := Metric.mem_ball_self S.hr

theorem memLp_score {t : E[k]} (ht : t ∈ Metric.ball t₀ S.r) : MemLp (S.ψ t) 2 P :=
  S.memLpL.mono' (S.measurableψ t).aestronglyMeasurable (.of_forall (S.boundScore t ht))

private theorem differentiableReg {z : ℝ × X} (hz : z ∈ S.G)
    {t : E[k]} (ht : t ∈ Metric.ball t₀ S.r) : DifferentiableAt ℝ (m z.2) t :=
  ((S.smooth z hz).differentiableOn (by norm_num) t (S.ball_subset ht)).differentiableAt
    (S.openU.mem_nhds (S.ball_subset ht))

private theorem differentiableGradient {z : ℝ × X} (hz : z ∈ S.G)
    {t : E[k]} (ht : t ∈ Metric.ball t₀ S.r) :
    DifferentiableAt ℝ (gradient (m z.2)) t :=
  ((nlls_contDiffOn_gradient S.openU (S.smooth z hz)).differentiableOn (by norm_num)
    t (S.ball_subset ht)).differentiableAt (S.openU.mem_nhds (S.ball_subset ht))

private def scoreDerivative (t : E[k]) (z : ℝ × X) : E[k] →L[ℝ] E[k] :=
  (m z.2 t - z.1) • fderiv ℝ (gradient (m z.2)) t +
    (toDual ℝ E[k] (gradient (m z.2) t)).smulRight (gradient (m z.2) t)

private theorem derivative_score {z : ℝ × X} (hz : z ∈ S.G)
    {t : E[k]} (ht : t ∈ Metric.ball t₀ S.r) :
    HasFDerivAt (fun a => S.ψ a z) (scoreDerivative (m := m) t z) t := by
  apply (nllsScore_hasFDerivAt m z t (S.differentiableReg hz ht)
    (S.differentiableGradient hz ht)).congr_of_eventuallyEq
  filter_upwards [S.openU.mem_nhds (S.ball_subset ht)] with a ha
  exact S.agrees z hz a ha

theorem score_lipschitz {t v : E[k]} (ht : t ∈ Metric.ball t₀ S.r)
    (hv : v ∈ Metric.ball t₀ S.r) (z : ℝ × X) :
    ‖S.ψ v z - S.ψ t z‖ ≤ S.B z * ‖v - t‖ := by
  by_cases hz : z ∈ S.G
  · apply (convex_ball t₀ S.r).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (S.derivative_score hz ha).differentiableAt) _ ht hv
    intro a ha
    rw [(S.derivative_score hz ha).fderiv, scoreDerivative,
      ← (nllsScore_hasFDerivAt m z a (S.differentiableReg hz ha)
        (S.differentiableGradient hz ha)).fderiv]
    exact S.boundDeriv z hz a ha
  · simp only [S.offGood z hz, sub_self, norm_zero]
    exact mul_nonneg (S.nonnegB z) (norm_nonneg _)

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 600000 in
/-- ECON Theorem 23.2. The population gradient is the expected NLLS score throughout the local ball. -/
theorem population_gradient {t : E[k]} (ht : t ∈ Metric.ball t₀ S.r) :
    HasGradientAt (Hansen_METRICS.Ch22.populationCriterion P (nllsHalfLoss m))
      (∫ z, S.ψ t z ∂P) t := by
  let D := (toDual ℝ E[k]).toContinuousLinearEquiv.toContinuousLinearMap
  have hint := (S.memLp_score ht).integrable (by norm_num)
  have hn := Metric.isOpen_ball.mem_nhds ht
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
    (F := fun a z => nllsHalfLoss m z a) (F' := fun a z => D (S.ψ a z))
    (bound := S.L) hn ?_ ?_ ?_ ?_ (S.memLpL.integrable (by norm_num)) ?_
  · rw [hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAt (fun a => ∫ z, nllsHalfLoss m z a ∂P) (D (∫ z, S.ψ t z ∂P)) t
    rwa [D.integral_comp_comm hint] at hd
  · filter_upwards [hn] with a ha
    exact ((((S.memLpResidual a ha).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
      ).integrable_sq).div_const 2).aestronglyMeasurable
  · exact (((S.memLpResidual t ht).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
      ).integrable_sq).div_const 2
  · exact (D.continuous.measurable.comp (S.measurableψ t)).aestronglyMeasurable
  · exact .of_forall fun z a ha => ((toDual ℝ E[k]).norm_map _).le.trans (S.boundScore a ha z)
  · filter_upwards [S.aeG] with z hz
    intro a ha
    exact (S.agrees z hz a (S.ball_subset ha)).symm ▸
      nllsHalfLoss_hasFDerivAt m z a (S.differentiableReg hz ha)

include S in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- ECON Theorem 23.2. The NLLS population Hessian at the true parameter is the gradient Gram matrix.
The conditional mean restriction zeros the expected residual times the regression Hessian. -/
theorem population_hessian (h : Assumption23_2 P Θ t₀ m) :
    HasFDerivAt (gradient (Hansen_METRICS.Ch22.populationCriterion P (nllsHalfLoss m)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (gradientGram P m t₀)) t₀ := by
  have hcenter := S.mem_ball_center
  have hn := Metric.ball_mem_nhds t₀ S.hr
  let g (z : ℝ × X) := gradient (m z.2) t₀
  let e (z : ℝ × X) := z.1 - m z.2 t₀
  let L := (toDual ℝ E[k]).toContinuousLinearEquiv.toContinuousLinearMap
  let K := ContinuousLinearMap.smulRightL ℝ E[k] E[k]
  let D := scoreDerivative (m := m) t₀
  let outer (z : ℝ × X) := K (L (g z)) (g z)
  let residual (z : ℝ × X) := -(e z) • S.H z.2
  have hDe : D =ᵐ[P] residual + outer := S.aeG.mono fun z hz => by
    simp only [D, residual, outer, scoreDerivative, g, e, neg_sub, Pi.add_apply, S.agreesH z hz]
    rfl
  have hg := S.memLpGradient t₀ hcenter
  have he := S.memLpResidual t₀ hcenter
  have hH := S.memLpH
  have hcont : Continuous (fun v : E[k] => K (L v) v) :=
    (K.continuous.comp L.continuous).clm_apply continuous_id
  have hsm : AEStronglyMeasurable outer P := hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hsr : AEStronglyMeasurable residual P :=
    he.aestronglyMeasurable.neg.smul hH.aestronglyMeasurable
  have hsmD := (hsr.add hsm).congr hDe.symm
  have hdiff : HasFDerivAt (fun t => ∫ z, S.ψ t z ∂P) (∫ z, D z ∂P) t₀ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
      (F := S.ψ) (F' := scoreDerivative (m := m)) (bound := S.B) hn
    · exact .of_forall fun a => (S.measurableψ a).aestronglyMeasurable
    · exact (S.memLp_score hcenter).integrable (by norm_num)
    · exact hsmD
    · filter_upwards [S.aeG] with z hz
      intro a ha
      rw [scoreDerivative, ← (nllsScore_hasFDerivAt m z a (S.differentiableReg hz ha)
        (S.differentiableGradient hz ha)).fderiv]
      exact S.boundDeriv z hz a ha
    · exact S.memLpB.integrable (by norm_num)
    · exact S.aeG.mono fun z hz a ha => S.derivative_score hz ha
  have := nlls_holder_four_four_two
  have hri : Integrable residual P :=
    (MemLp.smul (r := 2) (MemLp.neg he) hH).integrable (by norm_num)
  have hoe : (fun z => ‖outer z‖) = fun z => ‖g z‖ * ‖g z‖ := by
    funext z
    change ‖(toDual ℝ E[k] (g z)).smulRight (g z)‖ = _
    rw [ContinuousLinearMap.norm_smulRight_apply, (toDual ℝ E[k]).norm_map]
  have hoi : Integrable outer P := by
    apply (hg.norm.fun_mul (r := 2) hg.norm).integrable (by norm_num) |>.mono' hsm
    exact .of_forall fun z => (congrFun hoe z).le
  have hri0 : (∫ z, residual z ∂P) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    let T : (E[k] →L[ℝ] E[k]) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ _ x)
    let v (z : ℝ × X) := S.H z.2 x i
    have hv : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] v P := by
      have hHv : Measurable (fun y : X => T (S.H y)) := T.continuous.measurable.comp S.measurableH
      have hproj : @Measurable (ℝ × X) X (MeasurableSpace.comap Prod.snd inferInstance)
          _ Prod.snd := measurable_iff_comap_le.mpr le_rfl
      exact (hHv.comp hproj).aestronglyMeasurable
    have hEq (z : ℝ × X) : T (residual z) = -(v z * e z) := by
      change -(e z) * v z = _
      ring
    have hvi : Integrable (v * e) P := by
      have hp := T.integrable_comp hri
      rw [show (fun z => T (residual z)) = -(v * e) by
        funext z
        exact hEq z] at hp
      simpa only [neg_neg] using hp.neg
    have hz := nlls_residual_cross_zero e v (he.integrable (by norm_num)) hvi hv h.conditional_mean
    change T (∫ z, residual z ∂P) = 0
    rw [← T.integral_comp_comm hri]
    simp_rw [hEq]
    rw [integral_neg]
    change -(∫ z, v z * e z ∂P) = 0
    rw [hz, neg_zero]
  have hoGram : (∫ z, outer z ∂P) = Matrix.toEuclideanCLM (𝕜 := ℝ) (gradientGram P m t₀) := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    let T : (E[k] →L[ℝ] E[k]) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ _ x)
    change T (∫ z, outer z ∂P) = _
    rw [← T.integral_comp_comm hoi]
    have hcomp (z : ℝ × X) : T (outer z) = ∑ j : Fin k, (g z i * g z j) * x j := by
      change inner ℝ (g z) x * g z i = _
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hcomp]
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const]
      rfl
    · intro j _
      exact (((hg.eval_piLp i).fun_mul (r := 2) (hg.eval_piLp j)
        ).integrable (by norm_num)).mul_const (x j)
  have hDGram : (∫ z, D z ∂P) = Matrix.toEuclideanCLM (𝕜 := ℝ) (gradientGram P m t₀) := by
    rw [integral_congr_ae hDe]
    change (∫ z, residual z + outer z ∂P) = _
    rw [integral_add hri hoi, hri0, zero_add, hoGram]
  rw [hDGram] at hdiff
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [hn] with t ht
  exact (S.population_gradient ht).gradient

end NLLSLocalScore

end Hansen_METRICS.Ch23

