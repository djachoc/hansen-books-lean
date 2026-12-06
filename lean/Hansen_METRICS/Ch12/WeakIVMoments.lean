import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics
import Hansen_METRICS.Ch06.AsymptoticReview
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.CramerWold

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12

/-- Cross moments obey the weak law under an i.i.d. input and two square-integrable readouts. -/
theorem iid_sampleCrossMat_wlln {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {V : ℕ → Ω → T} {m p : ℕ}
    (hind : iIndepFun V P) (hid : ∀ i, IdentDistrib (V i) (V 0) P P)
    (a : T → EuclideanSpace ℝ (Fin m)) (b : T → EuclideanSpace ℝ (Fin p))
    (ha : Measurable a) (hb : Measurable b)
    (ha2 : MemLp (a ∘ V 0) 2 P) (hb2 : MemLp (b ∘ V 0) 2 P) :
    TendstoInMeasure P (sampleCrossMat (fun i => a ∘ V i) (fun i => b ∘ V i))
      atTop (fun _ => popCrossMat P (a ∘ V 0) (b ∘ V 0)) := by
  rw [Ch07.tendstoInMeasure_matrix_iff_entry]
  intro i j
  let f (x : T) := (a x).ofLp i * (b x).ofLp j
  have hf : Measurable f :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp ha).mul
      ((PiLp.continuous_apply 2 _ j).measurable.comp hb)
  have hR := Hansen_PSE.Ch07.theorem_7_4 (hind.comp (fun _ => f) (fun _ => hf))
    (fun i => (hid i).comp hf) ((ha2.eval_piLp i).integrable_mul (hb2.eval_piLp j))
  simpa only [sampleCrossMat, popCrossMat, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.of_apply, Function.comp_apply, f] using hR

/-- The weak-IV reduced-form score, vectorized by equation and instrument. -/
def weakIVScore {d ℓ : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace ℝ (Fin d × Fin ℓ) :=
  WithLp.toLp 2 (fun p => z.1.ofLp p.1 * z.2.ofLp p.2)

private theorem measurable_weakIVScore {d ℓ : ℕ} :
    Measurable (weakIVScore (d := d) (ℓ := ℓ)) := by
  apply Measurable.comp (PiLp.continuous_toLp 2 _).measurable
  refine measurable_pi_iff.mpr fun p => ?_
  have ha : Measurable (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp p.1) :=
    (PiLp.continuous_apply 2 _ p.1).measurable
  have hb : Measurable (fun v : EuclideanSpace ℝ (Fin ℓ) => v.ofLp p.2) :=
    (PiLp.continuous_apply 2 _ p.2).measurable
  exact (ha.comp measurable_fst).mul (hb.comp measurable_snd)

private theorem weakIVScore_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d ℓ : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hV : AEMeasurable (fun ω => (u ω,Z ω)) P)
    (hZu : Integrable (fun ω => ‖Z ω‖ ^ 2 * ‖u ω‖ ^ 2) P) :
    MemLp (fun ω => weakIVScore (u ω,Z ω)) 2 P := by
  rw [memLp_piLp_iff]
  intro p
  have hmeas := (PiLp.continuous_apply 2 _ p).measurable.comp_aemeasurable
    (measurable_weakIVScore.comp_aemeasurable hV)
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  refine Integrable.mono' hZu ((hmeas.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with ω
  change ‖((u ω).ofLp p.1 * (Z ω).ofLp p.2)^2‖ ≤ ‖Z ω‖^2 * ‖u ω‖^2
  rw [norm_pow, norm_mul, mul_pow, mul_comm (‖Z ω‖ ^ 2)]
  gcongr
  · exact PiLp.norm_apply_le (u ω) p.1
  · exact PiLp.norm_apply_le (Z ω) p.2

private theorem weakIVScore_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d ℓ : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (h : popCrossMat P Z u = 0) (p : Fin d × Fin ℓ) :
    (∫ ω, (weakIVScore (u ω,Z ω)).ofLp p ∂P) = 0 := by
  have hEntry : (popCrossMat P Z u) p.2 p.1 = 0 := by rw [h, Matrix.zero_apply]
  simpa [weakIVScore, popCrossMat, mul_comm] using hEntry

/-- The covariance of the vectorized reduced-form score. -/
def weakIVScoreCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d ℓ : ℕ} (u : Ω → EuclideanSpace ℝ (Fin d)) (Z : Ω → EuclideanSpace ℝ (Fin ℓ)) :
    Matrix (Fin d × Fin ℓ) (Fin d × Fin ℓ) ℝ :=
  Matrix.of fun p q => ∫ ω, u ω p.1 * u ω q.1 * (Z ω p.2 * Z ω q.2) ∂P

private theorem weakIVScore_directionalVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d ℓ : ℕ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (h0 : popCrossMat P Z u = 0) (h2 : MemLp (fun ω => weakIVScore (u ω,Z ω)) 2 P)
    (t : EuclideanSpace ℝ (Fin d × Fin ℓ)) :
    Var[fun ω => ⟪t, weakIVScore (u ω,Z ω)⟫; P] =
      t.ofLp ⬝ᵥ weakIVScoreCovariance P u Z *ᵥ t.ofLp := by
  let f (p : Fin d × Fin ℓ) (ω : Ω) := (weakIVScore (u ω,Z ω)).ofLp p
  have hLf (p : Fin d × Fin ℓ) : MemLp (fun ω => t.ofLp p * f p ω) 2 P :=
    (h2.eval_piLp p).const_mul (t.ofLp p)
  have hinner : (fun ω => ⟪t, weakIVScore (u ω,Z ω)⟫) =
      fun ω => ∑ p, t.ofLp p * f p ω := by
    funext ω
    simp [f, PiLp.inner_apply, mul_comm]
  rw [hinner, ← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    (hLf i).aemeasurable), covariance_fun_sum_fun_sum hLf hLf]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance,
    weakIVScore_integral_zero h0 p, weakIVScore_integral_zero h0 q]
  simp only [sub_zero]
  have heq : (∫ ω, f p ω * f q ω ∂P) = weakIVScoreCovariance P u Z p q := by
    apply integral_congr_ae
    filter_upwards with ω
    simp only [f, weakIVScore, WithLp.ofLp_toLp]
    ring
  rw [heq]
  ring

set_option maxHeartbeats 350000 in
/-- ECON Theorem 12.18. The weak-IV reduced-form scores satisfy the multivariate CLT
with the uncentered second moment of the score as covariance under exogeneity. -/
theorem weakIVScore_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d ℓ : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (u i ω, Z i ω)) (fun ω => (u 0 ω, Z 0 ω)) P P)
    (hZu : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖u 0 ω‖ ^ 2) P)
    (h0 : popCrossMat P (Z 0) (u 0) = 0)
    (hS : (weakIVScoreCovariance P (u 0) (Z 0)).PosSemidef)
    {ξ : Ω' → EuclideanSpace ℝ (Fin d × Fin ℓ)}
    (hξ : HasLaw ξ (multivariateGaussian 0 (weakIVScoreCovariance P (u 0) (Z 0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, weakIVScore (u i ω,Z i ω))
      atTop ξ (fun _ => P) P' := by
  let W (i : ℕ) (ω : Ω) := weakIVScore (u i ω,Z i ω)
  let S := weakIVScoreCovariance P (u 0) (Z 0)
  have hW2 : MemLp (W 0) 2 P := weakIVScore_memLp (hident 0).aemeasurable_fst hZu
  have hMean : (∫ ω, W 0 ω ∂P) = 0 := by
    apply PiLp.ext
    intro p
    change (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d × Fin ℓ => ℝ) p)
      (∫ ω, W 0 ω ∂P) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ (hW2.integrable (by norm_num))]
    exact weakIVScore_integral_zero h0 p
  have hWMeas (i : ℕ) : AEMeasurable (W i) P :=
    measurable_weakIVScore.comp_aemeasurable (hident i).aemeasurable_fst
  apply (tendstoInDistribution_iff_tendstoInDistribution_inner hξ.aemeasurable
    (fun n => (Finset.aemeasurable_fun_sum _ (fun i _ => hWMeas i)).const_smul (Real.sqrt n)⁻¹)).2
  intro t
  let L := innerSL ℝ t
  let G := multivariateGaussian 0 S
  have hiv : Var[fun ω => L (W 0 ω); P] = t.ofLp ⬝ᵥ S *ᵥ t.ofLp :=
    weakIVScore_directionalVariance h0 hW2 t
  have hVarG : Var[L; G] = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
    change Var[fun x => ⟪t,x⟫; G] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id t]
    exact covarianceBilin_multivariateGaussian hS t t
  have hMeanG : (∫ x, L x ∂G) = 0 := by
    calc
      _ = L (∫ x, x ∂G) := L.integral_comp_comm (φ := id) IsGaussian.integrable_id
      _ = _ := by simp [G]
  have hξL : HasLaw (fun ω => L (ξ ω)) (gaussianReal 0 Var[fun ω => L (W 0 ω); P].toNNReal) P' := by
    refine ⟨L.continuous.measurable.comp_aemeasurable hξ.aemeasurable, ?_⟩
    change P'.map (L ∘ ξ) = _
    rw [← L.continuous.measurable.aemeasurable.map_map_of_aemeasurable hξ.aemeasurable,
      hξ.map_eq, IsGaussian.map_eq_gaussianReal, hMeanG, hVarG, hiv]
  have hWp : MemLp (fun ω => L (W 0 ω)) 2 P := L.comp_memLp' hW2
  have he : (∫ ω, L (W 0 ω) ∂P) = 0 := by
    rw [ContinuousLinearMap.integral_comp_comm _ (hW2.integrable (by norm_num)), hMean, map_zero]
  have hIndW : iIndepFun W P :=
    hindep.comp (fun _ => weakIVScore (d := d) (ℓ := ℓ)) (fun _ => measurable_weakIVScore)
  have hIndL : iIndepFun (fun i ω => L (W i ω)) P :=
    hIndW.comp (fun _ => L) (fun _ => L.continuous.measurable)
  have hIdL (i : ℕ) : IdentDistrib (fun ω => L (W i ω)) (fun ω => L (W 0 ω)) P P :=
    ((hident i).comp (measurable_weakIVScore (d := d) (ℓ := ℓ))).comp L.continuous.measurable
  have hC := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i ω => L (W i ω)) (Y := fun ω => L (ξ ω)) (P := P) (P' := P')
    hξL hWp hIndL hIdL
  refine hC.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · change (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, L (W i ω)) - n * ∫ x, L (W 0 x) ∂P) =
      ⟪(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, W i ω,t⟫
    rw [he, mul_zero, sub_zero, real_inner_comm, real_inner_smul_right, inner_sum]
    rfl
  · exact (real_inner_comm t (ξ ω)).symm

end Hansen_METRICS.Ch12

