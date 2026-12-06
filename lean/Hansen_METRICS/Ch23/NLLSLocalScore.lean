import Hansen_METRICS.Ch23.NonlinearLeastSquares
import Hansen_METRICS.Ch23.NLLSDerivativeVersions
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Theorem 23.2. Half of the squared residual, whose derivative is the least-squares score. -/
def nllsHalfLoss {X : Type*} {k : ℕ} (m : X → E[k] → ℝ) (z : ℝ × X) (t : E[k]) : ℝ :=
  (z.1 - m z.2 t) ^ 2 / 2

theorem nllsHalfLoss_hasFDerivAt {X : Type*} {k : ℕ}
    (m : X → E[k] → ℝ) (z : ℝ × X) (t : E[k])
    (hm : DifferentiableAt ℝ (m z.2) t) :
    HasFDerivAt (nllsHalfLoss m z) (toDual ℝ E[k] (nllsScore m t z)) t := by
  have h := (((hasFDerivAt_const z.1 t).sub hm.hasFDerivAt).pow 2).const_smul
    (1 / 2 : ℝ)
  unfold nllsHalfLoss
  convert h using 1
  · funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hMap : toDual ℝ E[k] (nllsScore m t z) =
        (-(z.1 - m z.2 t)) • fderiv ℝ (m z.2) t := by
      rw [nllsScore, (toDual ℝ E[k]).map_smul, toDual_gradient]
    rw [hMap]
    simp only [Pi.sub_apply, zero_sub, smul_neg, ← neg_smul, smul_smul]
    congr 1
    push_cast
    ring

theorem nlls_holder_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

/-- ECON Theorem 23.2. Fixed-section measurable versions and integrable bounds for the NLLS loss and score. -/
structure NLLSLocalScore {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Measure (ℝ × X)) (Θ : Set E[k]) (t₀ : E[k]) (m : X → E[k] → ℝ) where
  r : ℝ
  hr : 0 < r
  U : Set E[k]
  openU : IsOpen U
  ball_subset : Metric.ball t₀ r ⊆ U
  parameter_subset : U ⊆ Θ
  G : Set (ℝ × X)
  measurableG : MeasurableSet G
  aeG : ∀ᵐ z ∂P, z ∈ G
  ψ : E[k] → ℝ × X → E[k]
  measurableψ : ∀ t, Measurable (ψ t)
  agrees : ∀ z ∈ G, ∀ t ∈ U, ψ t z = nllsScore m t z
  outside : ∀ t ∉ U, ψ t = 0
  offGood : ∀ z ∉ G, ∀ t, ψ t z = 0
  smooth : ∀ z ∈ G, ContDiffOn ℝ 2 (m z.2) U
  H : X → (E[k] →L[ℝ] E[k])
  measurableH : Measurable H
  agreesH : ∀ z ∈ G, H z.2 = fderiv ℝ (gradient (m z.2)) t₀
  memLpH : MemLp (fun z => H z.2) 4 P
  B : ℝ × X → ℝ
  measurableB : Measurable B
  nonnegB : ∀ z, 0 ≤ B z
  memLpB : MemLp B 2 P
  boundDeriv : ∀ z ∈ G, ∀ t ∈ Metric.ball t₀ r,
    ‖fderiv ℝ (fun a => nllsScore m a z) t‖ ≤ B z
  L : ℝ × X → ℝ
  memLpL : MemLp L 2 P
  boundScore : ∀ t ∈ Metric.ball t₀ r, ∀ z, ‖ψ t z‖ ≤ L z
  memLpResidual : ∀ t ∈ Metric.ball t₀ r, MemLp (fun z => z.1 - m z.2 t) 4 P
  memLpGradient : ∀ t ∈ Metric.ball t₀ r, MemLp (fun z => gradient (m z.2) t) 4 P

set_option maxHeartbeats 600000 in
/-- ECON Theorem 23.2. The smoothness assumptions produce measurable score versions
with uniform square-integrable bounds on the score and its derivative. -/
theorem exists_nllsLocalScore {X : Type*} [MeasurableSpace X] {k : ℕ}
    {P : Measure (ℝ × X)} [IsProbabilityMeasure P] {Θ : Set E[k]} {t₀ : E[k]}
    {m : X → E[k] → ℝ} (hm : ∀ t ∈ Θ, Measurable (fun x => m x t))
    (h : Assumption23_2 P Θ t₀ m) : Nonempty (NLLSLocalScore P Θ t₀ m) := by
  classical
  obtain ⟨r,hr,V,hV,hVr,hΘ,hs,M₀,M₁,M₂,hm₀,hm₁,hm₂,hM₀,hM₁,hM₂,hb⟩ := h.local_smooth
  let U := V ∩ interior Θ
  have hU : IsOpen U := hV.inter isOpen_interior
  have hUr : Metric.ball t₀ r ⊆ U := fun _ t =>
    ⟨hVr (Metric.ball_subset_closedBall t), hΘ (Metric.ball_subset_closedBall t)⟩
  have hUΘ : U ⊆ Θ := fun _ ht => interior_subset ht.2
  have hU₀ := hUr (Metric.mem_ball_self hr)
  obtain ⟨g,H,hg,hH,hEq⟩ := nlls_derivative_versions m hU (fun t ht => hm t (hUΘ ht)) hU₀
  obtain ⟨N,hN,hmN,hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hs.and hb))
  let G := Nᶜ
  have hG : MeasurableSet G := hmN.compl
  have hae : ∀ᵐ z ∂P, z ∈ G := ae_iff.mpr (by simpa [G] using hNull)
  have hgood z (hz : z ∈ G) :
      ContDiffOn ℝ 2 (m z.2) U ∧ (∀ t ∈ Metric.closedBall t₀ r,
        |m z.2 t| ≤ M₀ z.2 ∧ ‖gradient (m z.2) t‖ ≤ M₁ z.2 ∧
          ‖fderiv ℝ (gradient (m z.2)) t‖ ≤ M₂ z.2) := by
    have hp : ContDiffOn ℝ 2 (m z.2) V ∧ (∀ t ∈ Metric.closedBall t₀ r,
        |m z.2 t| ≤ M₀ z.2 ∧ ‖gradient (m z.2) t‖ ≤ M₁ z.2 ∧
          ‖fderiv ℝ (gradient (m z.2)) t‖ ≤ M₂ z.2) :=
      not_not.mp fun he => hz (hN he)
    exact ⟨hp.1.mono inter_subset_left, hp.2⟩
  let ψ (t : E[k]) (z : ℝ × X) := if t ∈ U then
      G.indicator (fun y : ℝ × X => (m y.2 t - y.1) • g t y.2) z else 0
  have hψ (t : E[k]) : Measurable (ψ t) := by
    by_cases ht : t ∈ U
    · rw [show ψ t = G.indicator (fun y : ℝ × X => (m y.2 t - y.1) • g t y.2) by
        funext z
        simp [ψ, ht]]
      apply Measurable.indicator _ hG
      have hm' : Measurable (fun z : ℝ × X => m z.2 t) := (hm t (hUΘ ht)).comp measurable_snd
      have hg' : Measurable (fun z : ℝ × X => g t z.2) := (hg t).comp measurable_snd
      exact (hm'.sub measurable_fst).fun_smul hg'
    · simpa only [ψ, ite_eq_right ht] using (measurable_const : Measurable (fun _ : ℝ × X => (0 : E[k])))
  have hψEq (z : ℝ × X) (hz : z ∈ G) (t : E[k]) (ht : t ∈ U) :
      ψ t z = nllsScore m t z := by
    simp only [ψ, ite_eq_left ht, indicator_of_mem hz,
      (hEq z.2 (hgood z hz).1).1 t ht, nllsScore, neg_sub]
  let B (z : ℝ × X) : ℝ := |M₁ z.2| ^ 2 + |M₂ z.2| * (|z.1| + |M₀ z.2|)
  let L (z : ℝ × X) : ℝ := (|z.1| + |M₀ z.2|) * |M₁ z.2|
  have hLpos (z : ℝ × X) : 0 ≤ L z :=
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have := nlls_holder_four_four_two
  have hm₀abs : MemLp (fun z => |M₀ z.2|) 4 P := by simpa using hM₀.norm
  have hm₁abs : MemLp (fun z => |M₁ z.2|) 4 P := by simpa using hM₁.norm
  have hm₂abs : MemLp (fun z => |M₂ z.2|) 4 P := by simpa using hM₂.norm
  have hyabs : MemLp (fun z : ℝ × X => |z.1|) 4 P := by simpa using h.response_L4.norm
  refine ⟨⟨r,hr,U,hU,hUr,hUΘ,G,hG,hae,ψ,hψ,hψEq,?_,?_,
    fun z hz => (hgood z hz).1,H,hH,fun z hz => (hEq z.2 (hgood z hz).1).2,
    ?_,B,?_,?_,nllsScore_modulus_memLp h.response_L4 hm₀abs hm₁abs hm₂abs,?_,
    L,(hyabs.add hm₀abs).fun_mul (r := 2) hm₁abs,?_,?_,?_⟩⟩
  · intro t ht
    funext z
    simp [ψ, ht]
  · intro z hz t
    by_cases ht : t ∈ U <;> simp [ψ, ht, hz]
  · apply hM₂.mono' (hH.comp measurable_snd).aestronglyMeasurable
    filter_upwards [hae] with z hz
    change ‖H z.2‖ ≤ M₂ z.2
    rw [(hEq z.2 (hgood z hz).1).2]
    exact ((hgood z hz).2 t₀ (Metric.mem_closedBall_self hr.le)).2.2
  · exact (((hm₁.comp measurable_snd).abs.pow_const 2).add
      ((hm₂.comp measurable_snd).abs.mul
        (measurable_fst.abs.add (hm₀.comp measurable_snd).abs)))
  · exact fun _ => add_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  · intro z hz t ht
    have hs' := (hgood z hz).1
    have hn := hU.mem_nhds (hUr ht)
    have hd := (hs'.differentiableOn (by norm_num) t (hUr ht)).differentiableAt hn
    have hdg := ((nlls_contDiffOn_gradient hU hs').differentiableOn (by norm_num) t
      (hUr ht)).differentiableAt hn
    obtain ⟨h₀,h₁,h₂⟩ := (hgood z hz).2 t (Metric.ball_subset_closedBall ht)
    exact nllsScore_fderiv_bound m z t hd hdg (h₀.trans (le_abs_self _))
      (h₁.trans (le_abs_self _)) (h₂.trans (le_abs_self _))
  · intro t ht z
    by_cases hz : z ∈ G
    · rw [hψEq z hz t (hUr ht), nllsScore, norm_smul, norm_neg, Real.norm_eq_abs]
      obtain ⟨h₀,h₁,_⟩ := (hgood z hz).2 t (Metric.ball_subset_closedBall ht)
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add_right (h₀.trans (le_abs_self _)) _))
        (h₁.trans (le_abs_self _)) (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa [ψ, hUr ht, hz] using hLpos z
  · intro t ht
    apply h.response_L4.sub
    apply hM₀.mono' ((hm t (hUΘ (hUr ht))).comp measurable_snd).aestronglyMeasurable
    filter_upwards [hae] with z hz
    simpa only [Real.norm_eq_abs, Function.comp_apply] using ((hgood z hz).2 t (Metric.ball_subset_closedBall ht)).1
  · intro t ht
    have he : (fun z : ℝ × X => g t z.2) =ᵐ[P] (fun z => gradient (m z.2) t) :=
      hae.mono (fun z hz => (hEq z.2 (hgood z hz).1).1 t (hUr ht))
    apply (memLp_congr_ae he).mp
    apply hM₁.mono' ((hg t).comp measurable_snd).aestronglyMeasurable
    filter_upwards [hae] with z hz
    change ‖g t z.2‖ ≤ M₁ z.2
    rw [(hEq z.2 (hgood z hz).1).1 t (hUr ht)]
    exact ((hgood z hz).2 t (Metric.ball_subset_closedBall ht)).2.1

end Hansen_METRICS.Ch23
