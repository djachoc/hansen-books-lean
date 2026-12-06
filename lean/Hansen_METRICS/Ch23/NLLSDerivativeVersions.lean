import Hansen_METRICS.Ch23.NonlinearLeastSquares
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

noncomputable section
namespace Hansen_METRICS.Ch23

open Filter MeasureTheory Set Function
open InnerProductSpace
open scoped Topology

private theorem exists_measurable_directional_version {X E D : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [CompleteSpace D]
    (g : X → E → D) {U : Set E} (hU : IsOpen U)
    (hG : ∀ t ∈ U, Measurable (fun x => g x t)) {t : E} (ht : t ∈ U) (u : E) :
    ∃ v : X → D, Measurable v ∧
      ∀ x (L : E →L[ℝ] D), HasFDerivAt (g x) L t → v x = L u := by
  classical
  let seq (n : ℕ) := (((n : ℝ)+1)⁻¹)
  have hs : Tendsto seq atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hspos (n : ℕ) : 0 < seq n := by
    dsimp [seq]
    positivity
  have hs' : Tendsto seq atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => ?_⟩
    exact (hspos n).ne'
  have hline : Tendsto (fun n => t + seq n • u) atTop (𝓝 t) := by
    have h0 : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
    have ht0 : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    simpa only [zero_smul, add_zero] using ht0.add (hs.smul h0)
  have he : ∀ᶠ n in atTop, t + seq n • u ∈ U := hline.eventually (hU.mem_nhds ht)
  let f (n : ℕ) (x : X) :=
    if t + seq n • u ∈ U then (seq n)⁻¹ • (g x (t + seq n • u) - g x t) else 0
  have hf (n : ℕ) : Measurable (f n) := by
    by_cases h : t + seq n • u ∈ U
    · simp only [f, ite_eq_left h]
      change Measurable ((seq n)⁻¹ • ((fun x => g x (t + seq n • u)) - fun x => g x t))
      exact
        ((hG _ h).sub (hG _ ht)).const_smul ((seq n)⁻¹)
    · simp only [f, ite_eq_right h]
      exact measurable_const
  let v := fun x => limUnder atTop (fun n => f n x)
  refine ⟨v, (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable,
    fun x L hL => ?_⟩
  have ha : HasDerivAt (fun c : ℝ => t + c • u) u 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add t).congr_deriv (by simp)
  have hb := hL.comp_hasDerivAt_of_eq (0 : ℝ) ha (by simp)
  have hc := (hb.tendsto_slope_zero).comp hs'
  have hSeq : Tendsto (fun n => f n x) atTop (𝓝 (L u)) := by
    refine hc.congr' ?_
    filter_upwards [he] with n hn
    simp only [comp_apply, zero_smul, zero_add, add_zero, f, ite_eq_left hn]
  exact hSeq.limUnder_eq

private theorem exists_nlls_gradient_versions {X : Type*} [MeasurableSpace X] {k : ℕ}
    (m : X → EuclideanSpace ℝ (Fin k) → ℝ) {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hm : ∀ t ∈ U, Measurable (fun x => m x t)) :
    ∃ g : EuclideanSpace ℝ (Fin k) → X → EuclideanSpace ℝ (Fin k),
      (∀ t, Measurable (g t)) ∧
      ∀ t ∈ U, ∀ x,
        DifferentiableAt ℝ (m x) t → g t x = gradient (m x) t := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  have h (t : E) (i : Fin k) : ∃ v : X → ℝ, Measurable v ∧
      (t ∈ U → ∀ x, DifferentiableAt ℝ (m x) t → v x = gradient (m x) t i) := by
    by_cases ht : t ∈ U
    · obtain ⟨v,hv,hEq⟩ := exists_measurable_directional_version m hU hm ht
        (EuclideanSpace.basisFun (Fin k) ℝ i)
      refine ⟨v,hv,fun _ x hx => ?_⟩
      rw [hEq x _ hx.hasFDerivAt, ← toDual_gradient]
      exact EuclideanSpace.inner_basisFun_real (Fin k) (gradient (m x) t) i
    · exact ⟨fun _ => 0, measurable_const, fun h => (ht h).elim⟩
  choose v hv hEq using h
  let g (t : E) (x : X) : E := WithLp.toLp 2 (fun i => v t i x)
  refine ⟨g, fun t => (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (hv t)), fun t ht x hx => ?_⟩
  apply PiLp.ext
  exact fun i => hEq t i ht x hx


/-- ECON Theorem 23.2. On an open region of twice continuous differentiability,
the gradient is continuously differentiable. -/
theorem nlls_contDiffOn_gradient {k : ℕ}
    {m : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hm : ContDiffOn ℝ 2 m U) :
    ContDiffOn ℝ 1 (gradient m) U := by
  let L := (toDual ℝ (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearEquiv
  have hd := hm.fderiv_of_isOpen (m := 1) hU (by norm_num)
  have he (t : EuclideanSpace ℝ (Fin k)) : L (fderiv ℝ m t) = gradient m t := by
    rw [← toDual_gradient]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin k))).symm_apply_apply _
  have hEq : (L ∘ fderiv ℝ m) = gradient m := funext he
  rw [← hEq]
  exact L.toContinuousLinearMap.contDiff.contDiffOn.comp hd (mapsTo_univ _ _)

/-- ECON Theorem 23.2. Countable directional differences give measurable
covariate versions of the gradient and the Hessian. The versions agree
pointwise at every covariate with an open twice continuously differentiable
regression section. -/
theorem nlls_derivative_versions {X : Type*} [MeasurableSpace X] {k : ℕ}
    (m : X → EuclideanSpace ℝ (Fin k) → ℝ) {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hm : ∀ t ∈ U, Measurable (fun x => m x t))
    {t₀ : EuclideanSpace ℝ (Fin k)} (h₀ : t₀ ∈ U) :
    ∃ g : EuclideanSpace ℝ (Fin k) → X → EuclideanSpace ℝ (Fin k),
      ∃ H : X → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      (∀ t, Measurable (g t)) ∧ Measurable H ∧
      ∀ x, ContDiffOn ℝ 2 (m x) U →
        (∀ t ∈ U, g t x = gradient (m x) t) ∧
        H x = fderiv ℝ (gradient (m x)) t₀ := by
  obtain ⟨g,hg,hEqu⟩ := exists_nlls_gradient_versions m hU hm
  let E := EuclideanSpace ℝ (Fin k)
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have h (j : Fin k) : ∃ w : X → E, Measurable w ∧
      ∀ x (L : E →L[ℝ] E), HasFDerivAt (fun t => g t x) L t₀ → w x = L (b j) :=
    exists_measurable_directional_version (fun x t => g t x) hU
      (fun t _ => hg t) h₀ (b j)
  choose w hw hEq using h
  let proj (j : Fin k) : E →L[ℝ] ℝ := EuclideanSpace.proj j
  let T (j : Fin k) := ContinuousLinearMap.smulRightL ℝ E E (proj j)
  let H (x : X) := ∑ j : Fin k, T j (w j x)
  have hH : Measurable H :=
    Finset.measurable_fun_sum _ fun j _ => (T j).continuous.measurable.comp (hw j)
  refine ⟨g,H,hg,hH,fun x hx => ?_⟩
  have he (t : E) (ht : t ∈ U) : g t x = gradient (m x) t :=
    hEqu t ht x ((hx.differentiableOn (by norm_num) t ht).differentiableAt (hU.mem_nhds ht))
  refine ⟨he,?_⟩
  let L := fderiv ℝ (gradient (m x)) t₀
  have hd := ((nlls_contDiffOn_gradient hU hx).differentiableOn (by norm_num) t₀ h₀
    |>.differentiableAt (hU.mem_nhds h₀)).hasFDerivAt
  have hg' : HasFDerivAt (fun t => g t x) L t₀ := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds h₀] with t ht
    exact he t ht
  apply ContinuousLinearMap.ext
  intro y
  simp only [H, _root_.sum_apply]
  have hV (j : Fin k) : T j (w j x) y = (b.repr y j) • L (b j) := by
    rw [hEq j x L hg']
    rfl
  simp_rw [hV, ← map_smul, ← map_sum, b.sum_repr]
  rfl

end Hansen_METRICS.Ch23
