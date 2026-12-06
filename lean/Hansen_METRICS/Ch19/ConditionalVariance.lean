import Hansen_METRICS.Ch19.KernelModel
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.CondVar
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Hansen_METRICS.Ch19

private theorem conditional_moment_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z Z₀ : Ω → ℝ × ℝ}
    (hZ : Measurable Z) (hZ₀ : Measurable Z₀) (hZZ : IdentDistrib Z Z₀ P P)
    {e : ℝ × ℝ → ℝ} {m : ℝ → ℝ}
    (he : Measurable e) (hm : Measurable m) (hei : Integrable (e ∘ Z₀) P)
    (hCE : P[e ∘ Z₀ | MeasurableSpace.comap (Prod.fst ∘ Z₀) inferInstance] =ᵐ[P]
      m ∘ Prod.fst ∘ Z₀) :
    P[e ∘ Z | MeasurableSpace.comap (Prod.fst ∘ Z) inferInstance] =ᵐ[P]
      m ∘ Prod.fst ∘ Z := by
  have heZ := (hZZ.symm.comp he).integrable_snd hei
  have hmZ₀ : Integrable (m ∘ Prod.fst ∘ Z₀) P := integrable_condExp.congr hCE
  have hmZ := (hZZ.symm.comp (hm.comp measurable_fst)).integrable_snd hmZ₀
  have hX : Measurable (Prod.fst ∘ Z) := measurable_fst.comp hZ
  have hX₀ : Measurable (Prod.fst ∘ Z₀) := measurable_fst.comp hZ₀
  have hC : StronglyMeasurable[MeasurableSpace.comap (Prod.fst ∘ Z) inferInstance]
      (m ∘ Prod.fst ∘ Z) := (hm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le heZ
    (fun _ _ _ => hmZ.integrableOn) ?_ hC.aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ _
  let T : Set (ℝ × ℝ) := Prod.fst ⁻¹' B
  have hT : MeasurableSet T := measurable_fst hB
  have hchange (g : ℝ × ℝ → ℝ) (U : Ω → ℝ × ℝ) (hU : Measurable U) :
      (∫ ω in (Prod.fst ∘ U) ⁻¹' B, g (U ω) ∂P) = ∫ ω, T.indicator g (U ω) ∂P := by
    rw [← integral_indicator ((measurable_fst.comp hU) hB)]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    by_cases hω : (U ω).1 ∈ B <;> simp [T, hω]
  change (∫ ω in (Prod.fst ∘ Z) ⁻¹' B, (m ∘ Prod.fst) (Z ω) ∂P) =
    ∫ ω in (Prod.fst ∘ Z) ⁻¹' B, e (Z ω) ∂P
  rw [hchange _ Z hZ, hchange _ Z hZ]
  change (∫ ω, (T.indicator (m ∘ Prod.fst) ∘ Z) ω ∂P) =
    ∫ ω, (T.indicator e ∘ Z) ω ∂P
  rw [(hZZ.comp ((hm.comp measurable_fst).indicator hT)).integral_eq,
    (hZZ.comp (he.indicator hT)).integral_eq]
  change (∫ ω, T.indicator (m ∘ Prod.fst) (Z₀ ω) ∂P) =
    ∫ ω, T.indicator e (Z₀ ω) ∂P
  rw [← hchange _ Z₀ hZ₀, ← hchange _ Z₀ hZ₀]
  exact (integral_congr_ae (ae_restrict_of_ae hCE.symm)).trans
    (setIntegral_condExp hX₀.comap_le hei ⟨B, hB, rfl⟩)

/-- ECON Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator).
Regression residuals have zero conditional mean and a finite second moment. -/
theorem regression_residual_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) :
    let e := fun z : ℝ × ℝ => z.2 - m z.1
    MemLp (e ∘ Z 0) 2 P ∧
      P[e ∘ Z 0 | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] =ᵐ[P] 0 := by
  intro e
  have hX : Measurable (Prod.fst ∘ Z 0) := measurable_fst.comp (hS.measurable_pair 0)
  let Mx := fun ω => m (Z 0 ω).1
  let Y := fun ω => (Z 0 ω).2
  have hL : MemLp Mx 2 P := (hS.response_L2.condExp one_le_two).ae_eq hS.regression_mean
  have hM : StronglyMeasurable[MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] Mx :=
    (hS.regression_measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hMCE : P[Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] = Mx :=
    condExp_of_stronglyMeasurable hX.comap_le hM (hL.integrable one_le_two)
  refine ⟨hS.response_L2.sub hL, ?_⟩
  have hsub := condExp_sub (m := MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance)
    (hS.response_L2.integrable one_le_two) (hL.integrable one_le_two)
  filter_upwards [hsub, hS.regression_mean] with ω hs hm
  change (P[Y - Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω = 0
  change (P[Y - Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω =
    (P[Y | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω -
      (P[Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω at hs
  change (P[Y | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω = Mx ω at hm
  rw [hs, hMCE, hm, sub_self]

private theorem finite_design_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (n : ℕ) :
    let X := fun ω (i : Fin n) => (Z i ω).1
    let Y := fun (i : Fin n) ω => (Z i ω).2
    let e := fun (i : Fin n) ω => Y i ω - m (X ω i)
    (∀ i, MemLp (Y i) 2 P) ∧ (∀ i, MemLp (e i) 2 P) ∧
      (∀ i, P[e i | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) ∧
      (∀ i j, P[fun ω => e i ω * e j ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω => if i = j then σ₂ (X ω i) else 0) := by
  intro X Y e
  let R := fun z : ℝ × ℝ => z.2 - m z.1
  let Z' := fun (i : Fin n) => Prod.swap ∘ Z i
  have hZm : ∀ i, Measurable (Z' i) := fun i => measurable_swap.comp (hS.measurable_pair i)
  have hi : iIndepFun Z' P :=
    (hS.independent.comp (fun _ => Prod.swap) (fun _ => measurable_swap)).precomp
      (fun _ _ h => Fin.ext h)
  have hRm : Measurable R := measurable_snd.sub (hS.regression_measurable.comp measurable_fst)
  obtain ⟨he₀, hCE₀⟩ := regression_residual_moments hS
  have hy : ∀ i : Fin n, MemLp (Y i) 2 P := fun i =>
    ((hS.ident_distrib i).symm.comp measurable_snd).memLp_snd hS.response_L2
  have he : ∀ i : Fin n, MemLp (e i) 2 P := fun i =>
    ((hS.ident_distrib i).symm.comp hRm).memLp_snd he₀
  have he1 (i : Fin n) : P[e i | MeasurableSpace.comap (fun ω => X ω i) inferInstance] =ᵐ[P] 0 :=
    conditional_moment_of_identDistrib (hS.measurable_pair i) (hS.measurable_pair 0)
      (hS.ident_distrib i) hRm measurable_const (he₀.integrable one_le_two) hCE₀
  have he2 (i : Fin n) :
      P[fun ω => e i ω ^ 2 | MeasurableSpace.comap (fun ω => X ω i) inferInstance] =ᵐ[P]
        fun ω => σ₂ (X ω i) :=
    conditional_moment_of_identDistrib (hS.measurable_pair i) (hS.measurable_pair 0)
      (hS.ident_distrib i) (hRm.pow_const 2) hS.variance_measurable he₀.integrable_sq hS.residual_variance
  have hjoin (i : Fin n) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
      (hI : Integrable (fun ω => F (Z i ω)) P) :
      P[fun ω => F (Z i ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        P[fun ω => F (Z i ω) | MeasurableSpace.comap (fun ω => X ω i) inferInstance] :=
    Ch04.condExp_indep_join hZm hi i (hF.comp measurable_swap) hI
  exact ⟨hy, he, (fun i => (hjoin i hRm ((he i).integrable one_le_two)).trans (he1 i)), by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte, ← sq]
      exact (hjoin i (hRm.pow_const 2) ((he i).integrable_sq)).trans (he2 i)
    · simp only [h, ↓reduceIte]
      exact Ch04.condExp_mul_indep_join_eq_zero hZm hi h (hRm.comp measurable_swap)
        (hRm.comp measurable_swap) ((he i).integrable one_le_two) ((he j).integrable one_le_two)
        (he1 i)⟩

private theorem weighted_conditional_variance {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : MeasurableSpace Ω} (hM : M ≤ mΩ)
    {Y e w : ι → Ω → ℝ} {v : Ω → ι → ℝ}
    (hW : ∀ i, StronglyMeasurable[M] (w i))
    (hYE : ∀ i, StronglyMeasurable[M] (Y i - e i))
    (he : ∀ i, MemLp (e i) 2 P)
    (hwy : ∀ i, MemLp (w i * Y i) 2 P) (hwe : ∀ i, MemLp (w i * e i) 2 P)
    (hE : ∀ i, P[e i | M] =ᵐ[P] 0)
    (hV : ∀ i j, P[fun ω => e i ω * e j ω | M] =ᵐ[P]
      fun ω => if i = j then v ω i else 0) :
    Var[fun ω => ∑ i, w i ω * Y i ω; P | M] =ᵐ[P]
      fun ω => ∑ i, w i ω ^ 2 * v ω i := by
  classical
  let W := fun (i : ι) => w i * e i
  let T := fun ω => ∑ i, W i ω
  let U := fun ω => ∑ i, w i ω * Y i ω
  let M₀ := fun ω => ∑ i, w i ω * (Y i ω - e i ω)
  have hT : Integrable T P := integrable_finsetSum _ fun i _ => (hwe i).integrable one_le_two
  have hdiff : U = T + M₀ := by
    funext ω
    simp only [U, T, W, M₀, Pi.mul_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hUi : Integrable U P := integrable_finsetSum _ fun i _ => (hwy i).integrable one_le_two
  have hMi : Integrable M₀ P := by
    convert hUi.sub hT using 1
    ext ω
    exact (eq_sub_iff_add_eq).mpr ((congrFun hdiff ω).trans (add_comm _ _)).symm
  have hMC : P[M₀ | M] = M₀ := condExp_of_stronglyMeasurable hM
    ((Finset.stronglyMeasurable_fun_sum _ fun i _ => (hW i).mul (hYE i))) hMi
  have hTC : P[T | M] =ᵐ[P] 0 := by
    have hT₀ : T = ∑ i, W i := by funext ω; simp only [T, Finset.sum_apply]
    rw [hT₀]
    refine (condExp_finsetSum (s := Finset.univ) (fun i _ => (hwe i).integrable one_le_two) M).trans ?_
    have hzero (i : ι) : P[W i | M] =ᵐ[P] 0 :=
      (condExp_mul_of_stronglyMeasurable_left (hW i) ((hwe i).integrable one_le_two)
        ((he i).integrable one_le_two)).trans ((hE i).mono fun ω h => by
          change w i ω * (P[e i | M]) ω = 0
          rw [h]
          exact mul_zero _)
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    simp only [Finset.sum_apply, Pi.zero_apply] at hω ⊢
    calc
      _ = ∑ _ : ι, (0 : ℝ) := Finset.sum_congr rfl fun i _ => hω i
      _ = 0 := by simp
  have hUC : P[U | M] =ᵐ[P] M₀ := by
    rw [hdiff]
    filter_upwards [condExp_add hT hMi M, hTC] with ω h₁ h₂
    simpa only [Pi.add_apply, hMC, h₂, Pi.zero_apply, zero_add] using h₁
  have hvar : Var[U; P | M] =ᵐ[P] P[fun ω => T ω ^ 2 | M] := by
    unfold condVar
    apply condExp_congr_ae
    filter_upwards [hUC] with ω hω
    change (U ω - (P[U | M]) ω) ^ 2 = T ω ^ 2
    rw [hω, hdiff, Pi.add_apply, add_sub_cancel_right]
  refine hvar.trans ?_
  have hexpand : (fun ω => T ω ^ 2) = fun ω => ∑ i, ∑ j, W i ω * W j ω := by
    funext ω
    dsimp only [T]
    rw [pow_two, Finset.sum_mul_sum]
  rw [hexpand]
  have hWW (i j : ι) : Integrable (fun ω => W i ω * W j ω) P :=
    memLp_one_iff_integrable.mp ((hwe i).mul (hwe j))
  have hcell (i j : ι) : P[fun ω => W i ω * W j ω | M] =ᵐ[P]
      fun ω => w i ω * w j ω * (if i = j then v ω i else 0) := by
    have hmul : (fun ω => W i ω * W j ω) = (w i * w j) * (e i * e j) := by
      funext ω
      simp only [W, Pi.mul_apply]
      ring
    rw [hmul]
    refine (condExp_mul_of_stronglyMeasurable_left ((hW i).mul (hW j))
      (hmul ▸ hWW i j) (memLp_one_iff_integrable.mp ((he i).mul (he j)))).trans ?_
    exact (hV i j).mono fun ω hω => by
      change w i ω * w j ω * (P[fun u => e i u * e j u | M]) ω = _
      rw [hω]
  have hi (i : ι) : P[fun ω => ∑ j, W i ω * W j ω | M] =ᵐ[P]
      fun ω => w i ω ^ 2 * v ω i := by
    have hf : (fun ω => ∑ j, W i ω * W j ω) = ∑ j, fun ω => W i ω * W j ω := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hf]
    apply (condExp_finsetSum (s := Finset.univ) (fun j _ => hWW i j) M).trans
    filter_upwards [ae_all_iff.mpr (hcell i)] with ω hω
    simp only [Finset.sum_apply, hω, mul_ite, mul_zero, pow_two]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hf : (fun ω => ∑ i, ∑ j, W i ω * W j ω) = ∑ i, fun ω => ∑ j, W i ω * W j ω := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hf]
  refine (condExp_finsetSum (s := Finset.univ)
    (fun i _ => integrable_finsetSum Finset.univ fun j _ => hWW i j) M).trans ?_
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  simp only [Finset.sum_apply, hω]

private theorem nwWeight_nonnegative_le_one {n : ℕ} {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u)
    (x b : ℝ) (X : Fin n → ℝ) (i : Fin n) : 0 ≤ nwWeight K x b X i ∧ nwWeight K x b X i ≤ 1 := by
  let s := ∑ j : Fin n, K (kernelOffset x b (X j))
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => hK _
  constructor
  · exact div_nonneg (hK _) hs
  · change K (kernelOffset x b (X i)) / s ≤ 1
    rcases hs.eq_or_lt with h | h
    · simp [h.symm]
    · rw [div_le_one h]
      exact Finset.single_le_sum (f := fun j : Fin n => K (kernelOffset x b (X j)))
        (fun j _ => hK _) (Finset.mem_univ i)

/-- ECON Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator).
Given the entire design, the variance of the fitted value is the conditional
variance-weighted sum of squared kernel weights, including zero total weight. -/
theorem result_19_7_finite_sample_conditional_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) {n : ℕ} {K : ℝ → ℝ}
    (hKm : Measurable K) (hK : ∀ u, 0 ≤ K u) (x b : ℝ) :
    let X := fun ω (i : Fin n) => (Z i ω).1
    let Y := fun ω (i : Fin n) => (Z i ω).2
    Var[fun ω => nwFit K x b (X ω) (Y ω); P | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => (∑ i : Fin n, K (kernelOffset x b (X ω i)) ^ 2 * σ₂ (X ω i)) /
        (∑ i : Fin n, K (kernelOffset x b (X ω i))) ^ 2 := by
  intro X Y
  let e := fun (i : Fin n) ω => Y ω i - m (X ω i)
  let W := fun (i : Fin n) ω => nwWeight K x b (X ω) i
  have hX : Measurable X := measurable_pi_iff.mpr fun i => measurable_fst.comp (hS.measurable_pair i)
  obtain ⟨hy, he, hE, hV⟩ := finite_design_moments hS n
  have hWm (i : Fin n) : Measurable (fun v : Fin n → ℝ => nwWeight K x b v i) := by
    unfold nwWeight kernelOffset
    fun_prop
  have hW (i : Fin n) : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (W i) :=
    ((hWm i).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hbound (i : Fin n) (ω : Ω) : ‖W i ω‖ ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := nwWeight_nonnegative_le_one hK x b (X ω) i
    change ‖nwWeight K x b (X ω) i‖ ≤ 1
    rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  have hLp {A : Ω → ℝ} (hA : MemLp A 2 P) (i : Fin n) : MemLp (W i * A) 2 P := by
    refine hA.mono (((hW i).mono hX.comap_le).aestronglyMeasurable.mul hA.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Pi.mul_apply, norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound i ω) (norm_nonneg (A ω))
  have hYE (i : Fin n) : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      ((fun ω => Y ω i) - e i) := by
    have h := ((hS.regression_measurable.comp (measurable_pi_apply i)).comp
      (Measurable.of_comap_le le_rfl : @Measurable Ω (Fin n → ℝ)
        (MeasurableSpace.comap X inferInstance) inferInstance X)).stronglyMeasurable
    convert h using 1
    funext ω
    change Y ω i - (Y ω i - m (X ω i)) = m (X ω i)
    ring
  refine (weighted_conditional_variance hX.comap_le hW hYE he
    (fun i => hLp (hy i) i) (fun i => hLp (he i) i) hE hV).trans ?_
  refine Eventually.of_forall fun ω => ?_
  simp only [W, nwWeight, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inv_pow]
  ring

private theorem conditional_distribution_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X E : Ω → Fin n → ℝ}
    (hX : Measurable X) (hE : Measurable E) {F g : (Fin n → ℝ) → ℝ}
    (hF : Measurable F) (hg : Measurable g) (hI : Integrable (F ∘ E) P)
    (hCEF : P[F ∘ E | MeasurableSpace.comap X inferInstance] =ᵐ[P] g ∘ X) :
    ∀ᵐ d ∂P.map X, (∫ e, F e ∂condDistrib E X P d) = g d := by
  have hA : Measurable (fun d => ∫ e, F e ∂condDistrib E X P d) :=
    (StronglyMeasurable.integral_condDistrib (hF.comp measurable_snd).stronglyMeasurable).measurable
  have hB := condExp_ae_eq_integral_condDistrib hX hE.aemeasurable hF.stronglyMeasurable hI
  exact (ae_map_iff hX.aemeasurable (measurableSet_eq_fun hA hg)).2 (hB.symm.trans hCEF)

set_option maxHeartbeats 1000000 in
/-- ECON Result (19.16 exact conditional variance of local polynomial estimator).
Given the design, the coefficient covariance matrix is the polynomial design
sandwich. The conditional law formulation needs only the original response
second moment, even when the inverse design is unbounded across samples. -/
theorem result_19_16_exact_conditional_variance_local {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (n p : ℕ) (K : ℝ → ℝ) (x b : ℝ) :
    let X := fun ω (i : Fin n) => (Z i ω).1
    let E := fun ω (i : Fin n) => (Z i ω).2 - m (X ω i)
    ∀ᵐ d ∂P.map X, ∀ a c : Fin (p + 1),
      let D := localPolynomialDesign p x d
      let W := Matrix.diagonal fun i : Fin n => K (kernelOffset x b (d i))
      let V := Matrix.diagonal fun i : Fin n => σ₂ (d i)
      let A := localPolynomialWeights p K x b d
      let Q := condDistrib E X P d
      cov[fun e => (A *ᵥ (fun i => m (d i) + e i)) a,
        fun e => (A *ᵥ (fun i => m (d i) + e i)) c; Q] =
      ((Dᵀ * W * D)⁻¹ * (Dᵀ * W * V * W * D) * (Dᵀ * W * D)⁻¹) a c := by
  intro X E
  have hX : Measurable X := measurable_pi_iff.mpr fun i => measurable_fst.comp (hS.measurable_pair i)
  have hE : Measurable E := measurable_pi_iff.mpr fun i =>
    (measurable_snd.comp (hS.measurable_pair i)).sub
      (hS.regression_measurable.comp (measurable_fst.comp (hS.measurable_pair i)))
  obtain ⟨_, he, hEC, hVC⟩ := finite_design_moments hS n
  have hL2 (i : Fin n) : ∀ᵐ d ∂P.map X, MemLp (fun e : Fin n → ℝ => e i) 2 (condDistrib E X P d) := by
    let F := fun s : (Fin n → ℝ) × (Fin n → ℝ) => (s.2 i) ^ 2
    have hF : Measurable F := ((measurable_pi_apply i).comp measurable_snd).pow_const 2
    have hFI : Integrable F (P.map fun ω => (X ω, E ω)) :=
      (integrable_map_measure hF.aestronglyMeasurable (hX.prodMk hE).aemeasurable).2
        (he i).integrable_sq
    filter_upwards [hFI.condDistrib_ae_map hX.aemeasurable hE.aemeasurable] with d hd
    exact (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 hd
  have hE₀ (i : Fin n) : ∀ᵐ d ∂P.map X, (∫ e, e i ∂condDistrib E X P d) = 0 :=
    conditional_distribution_integral_eq hX hE (measurable_pi_apply i) measurable_const
      ((he i).integrable one_le_two) (hEC i)
  have hV (i j : Fin n) : ∀ᵐ d ∂P.map X,
      (∫ e, e i * e j ∂condDistrib E X P d) = if i = j then σ₂ (d i) else 0 :=
    conditional_distribution_integral_eq hX hE ((measurable_pi_apply i).mul (measurable_pi_apply j))
      (by split_ifs; exact hS.variance_measurable.comp (measurable_pi_apply i); exact measurable_const)
      (memLp_one_iff_integrable.mp ((he i).mul (he j))) (hVC i j)
  filter_upwards [ae_all_iff.mpr hL2, ae_all_iff.mpr hE₀, ae_all_iff.mpr fun i => ae_all_iff.mpr (hV i)]
    with d hl hm hv
  intro a c D W V A Q
  have hc (i j : Fin n) : cov[fun e => e i, fun e => e j; Q] = V i j := by
    rw [covariance_eq_sub (hl i) (hl j), hm i, zero_mul, sub_zero]
    change (∫ e, e i * e j ∂condDistrib E X P d) = V i j
    rw [hv i j]
    by_cases h : i = j <;> simp [V, h]
  have hV₀ := Ch04.result_4_6_covariance_linear_transformation A hl hc a c
  let R := fun (e : Fin n → ℝ) (j : Fin (p + 1)) => (A *ᵥ e) j
  have hi (j : Fin (p + 1)) : Integrable (fun e => R e j) Q := by
    simp only [R, Matrix.mulVec, dotProduct]
    exact integrable_finsetSum _ fun i _ => ((hl i).integrable one_le_two).const_mul (A j i)
  change cov[fun e => (A *ᵥ ((fun i => m (d i)) + e)) a,
    fun e => (A *ᵥ ((fun i => m (d i)) + e)) c; Q] = _
  have heq (j : Fin (p + 1)) : (fun e => (A *ᵥ ((fun i => m (d i)) + e)) j) =
      fun e => R e j + (A *ᵥ (fun i => m (d i))) j := by
    funext e
    rw [Matrix.mulVec_add, Pi.add_apply, add_comm]
  rw [heq a, heq c, covariance_add_const_left (hi a), covariance_add_const_right (hi c), hV₀]
  have hW : Wᵀ = W := Matrix.diagonal_transpose _
  have hSym : (Dᵀ * W * D)ᵀ = Dᵀ * W * D := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.mul_assoc]
  change ((Dᵀ * W * D)⁻¹ * Dᵀ * W * V * ((Dᵀ * W * D)⁻¹ * Dᵀ * W)ᵀ) a c = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    hSym, Matrix.transpose_transpose, hW]
  simp only [Matrix.mul_assoc]

/-- ECON Result (19.16 exact conditional variance of local polynomial estimator). The closed-form
local linear intercept weight llWeight (used by Theorems 19.1, 19.2, 19.6, 19.8, 19.9, 19.10) is the intercept row
of the weighted least-squares map `(Z'KZ)⁻¹Z'K` of Definition (19.4), including the
singular case where both sides vanish. -/
theorem result_19_16_exact_conditional_variance_local_llWeight {n : ℕ} (K : ℝ → ℝ) (x b : ℝ) (hb : b ≠ 0)
    (X : Fin n → ℝ) (i : Fin n) :
    llWeight K x b X i = localPolynomialWeights 1 K x b X 0 i := by
  let k := fun j : Fin n => K (kernelOffset x b (X j))
  let r := fun j : Fin n => kernelOffset x b (X j)
  let S := fun p : ℕ => ∑ j : Fin n, k j * r j ^ p
  have hX (j : Fin n) : X j - x = b * r j := by
    dsimp only [r, kernelOffset]; field_simp
  let M := (localPolynomialDesign 1 x X)ᵀ *
    Matrix.diagonal (fun j : Fin n => K (kernelOffset x b (X j))) * localPolynomialDesign 1 x X
  have hM (a c : Fin 2) : M a c = b ^ ((a : ℕ) + c) * S ((a : ℕ) + c) := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, localPolynomialDesign, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, S]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hX j]
    simp only [k, r]
    ring
  have h00 := hM 0 0
  have h01 := hM 0 1
  have h10 := hM 1 0
  have h11 := hM 1 1
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, zero_add, add_zero] at h00 h01 h10 h11
  have hdet : M.det = b ^ 2 * (S 0 * S 2 - S 1 ^ 2) := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
  have hW : localPolynomialWeights 1 K x b X 0 i = (M⁻¹ * (localPolynomialDesign 1 x X)ᵀ *
      Matrix.diagonal (fun j : Fin n => K (kernelOffset x b (X j)))) 0 i := rfl
  rw [hW, Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, localPolynomialDesign, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, mul_one]
  have hinv0 : M⁻¹ 0 0 = (M.det)⁻¹ * M 1 1 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']; simp
  have hinv1 : M⁻¹ 0 1 = (M.det)⁻¹ * (-M 0 1) := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']; simp
  rw [hinv0, hinv1, hdet, h11, h01, hX i]
  change k i * (S 2 - r i * S 1) / (S 0 * S 2 - S 1 ^ 2) = _
  by_cases hD : S 0 * S 2 - S 1 ^ 2 = 0
  · simp [hD]
  · field_simp
    ring

/-- ECON Result (19.16 exact conditional variance of local polynomial estimator). The
Nadaraya-Watson weight is the local constant (`p = 0`)
weighted least-squares weight. -/
theorem result_19_16_exact_conditional_variance_local_nwWeight {n : ℕ} (K : ℝ → ℝ) (x b : ℝ)
    (X : Fin n → ℝ) (i : Fin n) :
    nwWeight K x b X i = localPolynomialWeights 0 K x b X 0 i := by
  have hW : localPolynomialWeights 0 K x b X 0 i =
      ((((localPolynomialDesign 0 x X)ᵀ * Matrix.diagonal (fun j : Fin n => K (kernelOffset x b (X j))) *
        localPolynomialDesign 0 x X)⁻¹ * (localPolynomialDesign 0 x X)ᵀ *
      Matrix.diagonal (fun j : Fin n => K (kernelOffset x b (X j))))) 0 i := rfl
  have hM : ((localPolynomialDesign 0 x X)ᵀ * Matrix.diagonal (fun j : Fin n => K (kernelOffset x b (X j))) *
        localPolynomialDesign 0 x X) = Matrix.of fun _ _ => ∑ j : Fin n, K (kernelOffset x b (X j)) := by
    ext a c
    simp [Matrix.mul_apply, localPolynomialDesign, Matrix.diagonal_apply]
  rw [hW, hM, Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_one]
  simp [Ring.inverse_eq_inv', localPolynomialDesign, nwWeight, div_eq_mul_inv, mul_comm]

/-- ECON Result (19.16 exact conditional variance of local polynomial estimator). The conditional
variance of the local linear intercept, computed under
the conditional law of the residual vector given the design, is the explicit weighted-variance
expression used in Theorems 19.2 and 19.6. -/
theorem result_19_16_exact_conditional_variance_local_ll {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (n : ℕ) (K : ℝ → ℝ) (x b : ℝ) (hb : b ≠ 0) :
    let X := fun ω (i : Fin n) => (Z i ω).1
    let E := fun ω (i : Fin n) => (Z i ω).2 - m (X ω i)
    ∀ᵐ d ∂P.map X,
      cov[fun e => llFit K x b d (fun i => m (d i) + e i),
        fun e => llFit K x b d (fun i => m (d i) + e i); condDistrib E X P d] =
      designWeightedVariance (llWeight K x b d) d σ₂ := by
  intro X E
  filter_upwards [result_19_16_exact_conditional_variance_local hS n 1 K x b] with d hd
  have h00 := hd 0 0
  set D := localPolynomialDesign 1 x d
  set W := Matrix.diagonal fun i : Fin n => K (kernelOffset x b (d i))
  set V := Matrix.diagonal fun i : Fin n => σ₂ (d i)
  set A := localPolynomialWeights 1 K x b d with hA
  have hfit : (fun e : Fin n → ℝ => llFit K x b d (fun i => m (d i) + e i)) =
      fun e => (A *ᵥ (fun i => m (d i) + e i)) 0 := by
    funext e
    simp only [llFit, Matrix.mulVec, dotProduct, hA,
      result_19_16_exact_conditional_variance_local_llWeight K x b hb d]
  rw [hfit]
  dsimp only at h00
  rw [h00]
  have hWt : Wᵀ = W := Matrix.diagonal_transpose _
  have hSym : (Dᵀ * W * D)ᵀ = Dᵀ * W * D := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hWt, Matrix.mul_assoc]
  have hAVA : (Dᵀ * W * D)⁻¹ * (Dᵀ * W * V * W * D) * (Dᵀ * W * D)⁻¹ = A * V * Aᵀ := by
    rw [hA]
    change _ = (Dᵀ * W * D)⁻¹ * Dᵀ * W * V * ((Dᵀ * W * D)⁻¹ * Dᵀ * W)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      hSym, Matrix.transpose_transpose, hWt]
    simp only [Matrix.mul_assoc]
  rw [hAVA, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V, designWeightedVariance,
    ← result_19_16_exact_conditional_variance_local_llWeight K x b hb d, hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Hansen_METRICS.Ch19
