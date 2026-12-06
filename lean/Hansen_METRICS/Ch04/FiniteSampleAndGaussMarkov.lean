import Hansen_METRICS.Ch02
import Hansen_METRICS.Ch03
import Hansen_PSE.Ch05
import Hansen_PSE.Ch06
import StatLean.MultipleTesting.ForMathlib.ChiSquared
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.CondVar
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.CondDistrib

/-!
Hansen Econometrics, Chapter 4 (Part A): Finite-Sample OLS, Kinal and Modern Gauss-Markov.

Formalizes Sections 4.2-4.9 of Bruce E. Hansen (2022), *Econometrics*:
* `Assumption4_1`, `Assumption4_2`, `Assumption4_3`
* `result_4_3_sample_mean_expectation`, `result_4_3_sample_mean_variance`
* `result_4_5_ols_error_decomposition`, `theorem_4_1`, `theorem_4_1_random_design`
* `result_4_6_conditional_error_covariance_matrix`, `result_4_6_covariance_linear_transformation`,
  `theorem_4_2`
* `theorem_4_3` (Kinal 1980 exact moment existence), `result_4_7_unconditional_ols_moments`,
  `result_4_7_total_variance_heteroskedastic`
* `cefClass`, `theorem_4_4` (modern Gauss-Markov), `result_4_8_best_linear_unbiased_estimator`
* `result_4_9_ols_moments_correlated_errors`, `glsCoef`, `theorem_4_5` (modern GLS),
  `result_4_9_gls_moments_efficiency`
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal NNReal Topology MatrixOrder

namespace Hansen_METRICS.Ch04

/-! ### Internal π-λ Conditional Expectation Join Helpers (Assumption 4.1) -/

private lemma ae_eq_condExp_comap_pi_of_setIntegral_pi
    {Ω ι β : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → β} (hX : ∀ i : ι, Measurable (fun ω => X ω i))
    {g h : Ω → ℝ} (hg : Integrable g P) (hh : Integrable h P)
    (hh_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] h)
    (hrect : ∀ B : ι → Set β, (∀ i : ι, MeasurableSet (B i)) →
      ∫ ω in X ⁻¹' Set.univ.pi B, h ω ∂P = ∫ ω in X ⁻¹' Set.univ.pi B, g ω ∂P) :
    h =ᵐ[P] P[g | MeasurableSpace.comap X inferInstance] := by
  have hX_meas : Measurable X := measurable_pi_iff.mpr hX
  refine ae_eq_condExp_of_forall_setIntegral_eq hX_meas.comap_le hg
    (fun _ _ _ => hh.integrableOn) ?_ hh_sm.aestronglyMeasurable
  rintro s ⟨E, hE, rfl⟩ _
  let C : Set (Set (ι → β)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun _ : ι => {A : Set β | MeasurableSet A}
  have hgen : MeasurableSpace.pi = MeasurableSpace.generateFrom C := generateFrom_pi.symm
  have hpi : IsPiSystem C := isPiSystem_pi
  have huniv : ∫ ω, h ω ∂P = ∫ ω, g ω ∂P := by
    have hu : X ⁻¹' Set.univ.pi (fun _ => Set.univ) = (Set.univ : Set Ω) := by ext; simp
    have hr := hrect (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    rwa [hu, setIntegral_univ, setIntegral_univ] at hr
  refine MeasurableSpace.induction_on_inter hgen hpi
    (C := fun A _ => ∫ ω in X ⁻¹' A, h ω ∂P = ∫ ω in X ⁻¹' A, g ω ∂P) ?_ ?_ ?_ ?_ E hE
  · simp
  · rintro _ ⟨B, hB, rfl⟩
    exact hrect B (fun i => hB i (Set.mem_univ i))
  · intro A hA ih
    have hAm : MeasurableSet (X ⁻¹' A) := hX_meas hA
    have h1 := integral_add_compl hAm hh
    have h2 := integral_add_compl hAm hg
    have hcompl : X ⁻¹' Aᶜ = (X ⁻¹' A)ᶜ := rfl
    rw [hcompl]
    linarith
  · intro f hdisj hf ih
    have hpre_eq : X ⁻¹' (⋃ m, f m) = ⋃ m, X ⁻¹' f m := preimage_iUnion
    have hdisj' : Pairwise (Disjoint on fun m => X ⁻¹' f m) :=
      fun _ _ hm => (hdisj hm).preimage X
    have hf' : ∀ m, MeasurableSet (X ⁻¹' f m) := fun m => hX_meas (hf m)
    rw [hpre_eq, integral_iUnion hf' hdisj' hh.integrableOn,
      integral_iUnion hf' hdisj' hg.integrableOn]
    exact tsum_congr ih

/-- ECON Result (4.6 conditional error covariance matrix). For an independent sample, adding the other observations' conditioning
coordinates preserves the conditional expectation of one observation. -/
lemma condExp_indep_join
    {Ω ι α β : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → α × β} (hZ_meas : ∀ j : ι, Measurable (Z j)) (hindep : iIndepFun Z P)
    (i : ι) {f : α × β → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω => f (Z i ω)) P) :
    P[fun ω => f (Z i ω) | MeasurableSpace.comap (fun ω j => (Z j ω).2) inferInstance] =ᵐ[P]
      P[fun ω => f (Z i ω) | MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] := by
  let X : Ω → ι → β := fun ω j => (Z j ω).2
  have hX_meas : ∀ j : ι, Measurable (fun ω => X ω j) :=
    fun j => measurable_snd.comp (hZ_meas j)
  have hmXi_le_mX :
      MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance ≤
        MeasurableSpace.comap X inferInstance := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨Function.eval i ⁻¹' A, measurable_pi_apply i hA, rfl⟩
  have hmXi_le : MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance ≤ mΩ :=
    (hX_meas i).comap_le
  set h : Ω → ℝ :=
    P[fun ω => f (Z i ω) | MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance]
  have hh_sm_Xi :
      StronglyMeasurable[MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] h :=
    stronglyMeasurable_condExp
  have hh_sm_X : StronglyMeasurable[MeasurableSpace.comap X inferInstance] h :=
    hh_sm_Xi.mono hmXi_le_mX
  have hh_int : Integrable h P := integrable_condExp
  refine (ae_eq_condExp_comap_pi_of_setIntegral_pi hX_meas hf_int hh_int hh_sm_X ?_).symm
  intro B hB
  let S_i : Set Ω := {ω | X ω i ∈ B i}
  let S_rest : Set Ω := ⋂ j ∈ Finset.univ.erase i, {ω | X ω j ∈ B j}
  have hrect_split : X ⁻¹' Set.univ.pi B = S_i ∩ S_rest := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, S_i, S_rest, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hall => ⟨hall i, fun j _ => hall j⟩,
      fun ⟨hi, hrest⟩ j => if hji : j = i then hji ▸ hi else hrest j hji⟩
  have hSi_mXi :
      MeasurableSet[MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] S_i :=
    ⟨B i, hB i, rfl⟩
  have hSi_meas : MeasurableSet S_i := hmXi_le _ hSi_mXi
  have hdisj : Disjoint ({i} : Finset ι) (Finset.univ.erase i) := by simp
  have hind_split := hindep.indepFun_finset ({i} : Finset ι) (Finset.univ.erase i) hdisj hZ_meas
  let restVal : Ω → (∀ j : Finset.univ.erase i, α × β) := fun ω j => Z j.1 ω
  have hrest_meas : Measurable restVal := measurable_pi_iff.mpr fun j => hZ_meas j.1
  have hind_Zi_rest : IndepFun (Z i) restVal P := by
    have heval : Z i = (fun u : (∀ j : ({i} : Finset ι), α × β) => u ⟨i, by simp⟩) ∘
        (fun ω (j : ({i} : Finset ι)) => Z j.1 ω) := rfl
    rw [heval]
    exact hind_split.comp (measurable_pi_apply _) measurable_id
  let E_rest : Set (∀ j : Finset.univ.erase i, α × β) :=
    Set.univ.pi fun j => Set.univ ×ˢ B j.1
  have hE_rest_meas : MeasurableSet E_rest :=
    MeasurableSet.univ_pi fun j => MeasurableSet.univ.prod (hB j.1)
  have hS_rest_eq : S_rest = restVal ⁻¹' E_rest := by
    ext ω; simp [S_rest, restVal, E_rest, X]
  let indRest : Ω → ℝ := (E_rest.indicator (fun _ => (1 : ℝ))) ∘ restVal
  have hindRest_apply : ∀ ω, indRest ω = S_rest.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [indRest, Function.comp_apply, hS_rest_eq]
    by_cases hω : restVal ω ∈ E_rest <;> simp [hω]
  obtain ⟨h_fn, hh_fn_meas, hh_fn_eq⟩ := hh_sm_Xi.measurable.exists_eq_measurable_comp
  let U_h : (α × β) → ℝ := fun z => (B i).indicator (fun x => h_fn x) z.2
  let U_g : (α × β) → ℝ := fun z => (B i).indicator (fun _ => f z) z.2
  have hUh_meas : Measurable U_h := by
    have : U_h = ((B i).indicator h_fn) ∘ Prod.snd := by
      ext z; by_cases hz : z.2 ∈ B i <;> simp [U_h, hz]
    rw [this]
    exact (hh_fn_meas.indicator (hB i)).comp measurable_snd
  have hUg_meas : Measurable U_g := by
    have : U_g = {z : α × β | z.2 ∈ B i}.indicator f := by
      ext z; by_cases hz : z.2 ∈ B i <;> simp [U_g, hz]
    rw [this]
    exact hf_meas.indicator (measurable_snd (hB i))
  have hUh_comp : (U_h ∘ Z i) = S_i.indicator h := by
    ext ω
    have hω_eq := congr_fun hh_fn_eq ω
    simp only [Function.comp_apply] at hω_eq ⊢
    by_cases hω : X ω i ∈ B i
    · simp [U_h, S_i, X, hω, hω_eq]
    · simp [U_h, S_i, X, hω]
  have hUg_comp : (U_g ∘ Z i) = S_i.indicator (fun ω => f (Z i ω)) := by
    ext ω
    by_cases hω : X ω i ∈ B i <;> simp [U_g, S_i, X, hω]
  have hind_h : IndepFun (S_i.indicator h) indRest P := by
    rw [← hUh_comp]
    exact hind_Zi_rest.comp hUh_meas (measurable_const.indicator hE_rest_meas)
  have hind_g : IndepFun (S_i.indicator (fun ω => f (Z i ω))) indRest P := by
    rw [← hUg_comp]
    exact hind_Zi_rest.comp hUg_meas (measurable_const.indicator hE_rest_meas)
  have hS_rest_meas : MeasurableSet S_rest := hS_rest_eq ▸ hrest_meas hE_rest_meas
  have h_prod_eq : ∀ F : Ω → ℝ, Integrable F P →
      ∫ ω in S_i ∩ S_rest, F ω ∂P = ∫ ω, (S_i.indicator F * indRest) ω ∂P := by
    intro F _
    rw [← integral_indicator (hSi_meas.inter hS_rest_meas)]
    congr 1; ext ω
    rw [Pi.mul_apply, hindRest_apply]
    by_cases h1 : ω ∈ S_i <;> by_cases h2 : ω ∈ S_rest <;> simp [h1, h2]
  have hRest_int : Integrable indRest P :=
    ((integrable_const (1 : ℝ)).indicator hS_rest_meas).congr
      (ae_of_all _ fun ω => (hindRest_apply ω).symm)
  rw [hrect_split, h_prod_eq h hh_int, h_prod_eq _ hf_int,
    hind_h.integral_mul_eq_mul_integral (hh_int.indicator hSi_meas).aestronglyMeasurable
      hRest_int.aestronglyMeasurable,
    hind_g.integral_mul_eq_mul_integral (hf_int.indicator hSi_meas).aestronglyMeasurable
      hRest_int.aestronglyMeasurable,
    integral_indicator hSi_meas, integral_indicator hSi_meas,
    setIntegral_condExp hmXi_le hf_int hSi_mXi]

/-- ECON Result (4.6 conditional error covariance matrix). Products of residuals from distinct independent observations have zero
conditional expectation given all conditioning coordinates when the first residual is centered. -/
lemma condExp_mul_indep_join_eq_zero
    {Ω ι α β : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → α × β} (hZ_meas : ∀ m : ι, Measurable (Z m)) (hindep : iIndepFun Z P)
    {i j : ι} (hij : i ≠ j) {f₁ f₂ : α × β → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_int : Integrable (fun ω => f₁ (Z i ω)) P)
    (hf₂_int : Integrable (fun ω => f₂ (Z j ω)) P)
    (hf₁_ce : P[fun ω => f₁ (Z i ω) | MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance]
      =ᵐ[P] 0) :
    P[fun ω => f₁ (Z i ω) * f₂ (Z j ω) |
      MeasurableSpace.comap (fun ω m => (Z m ω).2) inferInstance] =ᵐ[P] 0 := by
  let X : Ω → ι → β := fun ω m => (Z m ω).2
  have hX_meas : ∀ m : ι, Measurable (fun ω => X ω m) :=
    fun m => measurable_snd.comp (hZ_meas m)
  have hmXi_le : MeasurableSpace.comap (fun ω => X ω i) inferInstance ≤ mΩ :=
    (hX_meas i).comap_le
  have hind_ij : IndepFun (fun ω => f₁ (Z i ω)) (fun ω => f₂ (Z j ω)) P :=
    (hindep.indepFun hij).comp hf₁_meas hf₂_meas
  have hprod_int : Integrable (fun ω => f₁ (Z i ω) * f₂ (Z j ω)) P :=
    hind_ij.integrable_mul hf₁_int hf₂_int
  refine (ae_eq_condExp_comap_pi_of_setIntegral_pi hX_meas hprod_int (integrable_zero _ _ _)
    stronglyMeasurable_zero ?_).symm
  intro B hB
  simp only [Pi.zero_apply, integral_zero]
  let S_i : Set Ω := {ω | X ω i ∈ B i}
  let S_rest : Set Ω := ⋂ m ∈ Finset.univ.erase i, {ω | X ω m ∈ B m}
  have hrect_split : X ⁻¹' Set.univ.pi B = S_i ∩ S_rest := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, S_i, S_rest, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hall => ⟨hall i, fun m _ => hall m⟩,
      fun ⟨hi, hr⟩ m => if hmi : m = i then hmi ▸ hi else hr m hmi⟩
  have hSi_mXi :
      MeasurableSet[MeasurableSpace.comap (fun ω => X ω i) inferInstance] S_i :=
    ⟨B i, hB i, rfl⟩
  have hSi_meas : MeasurableSet S_i := hmXi_le _ hSi_mXi
  have hdisj : Disjoint ({i} : Finset ι) (Finset.univ.erase i) := by simp
  have hind_split := hindep.indepFun_finset ({i} : Finset ι) (Finset.univ.erase i) hdisj hZ_meas
  let restVal : Ω → (∀ m : Finset.univ.erase i, α × β) := fun ω m => Z m.1 ω
  have hrest_meas : Measurable restVal := measurable_pi_iff.mpr fun m => hZ_meas m.1
  have hind_Zi_rest : IndepFun (Z i) restVal P := by
    have heval : Z i = (fun u : (∀ m : ({i} : Finset ι), α × β) => u ⟨i, by simp⟩) ∘
        (fun ω (m : ({i} : Finset ι)) => Z m.1 ω) := rfl
    rw [heval]
    exact hind_split.comp (measurable_pi_apply _) measurable_id
  let E_rest : Set (∀ m : Finset.univ.erase i, α × β) :=
    Set.univ.pi fun m => Set.univ ×ˢ B m.1
  have hE_rest_meas : MeasurableSet E_rest :=
    MeasurableSet.univ_pi fun m => MeasurableSet.univ.prod (hB m.1)
  have hS_rest_eq : S_rest = restVal ⁻¹' E_rest := by
    ext ω; simp [S_rest, restVal, E_rest, X]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let jSub : Finset.univ.erase i := ⟨j, hj_mem⟩
  let V_rest : (∀ m : Finset.univ.erase i, α × β) → ℝ :=
    E_rest.indicator (fun u => f₂ (u jSub))
  have hV_rest_meas : Measurable V_rest :=
    (hf₂_meas.comp (measurable_pi_apply jSub)).indicator hE_rest_meas
  let U_i : (α × β) → ℝ := {z : α × β | z.2 ∈ B i}.indicator f₁
  have hUi_meas : Measurable U_i := hf₁_meas.indicator (measurable_snd (hB i))
  have hUi_comp : (U_i ∘ Z i) = S_i.indicator (fun ω => f₁ (Z i ω)) := by
    ext ω; by_cases hω : X ω i ∈ B i <;> simp [U_i, S_i, X, hω]
  have hV_comp : (V_rest ∘ restVal) = S_rest.indicator (fun ω => f₂ (Z j ω)) := by
    ext ω
    simp only [Function.comp_apply, V_rest, hS_rest_eq, jSub]
    by_cases hω : restVal ω ∈ E_rest <;> simp [hω, restVal]
  have hind_prod :
      IndepFun (S_i.indicator (fun ω => f₁ (Z i ω)))
        (S_rest.indicator (fun ω => f₂ (Z j ω))) P := by
    rw [← hUi_comp, ← hV_comp]
    exact hind_Zi_rest.comp hUi_meas hV_rest_meas
  have hS_rest_meas : MeasurableSet S_rest := hS_rest_eq ▸ hrest_meas hE_rest_meas
  have h_rewrite : ∫ ω in S_i ∩ S_rest, f₁ (Z i ω) * f₂ (Z j ω) ∂P =
      ∫ ω, (S_i.indicator (fun ω' => f₁ (Z i ω')) *
        S_rest.indicator (fun ω' => f₂ (Z j ω'))) ω ∂P := by
    rw [← integral_indicator (hSi_meas.inter hS_rest_meas)]
    congr 1; ext ω
    rw [Pi.mul_apply]
    by_cases h1 : ω ∈ S_i <;> by_cases h2 : ω ∈ S_rest <;> simp [h1, h2]
  have hzero_i : ∫ ω, S_i.indicator (fun ω' => f₁ (Z i ω')) ω ∂P = 0 := by
    rw [integral_indicator hSi_meas, ← setIntegral_condExp hmXi_le hf₁_int hSi_mXi]
    have hae0 : ∀ᵐ ω ∂P.restrict S_i,
        P[fun ω' => f₁ (Z i ω') |
          MeasurableSpace.comap (fun ω' => X ω' i) inferInstance] ω = 0 :=
      ae_restrict_of_ae hf₁_ce
    rw [integral_congr_ae hae0, integral_zero]
  rw [hrect_split, h_rewrite,
    hind_prod.integral_mul_eq_mul_integral (hf₁_int.indicator hSi_meas).aestronglyMeasurable
      (hf₂_int.indicator hS_rest_meas).aestronglyMeasurable,
    hzero_i, zero_mul]

/-! ### Assumption 4.1 (Section 4.2) -/

/-- ECON Assumption 4.1.
Independent and identically distributed observation pairs `Z i : Ω → ℝ × (Fin k → ℝ)` (`i : Fin n`),
combining Borel measurability, mutual independence (`iIndepFun Z P`), and identical marginal
distributions (`IdentDistrib (Z i) (Z 0) P P`). -/
structure Assumption4_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ} [NeZero n]
    (Z : Fin n → Ω → ℝ × (Fin k → ℝ)) : Prop where
  measurable : ∀ i : Fin n, Measurable (Z i)
  indep : iIndepFun Z P
  identDistrib : ∀ i : Fin n, IdentDistrib (Z i) (Z 0) P P

/-! ### Sample Mean Moments (Section 4.3) -/

/-- ECON Result (4.3 sample mean expectation).
Unbiasedness of the sample mean: if `0 < n`, each `Y i` is integrable, and `∫ Y i ∂P = μ` for all
`i : Fin n` (without needing independence), then `∫ ω, (n : ℝ)⁻¹ * ∑ i, Y i ω ∂P = μ`. -/
theorem result_4_3_sample_mean_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ} {μ : ℝ}
    (hint : ∀ i : Fin n, Integrable (Y i) P)
    (hmean : ∀ i : Fin n, (∫ ω, Y i ω ∂P) = μ) :
    (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ∂P) = μ :=
  Hansen_PSE.Ch06.theorem_6_1 P hn hint hmean

/-- ECON Result (4.3 sample mean variance).
Variance of the sample mean under pairwise-independent `L²(P)` observations with common variance
`σ2`: `Var[fun ω => (n : ℝ)⁻¹ * ∑ i, Y i ω; P] = σ2 / n`. -/
theorem result_4_3_sample_mean_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hL2 : ∀ i : Fin n, MemLp (Y i) 2 P)
    (hvar : ∀ i : Fin n, Var[Y i; P] = σ2)
    (hind : Pairwise fun i j : Fin n => IndepFun (Y i) (Y j) P) :
    Var[fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω; P] = σ2 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun ω : Ω => ((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, Y i ω) = 0 := by ext; simp
    rw [h0, Nat.cast_zero, div_zero]
    exact variance_zero P
  · exact Hansen_PSE.Ch06.theorem_6_3_pairwise P hn hind hL2 hvar

/-- ECON Result (4.3 sample mean variance).
Uncorrelated version: pairwise zero covariance `cov[Y i, Y j; P] = 0` (`i ≠ j`) replaces pairwise
independence (PSE Theorem 6.3). -/
theorem result_4_3_sample_mean_variance_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hL2 : ∀ i : Fin n, MemLp (Y i) 2 P)
    (hvar : ∀ i : Fin n, Var[Y i; P] = σ2)
    (hcov : Pairwise fun i j : Fin n => cov[Y i, Y j; P] = 0) :
    Var[fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω; P] = σ2 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun ω : Ω => ((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, Y i ω) = 0 := by ext; simp
    rw [h0, Nat.cast_zero, div_zero]
    exact variance_zero P
  · exact Hansen_PSE.Ch06.theorem_6_3_uncorrelated P hn hcov hL2 hvar

/-! ### Assumptions 4.2 and 4.3 (Section 4.4) -/

/-- ECON Assumption 4.2.
Linear regression model `(Y, X)` with parameter `β : Fin k → ℝ`: `X` is measurable, `Y ∈ L²(P)`,
each coordinate `X · j ∈ L²(P)`, the linear conditional expectation restriction
`P[Y - ∑ j, X · j * β j | σ(X)] =ᵐ[P] 0` holds, and the population design matrix
`Q_{XX} = 𝔼[X X']` is positive definite. -/
structure Assumption4_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ}
    (Y : Ω → ℝ) (X : Ω → Fin k → ℝ) (β : Fin k → ℝ) : Prop where
  measurable_X : Measurable X
  memLp_Y : MemLp Y 2 P
  memLp_X : ∀ j : Fin k, MemLp (fun ω => X ω j) 2 P
  condExp_err_zero :
    P[fun ω => Y ω - ∑ j : Fin k, X ω j * β j | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0
  posDef_gram : (Matrix.of fun a b : Fin k => ∫ ω, X ω a * X ω b ∂P).PosDef

/-- ECON Assumption 4.3.
Homoskedastic linear regression model: `Assumption 4.2` together with constant conditional error
variance `condVar (σ(X)) (Y - ∑ j, X · j * β j) P =ᵐ[P] fun _ => σ2`. -/
structure Assumption4_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ}
    (Y : Ω → ℝ) (X : Ω → Fin k → ℝ) (β : Fin k → ℝ) (σ2 : ℝ) : Prop
    extends Assumption4_2 P Y X β where
  condVar_eq :
    condVar (MeasurableSpace.comap X inferInstance)
      (fun ω => Y ω - ∑ j : Fin k, X ω j * β j) P =ᵐ[P] fun _ => σ2

/-- The homoskedastic regression assumptions give a constant conditional second
moment of the error, since the conditional mean of the error vanishes. -/
theorem Assumption4_3.condExp_error_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {Y : Ω → ℝ} {X : Ω → Fin k → ℝ} {β : Fin k → ℝ} {σ2 : ℝ}
    (h : Assumption4_3 P Y X β σ2) :
    P[fun ω => (Y ω - ∑ j, X ω j * β j)^2 | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun _ => σ2 := by
  let e := fun ω => Y ω - ∑ j, X ω j * β j
  have he : MemLp e 2 P :=
    h.memLp_Y.sub (memLp_finsetSum _ fun j _ => (h.memLp_X j).mul_const (β j))
  have hvar := condVar_ae_eq_condExp_sq_sub_sq_condExp h.measurable_X.comap_le he
  filter_upwards [hvar, h.condVar_eq, h.condExp_err_zero] with ω h₁ h₂ h₃
  change P[e | MeasurableSpace.comap X inferInstance] ω = 0 at h₃
  rw [show e ^ 2 = (fun ω => (Y ω - ∑ j, X ω j * β j) ^ 2) from rfl] at h₁
  simpa [e, Pi.sub_apply, Pi.pow_apply, h₂, h₃] using h₁.symm

private lemma posDef_gram_of_rank_eq {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : X.rank = k) : (Xᵀ * X).PosDef :=
  (Ch03.posDef_transpose_mul_self_iff_rank X).mpr (by simpa using hX)

/-! ### OLS Error Decomposition (Section 4.5) -/

/-- ECON Result (4.5 OLS error decomposition).
Under full column rank `X.rank = k`, substituting `Y = X *ᵥ β + e` into `olsCoef` gives
`olsCoef X (X *ᵥ β + e) = β + (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)` (4.6). -/
theorem result_4_5_ols_error_decomposition {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (β : Fin k → ℝ) (e : Fin n → ℝ) :
    Ch03.olsCoef X (X *ᵥ β + e) = β + (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) :=
  Ch03.olsCoef_linear_model (posDef_gram_of_rank_eq hX) β e

/-! ### Theorem 4.1, Conditional Unbiasedness of OLS (Section 4.5) -/

private lemma olsCoef_apply_eq_sum {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) (j : Fin k) :
    Ch03.olsCoef X y j = ∑ i : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j i * y i := by
  rw [Ch03.olsCoef, Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct]

private lemma integrable_olsCoef_coord {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {Q : Measure (Fin n → ℝ)} (hint : ∀ i : Fin n, Integrable (fun y => y i) Q) (j : Fin k) :
    Integrable (fun y => Ch03.olsCoef X y j) Q := by
  have hlin : (fun y : Fin n → ℝ => Ch03.olsCoef X y j) =
      fun y => ∑ i : Fin n, ((Xᵀ * X)⁻¹ * Xᵀ) j i * y i :=
    funext fun y => olsCoef_apply_eq_sum X y j
  rw [hlin]
  exact integrable_finsetSum Finset.univ fun i _ => (hint i).const_mul _

private lemma eval_integral_pi_real {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : α → ι → ℝ} (hf : ∀ j : ι, Integrable (fun x => f x j) μ) (j : ι) :
    (∫ x, f x ∂μ) j = ∫ x, f x j ∂μ := by
  have hf_pi : Integrable f μ := integrable_pi_iff.mpr hf
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).integral_comp_comm hf_pi).symm

/-- ECON Theorem 4.1.
Fixed-design conditional unbiasedness of OLS: if `X.rank = k`, `Q` is a probability measure on
`Fin n → ℝ` with integrable coordinates, and `∫ y, y i ∂Q = (X *ᵥ β) i` for all `i : Fin n`, then
`Ch03.olsCoef X` has mean `β` under `Q` (`∫ y, Ch03.olsCoef X y ∂Q = β`, (4.7)). -/
theorem theorem_4_1 {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q] {β : Fin k → ℝ}
    (hint : ∀ i : Fin n, Integrable (fun y => y i) Q)
    (hmean : ∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ β) i) :
    (∫ y, Ch03.olsCoef X y ∂Q) = β := by
  let A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hXpd := posDef_gram_of_rank_eq hX
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  have hcoord_int : ∀ j : Fin k, Integrable (fun y => Ch03.olsCoef X y j) Q :=
    integrable_olsCoef_coord X hint
  ext j
  rw [eval_integral_pi_real hcoord_int j]
  have hlin : (fun y : Fin n → ℝ => Ch03.olsCoef X y j) =
      fun y => ∑ i : Fin n, A j i * y i :=
    funext fun y => olsCoef_apply_eq_sum X y j
  rw [hlin, integral_finsetSum Finset.univ fun i _ => (hint i).const_mul (A j i)]
  simp_rw [integral_const_mul, hmean]
  change (A *ᵥ (X *ᵥ β)) j = β j
  rw [Matrix.mulVec_mulVec]
  have hAX : A * X = 1 := by
    dsimp [A]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hudet]
  rw [hAX, Matrix.one_mulVec]

private lemma condExp_identDistrib_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Z₁ Z₂ : Ω → ℝ × (Fin k → ℝ)}
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hid : IdentDistrib Z₁ Z₂ P P)
    {f : ℝ × (Fin k → ℝ) → ℝ} (hf : Measurable f)
    {g : (Fin k → ℝ) → ℝ} (hg : Measurable g)
    (hf₂_int : Integrable (fun ω => f (Z₂ ω)) P)
    (hg₂_int : Integrable (fun ω => g (Z₂ ω).2) P)
    (hce₂ : P[fun ω => f (Z₂ ω) | MeasurableSpace.comap (fun ω => (Z₂ ω).2) inferInstance] =ᵐ[P]
      fun ω => g (Z₂ ω).2) :
    P[fun ω => f (Z₁ ω) | MeasurableSpace.comap (fun ω => (Z₁ ω).2) inferInstance] =ᵐ[P]
      fun ω => g (Z₁ ω).2 := by
  have hf₁_int : Integrable (fun ω => f (Z₁ ω)) P := (hid.symm.comp hf).integrable_snd hf₂_int
  have hg₁_int : Integrable (fun ω => g (Z₁ ω).2) P :=
    (hid.symm.comp (hg.comp measurable_snd)).integrable_snd hg₂_int
  have hX₁ : Measurable (fun ω => (Z₁ ω).2) := measurable_snd.comp hZ₁
  have hX₂ : Measurable (fun ω => (Z₂ ω).2) := measurable_snd.comp hZ₂
  have hsm₁ : StronglyMeasurable[MeasurableSpace.comap (fun ω => (Z₁ ω).2) inferInstance]
      (fun ω => g (Z₁ ω).2) :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX₁.comap_le hf₁_int
    (fun _ _ _ => hg₁_int.integrableOn) ?_ hsm₁.aestronglyMeasurable).symm
  rintro s ⟨B, hB, rfl⟩ _
  let φ_g : ℝ × (Fin k → ℝ) → ℝ := fun z => B.indicator g z.2
  let φ_f : ℝ × (Fin k → ℝ) → ℝ := fun z => {u : ℝ × (Fin k → ℝ) | u.2 ∈ B}.indicator f z
  have hφg_meas : Measurable φ_g := (hg.indicator hB).comp measurable_snd
  have hφf_meas : Measurable φ_f := hf.indicator (measurable_snd hB)
  have h1 : ∫ ω in (fun ω' => (Z₁ ω').2) ⁻¹' B, g (Z₁ ω).2 ∂P = ∫ ω, (φ_g ∘ Z₁) ω ∂P := by
    rw [← integral_indicator (hX₁ hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : (Z₁ ω).2 ∈ B <;> simp [φ_g, hω]
  have h2 : ∫ ω in (fun ω' => (Z₂ ω').2) ⁻¹' B, g (Z₂ ω).2 ∂P = ∫ ω, (φ_g ∘ Z₂) ω ∂P := by
    rw [← integral_indicator (hX₂ hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : (Z₂ ω).2 ∈ B <;> simp [φ_g, hω]
  have h3 : ∫ ω in (fun ω' => (Z₁ ω').2) ⁻¹' B, f (Z₁ ω) ∂P = ∫ ω, (φ_f ∘ Z₁) ω ∂P := by
    rw [← integral_indicator (hX₁ hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : (Z₁ ω).2 ∈ B <;> simp [φ_f, hω]
  have h4 : ∫ ω in (fun ω' => (Z₂ ω').2) ⁻¹' B, f (Z₂ ω) ∂P = ∫ ω, (φ_f ∘ Z₂) ω ∂P := by
    rw [← integral_indicator (hX₂ hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : (Z₂ ω).2 ∈ B <;> simp [φ_f, hω]
  have hset₂ : ∫ ω in (fun ω' => (Z₂ ω').2) ⁻¹' B, g (Z₂ ω).2 ∂P =
      ∫ ω in (fun ω' => (Z₂ ω').2) ⁻¹' B, f (Z₂ ω) ∂P := by
    rw [← integral_congr_ae (ae_restrict_of_ae hce₂)]
    exact setIntegral_condExp hX₂.comap_le hf₂_int ⟨B, hB, rfl⟩
  rw [h1, (hid.comp hφg_meas).integral_eq, ← h2, hset₂, h4,
    ← (hid.comp hφf_meas).integral_eq, ← h3]

/-- ECON Theorem 4.1.
Random-design form of Theorem 4.1 via `condDistrib`: under `Assumption 4.1`, `Assumption 4.2`
for `(Y_0, X_0)`, and almost-sure full column rank `∀ᵐ ω ∂P, (Xmat ω).rank = k`, OLS is
conditionally unbiased under `condDistrib Yvec Xmat P x` for `(P.map Xmat)`-a.e. design `x`. -/
theorem theorem_4_1_random_design
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} [NeZero n] {Z : Fin n → Ω → ℝ × (Fin k → ℝ)} {β : Fin k → ℝ}
    (h41 : Assumption4_1 P Z)
    (h42 : Assumption4_2 P (fun ω => (Z 0 ω).1) (fun ω => (Z 0 ω).2) β)
    (hrank : ∀ᵐ ω ∂P, (Matrix.of fun i j => (Z i ω).2 j).rank = k) :
    let Xmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i j => (Z i ω).2 j
    let Yvec : Ω → Fin n → ℝ := fun ω i => (Z i ω).1
    ∀ᵐ x ∂(P.map Xmat), (∫ y, Ch03.olsCoef x y ∂(condDistrib Yvec Xmat P x)) = β := by
  intro Xmat Yvec
  let Xrow : Ω → Fin n → Fin k → ℝ := fun ω i => (Z i ω).2
  have hXrow_meas : Measurable Xrow :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (h41.measurable i)
  have hof_meas : Measurable (Matrix.of : (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hof_symm_meas :
      Measurable (Matrix.of.symm : Matrix (Fin n) (Fin k) ℝ → (Fin n → Fin k → ℝ)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hXmat_meas : Measurable Xmat := hof_meas.comp hXrow_meas
  have hYvec_meas : Measurable Yvec :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (h41.measurable i)
  have hcomap_eq : MeasurableSpace.comap Xmat inferInstance =
      MeasurableSpace.comap Xrow inferInstance := by
    ext s; constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨Matrix.of ⁻¹' A, hof_meas hA, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Matrix.of.symm ⁻¹' B, hof_symm_meas hB, rfl⟩
  let f_err : ℝ × (Fin k → ℝ) → ℝ := fun z => z.1 - ∑ j : Fin k, z.2 j * β j
  have hferr_meas : Measurable f_err := by dsimp [f_err]; fun_prop
  have he0_L2 : MemLp (fun ω => f_err (Z 0 ω)) 2 P :=
    h42.memLp_Y.sub (memLp_finsetSum Finset.univ fun j _ => (h42.memLp_X j).mul_const (β j))
  have he0_int : Integrable (fun ω => f_err (Z 0 ω)) P := he0_L2.integrable one_le_two
  have hYi_int : ∀ i : Fin n, Integrable (fun ω => Yvec ω i) P := fun i =>
    ((h41.identDistrib i).symm.comp measurable_fst).integrable_snd
      (h42.memLp_Y.integrable one_le_two)
  have he_ce : ∀ i : Fin n,
      P[fun ω => f_err (Z i ω) | MeasurableSpace.comap Xmat inferInstance] =ᵐ[P] 0 := by
    intro i
    have hci : P[fun ω => f_err (Z i ω) |
        MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] =ᵐ[P] 0 :=
      condExp_identDistrib_pair (h41.measurable i) (h41.measurable 0) (h41.identDistrib i)
        hferr_meas measurable_const he0_int (integrable_zero _ _ _) h42.condExp_err_zero
    have hjoin := condExp_indep_join h41.measurable h41.indep i hferr_meas
      (((h41.identDistrib i).symm.comp hferr_meas).integrable_snd he0_int)
    rw [hcomap_eq]
    exact hjoin.trans hci
  have hY_ce : ∀ i : Fin n,
      P[fun ω => Yvec ω i | MeasurableSpace.comap Xmat inferInstance] =ᵐ[P]
        fun ω => (Xmat ω *ᵥ β) i := by
    intro i
    have hXi_int : Integrable (fun ω => (Xmat ω *ᵥ β) i) P := by
      have : (fun ω => (Xmat ω *ᵥ β) i) = fun ω => ∑ j : Fin k, (Z i ω).2 j * β j := by
        ext ω; simp [Xmat, Matrix.mulVec, dotProduct]
      rw [this]
      exact integrable_finsetSum Finset.univ fun j _ =>
        (((h41.identDistrib i).symm.comp
          ((measurable_pi_apply j).comp measurable_snd)).integrable_snd
          ((h42.memLp_X j).integrable one_le_two)).mul_const (β j)
    have hlin_meas : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => (x *ᵥ β) i) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    have hXi_sm : StronglyMeasurable[MeasurableSpace.comap Xmat inferInstance]
        (fun ω => (Xmat ω *ᵥ β) i) :=
      (hlin_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hX_self : P[fun ω => (Xmat ω *ᵥ β) i | MeasurableSpace.comap Xmat inferInstance] =
        fun ω => (Xmat ω *ᵥ β) i :=
      condExp_of_stronglyMeasurable hXmat_meas.comap_le hXi_sm hXi_int
    have hdecomp : (fun ω => Yvec ω i) =
        (f_err ∘ Z i) + (fun ω => (Xmat ω *ᵥ β) i) := by
      ext ω; simp [Yvec, f_err, Xmat, Matrix.mulVec, dotProduct]
    rw [hdecomp]
    filter_upwards [condExp_add
      (((h41.identDistrib i).symm.comp hferr_meas).integrable_snd he0_int)
      hXi_int (MeasurableSpace.comap Xmat inferInstance), he_ce i] with ω hadd h0
    simp only [Pi.add_apply, Pi.zero_apply] at hadd h0
    rw [hadd]
    change P[fun ω' => f_err (Z i ω') | MeasurableSpace.comap Xmat inferInstance] ω +
      P[fun ω' => (Xmat ω' *ᵥ β) i | MeasurableSpace.comap Xmat inferInstance] ω = _
    rw [h0, hX_self, zero_add]
  have hcd_int : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), Integrable (fun y : Fin n → ℝ => y i) (condDistrib Yvec Xmat P x) := by
    intro i
    let proj_i : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ := fun p => p.2 i
    have hproj_meas : Measurable proj_i := by dsimp [proj_i]; fun_prop
    have hf_map : Integrable proj_i (P.map fun ω => (Xmat ω, Yvec ω)) :=
      (integrable_map_measure hproj_meas.aestronglyMeasurable
        (hXmat_meas.prodMk hYvec_meas).aemeasurable).mpr (hYi_int i)
    exact hf_map.condDistrib_ae_map hXmat_meas.aemeasurable hYvec_meas.aemeasurable
  have hcd_mean : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), (∫ y, y i ∂(condDistrib Yvec Xmat P x)) = (x *ᵥ β) i := by
    intro i
    have hbridge := condExp_ae_eq_integral_condDistrib hXmat_meas hYvec_meas.aemeasurable
      (measurable_pi_apply i).stronglyMeasurable (hYi_int i)
    have hae_P : ∀ᵐ ω ∂P, (∫ y, y i ∂(condDistrib Yvec Xmat P (Xmat ω))) = (Xmat ω *ᵥ β) i := by
      filter_upwards [hbridge.symm, hY_ce i] with ω h1 h2
      exact h1.trans h2
    have hmeas_set : MeasurableSet
        {x : Matrix (Fin n) (Fin k) ℝ | (∫ y, y i ∂(condDistrib Yvec Xmat P x)) = (x *ᵥ β) i} := by
      let proj_i : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ := fun p => p.2 i
      have hproj_sm : StronglyMeasurable proj_i := (by dsimp [proj_i]; fun_prop : Measurable proj_i).stronglyMeasurable
      have hm1 : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ =>
          ∫ y, proj_i (x, y) ∂(condDistrib Yvec Xmat P x)) :=
        (StronglyMeasurable.integral_condDistrib hproj_sm).measurable
      have hm2 : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => (x *ᵥ β) i) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact measurableSet_eq_fun hm1 hm2
    exact (ae_map_iff hXmat_meas.aemeasurable hmeas_set).mpr hae_P
  have hrank_map : ∀ᵐ x ∂(P.map Xmat), x.rank = k := by
    have hdet_eq : ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k ↔ (xᵀ * x).PosDef :=
      fun x => ⟨posDef_gram_of_rank_eq, fun h => by
        simpa using (Ch03.posDef_transpose_mul_self_iff_rank x).mp h⟩
    have hpsd_det : ∀ x : Matrix (Fin n) (Fin k) ℝ, (xᵀ * x).PosDef ↔ (xᵀ * x).det ≠ 0 := by
      intro x
      constructor
      · exact fun h => h.det_pos.ne'
      · intro hne
        have hu : IsUnit (xᵀ * x) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
        have hinj : Function.Injective x.mulVec := by
          intro u v huv
          have hsub : (xᵀ * x) *ᵥ (u - v) = 0 := by
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self, Matrix.mulVec_zero]
          have hd : IsUnit (xᵀ * x).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
          have h0 : u - v = 0 := by
            calc u - v = 1 *ᵥ (u - v) := (Matrix.one_mulVec _).symm
              _ = ((xᵀ * x)⁻¹ * (xᵀ * x)) *ᵥ (u - v) := by rw [Matrix.nonsing_inv_mul _ hd]
              _ = (xᵀ * x)⁻¹ *ᵥ ((xᵀ * x) *ᵥ (u - v)) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hsub, Matrix.mulVec_zero]
          exact sub_eq_zero.mp h0
        exact (Ch03.posDef_transpose_mul_self_iff x).mpr hinj
    have hmeas_rank : MeasurableSet {x : Matrix (Fin n) (Fin k) ℝ | x.rank = k} := by
      have heq_set : {x : Matrix (Fin n) (Fin k) ℝ | x.rank = k} =
          {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).det ≠ 0} := by
        ext x; simp [hdet_eq, hpsd_det]
      rw [heq_set]
      have hcont : Continuous (fun x : Matrix (Fin n) (Fin k) ℝ => (xᵀ * x).det) := by
        fun_prop
      exact (isOpen_ne.preimage hcont).measurableSet
    exact (ae_map_iff hXmat_meas.aemeasurable hmeas_rank).mpr hrank
  filter_upwards [hrank_map, ae_all_iff.mpr hcd_int, ae_all_iff.mpr hcd_mean] with x hx hint_x hm_x
  exact theorem_4_1 hx hint_x hm_x

/-- ECON Theorem 4.1.
Random-design conditional unbiasedness under strict exogeneity alone: if `Xmat`, `Yvec` are
measurable, each `Yvec · i` is integrable, `P[Yvec · i | σ(Xmat)] =ᵐ[P] (Xmat · *ᵥ β) i` for every
`i` (that is, `𝔼[Y | X] = Xβ`), and `Xmat` has full column rank a.s., then OLS is conditionally
unbiased under `condDistrib Yvec Xmat P x` for `(P.map Xmat)`-a.e. `x`. No independence, identical
distribution, second moment or `Q_XX > 0` is needed. -/
theorem theorem_4_1_random_design_strictExog
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} {Xmat : Ω → Matrix (Fin n) (Fin k) ℝ} {Yvec : Ω → Fin n → ℝ} {β : Fin k → ℝ}
    (hXmat_meas : Measurable Xmat) (hYvec_meas : Measurable Yvec)
    (hYi_int : ∀ i : Fin n, Integrable (fun ω => Yvec ω i) P)
    (hY_ce : ∀ i : Fin n,
      P[fun ω => Yvec ω i | MeasurableSpace.comap Xmat inferInstance] =ᵐ[P]
        fun ω => (Xmat ω *ᵥ β) i)
    (hrank : ∀ᵐ ω ∂P, (Xmat ω).rank = k) :
    ∀ᵐ x ∂(P.map Xmat), (∫ y, Ch03.olsCoef x y ∂(condDistrib Yvec Xmat P x)) = β := by
  have hcd_int : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), Integrable (fun y : Fin n → ℝ => y i) (condDistrib Yvec Xmat P x) := by
    intro i
    let proj_i : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ := fun p => p.2 i
    have hproj_meas : Measurable proj_i := by dsimp [proj_i]; fun_prop
    have hf_map : Integrable proj_i (P.map fun ω => (Xmat ω, Yvec ω)) :=
      (integrable_map_measure hproj_meas.aestronglyMeasurable
        (hXmat_meas.prodMk hYvec_meas).aemeasurable).mpr (hYi_int i)
    exact hf_map.condDistrib_ae_map hXmat_meas.aemeasurable hYvec_meas.aemeasurable
  have hcd_mean : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), (∫ y, y i ∂(condDistrib Yvec Xmat P x)) = (x *ᵥ β) i := by
    intro i
    have hbridge := condExp_ae_eq_integral_condDistrib hXmat_meas hYvec_meas.aemeasurable
      (measurable_pi_apply i).stronglyMeasurable (hYi_int i)
    have hae_P : ∀ᵐ ω ∂P, (∫ y, y i ∂(condDistrib Yvec Xmat P (Xmat ω))) = (Xmat ω *ᵥ β) i := by
      filter_upwards [hbridge.symm, hY_ce i] with ω h1 h2
      exact h1.trans h2
    have hmeas_set : MeasurableSet
        {x : Matrix (Fin n) (Fin k) ℝ | (∫ y, y i ∂(condDistrib Yvec Xmat P x)) = (x *ᵥ β) i} := by
      let proj_i : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ := fun p => p.2 i
      have hproj_sm : StronglyMeasurable proj_i :=
        (by dsimp [proj_i]; fun_prop : Measurable proj_i).stronglyMeasurable
      have hm1 : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ =>
          ∫ y, proj_i (x, y) ∂(condDistrib Yvec Xmat P x)) :=
        (StronglyMeasurable.integral_condDistrib hproj_sm).measurable
      have hm2 : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => (x *ᵥ β) i) := by
        simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact measurableSet_eq_fun hm1 hm2
    exact (ae_map_iff hXmat_meas.aemeasurable hmeas_set).mpr hae_P
  have hrank_map : ∀ᵐ x ∂(P.map Xmat), x.rank = k := by
    have hdet_eq : ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k ↔ (xᵀ * x).PosDef :=
      fun x => ⟨fun h => (Ch03.posDef_transpose_mul_self_iff_rank x).mpr (by simpa using h),
        fun h => by simpa using (Ch03.posDef_transpose_mul_self_iff_rank x).mp h⟩
    have hpsd_det : ∀ x : Matrix (Fin n) (Fin k) ℝ, (xᵀ * x).PosDef ↔ (xᵀ * x).det ≠ 0 := by
      intro x
      constructor
      · exact fun h => h.det_pos.ne'
      · intro hne
        have hu : IsUnit (xᵀ * x) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
        have hinj : Function.Injective x.mulVec := by
          intro u v huv
          have hsub : (xᵀ * x) *ᵥ (u - v) = 0 := by
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self, Matrix.mulVec_zero]
          have hd : IsUnit (xᵀ * x).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
          have h0 : u - v = 0 := by
            calc u - v = 1 *ᵥ (u - v) := (Matrix.one_mulVec _).symm
              _ = ((xᵀ * x)⁻¹ * (xᵀ * x)) *ᵥ (u - v) := by rw [Matrix.nonsing_inv_mul _ hd]
              _ = (xᵀ * x)⁻¹ *ᵥ ((xᵀ * x) *ᵥ (u - v)) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hsub, Matrix.mulVec_zero]
          exact sub_eq_zero.mp h0
        exact (Ch03.posDef_transpose_mul_self_iff x).mpr hinj
    have hmeas_rank : MeasurableSet {x : Matrix (Fin n) (Fin k) ℝ | x.rank = k} := by
      have heq_set : {x : Matrix (Fin n) (Fin k) ℝ | x.rank = k} =
          {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).det ≠ 0} := by
        ext x; simp [hdet_eq, hpsd_det]
      rw [heq_set]
      have hcont : Continuous (fun x : Matrix (Fin n) (Fin k) ℝ => (xᵀ * x).det) := by
        fun_prop
      exact (isOpen_ne.preimage hcont).measurableSet
    exact (ae_map_iff hXmat_meas.aemeasurable hmeas_rank).mpr hrank
  filter_upwards [hrank_map, ae_all_iff.mpr hcd_int, ae_all_iff.mpr hcd_mean] with x hx hint_x hm_x
  exact theorem_4_1 hx hint_x hm_x

/-! ### Conditional Error Covariance Matrix (Section 4.6) -/

/-- ECON Result (4.6 conditional error covariance matrix).
Under `Assumption 4.1` and `Assumption 4.2`, the stacked regression errors
`e i ω = Y i ω - ∑ l, X i ω l * β l` satisfy
`P[fun ω => e i ω * e j ω | σ(X)] =ᵐ[P] if i = j then P[(e i)^2 | σ(X_i)] else 0`, and if `σ2fun`
is a measurable conditional variance function representing `P[(e 0)^2 | σ(X_0)]`, then
`P[fun ω => e i ω * e j ω | σ(X)] =ᵐ[P] fun ω => if i = j then σ2fun (X ω i) else 0` (4.8). -/
theorem result_4_6_conditional_error_covariance_matrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} [NeZero n] {Z : Fin n → Ω → ℝ × (Fin k → ℝ)} {β : Fin k → ℝ}
    (h41 : Assumption4_1 P Z)
    (h42 : Assumption4_2 P (fun ω => (Z 0 ω).1) (fun ω => (Z 0 ω).2) β) :
    let X : Ω → Fin n → Fin k → ℝ := fun ω i => (Z i ω).2
    let e : Fin n → Ω → ℝ := fun i ω => (Z i ω).1 - ∑ l : Fin k, (Z i ω).2 l * β l
    (∀ i j : Fin n,
      P[fun ω => e i ω * e j ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        if i = j then P[fun ω => (e i ω) ^ 2 | MeasurableSpace.comap (fun ω => X ω i) inferInstance]
        else 0) ∧
    (∀ {σ2fun : (Fin k → ℝ) → ℝ}, Measurable σ2fun →
      (P[fun ω => (e 0 ω) ^ 2 | MeasurableSpace.comap (fun ω => X ω 0) inferInstance] =ᵐ[P]
        fun ω => σ2fun (X ω 0)) →
      ∀ i j : Fin n,
        P[fun ω => e i ω * e j ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
          fun ω => if i = j then σ2fun (X ω i) else 0) := by
  intro X e
  let f_err : ℝ × (Fin k → ℝ) → ℝ := fun z => z.1 - ∑ l : Fin k, z.2 l * β l
  have hferr_meas : Measurable f_err := by dsimp [f_err]; fun_prop
  have he0_L2 : MemLp (e 0) 2 P :=
    h42.memLp_Y.sub (memLp_finsetSum Finset.univ fun l _ => (h42.memLp_X l).mul_const (β l))
  have he_L2 : ∀ i : Fin n, MemLp (e i) 2 P := fun i =>
    ((h41.identDistrib i).symm.comp hferr_meas).memLp_snd he0_L2
  have he_int : ∀ i : Fin n, Integrable (e i) P := fun i => (he_L2 i).integrable one_le_two
  have he_sq_int : ∀ i : Fin n, Integrable (fun ω => (e i ω) ^ 2) P :=
    fun i => (he_L2 i).integrable_sq
  have he_ce : ∀ i : Fin n,
      P[e i | MeasurableSpace.comap (fun ω => X ω i) inferInstance] =ᵐ[P] 0 := fun i =>
    condExp_identDistrib_pair (h41.measurable i) (h41.measurable 0) (h41.identDistrib i)
      hferr_meas measurable_const (he_int 0) (integrable_zero _ _ _) h42.condExp_err_zero
  have hpart1 : ∀ i j : Fin n,
      P[fun ω => e i ω * e j ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        if i = j then P[fun ω => (e i ω) ^ 2 | MeasurableSpace.comap (fun ω => X ω i) inferInstance]
        else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq_eq : (fun ω => e i ω * e i ω) = fun ω => (f_err (Z i ω)) ^ 2 := by
        ext ω; simp [e, f_err, sq]
      rw [hsq_eq]
      exact condExp_indep_join h41.measurable h41.indep i (hferr_meas.pow_const 2) (he_sq_int i)
    · simp only [hij, ↓reduceIte]
      exact condExp_mul_indep_join_eq_zero h41.measurable h41.indep hij hferr_meas hferr_meas
        (he_int i) (he_int j) (he_ce i)
  refine ⟨hpart1, ?_⟩
  intro σ2fun hσ_meas hσ0 i j
  by_cases hij : i = j
  · subst hij
    have hσ0_int : Integrable (fun ω => σ2fun (X ω 0)) P :=
      (integrable_congr hσ0).mp integrable_condExp
    have hσi : P[fun ω => (e i ω) ^ 2 | MeasurableSpace.comap (fun ω => X ω i) inferInstance] =ᵐ[P]
        fun ω => σ2fun (X ω i) :=
      condExp_identDistrib_pair (h41.measurable i) (h41.measurable 0) (h41.identDistrib i)
        (hferr_meas.pow_const 2) hσ_meas (he_sq_int 0) hσ0_int hσ0
    filter_upwards [hpart1 i i, hσi] with ω h1 h2
    simp only [↓reduceIte] at h1 ⊢
    exact h1.trans h2
  · filter_upwards [hpart1 i j] with ω h1
    simp only [hij, ↓reduceIte, Pi.zero_apply] at h1 ⊢
    exact h1

/-! ### Covariance under a Linear Transformation (Section 4.6) -/

/-- ECON Result (4.6 covariance under a linear transformation).
For any fixed matrix `A : Matrix (Fin m) (Fin n) ℝ` and probability measure `Q` on `Fin n → ℝ`
with `L²(Q)` coordinates and covariance matrix `D`, the transformed vector `y ↦ A *ᵥ y` satisfies
`cov[(A *ᵥ ·) a, (A *ᵥ ·) b; Q] = (A * D * Aᵀ) a b` (4.9). -/
theorem result_4_6_covariance_linear_transformation {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    (hcov : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; Q] = D i j)
    (a b : Fin m) :
    cov[fun y => (A *ᵥ y) a, fun y => (A *ᵥ y) b; Q] = (A * D * Aᵀ) a b := by
  have ha : (fun y : Fin n → ℝ => (A *ᵥ y) a) = fun y => ∑ i : Fin n, A a i * y i := by
    ext y; simp [Matrix.mulVec, dotProduct]
  have hb : (fun y : Fin n → ℝ => (A *ᵥ y) b) = fun y => ∑ j : Fin n, A b j * y j := by
    ext y; simp [Matrix.mulVec, dotProduct]
  rw [ha, hb, covariance_fun_sum_fun_sum
    (fun i => (hL2 i).const_mul (A a i)) (fun j => (hL2 j).const_mul (A b j))]
  have hcell : ∀ i j : Fin n,
      cov[fun y => A a i * y i, fun y => A b j * y j; Q] = A a i * D i j * A b j := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j]; ring
  simp_rw [hcell]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### Theorem 4.2, Conditional Covariance Matrix of OLS (Section 4.6) -/

/-- ECON Theorem 4.2.
Fixed-design conditional covariance of OLS: if `X.rank = k` and `Q` has `L²(Q)` coordinates with
covariance matrix `D`, then
`cov[olsCoef X · a, olsCoef X · b; Q] = ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) a b` (4.10),
which simplifies to `σ2 * (Xᵀ * X)⁻¹ a b` under homoskedasticity `D = σ2 • 1`. -/
theorem theorem_4_2 {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {D : Matrix (Fin n) (Fin n) ℝ} {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    (hcov : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; Q] = D i j) :
    (∀ a b : Fin k,
      cov[fun y => Ch03.olsCoef X y a, fun y => Ch03.olsCoef X y b; Q] =
        ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) a b) ∧
    (∀ σ2 : ℝ, D = σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) → ∀ a b : Fin k,
      cov[fun y => Ch03.olsCoef X y a, fun y => Ch03.olsCoef X y b; Q] =
        σ2 * (Xᵀ * X)⁻¹ a b) := by
  have hXpd := posDef_gram_of_rank_eq hX
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  have hinv_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  let A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hgen : ∀ a b : Fin k,
      cov[fun y => Ch03.olsCoef X y a, fun y => Ch03.olsCoef X y b; Q] =
        ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) a b := by
    intro a b
    have hols : ∀ c : Fin k, (fun y : Fin n → ℝ => Ch03.olsCoef X y c) =
        fun y => (A *ᵥ y) c := by
      intro c; ext y; dsimp [A]; rw [Ch03.olsCoef, Matrix.mulVec_mulVec]
    rw [hols a, hols b, result_4_6_covariance_linear_transformation A hL2 hcov a b]
    have hAT : Aᵀ = X * (Xᵀ * X)⁻¹ := by
      dsimp [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm]
    rw [hAT]; dsimp [A]; simp only [Matrix.mul_assoc]
  refine ⟨hgen, fun σ2 hD a b => ?_⟩
  rw [hgen a b, hD]
  have hhom : (Xᵀ * X)⁻¹ * (Xᵀ * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * X) * (Xᵀ * X)⁻¹ =
      σ2 • (Xᵀ * X)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ hudet, Matrix.one_mul]
  rw [hhom, Matrix.smul_apply, smul_eq_mul]

/-- ECON Theorem 4.2.
Random-design form via `condDistrib`: with errors `e_i = Y_i - (X β)_i` in `L²(P)`, strict
exogeneity `P[e_i | σ(X)] = 0` and conditional second moments `P[e_i e_j | σ(X)] = D(X)_{ij}`
(a measurable `D`), and full column rank a.s., for `(P.map Xmat)`-a.e. design `x` the conditional
law `condDistrib Yvec Xmat P x` gives OLS mean `β` and covariance
`(xᵀx)⁻¹ (xᵀ D(x) x) (xᵀx)⁻¹` (4.10). No moment of `X` and no independence is assumed.
`result_4_6_conditional_error_covariance_matrix` supplies `D` under Assumptions 4.1 and 4.2. -/
theorem theorem_4_2_random_design
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} {Xmat : Ω → Matrix (Fin n) (Fin k) ℝ} {Yvec : Ω → Fin n → ℝ} {β : Fin k → ℝ}
    {Dfun : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hXmat_meas : Measurable Xmat) (hYvec_meas : Measurable Yvec)
    (hD_meas : ∀ i j : Fin n, Measurable fun x => Dfun x i j)
    (he_L2 : ∀ i : Fin n, MemLp (fun ω => Yvec ω i - (Xmat ω *ᵥ β) i) 2 P)
    (he_ce : ∀ i : Fin n, P[fun ω => Yvec ω i - (Xmat ω *ᵥ β) i |
      MeasurableSpace.comap Xmat inferInstance] =ᵐ[P] 0)
    (hee_ce : ∀ i j : Fin n,
      P[fun ω => (Yvec ω i - (Xmat ω *ᵥ β) i) * (Yvec ω j - (Xmat ω *ᵥ β) j) |
        MeasurableSpace.comap Xmat inferInstance] =ᵐ[P] fun ω => Dfun (Xmat ω) i j)
    (hrank : ∀ᵐ ω ∂P, (Xmat ω).rank = k) :
    ∀ᵐ x ∂(P.map Xmat), (∫ y, Ch03.olsCoef x y ∂(condDistrib Yvec Xmat P x)) = β ∧
      ∀ a b : Fin k,
        cov[fun y => Ch03.olsCoef x y a, fun y => Ch03.olsCoef x y b;
          condDistrib Yvec Xmat P x] =
          ((xᵀ * x)⁻¹ * (xᵀ * Dfun x * x) * (xᵀ * x)⁻¹) a b := by
  have htransfer : ∀ (f : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ)
      (g : Matrix (Fin n) (Fin k) ℝ → ℝ), StronglyMeasurable f → Measurable g →
      Integrable (fun ω => f (Xmat ω, Yvec ω)) P →
      P[fun ω => f (Xmat ω, Yvec ω) | MeasurableSpace.comap Xmat inferInstance] =ᵐ[P]
        (fun ω => g (Xmat ω)) →
      ∀ᵐ x ∂(P.map Xmat), (∫ y, f (x, y) ∂(condDistrib Yvec Xmat P x)) = g x := by
    intro f g hf hg hint hce
    have hbridge := condExp_prod_ae_eq_integral_condDistrib hXmat_meas
      hYvec_meas.aemeasurable hf hint
    have hae_P : ∀ᵐ ω ∂P,
        (∫ y, f (Xmat ω, y) ∂(condDistrib Yvec Xmat P (Xmat ω))) = g (Xmat ω) := by
      filter_upwards [hbridge.symm, hce] with ω h1 h2
      exact h1.trans h2
    have hmeas_set : MeasurableSet
        {x : Matrix (Fin n) (Fin k) ℝ | (∫ y, f (x, y) ∂(condDistrib Yvec Xmat P x)) = g x} :=
      measurableSet_eq_fun (StronglyMeasurable.integral_condDistrib hf).measurable hg
    exact (ae_map_iff hXmat_meas.aemeasurable hmeas_set).mpr hae_P
  have hint_transfer : ∀ (f : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ), Measurable f →
      Integrable (fun ω => f (Xmat ω, Yvec ω)) P →
      ∀ᵐ x ∂(P.map Xmat), Integrable (fun y => f (x, y)) (condDistrib Yvec Xmat P x) := by
    intro f hf hint
    have hf_map : Integrable f (P.map fun ω => (Xmat ω, Yvec ω)) :=
      (integrable_map_measure hf.aestronglyMeasurable
        (hXmat_meas.prodMk hYvec_meas).aemeasurable).mpr hint
    exact hf_map.condDistrib_ae_map hXmat_meas.aemeasurable hYvec_meas.aemeasurable
  let r : Fin n → Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ := fun i p => p.2 i - (p.1 *ᵥ β) i
  have hr_meas : ∀ i : Fin n, Measurable (r i) := by
    intro i; simp only [r, Matrix.mulVec, dotProduct]; fun_prop
  have hmean_r : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), (∫ y, r i (x, y) ∂(condDistrib Yvec Xmat P x)) = 0 := fun i =>
    htransfer (r i) (fun _ => 0) (hr_meas i).stronglyMeasurable measurable_const
      ((he_L2 i).integrable one_le_two) (he_ce i)
  have hint_r : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), Integrable (fun y => r i (x, y)) (condDistrib Yvec Xmat P x) :=
    fun i => hint_transfer (r i) (hr_meas i) ((he_L2 i).integrable one_le_two)
  have hsq_r : ∀ i : Fin n,
      ∀ᵐ x ∂(P.map Xmat), Integrable (fun y => (r i (x, y)) ^ 2) (condDistrib Yvec Xmat P x) :=
    fun i => hint_transfer (fun p => (r i p) ^ 2) ((hr_meas i).pow_const 2)
      ((he_L2 i).integrable_sq)
  have hcross : ∀ i j : Fin n, ∀ᵐ x ∂(P.map Xmat),
      (∫ y, r i (x, y) * r j (x, y) ∂(condDistrib Yvec Xmat P x)) = Dfun x i j := fun i j =>
    htransfer (fun p => r i p * r j p) (fun x => Dfun x i j)
      ((hr_meas i).mul (hr_meas j)).stronglyMeasurable (hD_meas i j)
      ((he_L2 i).integrable_mul (he_L2 j)) (hee_ce i j)
  have hrank_map : ∀ᵐ x ∂(P.map Xmat), x.rank = k := by
    have hdet_eq : ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k ↔ (xᵀ * x).PosDef :=
      fun x => ⟨fun h => (Ch03.posDef_transpose_mul_self_iff_rank x).mpr (by simpa using h),
        fun h => by simpa using (Ch03.posDef_transpose_mul_self_iff_rank x).mp h⟩
    have hpsd_det : ∀ x : Matrix (Fin n) (Fin k) ℝ, (xᵀ * x).PosDef ↔ (xᵀ * x).det ≠ 0 := by
      intro x
      constructor
      · exact fun h => h.det_pos.ne'
      · intro hne
        have hu : IsUnit (xᵀ * x) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
        have hinj : Function.Injective x.mulVec := by
          intro u v huv
          have h2 : (xᵀ * x) *ᵥ u = (xᵀ * x) *ᵥ v := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
          exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) h2
        exact (Ch03.posDef_transpose_mul_self_iff x).mpr hinj
    have hmeas_rank : MeasurableSet {x : Matrix (Fin n) (Fin k) ℝ | x.rank = k} := by
      have heq_set : {x : Matrix (Fin n) (Fin k) ℝ | x.rank = k} =
          {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).det ≠ 0} := by
        ext x; simp [hdet_eq, hpsd_det]
      rw [heq_set]
      have hcont : Continuous (fun x : Matrix (Fin n) (Fin k) ℝ => (xᵀ * x).det) := by
        fun_prop
      exact (isOpen_ne.preimage hcont).measurableSet
    exact (ae_map_iff hXmat_meas.aemeasurable hmeas_rank).mpr hrank
  filter_upwards [hrank_map, ae_all_iff.mpr hmean_r, ae_all_iff.mpr hint_r,
    ae_all_iff.mpr hsq_r, ae_all_iff.mpr fun i => ae_all_iff.mpr (hcross i)]
    with x hx hm hi hs hc
  have hy_eq : ∀ i : Fin n, (fun y : Fin n → ℝ => y i) = fun y => r i (x, y) + (x *ᵥ β) i := by
    intro i; funext y; simp [r]
  have hyi_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ => y i) (condDistrib Yvec Xmat P x) := by
    intro i; rw [hy_eq i]; exact (hi i).add (integrable_const _)
  have hmean_x : ∀ i : Fin n, (∫ y, y i ∂(condDistrib Yvec Xmat P x)) = (x *ᵥ β) i := by
    intro i
    rw [hy_eq i, integral_add (hi i) (integrable_const _), hm i, integral_const, probReal_univ,
      smul_eq_mul, one_mul, zero_add]
  have hL2_x : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ => y i) 2 (condDistrib Yvec Xmat P x) := by
    intro i
    have hr2 : MemLp (fun y => r i (x, y)) 2 (condDistrib Yvec Xmat P x) :=
      (memLp_two_iff_integrable_sq (hi i).aestronglyMeasurable).mpr (hs i)
    rw [hy_eq i]; exact hr2.add (memLp_const _)
  have hcov_x : ∀ i j : Fin n,
      cov[fun y => y i, fun y => y j; condDistrib Yvec Xmat P x] = Dfun x i j := by
    intro i j
    rw [covariance, hmean_x i, hmean_x j]
    exact hc i j
  exact ⟨theorem_4_1 hx hyi_int hmean_x, (theorem_4_2 hx hL2_x hcov_x).1⟩


/-! ### Kinal's Theorem and Unconditional OLS Moments (Section 4.7) -/

-- 1. Orthonormal 1-eigenspace factorization of a symmetric idempotent matrix
private lemma symmetric_idempotent_orthonormal_rows
    {n ν : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_herm : M.IsHermitian) (hM_idem : IsIdempotentElem M) (hrank : M.rank = ν) :
    ∃ V : Matrix (Fin ν) (Fin n) ℝ,
      V * Vᵀ = 1 ∧
      ∀ z : Fin n → ℝ, z ⬝ᵥ (M *ᵥ z) = ∑ s : Fin ν, ((V *ᵥ z) s) ^ 2 := by
  have hspec : spectrum ℝ M ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hM_idem
  set ev := hM_herm.eigenvalues
  have hev01 : ∀ i : Fin n, ev i = 0 ∨ ev i = 1 := fun i => by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hspec (hM_herm.eigenvalues_mem_spectrum_real i)
  have hcard1 : Fintype.card {i : Fin n // ev i = 1} = ν := by
    have hr := hM_herm.rank_eq_card_non_zero_eigs
    rw [hrank] at hr
    dsimp [ev]
    rw [hr]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rcases hev01 i with h0 | h1
    · simp [ev, h0]
    · simp [ev, h1]
  let eSub : {i : Fin n // ev i = 1} ≃ Fin ν := Fintype.equivFinOfCardEq hcard1
  let U : Matrix (Fin n) (Fin n) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  let V : Matrix (Fin ν) (Fin n) ℝ := Matrix.of fun s m => U m (eSub.symm s).1
  refine ⟨V, ?_, ?_⟩
  · ext s t
    simp only [V, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hcol := congr_fun (congr_fun hUtU (eSub.symm s).1) (eSub.symm t).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hcol
    rw [hcol]
    by_cases hst : s = t
    · subst hst; simp
    · have hne : (eSub.symm s).1 ≠ (eSub.symm t).1 :=
        fun h => hst (eSub.symm.injective (Subtype.ext h))
      simp [hst, hne]
  · intro z
    have hM_diag : M = U * Matrix.diagonal ev * Uᵀ := by
      have hst := hM_herm.spectral_theorem
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hst
    have hquad : z ⬝ᵥ (M *ᵥ z) = ∑ i : Fin n, ev i * ((Uᵀ *ᵥ z) i) ^ 2 := by
      conv_lhs => rw [hM_diag]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      set w : Fin n → ℝ := Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ z)
      have h1 : z ⬝ᵥ (U *ᵥ w) = (Uᵀ *ᵥ z) ⬝ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      dsimp [w]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun i => ev i = 1)
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun i => ev i = 0)
    have hdisj : Disjoint S₁ S₀ := by
      rw [Finset.disjoint_filter]; intro i _ h1 h0; linarith
    have hunion : S₁ ∪ S₀ = Finset.univ := by
      ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact (hev01 i).symm
    rw [← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ S₀, ev i * ((Uᵀ *ᵥ z) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have h1 : ∑ i ∈ S₁, ev i * ((Uᵀ *ᵥ z) i) ^ 2 = ∑ i ∈ S₁, ((Uᵀ *ᵥ z) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    rw [h1, h0, add_zero]
    have hbij : ∑ s : Fin ν, ((V *ᵥ z) s) ^ 2 = ∑ x : {i : Fin n // ev i = 1}, ((Uᵀ *ᵥ z) x.1) ^ 2 := by
      rw [← eSub.symm.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [V, Matrix.mulVec, dotProduct]
    rw [hbij, ← Finset.sum_subtype S₁ (fun i => by simp [S₁]) (fun i => ((Uᵀ *ᵥ z) i) ^ 2)]

-- 2. Schur-complement / FWL identity for every diagonal entry of (XᵀX)⁻¹
private lemma gram_inv_diag_eq_inv_quad_annih
    {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : (Xᵀ * X).PosDef) (j : Fin k) :
    let X_sub : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ := Matrix.of fun i l => X i l.1
    let x_j : Fin n → ℝ := fun i => X i j
    (X_subᵀ * X_sub).PosDef ∧
      0 < x_j ⬝ᵥ (Ch03.annih X_sub *ᵥ x_j) ∧
      (Xᵀ * X)⁻¹ j j = (x_j ⬝ᵥ (Ch03.annih X_sub *ᵥ x_j))⁻¹ := by
  intro X_sub x_j
  have hinj : Function.Injective X.mulVec := (Ch03.posDef_transpose_mul_self_iff X).mp hX
  have hinj_sub : Function.Injective X_sub.mulVec := by
    intro u v huv
    let u' : Fin k → ℝ := fun l => if h : l = j then 0 else u ⟨l, h⟩
    let v' : Fin k → ℝ := fun l => if h : l = j then 0 else v ⟨l, h⟩
    have hmul : ∀ w : {l : Fin k // l ≠ j} → ℝ,
        X *ᵥ (fun l => if h : l = j then 0 else w ⟨l, h⟩) = X_sub *ᵥ w := by
      intro w; ext i
      simp only [Matrix.mulVec, dotProduct, X_sub, Matrix.of_apply]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceDIte, mul_zero, add_zero]
      refine (Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun a₁ _ a₂ _ h => Subtype.ext_iff.mp h)
        (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun a ha => ?_))
      have hne : a ≠ j := (Finset.mem_erase.mp ha).1
      simp [hne]
    have heq' : u' = v' := hinj (by dsimp [u', v']; rw [hmul u, hmul v, huv])
    ext l
    have hl := congr_fun heq' l.1
    simpa [u', v', l.2] using hl
  have hXsub_pd : (X_subᵀ * X_sub).PosDef := (Ch03.posDef_transpose_mul_self_iff X_sub).mpr hinj_sub
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hudet_sub : IsUnit (X_subᵀ * X_sub).det := (Matrix.isUnit_iff_isUnit_det _).mp hXsub_pd.isUnit
  let v : Fin k → ℝ := fun l => (Xᵀ * X)⁻¹ l j
  have hv_pos : 0 < v j := by
    have hinv_pd : (Xᵀ * X)⁻¹.PosDef := hX.inv
    have hne0 : Pi.single (M := fun _ : Fin k => ℝ) j (1 : ℝ) ≠ 0 := fun h0 => by
      have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 j
      norm_num at h10
    have h1 := hinv_pd.dotProduct_mulVec_pos hne0
    simpa [v, star_trivial, Matrix.mulVec_single, dotProduct_single] using h1
  have hnormal : (Xᵀ * X) *ᵥ v = Pi.single j 1 := by
    have hmul := Matrix.mul_nonsing_inv (Xᵀ * X) hudet
    ext l
    have hentry := congr_fun (congr_fun hmul l) j
    simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hentry
  let v_sub : {l : Fin k // l ≠ j} → ℝ := fun l => v l.1
  have hXv_split : X *ᵥ v = v j • x_j + X_sub *ᵥ v_sub := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x_j, X_sub,
      v_sub, Matrix.of_apply]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), add_comm]
    congr 1
    · ring
    · refine Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
        (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
  have horth_sub : X_subᵀ *ᵥ (X *ᵥ v) = 0 := by
    ext l
    have hl := congr_fun hnormal l.1
    rw [Pi.single_eq_of_ne l.2, ← Matrix.mulVec_mulVec] at hl
    simpa [X_sub, Matrix.mulVec, dotProduct] using hl
  have hv_sub_eq : X_sub *ᵥ v_sub = -(v j • (Ch03.hat X_sub *ᵥ x_j)) := by
    rw [hXv_split, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at horth_sub
    have hsolve : (X_subᵀ * X_sub) *ᵥ v_sub = -(v j • (X_subᵀ *ᵥ x_j)) :=
      eq_neg_of_add_eq_zero_right horth_sub
    have hv_only : v_sub = -(v j • ((X_subᵀ * X_sub)⁻¹ *ᵥ (X_subᵀ *ᵥ x_j))) := by
      calc v_sub = 1 *ᵥ v_sub := (Matrix.one_mulVec _).symm
        _ = ((X_subᵀ * X_sub)⁻¹ * (X_subᵀ * X_sub)) *ᵥ v_sub := by
            rw [Matrix.nonsing_inv_mul _ hudet_sub]
        _ = (X_subᵀ * X_sub)⁻¹ *ᵥ ((X_subᵀ * X_sub) *ᵥ v_sub) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = -(v j • ((X_subᵀ * X_sub)⁻¹ *ᵥ (X_subᵀ *ᵥ x_j))) := by
            rw [hsolve, Matrix.mulVec_neg, Matrix.mulVec_smul]
    rw [hv_only, Matrix.mulVec_neg, Matrix.mulVec_smul, Ch03.hat_mulVec, Ch03.olsFitted, Ch03.olsCoef]
  have hXv_annih : X *ᵥ v = v j • (Ch03.annih X_sub *ᵥ x_j) := by
    rw [hXv_split, hv_sub_eq, Ch03.annih, Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub,
      sub_eq_add_neg]
  have hj_eq : v j * (x_j ⬝ᵥ (Ch03.annih X_sub *ᵥ x_j)) = 1 := by
    have hj := congr_fun hnormal j
    rw [Pi.single_eq_same, ← Matrix.mulVec_mulVec] at hj
    have hdot : (Xᵀ *ᵥ (X *ᵥ v)) j = x_j ⬝ᵥ (X *ᵥ v) := by
      simp [Matrix.mulVec, dotProduct, x_j]
    rw [hdot, hXv_annih, dotProduct_smul, smul_eq_mul] at hj
    exact hj
  have hquad_pos : 0 < x_j ⬝ᵥ (Ch03.annih X_sub *ᵥ x_j) := by
    by_contra hle
    push Not at hle
    have : v j * (x_j ⬝ᵥ (Ch03.annih X_sub *ᵥ x_j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hv_pos.le hle
    linarith
  have hv_inv : v j = (x_j ⬝ᵥ (Ch03.annih X_sub *ᵥ x_j))⁻¹ :=
    eq_inv_of_mul_eq_one_left hj_eq
  exact ⟨hXsub_pd, hquad_pos, hv_inv⟩

-- 3. Intercept diagonal bound and invariance of slope diagonal entries under column shifts by 1
private lemma intercept_gram_inv_zero_bound_and_demean
    {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : (Xᵀ * X).PosDef) (h1 : ∀ i : Fin n, X i ⟨0, by omega⟩ = 1) :
    let j₀ : Fin k := ⟨0, by omega⟩
    let Xbar : {l : Fin k // l ≠ j₀} → ℝ := fun l => (n : ℝ)⁻¹ * ∑ i : Fin n, X i l.1
    let X_dem : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i l =>
      if h : l = j₀ then 1 else X i l - Xbar ⟨l, h⟩
    (X_demᵀ * X_dem).PosDef ∧
      (∀ l : {l : Fin k // l ≠ j₀}, (Xᵀ * X)⁻¹ l.1 l.1 = (X_demᵀ * X_dem)⁻¹ l.1 l.1) ∧
      (Xᵀ * X)⁻¹ j₀ j₀ ≤ 2 * (n : ℝ)⁻¹ +
        (k : ℝ) * (∑ l : {l : Fin k // l ≠ j₀}, (X_demᵀ * X_dem)⁻¹ l.1 l.1) *
          (∑ l : {l : Fin k // l ≠ j₀}, (Xbar l) ^ 2) := by
  intro j₀ Xbar X_dem
  have h1' : ∀ i : Fin n, X i j₀ = 1 := h1
  -- Construct upper-triangular column-shearing matrix U with X_dem = X * U
  let U : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b =>
    if a = b then 1 else if a = j₀ then (if hb : b = j₀ then 0 else -Xbar ⟨b, hb⟩) else 0
  let Uinv : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b =>
    if a = b then 1 else if a = j₀ then (if hb : b = j₀ then 0 else Xbar ⟨b, hb⟩) else 0
  have hshear_mul : ∀ (s₁ s₂ : {l : Fin k // l ≠ j₀} → ℝ), (∀ l, s₁ l + s₂ l = 0) →
      (Matrix.of fun a b : Fin k =>
        if a = b then (1 : ℝ) else if a = j₀ then (if hb : b = j₀ then 0 else s₁ ⟨b, hb⟩) else 0) *
      (Matrix.of fun a b : Fin k =>
        if a = b then (1 : ℝ) else if a = j₀ then (if hb : b = j₀ then 0 else s₂ ⟨b, hb⟩) else 0) = 1 := by
    intro s₁ s₂ hs
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        by_cases haj : a = j₀
        · subst haj; simp [hca, Ne.symm hca]
        · simp [haj, Ne.symm hca]
      · simp
    · simp only [hab, ↓reduceIte]
      by_cases haj : a = j₀
      · subst haj
        have hbj : b ≠ j₀ := fun h => hab h.symm
        have hjb : j₀ ≠ b := Ne.symm hbj
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hmem_b : b ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hbj, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase j₀) _ hmem_b]
        have hrest0 : ∑ c ∈ (Finset.univ.erase j₀).erase b,
            (if j₀ = c then (1 : ℝ) else if j₀ = j₀ then if hc : c = j₀ then 0 else s₁ ⟨c, hc⟩ else 0) *
              (if c = b then 1 else if c = j₀ then if hb : b = j₀ then 0 else s₂ ⟨b, hb⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hcj : c ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hjc : j₀ ≠ c := Ne.symm hcj
          simp [hcb, hcj, hjc]
        rw [hrest0, add_zero]
        simp only [↓reduceIte, hbj, hjb, ↓reduceDIte, one_mul, mul_one]
        linarith [hs ⟨b, hbj⟩]
      · refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hac : a = c
        · subst hac; simp [hab, haj]
        · simp [hac, haj]
  have hUUinv : U * Uinv = 1 := hshear_mul (fun l => -Xbar l) Xbar (fun l => neg_add_cancel _)
  have hUinvU : Uinv * U = 1 := hshear_mul Xbar (fun l => -Xbar l) (fun l => add_neg_cancel _)
  have hX_dem_eq : X_dem = X * U := by
    ext i b
    simp only [X_dem, U, Matrix.mul_apply, Matrix.of_apply]
    by_cases hbj : b = j₀
    · subst hbj
      rw [Finset.sum_eq_single j₀]
      · simp [h1' i]
      · intro c _ hcj; simp [hcj]
      · simp
    · have hjb : j₀ ≠ b := Ne.symm hbj
      simp only [hbj, ↓reduceDIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hmem_b : b ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hbj, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase j₀) _ hmem_b]
      rw [Finset.sum_eq_zero fun c hc => by
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hcj : c ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [hcb, hcj]]
      simp only [add_zero, hjb, ↓reduceIte, h1' i, one_mul, mul_one]
      ring
  have hinj_X : Function.Injective X.mulVec := (Ch03.posDef_transpose_mul_self_iff X).mp hX
  have hinj_dem : Function.Injective X_dem.mulVec := by
    intro u v huv
    rw [hX_dem_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
    have hUu : U *ᵥ u = U *ᵥ v := hinj_X huv
    calc u = (Uinv * U) *ᵥ u := by rw [hUinvU, Matrix.one_mulVec]
      _ = Uinv *ᵥ (U *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Uinv *ᵥ (U *ᵥ v) := by rw [hUu]
      _ = (Uinv * U) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = v := by rw [hUinvU, Matrix.one_mulVec]
  have hXdem_pd : (X_demᵀ * X_dem).PosDef :=
    (Ch03.posDef_transpose_mul_self_iff X_dem).mpr hinj_dem
  let uUnit : (Matrix (Fin k) (Fin k) ℝ)ˣ := ⟨U, Uinv, hUUinv, hUinvU⟩
  have hU_unit : IsUnit U := uUnit.isUnit
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp hU_unit
  have hU_inv_eq : U⁻¹ = Uinv := by
    calc U⁻¹ = U⁻¹ * (U * Uinv) := by rw [hUUinv, Matrix.mul_one]
      _ = (U⁻¹ * U) * Uinv := (Matrix.mul_assoc _ _ _).symm
      _ = Uinv := by rw [Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mul]
  have hXtX_dem_inv : (X_demᵀ * X_dem)⁻¹ = Uinv * (Xᵀ * X)⁻¹ * Uinvᵀ := by
    have hgram : X_demᵀ * X_dem = Uᵀ * (Xᵀ * X) * U := by
      rw [hX_dem_eq, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hUt_inv : (Uᵀ)⁻¹ = Uinvᵀ := by
      rw [← Matrix.transpose_nonsing_inv, hU_inv_eq]
    rw [hgram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hU_inv_eq, hUt_inv, Matrix.mul_assoc]
  have hdiag_eq : ∀ l : {l : Fin k // l ≠ j₀},
      (Xᵀ * X)⁻¹ l.1 l.1 = (X_demᵀ * X_dem)⁻¹ l.1 l.1 := by
    intro l
    rw [hXtX_dem_inv]
    have hrow : ∀ c : Fin k, Uinv l.1 c = if c = l.1 then 1 else 0 := by
      intro c; dsimp [Uinv]
      by_cases hlc : l.1 = c
      · subst hlc; simp
      · have hne : c ≠ l.1 := fun h => hlc h.symm
        simp [hlc, hne, l.2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow]
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hinv_pd : (Xᵀ * X)⁻¹.PosDef := hX.inv
  have hinv_psd : (Xᵀ * X)⁻¹.PosSemidef := hinv_pd.posSemidef
  have hinv_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hinv_pd.isHermitian
  set M := (Xᵀ * X)⁻¹ with hM_def
  have hM_diag_pos : ∀ a : Fin k, 0 < M a a := by
    intro a
    have hne0 : Pi.single (M := fun _ : Fin k => ℝ) a (1 : ℝ) ≠ 0 := fun h0 => by
      have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 a
      norm_num at h10
    have h1a := hinv_pd.dotProduct_mulVec_pos hne0
    simpa [M, star_trivial, Matrix.mulVec_single, dotProduct_single] using h1a
  have hM_cs : ∀ l : {l : Fin k // l ≠ j₀}, (M l.1 j₀) ^ 2 ≤ M l.1 l.1 * M j₀ j₀ := by
    intro l
    let w : Fin k → ℝ := (-M l.1 j₀) • Pi.single l.1 1 + M l.1 l.1 • Pi.single j₀ 1
    have hquad := hinv_psd.dotProduct_mulVec_nonneg w
    simp only [star_trivial] at hquad
    have hsym : M j₀ l.1 = M l.1 j₀ := by
      have h := congr_fun (congr_fun hinv_symm l.1) j₀
      simpa [M, Matrix.transpose_apply] using h
    have hexp : w ⬝ᵥ (M *ᵥ w) = M l.1 l.1 * (M l.1 l.1 * M j₀ j₀ - (M l.1 j₀) ^ 2) := by
      dsimp [w]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_single,
        Matrix.mulVec_single, MulOpposite.op_one, one_smul, one_smul, add_dotProduct,
        dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, smul_dotProduct]
      simp only [single_dotProduct, one_mul, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hsym]
      ring
    rw [hexp] at hquad
    by_contra hlt
    have hneg : M l.1 l.1 * (M l.1 l.1 * M j₀ j₀ - (M l.1 j₀) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (hM_diag_pos l.1) (by linarith)
    linarith
  have hrow0 : (n : ℝ) * M j₀ j₀ + (n : ℝ) * ∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀ = 1 := by
    have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv (Xᵀ * X) hudet) j₀) j₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq, ← hM_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hmul
    have h00 : (Xᵀ * X) j₀ j₀ = (n : ℝ) := by
      simp [Matrix.mul_apply, h1']
    have h0l : ∀ c : Fin k, (Xᵀ * X) j₀ c = ∑ i : Fin n, X i c := by
      intro c; simp [Matrix.mul_apply, h1']
    rw [h00] at hmul
    have hrest_eq : ∑ c ∈ Finset.univ.erase j₀, (Xᵀ * X) j₀ c * M c j₀ =
        (n : ℝ) * ∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_erase.mp hc).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
        (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun c _ => ?_)
      rw [h0l c]
      dsimp [Xbar]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    linarith
  have hv0_eq : M j₀ j₀ = (n : ℝ)⁻¹ - ∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀ := by
    have hdiv : (n : ℝ) * (M j₀ j₀ + ∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀) = 1 := by
      linarith
    have hsum1 : M j₀ j₀ + ∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀ = (n : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right hdiv
    linarith
  have hv0_le : M j₀ j₀ ≤ (n : ℝ)⁻¹ +
      ∑ l : {l : Fin k // l ≠ j₀}, |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) := by
    have habs : -(∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀) ≤
        ∑ l : {l : Fin k // l ≠ j₀}, |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) := by
      calc -(∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀)
          ≤ |∑ l : {l : Fin k // l ≠ j₀}, Xbar l * M l.1 j₀| := neg_le_abs _
        _ ≤ ∑ l : {l : Fin k // l ≠ j₀}, |Xbar l * M l.1 j₀| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : {l : Fin k // l ≠ j₀}, |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (hM_cs l)
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hterm_young : ∀ l : {l : Fin k // l ≠ j₀},
      |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) ≤
        ((2 * (k : ℝ))⁻¹) * M j₀ j₀ + ((k : ℝ) / 2) * M l.1 l.1 * (Xbar l) ^ 2 := by
    intro l
    have hsq_nn : 0 ≤ (Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) -
        Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) ^ 2 := sq_nonneg _
    have ha_nn : 0 ≤ (2 * (k : ℝ))⁻¹ * M j₀ j₀ := by positivity [hM_diag_pos j₀]
    have hb_nn : 0 ≤ ((k : ℝ) / 2) * M l.1 l.1 := by positivity [hM_diag_pos l.1]
    have hprod_sqrt :
        2 * Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) *
          (Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) =
        |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) := by
      have hmul : ((2 * (k : ℝ))⁻¹ * M j₀ j₀) * (((k : ℝ) / 2) * M l.1 l.1) =
          ((1 / 2 : ℝ) ^ 2) * (M l.1 l.1 * M j₀ j₀) := by
        calc ((2 * (k : ℝ))⁻¹ * M j₀ j₀) * (((k : ℝ) / 2) * M l.1 l.1)
            = ((k : ℝ)⁻¹ * (k : ℝ)) * ((1 / 2 : ℝ) ^ 2 * (M l.1 l.1 * M j₀ j₀)) := by
              rw [mul_inv]; ring
          _ = ((1 / 2 : ℝ) ^ 2) * (M l.1 l.1 * M j₀ j₀) := by rw [inv_mul_cancel₀ hk_ne, one_mul]
      calc 2 * Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) *
              (Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|)
          = 2 * |Xbar l| *
              (Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) * Real.sqrt (((k : ℝ) / 2) * M l.1 l.1)) := by ring
        _ = 2 * |Xbar l| * Real.sqrt (((2 * (k : ℝ))⁻¹ * M j₀ j₀) * (((k : ℝ) / 2) * M l.1 l.1)) := by
              rw [← Real.sqrt_mul ha_nn]
        _ = 2 * |Xbar l| * ((1 / 2) * Real.sqrt (M l.1 l.1 * M j₀ j₀)) := by
              rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        _ = |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) := by ring
    have hexp_sq : (Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) -
        Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) ^ 2 =
        (2 * (k : ℝ))⁻¹ * M j₀ j₀ + ((k : ℝ) / 2) * M l.1 l.1 * (Xbar l) ^ 2 -
          2 * Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) *
            (Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) := by
      calc (Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) -
            Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) ^ 2
          = Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) ^ 2 +
              Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) ^ 2 * |Xbar l| ^ 2 -
                2 * Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) *
                  (Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) := by ring
        _ = (2 * (k : ℝ))⁻¹ * M j₀ j₀ + ((k : ℝ) / 2) * M l.1 l.1 * (Xbar l) ^ 2 -
              2 * Real.sqrt ((2 * (k : ℝ))⁻¹ * M j₀ j₀) *
                (Real.sqrt (((k : ℝ) / 2) * M l.1 l.1) * |Xbar l|) := by
            rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, sq_abs]
    linarith
  have hsum_young : ∑ l : {l : Fin k // l ≠ j₀}, |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀) ≤
      (1 / 2) * M j₀ j₀ +
        ((k : ℝ) / 2) * (∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1) *
          (∑ l : {l : Fin k // l ≠ j₀}, (Xbar l) ^ 2) := by
    calc ∑ l : {l : Fin k // l ≠ j₀}, |Xbar l| * Real.sqrt (M l.1 l.1 * M j₀ j₀)
        ≤ ∑ l : {l : Fin k // l ≠ j₀},
            (((2 * (k : ℝ))⁻¹) * M j₀ j₀ + ((k : ℝ) / 2) * M l.1 l.1 * (Xbar l) ^ 2) :=
          Finset.sum_le_sum fun l _ => hterm_young l
      _ = (Fintype.card {l : Fin k // l ≠ j₀} : ℝ) * (((2 * (k : ℝ))⁻¹) * M j₀ j₀) +
            ((k : ℝ) / 2) * ∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1 * (Xbar l) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ ≤ (k : ℝ) * (((2 * (k : ℝ))⁻¹) * M j₀ j₀) +
            ((k : ℝ) / 2) * ((∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1) *
              (∑ l : {l : Fin k // l ≠ j₀}, (Xbar l) ^ 2)) := by
          have hcard_le : (Fintype.card {l : Fin k // l ≠ j₀} : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Fintype.card_subtype_le (fun l : Fin k => l ≠ j₀)).trans_eq
              (Fintype.card_fin k)
          have hprod_le : ∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1 * (Xbar l) ^ 2 ≤
              (∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1) *
                (∑ l : {l : Fin k // l ≠ j₀}, (Xbar l) ^ 2) := by
            refine Finset.sum_le_sum (fun l _ => ?_) |>.trans_eq
              (Finset.sum_mul _ _ _).symm
            refine mul_le_mul_of_nonneg_left ?_ (hM_diag_pos l.1).le
            exact Finset.single_le_sum (fun m _ => sq_nonneg (Xbar m)) (Finset.mem_univ l)
          refine add_le_add (mul_le_mul_of_nonneg_right hcard_le (by positivity [hM_diag_pos j₀]))
            (mul_le_mul_of_nonneg_left hprod_le (by positivity))
      _ = (1 / 2) * M j₀ j₀ +
            ((k : ℝ) / 2) * (∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1) *
              (∑ l : {l : Fin k // l ≠ j₀}, (Xbar l) ^ 2) := by
          congr 1
          · calc (k : ℝ) * (((2 * (k : ℝ))⁻¹) * M j₀ j₀)
                = ((k : ℝ) * (k : ℝ)⁻¹) * ((1 / 2) * M j₀ j₀) := by rw [mul_inv]; ring
              _ = (1 / 2) * M j₀ j₀ := by rw [mul_inv_cancel₀ hk_ne, one_mul]
          · ring
  have hfinal : M j₀ j₀ ≤ 2 * (n : ℝ)⁻¹ +
      (k : ℝ) * (∑ l : {l : Fin k // l ≠ j₀}, M l.1 l.1) *
        (∑ l : {l : Fin k // l ≠ j₀}, (Xbar l) ^ 2) := by linarith
  refine ⟨hXdem_pd, hdiag_eq, ?_⟩
  simpa only [M, hdiag_eq] using hfinal

-- 4. Central chi-squared negative-rpow integrability equivalence & inverse expectation
private lemma lintegral_chiSquared_neg_rpow_lt_top_iff
    {ν : ℕ} (hν : 1 ≤ ν) {r : ℝ} (_hr : 0 < r) :
    (∫⁻ q, ENNReal.ofReal (if 0 < q then q ^ (-r / 2) else 0)
        ∂(StatLean.MultipleTesting.chiSquared ν)) < ⊤ ↔
      r < (ν : ℝ) := by
  have ha : (0 : ℝ) < (ν : ℝ) / 2 := by positivity
  have hrate : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
  let f : ℝ → ℝ := fun q => if 0 < q then q ^ (-r / 2) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const (-r / 2)) measurable_const
  have hf_nn : ∀ q : ℝ, 0 ≤ f q := fun q => by
    dsimp [f]; split_ifs with hq
    · exact Real.rpow_nonneg hq.le _
    · exact le_rfl
  have hlint_eq : (∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν)) =
      ∫⁻ q, ‖f q‖ₑ ∂(StatLean.MultipleTesting.chiSquared ν) :=
    lintegral_congr fun q => (Real.enorm_eq_ofReal (hf_nn q)).symm
  have hlint_iff : (∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν)) < ⊤ ↔
      Integrable f (StatLean.MultipleTesting.chiSquared ν) := by
    rw [hlint_eq, Integrable, and_iff_right hf_meas.aestronglyMeasurable, HasFiniteIntegral]
  rw [hlint_iff]
  have hmeasG : Measurable (gammaPDF ((ν : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((ν : ℝ) / 2) (1 / 2)).ennreal_ofReal
  rw [StatLean.MultipleTesting.chiSquared, gammaMeasure,
    integrable_withDensity_iff hmeasG (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun q => f q * (gammaPDF ((ν : ℝ) / 2) (1 / 2) q).toReal) =
      fun q => f q * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q := by
    ext q
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hrate q)]
  rw [hcongr, ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  have hIic : IntegrableOn (fun q => f q * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q)
      (Iic 0) volume := by
    refine integrableOn_zero.congr_fun (fun q hq => ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hq
    simp [f, not_lt.mpr hq]
  rw [and_iff_right hIic]
  set C : ℝ := ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2)) / Real.Gamma ((ν : ℝ) / 2)
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos hrate _) (Real.Gamma_pos_of_pos ha)
  constructor
  · intro hint
    have hIoo : IntegrableOn (fun q => f q * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q)
        (Ioo 0 1) volume := hint.mono_set Ioo_subset_Ioi_self
    have hrpow_Ioo : IntegrableOn (fun q : ℝ => q ^ (((ν : ℝ) - r) / 2 - 1)) (Ioo 0 1) volume := by
      have hc2 : 0 < C * Real.exp (-(1 / 2 : ℝ)) := mul_pos hC_pos (Real.exp_pos _)
      have hscaled : IntegrableOn
          (fun q => (C * Real.exp (-(1 / 2 : ℝ)))⁻¹ * (f q * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q))
          (Ioo 0 1) volume := hIoo.const_mul (C * Real.exp (-(1 / 2 : ℝ)))⁻¹
      refine Integrable.mono' hscaled
        (measurable_id.pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      obtain ⟨hq0, hq1⟩ := hq
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
      have hfg : f q * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q =
          C * q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q) := by
        simp only [f, hq0, ↓reduceIte, gammaPDFReal, hq0.le]
        have hrp : q ^ (-r / 2) * q ^ ((ν : ℝ) / 2 - 1) = q ^ (((ν : ℝ) - r) / 2 - 1) := by
          rw [← Real.rpow_add hq0]; congr 1; ring
        calc q ^ (-r / 2) * (C * q ^ ((ν : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * q)))
            = C * (q ^ (-r / 2) * q ^ ((ν : ℝ) / 2 - 1)) * Real.exp (-(1 / 2 : ℝ) * q) := by
              rw [neg_mul]; ring
          _ = C * q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q) := by rw [hrp]
      rw [hfg]
      have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * q) :=
        Real.exp_le_exp.mpr (by linarith)
      have hq_pos : 0 < q ^ (((ν : ℝ) - r) / 2 - 1) := Real.rpow_pos_of_pos hq0 _
      calc q ^ (((ν : ℝ) - r) / 2 - 1)
          = (C * Real.exp (-(1 / 2 : ℝ)))⁻¹ *
              ((C * Real.exp (-(1 / 2 : ℝ))) * q ^ (((ν : ℝ) - r) / 2 - 1)) := by
              rw [inv_mul_cancel_left₀ hc2.ne']
        _ ≤ (C * Real.exp (-(1 / 2 : ℝ)))⁻¹ *
              (C * q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [mul_right_comm]
              exact mul_le_mul_of_nonneg_left hexp_ge (mul_pos hC_pos hq_pos).le
    have hexp_gt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow_Ioo
    linarith
  · intro hlt
    have hmodel : IntegrableOn
        (fun q : ℝ => q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q))
        (Ioi 0) volume := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (s := ((ν : ℝ) - r) / 2 - 1) (b := 1 / 2) (by linarith) (by norm_num) hrate
      refine h.congr_fun (fun q _ => ?_) measurableSet_Ioi
      change q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q ^ (1 : ℝ)) = _
      rw [Real.rpow_one]
    have hCm : IntegrableOn
        (fun q : ℝ => C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q)))
        (Ioi 0) volume := hmodel.const_mul C
    refine hCm.congr_fun (fun q hq => ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hq
    simp only [f, hq, ↓reduceIte, gammaPDFReal, hq.le]
    have hrp : q ^ (-r / 2) * q ^ ((ν : ℝ) / 2 - 1) = q ^ (((ν : ℝ) - r) / 2 - 1) := by
      rw [← Real.rpow_add hq]; congr 1; ring
    calc C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q))
        = C * (q ^ (-r / 2) * q ^ ((ν : ℝ) / 2 - 1)) * Real.exp (-(1 / 2 * q)) := by
          rw [hrp, neg_mul]; ring
      _ = q ^ (-r / 2) * (C * q ^ ((ν : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * q))) := by ring

private lemma integral_inv_chiSquared {ν : ℕ} (hν : 3 ≤ ν) :
    Integrable (fun q : ℝ => q⁻¹) (StatLean.MultipleTesting.chiSquared ν) ∧
      (∫ q : ℝ, q⁻¹ ∂(StatLean.MultipleTesting.chiSquared ν)) = ((ν : ℝ) - 2)⁻¹ := by
  have ha : (0 : ℝ) < (ν : ℝ) / 2 := by positivity
  have ha1 : (0 : ℝ) < (ν : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    linarith
  have hrate : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
  have hmeasG : Measurable (gammaPDF ((ν : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((ν : ℝ) / 2) (1 / 2)).ennreal_ofReal
  set C : ℝ := ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2)) / Real.Gamma ((ν : ℝ) / 2)
  have hEqIoi : Set.EqOn (fun q : ℝ => q⁻¹ * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q)
      (fun q : ℝ => C * (q ^ (((ν : ℝ) / 2 - 1) - 1) * Real.exp (-((1 / 2 : ℝ) * q))))
      (Ioi 0) := by
    intro q hq
    rw [Set.mem_Ioi] at hq
    simp only [gammaPDFReal, hq.le, ↓reduceIte]
    have hinv_rpow : q⁻¹ * q ^ ((ν : ℝ) / 2 - 1) = q ^ (((ν : ℝ) / 2 - 1) - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq]; congr 1; ring
    calc q⁻¹ * (C * q ^ ((ν : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * q)))
        = C * ((q⁻¹ * q ^ ((ν : ℝ) / 2 - 1)) * Real.exp (-((1 / 2 : ℝ) * q))) := by ring
      _ = C * (q ^ (((ν : ℝ) / 2 - 1) - 1) * Real.exp (-((1 / 2 : ℝ) * q))) := by
          rw [hinv_rpow]
  have hint : Integrable (fun q : ℝ => q⁻¹) (StatLean.MultipleTesting.chiSquared ν) := by
    rw [StatLean.MultipleTesting.chiSquared, gammaMeasure,
      integrable_withDensity_iff hmeasG (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun q : ℝ => q⁻¹ * (gammaPDF ((ν : ℝ) / 2) (1 / 2) q).toReal) =
        fun q => q⁻¹ * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q := by
      ext q; rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hrate q)]
    rw [hcongr, ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine integrableOn_zero.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iic, MeasureTheory.ae_iff]
      refine measure_mono_null (t := {(0 : ℝ)}) ?_ Real.volume_singleton
      intro q hq
      simp only [Set.mem_ofPred_eq, Classical.not_imp, Set.mem_Iic] at hq
      rcases lt_or_eq_of_le hq.1 with hlt | heq
      · exact absurd (by simp [gammaPDFReal, not_le.mpr hlt]) hq.2
      · exact heq
    · have hmodel : IntegrableOn
          (fun q : ℝ => q ^ (((ν : ℝ) / 2 - 1) - 1) * Real.exp (-((1 / 2 : ℝ) * q)))
          (Ioi 0) volume := by
        have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
          (s := ((ν : ℝ) / 2 - 1) - 1) (b := 1 / 2) (by linarith) (by norm_num) hrate
        refine h.congr_fun (fun q _ => ?_) measurableSet_Ioi
        change q ^ (((ν : ℝ) / 2 - 1) - 1) * Real.exp (-(1 / 2 : ℝ) * q ^ (1 : ℝ)) = _
        rw [Real.rpow_one, neg_mul]
      have hCm : IntegrableOn
          (fun q : ℝ => C * (q ^ (((ν : ℝ) / 2 - 1) - 1) * Real.exp (-((1 / 2 : ℝ) * q))))
          (Ioi 0) volume := hmodel.const_mul C
      exact hCm.congr_fun (fun q hq => (hEqIoi hq).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [StatLean.MultipleTesting.chiSquared, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeasG (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hcongr2 : (fun q : ℝ => (gammaPDF ((ν : ℝ) / 2) (1 / 2) q).toReal • q⁻¹) =
      fun q => q⁻¹ * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q := by
    ext q
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hrate q), smul_eq_mul, mul_comm]
  simp_rw [hcongr2]
  have hrestrict : (∫ q : ℝ, q⁻¹ * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q) =
      ∫ q in Ioi (0 : ℝ), q⁻¹ * gammaPDFReal ((ν : ℝ) / 2) (1 / 2) q := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (t := {(0 : ℝ)}) ?_ Real.volume_singleton
    intro q hq
    simp only [Set.mem_ofPred_eq, Classical.not_imp, Set.mem_Ioi, not_lt] at hq
    rcases lt_or_eq_of_le hq.1 with hlt | heq
    · exact absurd (by simp [gammaPDFReal, not_le.mpr hlt]) hq.2
    · exact heq
  rw [hrestrict, setIntegral_congr_fun measurableSet_Ioi hEqIoi, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha1 hrate]
  have hGamma_step : Real.Gamma ((ν : ℝ) / 2) =
      ((ν : ℝ) / 2 - 1) * Real.Gamma ((ν : ℝ) / 2 - 1) := by
    have : (ν : ℝ) / 2 = ((ν : ℝ) / 2 - 1) + 1 := by ring
    conv_lhs => rw [this]
    exact Real.Gamma_add_one ha1.ne'
  have hG1_ne : Real.Gamma ((ν : ℝ) / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
  have hpow2 : ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2)) * ((1 / (1 / 2 : ℝ)) ^ ((ν : ℝ) / 2 - 1)) = 1 / 2 := by
    calc ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2)) * ((1 / (1 / 2 : ℝ)) ^ ((ν : ℝ) / 2 - 1))
        = ((2 : ℝ) ^ (-1 : ℝ)) ^ ((ν : ℝ) / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2 - 1) := by
          congr 1
          · congr 1; norm_num
          · congr 1; norm_num
      _ = (2 : ℝ) ^ ((-1 : ℝ) * ((ν : ℝ) / 2) + ((ν : ℝ) / 2 - 1)) := by
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      _ = 1 / 2 := by
          rw [show (-1 : ℝ) * ((ν : ℝ) / 2) + ((ν : ℝ) / 2 - 1) = -1 from by ring]
          norm_num
  dsimp [C]
  rw [hGamma_step]
  have hsub_ne : (ν : ℝ) / 2 - 1 ≠ 0 := ha1.ne'
  have hsub2_ne : (ν : ℝ) - 2 ≠ 0 := by linarith
  calc (1 / 2) ^ ((ν : ℝ) / 2) / (((ν : ℝ) / 2 - 1) * Real.Gamma ((ν : ℝ) / 2 - 1)) *
          ((1 / (1 / 2)) ^ ((ν : ℝ) / 2 - 1) * Real.Gamma ((ν : ℝ) / 2 - 1))
      = ((((1 / 2 : ℝ) ^ ((ν : ℝ) / 2)) * ((1 / (1 / 2 : ℝ)) ^ ((ν : ℝ) / 2 - 1))) /
          ((ν : ℝ) / 2 - 1)) *
          (Real.Gamma ((ν : ℝ) / 2 - 1) / Real.Gamma ((ν : ℝ) / 2 - 1)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = (1 / 2) / ((ν : ℝ) / 2 - 1) := by rw [hpow2, div_self hG1_ne, mul_one]
    _ = ((ν : ℝ) - 2)⁻¹ := by
        have heq_den : (ν : ℝ) / 2 - 1 = (1 / 2 : ℝ) * ((ν : ℝ) - 2) := by ring
        rw [heq_den, div_mul_eq_div_div, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div]

-- 5. Uniform shifted-Gaussian negative-power lintegral sandwich (avoids Bessel/Poisson series)
private lemma map_pi_eq_pi_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : (i : ι) → Ω → α i} (hW_meas : ∀ i, Measurable (W i)) (hW_ind : iIndepFun W P) :
    P.map (fun ω i => W i ω) = Measure.pi (fun i => P.map (W i)) := by
  have hprob : ∀ i, IsProbabilityMeasure (P.map (W i)) := fun i =>
    ⟨by rw [Measure.map_apply (hW_meas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr hW_meas) (MeasurableSet.univ_pi hs)]
  have hpre : (fun ω i => W i ω) ⁻¹' Set.univ.pi s = ⋂ i ∈ Finset.univ, W i ⁻¹' s i := by
    ext ω; simp
  rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hW_ind Finset.univ (fun i _ => hs i)]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply (hW_meas i) (hs i)).symm

private lemma pi_gaussianReal_eq_withDensity (ν : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin ν => gaussianReal 0 v) =
      (volume : Measure (Fin ν → ℝ)).withDensity
        (fun x => ENNReal.ofReal
          ((2 * Real.pi * (v : ℝ)) ^ (-(ν : ℝ) / 2) *
            Real.exp (-(∑ i : Fin ν, (x i) ^ 2) / (2 * (v : ℝ))))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : (fun _ : Fin ν => gaussianReal 0 v) =
      fun _ : Fin ν => (volume : Measure ℝ).withDensity (gaussianPDF 0 v) := by
    funext _; exact gaussianReal_of_var_ne_zero 0 hv
  have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    rw [← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  rw [h1, ← MeasureTheory.pi_withDensity_prod (fun _ => measurable_gaussianPDF 0 v)]
  change (volume : Measure (Fin ν → ℝ)).withDensity _ = _
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 v (x i))]
  congr 1
  have hterm : ∀ i : Fin ν,
      gaussianPDFReal 0 v (x i) =
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x i ^ 2) / (2 * (v : ℝ))) := by
    intro i; simp [gaussianPDFReal_def]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  have h2piv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2piv.le, ← Real.rpow_natCast _ ν,
    ← Real.rpow_mul h2piv.le]
  congr 1; ring

private lemma lintegral_sum_sq_pi_gaussianReal
    {ν : ℕ} (hν : 1 ≤ ν) {r : ℝ} (_hr : 0 < r) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫⁻ u : Fin ν → ℝ,
        ENNReal.ofReal (if 0 < ∑ s : Fin ν, (u s) ^ 2 then (∑ s : Fin ν, (u s) ^ 2) ^ (-r / 2) else 0)
        ∂(Measure.pi fun _ : Fin ν => gaussianReal 0 v)) =
      ENNReal.ofReal ((v : ℝ) ^ (-r / 2)) *
        ∫⁻ q : ℝ, ENNReal.ofReal (if 0 < q then q ^ (-r / 2) else 0)
          ∂(StatLean.MultipleTesting.chiSquared ν) := by
  let f : ℝ → ℝ := fun q => if 0 < q then q ^ (-r / 2) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const (-r / 2)) measurable_const
  have hf_nn : ∀ q : ℝ, 0 ≤ f q := fun q => by
    dsimp [f]; split_ifs with hq
    · exact Real.rpow_nonneg hq.le _
    · exact le_rfl
  let μ₀ : Measure (Fin ν → ℝ) := Measure.pi (fun _ : Fin ν => gaussianReal 0 1)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  have hscale_1d : (gaussianReal 0 1).map (fun t : ℝ => σ * t) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul σ, mul_zero]
    congr 1
    ext; simp [hσ_sq]
  have hscale_pi : Measure.pi (fun _ : Fin ν => gaussianReal 0 v) =
      μ₀.map (fun z : Fin ν → ℝ => fun s => σ * z s) := by
    refine Measure.pi_eq fun s hs => ?_
    have hm : Measurable (fun z : Fin ν → ℝ => fun i => σ * z i) :=
      measurable_pi_iff.mpr fun i => (measurable_const_mul σ).comp (measurable_pi_apply i)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : Fin ν → ℝ => fun i => σ * z i) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => (fun t : ℝ => σ * t) ⁻¹' s i) := by ext z; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply (measurable_const_mul σ) (hs i), hscale_1d]
  have hsum_meas : Measurable (fun u : Fin ν → ℝ => ∑ s : Fin ν, (u s) ^ 2) :=
    Finset.measurable_sum _ fun s _ => (measurable_pi_apply s).pow_const 2
  have hm_scale : Measurable (fun z : Fin ν → ℝ => fun i => σ * z i) :=
    measurable_pi_iff.mpr fun i => (measurable_const_mul σ).comp (measurable_pi_apply i)
  change (∫⁻ u : Fin ν → ℝ, ENNReal.ofReal (f (∑ s : Fin ν, (u s) ^ 2)) ∂_) =
    ENNReal.ofReal ((v : ℝ) ^ (-r / 2)) * ∫⁻ q : ℝ, ENNReal.ofReal (f q) ∂_
  rw [hscale_pi]
  have hlm := lintegral_map (μ := μ₀)
    (show Measurable (fun u : Fin ν → ℝ => ENNReal.ofReal (f (∑ s : Fin ν, (u s) ^ 2))) from
      (hf_meas.comp hsum_meas).ennreal_ofReal) hm_scale
  rw [hlm]
  have hhom : ∀ z : Fin ν → ℝ,
      ENNReal.ofReal (f (∑ s : Fin ν, (σ * z s) ^ 2)) =
        ENNReal.ofReal ((v : ℝ) ^ (-r / 2)) * ENNReal.ofReal (f (∑ s : Fin ν, (z s) ^ 2)) := by
    intro z
    have hsq_eq : ∑ s : Fin ν, (σ * z s) ^ 2 = (v : ℝ) * ∑ s : Fin ν, (z s) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, hσ_sq]
    rw [hsq_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hv_pos.le _)]
    congr 1
    dsimp [f]
    by_cases hpos : 0 < ∑ s : Fin ν, (z s) ^ 2
    · have hvz : 0 < (v : ℝ) * ∑ s : Fin ν, (z s) ^ 2 := mul_pos hv_pos hpos
      simp only [hvz, hpos, ↓reduceIte]
      exact Real.mul_rpow hv_pos.le hpos.le
    · have hvz : ¬ (0 < (v : ℝ) * ∑ s : Fin ν, (z s) ^ 2) := fun h =>
        hpos (pos_of_mul_pos_right h hv_pos.le)
      simp only [hvz, hpos, ↓reduceIte, mul_zero]
  simp_rw [hhom]
  rw [lintegral_const_mul _
    (show Measurable (fun a : Fin ν → ℝ => ENNReal.ofReal (f (∑ s : Fin ν, (a s) ^ 2))) from
      (hf_meas.comp hsum_meas).ennreal_ofReal)]
  congr 1
  -- Coordinate projections under μ₀ are i.i.d. N(0, 1), so ∑ s, (z s)^2 has law chiSquared ν
  have hcoord_meas : ∀ s : Fin ν, Measurable (fun z : Fin ν → ℝ => z s) := measurable_pi_apply
  have hcoord_law : ∀ s : Fin ν, μ₀.map (fun z : Fin ν → ℝ => z s) = gaussianReal 0 1 := by
    intro s
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin ν => gaussianReal 0 1) s).map_eq
  have hcoord_ind : iIndepFun (fun s (z : Fin ν → ℝ) => z s) μ₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre : (⋂ i ∈ S, (fun z : Fin ν → ℝ => z i) ⁻¹' sets i) =
        (S : Set (Fin ν)).pi sets := by ext z; simp
    rw [hpre, Measure.pi_pi_finset]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← hcoord_law i, Measure.map_apply (hcoord_meas i) (hsets i hi)]
  have hchi : μ₀.map (fun z : Fin ν → ℝ => ∑ s : Fin ν, (z s) ^ 2) =
      StatLean.MultipleTesting.chiSquared ν :=
    StatLean.MultipleTesting.map_sum_sq_eq_chiSquared hν μ₀
      (fun s z => z s) hcoord_meas hcoord_law hcoord_ind
  rw [← hchi, lintegral_map hf_meas.ennreal_ofReal hsum_meas]

private lemma lintegral_shifted_stdNormal_sum_sq_neg_rpow_sandwich
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ} (hν : 1 ≤ ν) {r Λ : ℝ} (hr : 0 < r)
    {m : Fin ν → ℝ} (hm : ∑ s : Fin ν, (m s) ^ 2 ≤ Λ)
    {W : Fin ν → Ω → ℝ} (hW_meas : ∀ s : Fin ν, Measurable (W s))
    (hW_law : ∀ s : Fin ν, P.map (W s) = gaussianReal 0 1) (hW_ind : iIndepFun W P) :
    ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ ((r - (ν : ℝ)) / 2)) *
        (∫⁻ q, ENNReal.ofReal (if 0 < q then q ^ (-r / 2) else 0)
          ∂(StatLean.MultipleTesting.chiSquared ν)) ≤
      (∫⁻ ω, ENNReal.ofReal
          (if 0 < ∑ s : Fin ν, (m s + W s ω) ^ 2 then
            (∑ s : Fin ν, (m s + W s ω) ^ 2) ^ (-r / 2) else 0) ∂P) ∧
      (∫⁻ ω, ENNReal.ofReal
          (if 0 < ∑ s : Fin ν, (m s + W s ω) ^ 2 then
            (∑ s : Fin ν, (m s + W s ω) ^ 2) ^ (-r / 2) else 0) ∂P) ≤
        ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ (((ν : ℝ) - r) / 2)) *
          (∫⁻ q, ENNReal.ofReal (if 0 < q then q ^ (-r / 2) else 0)
            ∂(StatLean.MultipleTesting.chiSquared ν)) := by
  let f : ℝ → ℝ := fun q => if 0 < q then q ^ (-r / 2) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const (-r / 2)) measurable_const
  let g : (Fin ν → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (f (∑ s : Fin ν, (u s) ^ 2))
  have hg_meas : Measurable g :=
    (hf_meas.comp (Finset.measurable_sum _ fun s _ => (measurable_pi_apply s).pow_const 2)).ennreal_ofReal
  -- Push forward W to canonical product space μ₁ := Measure.pi (fun _ => gaussianReal 0 1)
  have hW_pi : P.map (fun ω s => W s ω) = Measure.pi (fun _ : Fin ν => gaussianReal 0 1) := by
    rw [map_pi_eq_pi_of_iIndepFun hW_meas hW_ind]
    congr 1; funext s; exact hW_law s
  have htarget_eq :
      (∫⁻ ω, ENNReal.ofReal (f (∑ s : Fin ν, (m s + W s ω) ^ 2)) ∂P) =
        ∫⁻ w : Fin ν → ℝ, g (w + m) ∂(Measure.pi fun _ : Fin ν => gaussianReal 0 1) := by
    have hgm : Measurable (fun w : Fin ν → ℝ => g (w + m)) :=
      hg_meas.comp (measurable_id.add_const m)
    rw [← hW_pi, lintegral_map hgm (measurable_pi_iff.mpr hW_meas)]
    refine lintegral_congr fun ω => ?_
    dsimp [g]
    congr 2
    exact Finset.sum_congr rfl fun s _ => by simp [add_comm]
  -- Express ∫⁻ w, g (w + m) ∂μ₁ as Lebesgue integral with shifted density φ₁(u - m)
  let φ : ℝ≥0 → (Fin ν → ℝ) → ℝ≥0∞ := fun v u =>
    ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(ν : ℝ) / 2) *
      Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (v : ℝ))))
  have hφ_meas : ∀ v : ℝ≥0, Measurable (φ v) := fun v => by
    dsimp [φ]
    have hsum : Measurable (fun u : Fin ν → ℝ => ∑ s : Fin ν, (u s) ^ 2) :=
      Finset.measurable_sum _ fun s _ => (measurable_pi_apply s).pow_const 2
    exact (measurable_const.mul (Real.measurable_exp.comp ((hsum.neg).div_const _))).ennreal_ofReal
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hv2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  let vhalf : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hvhalf : vhalf ≠ 0 := by
    intro h
    have hc : (vhalf : ℝ) = (0 : ℝ≥0) := congr_arg NNReal.toReal h
    change (1 / 2 : ℝ) = 0 at hc
    norm_num at hc
  have htarget_vol :
      (∫⁻ w : Fin ν → ℝ, g (w + m) ∂(Measure.pi fun _ : Fin ν => gaussianReal 0 1)) =
        ∫⁻ u : Fin ν → ℝ, φ 1 (u - m) * g u ∂(volume : Measure (Fin ν → ℝ)) := by
    rw [pi_gaussianReal_eq_withDensity ν hv1]
    have hgm_add : Measurable (fun w : Fin ν → ℝ => g (w + m)) :=
      hg_meas.comp (continuous_id.add continuous_const).measurable
    have hwd := lintegral_withDensity_eq_lintegral_mul (volume : Measure (Fin ν → ℝ))
      (hφ_meas 1) hgm_add
    simp only [Pi.mul_apply] at hwd
    change (∫⁻ w : Fin ν → ℝ, g (w + m) ∂(volume.withDensity (φ 1))) = _
    rw [hwd]
    have htrans := lintegral_add_right_eq_self
      (μ := (volume : Measure (Fin ν → ℝ))) (fun u => φ 1 (u - m) * g u) m
    simpa only [add_sub_cancel_right] using htrans
  have hvol_v : ∀ (v : ℝ≥0) (hv : v ≠ 0),
      (∫⁻ u : Fin ν → ℝ, φ v u * g u ∂(volume : Measure (Fin ν → ℝ))) =
        ENNReal.ofReal ((v : ℝ) ^ (-r / 2)) *
          ∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν) := by
    intro v hv
    have hwd := lintegral_withDensity_eq_lintegral_mul (volume : Measure (Fin ν → ℝ))
      (hφ_meas v) hg_meas
    simp only [Pi.mul_apply] at hwd
    rw [← hwd]
    change (∫⁻ u : Fin ν → ℝ, g u ∂(Measure.withDensity volume _)) = _
    rw [← pi_gaussianReal_eq_withDensity ν hv]
    exact lintegral_sum_sq_pi_gaussianReal hν hr hv
  -- Pointwise density inequalities between φ 1 (u - m), φ vhalf u, and φ 2 u
  have hφ_lower : ∀ u : Fin ν → ℝ,
      ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ (-(ν : ℝ) / 2)) * φ vhalf u ≤ φ 1 (u - m) := by
    intro u
    dsimp [φ, vhalf]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq_ub : ∑ s : Fin ν, (u s - m s) ^ 2 ≤
        2 * (∑ s : Fin ν, (u s) ^ 2) + 2 * Λ := by
      have hpt : ∑ s : Fin ν, (u s - m s) ^ 2 ≤
          2 * (∑ s : Fin ν, (u s) ^ 2) + 2 * (∑ s : Fin ν, (m s) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        have hid : (u s - m s) ^ 2 + (u s + m s) ^ 2 = 2 * (u s) ^ 2 + 2 * (m s) ^ 2 := by ring
        linarith [sq_nonneg (u s + m s)]
      linarith
    have hexp_le : Real.exp (-Λ) * Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (1 / 2 : ℝ))) ≤
        Real.exp (-(∑ s : Fin ν, (u s - m s) ^ 2) / (2 * (1 : ℝ))) := by
      rw [← Real.exp_add]
      have hdiff : -(∑ s : Fin ν, (u s - m s) ^ 2) / (2 * (1 : ℝ)) -
          (-Λ + -(∑ s : Fin ν, (u s) ^ 2) / (2 * (1 / 2 : ℝ))) =
          (2 * (∑ s : Fin ν, (u s) ^ 2) + 2 * Λ - ∑ s : Fin ν, (u s - m s) ^ 2) / 2 := by ring
      exact Real.exp_le_exp.mpr
        (sub_nonneg.mp (hdiff ▸ div_nonneg (sub_nonneg.mpr hsq_ub) zero_le_two))
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hpref : (2 : ℝ) ^ (-(ν : ℝ) / 2) * (2 * Real.pi * (1 / 2 : ℝ)) ^ (-(ν : ℝ) / 2) =
        (2 * Real.pi * (1 : ℝ)) ^ (-(ν : ℝ) / 2) := by
      rw [← Real.mul_rpow two_pos.le (by positivity)]
      congr 1; ring
    calc Real.exp (-Λ) * (2 : ℝ) ^ (-(ν : ℝ) / 2) *
            ((2 * Real.pi * (1 / 2 : ℝ)) ^ (-(ν : ℝ) / 2) *
              Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (1 / 2 : ℝ))))
        = ((2 : ℝ) ^ (-(ν : ℝ) / 2) * (2 * Real.pi * (1 / 2 : ℝ)) ^ (-(ν : ℝ) / 2)) *
            (Real.exp (-Λ) * Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (1 / 2 : ℝ)))) := by ring
      _ = (2 * Real.pi * (1 : ℝ)) ^ (-(ν : ℝ) / 2) *
            (Real.exp (-Λ) * Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (1 / 2 : ℝ)))) := by
          rw [hpref]
      _ ≤ (2 * Real.pi * (1 : ℝ)) ^ (-(ν : ℝ) / 2) *
            Real.exp (-(∑ s : Fin ν, (u s - m s) ^ 2) / (2 * (1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hφ_upper : ∀ u : Fin ν → ℝ,
      φ 1 (u - m) ≤ ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2)) * φ 2 u := by
    intro u
    dsimp [φ]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq_lb : ∑ s : Fin ν, (u s) ^ 2 ≤ 2 * (∑ s : Fin ν, (u s - m s) ^ 2) + 2 * Λ := by
      have hpt : ∑ s : Fin ν, (u s) ^ 2 ≤
          2 * (∑ s : Fin ν, (u s - m s) ^ 2) + 2 * (∑ s : Fin ν, (m s) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        have hid : (u s) ^ 2 + (u s - 2 * m s) ^ 2 = 2 * (u s - m s) ^ 2 + 2 * (m s) ^ 2 := by ring
        linarith [sq_nonneg (u s - 2 * m s)]
      linarith
    have hexp_le : Real.exp (-(∑ s : Fin ν, (u s - m s) ^ 2) / (2 * (1 : ℝ))) ≤
        Real.exp (Λ / 2) * Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (2 : ℝ))) := by
      rw [← Real.exp_add]
      have hdiff : (Λ / 2 + -(∑ s : Fin ν, (u s) ^ 2) / (2 * (2 : ℝ))) -
          (-(∑ s : Fin ν, (u s - m s) ^ 2) / (2 * (1 : ℝ))) =
          (2 * (∑ s : Fin ν, (u s - m s) ^ 2) + 2 * Λ - ∑ s : Fin ν, (u s) ^ 2) / 4 := by ring
      exact Real.exp_le_exp.mpr
        (sub_nonneg.mp (hdiff ▸ div_nonneg (sub_nonneg.mpr hsq_lb) (by norm_num)))
    have hpref : (2 : ℝ) ^ ((ν : ℝ) / 2) * (2 * Real.pi * (2 : ℝ)) ^ (-(ν : ℝ) / 2) =
        (2 * Real.pi * (1 : ℝ)) ^ (-(ν : ℝ) / 2) := by
      have h2_inv : (2 : ℝ) ^ ((ν : ℝ) / 2) = ((1 / 2 : ℝ)) ^ (-(ν : ℝ) / 2) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) from by norm_num, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [h2_inv, ← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; ring
    calc (2 * Real.pi * (1 : ℝ)) ^ (-(ν : ℝ) / 2) *
            Real.exp (-(∑ s : Fin ν, (u s - m s) ^ 2) / (2 * (1 : ℝ)))
        ≤ (2 * Real.pi * (1 : ℝ)) ^ (-(ν : ℝ) / 2) *
            (Real.exp (Λ / 2) * Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((2 : ℝ) ^ ((ν : ℝ) / 2) * (2 * Real.pi * (2 : ℝ)) ^ (-(ν : ℝ) / 2)) *
            (Real.exp (Λ / 2) * Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (2 : ℝ)))) := by
          rw [hpref]
      _ = Real.exp (Λ / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2) *
            ((2 * Real.pi * (2 : ℝ)) ^ (-(ν : ℝ) / 2) *
              Real.exp (-(∑ s : Fin ν, (u s) ^ 2) / (2 * (2 : ℝ)))) := by ring
  change _ ≤ ∫⁻ ω, ENNReal.ofReal (f (∑ s, (m s + W s ω) ^ 2)) ∂P ∧
    (∫⁻ ω, ENNReal.ofReal (f (∑ s, (m s + W s ω) ^ 2)) ∂P) ≤ _
  rw [htarget_eq, htarget_vol]
  constructor
  · calc ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ ((r - (ν : ℝ)) / 2)) *
            ∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν)
        = ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ (-(ν : ℝ) / 2)) *
            (ENNReal.ofReal ((vhalf : ℝ) ^ (-r / 2)) *
              ∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hvh_rpow : (vhalf : ℝ) ^ (-r / 2) = (2 : ℝ) ^ (r / 2) := by
            change (1 / 2 : ℝ) ^ (-r / 2) = (2 : ℝ) ^ (r / 2)
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) from by norm_num, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          rw [hvh_rpow, mul_assoc, ← Real.rpow_add two_pos]
          congr 2; ring
      _ = ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ (-(ν : ℝ) / 2)) *
            ∫⁻ u, φ vhalf u * g u ∂(volume : Measure (Fin ν → ℝ)) := by
          rw [hvol_v vhalf hvhalf]
      _ = ∫⁻ u, (ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ (-(ν : ℝ) / 2)) * φ vhalf u) * g u
            ∂(volume : Measure (Fin ν → ℝ)) := by
          rw [← lintegral_const_mul _
            (show Measurable (fun u => φ vhalf u * g u) from (hφ_meas vhalf).mul hg_meas)]
          exact lintegral_congr fun u => (mul_assoc _ _ _).symm
      _ ≤ ∫⁻ u, φ 1 (u - m) * g u ∂(volume : Measure (Fin ν → ℝ)) :=
          lintegral_mono fun u => mul_le_mul_of_nonneg_right (hφ_lower u) zero_le
  · calc (∫⁻ u, φ 1 (u - m) * g u ∂(volume : Measure (Fin ν → ℝ)))
        ≤ ∫⁻ u, (ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2)) * φ 2 u) * g u
            ∂(volume : Measure (Fin ν → ℝ)) :=
          lintegral_mono fun u => mul_le_mul_of_nonneg_right (hφ_upper u) zero_le
      _ = ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2)) *
            ∫⁻ u, φ 2 u * g u ∂(volume : Measure (Fin ν → ℝ)) := by
          rw [← lintegral_const_mul _
            (show Measurable (fun u => φ 2 u * g u) from (hφ_meas 2).mul hg_meas)]
          exact lintegral_congr fun u => mul_assoc _ _ _
      _ = ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2)) *
            (ENNReal.ofReal (((2 : ℝ≥0) : ℝ) ^ (-r / 2)) *
              ∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν)) := by
          rw [hvol_v 2 hv2]
      _ = ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ (((ν : ℝ) - r) / 2)) *
            ∫⁻ q, ENNReal.ofReal (f q) ∂(StatLean.MultipleTesting.chiSquared ν) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          change Real.exp (Λ / 2) * (2 : ℝ) ^ ((ν : ℝ) / 2) * (2 : ℝ) ^ (-r / 2) = _
          rw [mul_assoc, ← Real.rpow_add two_pos]
          congr 2; ring

-- 6. Almost-sure full column rank via addHaar_submodule + Fubini
private lemma measurableSet_not_linearIndependent_rows (t d : ℕ) :
    MeasurableSet {u : Fin t → (Fin d → ℝ) | ¬ LinearIndependent ℝ u} := by
  have heq : {u : Fin t → (Fin d → ℝ) | ¬ LinearIndependent ℝ u} =
      {u : Fin t → (Fin d → ℝ) | ((Matrix.of u) * (Matrix.of u)ᵀ).det = 0} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    have hli_iff : LinearIndependent ℝ u ↔ Function.Injective (Matrix.of u)ᵀ.mulVec := by
      rw [Fintype.linearIndependent_iff]
      constructor
      · intro h v w hvw
        have hsub : (Matrix.of u)ᵀ *ᵥ (v - w) = 0 := by
          rw [Matrix.mulVec_sub, sub_eq_zero]; exact hvw
        have hsum : ∑ i : Fin t, (v - w) i • u i = 0 := by
          ext j
          have hj := congr_fun hsub j
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_comm] using hj
        ext i; exact sub_eq_zero.mp (h (v - w) hsum i)
      · intro hinj c hc
        have hmul0 : (Matrix.of u)ᵀ *ᵥ c = (Matrix.of u)ᵀ *ᵥ 0 := by
          rw [Matrix.mulVec_zero]
          ext j
          have hj := congr_fun hc j
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_comm] using hj
        exact congr_fun (hinj hmul0)
    have hinj_det_iff : Function.Injective (Matrix.of u)ᵀ.mulVec ↔
        ((Matrix.of u) * (Matrix.of u)ᵀ).det ≠ 0 := by
      constructor
      · intro hinj
        have hpd : ((Matrix.of u) * (Matrix.of u)ᵀ).PosDef := by
          simpa [Matrix.transpose_transpose] using
            (Ch03.posDef_transpose_mul_self_iff (Matrix.of u)ᵀ).mpr hinj
        exact hpd.det_pos.ne'
      · intro hne v w hvw
        have hudet : IsUnit ((Matrix.of u) * (Matrix.of u)ᵀ).det := isUnit_iff_ne_zero.mpr hne
        have hmul_eq : ((Matrix.of u) * (Matrix.of u)ᵀ) *ᵥ v =
            ((Matrix.of u) * (Matrix.of u)ᵀ) *ᵥ w := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvw]
        calc v = (((Matrix.of u) * (Matrix.of u)ᵀ)⁻¹ * ((Matrix.of u) * (Matrix.of u)ᵀ)) *ᵥ v := by
              rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
          _ = ((Matrix.of u) * (Matrix.of u)ᵀ)⁻¹ *ᵥ (((Matrix.of u) * (Matrix.of u)ᵀ) *ᵥ v) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = ((Matrix.of u) * (Matrix.of u)ᵀ)⁻¹ *ᵥ (((Matrix.of u) * (Matrix.of u)ᵀ) *ᵥ w) := by
              rw [hmul_eq]
          _ = (((Matrix.of u) * (Matrix.of u)ᵀ)⁻¹ * ((Matrix.of u) * (Matrix.of u)ᵀ)) *ᵥ w :=
              Matrix.mulVec_mulVec _ _ _
          _ = w := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
    rw [hli_iff, hinj_det_iff, Classical.not_not]
  rw [heq]
  have hcont : Continuous (fun u : Fin t → (Fin d → ℝ) => ((Matrix.of u) * (Matrix.of u)ᵀ).det) := by
    have hM : Continuous (fun u : Fin t → (Fin d → ℝ) => (Matrix.of u) * (Matrix.of u)ᵀ) := by
      refine continuous_matrix fun a b => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
      refine continuous_finsetSum _ fun c _ => ?_
      have hca : Continuous (fun u : Fin t → (Fin d → ℝ) => u a c) :=
        (continuous_apply c).comp (continuous_apply a)
      have hcb : Continuous (fun u : Fin t → (Fin d → ℝ) => u b c) :=
        (continuous_apply c).comp (continuous_apply b)
      exact hca.mul hcb
    exact Continuous.matrix_det hM
  exact (isClosed_eq hcont continuous_const).measurableSet

private lemma ae_linearIndependent_of_iIndepFun_ac
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} : ∀ {t : ℕ} (_htd : t ≤ d) {Z : Fin t → Ω → (Fin d → ℝ)},
    (∀ i : Fin t, Measurable (Z i)) →
    iIndepFun Z P →
    (∀ i : Fin t, P.map (Z i) ≪ (volume : Measure (Fin d → ℝ))) →
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun i : Fin t => Z i ω)
  | 0, _, _, _, _, _ => ae_of_all _ fun _ => linearIndependent_empty_type
  | t + 1, htd, Z, hZ_meas, hindep, hac => by
    let Z_init : Fin t → Ω → (Fin d → ℝ) := fun i => Z i.castSucc
    let Z_last : Ω → (Fin d → ℝ) := Z (Fin.last t)
    have hZ_init_meas : ∀ i : Fin t, Measurable (Z_init i) := fun i => hZ_meas i.castSucc
    have hind_init : iIndepFun Z_init P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let emb : Fin t ↪ Fin (t + 1) := ⟨Fin.castSucc, Fin.castSucc_injective t⟩
      let sets' : Fin (t + 1) → Set (Fin d → ℝ) := fun j =>
        if h : ∃ i : Fin t, i.castSucc = j then sets (Classical.choose h) else Set.univ
      have hsets'_eq : ∀ i : Fin t, sets' i.castSucc = sets i := by
        intro i
        have hex : ∃ i' : Fin t, i'.castSucc = i.castSucc := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := Fin.castSucc_injective t (Classical.choose_spec hex)
        simp only [sets', hex, ↓reduceDIte, hch]
      have hinter : (⋂ i ∈ S, Z_init i ⁻¹' sets i) =
          ⋂ j ∈ S.map emb, Z j ⁻¹' sets' j := by
        ext ω; simp [Z_init, emb, hsets'_eq]
      have hsets'_meas : ∀ j ∈ S.map emb, MeasurableSet (sets' j) := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        change MeasurableSet (sets' i.castSucc)
        rw [hsets'_eq]
        exact hsets i hi
      rw [hinter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep (S.map emb) hsets'_meas,
        Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      change P (Z i.castSucc ⁻¹' sets' i.castSucc) = P (Z_init i ⁻¹' sets i)
      rw [hsets'_eq]
    have hac_init : ∀ i : Fin t, P.map (Z_init i) ≪ (volume : Measure (Fin d → ℝ)) :=
      fun i => hac i.castSucc
    have ih := ae_linearIndependent_of_iIndepFun_ac (Nat.le_of_succ_le htd)
      hZ_init_meas hind_init hac_init
    -- Independence between (fun ω => fun i => Z_init i ω) and Z_last
    let initVec : Ω → (Fin t → (Fin d → ℝ)) := fun ω i => Z_init i ω
    have hinitVec_meas : Measurable initVec := measurable_pi_iff.mpr hZ_init_meas
    have hind_pair : IndepFun initVec Z_last P := by
      let S_init : Finset (Fin (t + 1)) := Finset.univ.erase (Fin.last t)
      let S_last : Finset (Fin (t + 1)) := {Fin.last t}
      have hdisj : Disjoint S_init S_last := by simp [S_init, S_last]
      have hsplit := hindep.indepFun_finset S_init S_last hdisj hZ_meas
      have hcast_mem : ∀ i : Fin t, i.castSucc ∈ S_init := by
        intro i; simp [S_init, Fin.castSucc_ne_last]
      let proj_init : (∀ j : S_init, Fin d → ℝ) → (Fin t → Fin d → ℝ) :=
        fun u i => u ⟨i.castSucc, hcast_mem i⟩
      let proj_last : (∀ j : S_last, Fin d → ℝ) → (Fin d → ℝ) :=
        fun u => u ⟨Fin.last t, by simp [S_last]⟩
      have hp1 : Measurable proj_init :=
        measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.castSucc, hcast_mem i⟩ : S_init)
      have hp2 : Measurable proj_last :=
        measurable_pi_apply (⟨Fin.last t, by simp [S_last]⟩ : S_last)
      exact hsplit.comp hp1 hp2
    have hprod_law : P.map (fun ω => (initVec ω, Z_last ω)) =
        (P.map initVec).prod (P.map Z_last) :=
      (indepFun_iff_map_prod_eq_prod_map_map hinitVec_meas.aemeasurable
        (hZ_meas (Fin.last t)).aemeasurable).mp hind_pair
    -- Measurability of the bad set via Fin.snoc
    let bad : Set ((Fin t → (Fin d → ℝ)) × (Fin d → ℝ)) :=
      (fun p => Fin.snoc (α := fun _ => Fin d → ℝ) p.1 p.2) ⁻¹'
        {w : Fin (t + 1) → (Fin d → ℝ) | ¬ LinearIndependent ℝ w}
    have hsnoc_cont : Continuous (fun p : (Fin t → (Fin d → ℝ)) × (Fin d → ℝ) =>
        Fin.snoc (α := fun _ => Fin d → ℝ) p.1 p.2) := by
      refine continuous_pi fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [Fin.snoc_last] using continuous_snd
      · simpa [Fin.snoc_castSucc, Function.comp_def] using (continuous_apply i).comp continuous_fst
    have hbad_meas : MeasurableSet bad :=
      hsnoc_cont.measurable (measurableSet_not_linearIndependent_rows (t + 1) d)
    have hprob_init : IsProbabilityMeasure (P.map initVec) :=
      ⟨by rw [Measure.map_apply hinitVec_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hprob_last : IsProbabilityMeasure (P.map Z_last) :=
      ⟨by rw [Measure.map_apply (hZ_meas (Fin.last t)) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hsnoc_Z : ∀ ω : Ω,
        Fin.snoc (α := fun _ => Fin d → ℝ) (initVec ω) (Z_last ω) = fun j => Z j ω := by
      intro ω; ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Z_last, Fin.snoc_last]
      · simp [initVec, Z_init, Fin.snoc_castSucc]
    rw [MeasureTheory.ae_iff]
    have hpre_bad : {ω : Ω | ¬ LinearIndependent ℝ (fun j => Z j ω)} =
        (fun ω => (initVec ω, Z_last ω)) ⁻¹' bad := by
      ext ω; simp [bad, hsnoc_Z]
    rw [hpre_bad, ← Measure.map_apply (hinitVec_meas.prodMk (hZ_meas (Fin.last t))) hbad_meas,
      hprod_law, Measure.prod_apply hbad_meas]
    -- Show the slice measure is 0 for (P.map initVec)-a.e. u
    have hae_init : ∀ᵐ u ∂(P.map initVec), LinearIndependent ℝ u := by
      rw [MeasureTheory.ae_iff,
        Measure.map_apply hinitVec_meas (measurableSet_not_linearIndependent_rows t d)]
      exact MeasureTheory.ae_iff.mp ih
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad_meas) |>.mpr ?_
    filter_upwards [hae_init] with u hu_li
    -- When LinearIndependent ℝ u, Fin.snoc u x fails LinearIndependent iff x ∈ span (range u)
    have hslice_sub : Prod.mk u ⁻¹' bad ⊆ (Submodule.span ℝ (Set.range u) : Set (Fin d → ℝ)) := by
      intro x hx
      simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq] at hx
      by_contra hx_not_mem
      apply hx
      rw [linearIndependent_finSnoc]
      exact ⟨hu_li, hx_not_mem⟩
    have hspan_ne_top : Submodule.span ℝ (Set.range u) ≠ ⊤ := by
      intro htop
      let L_u : (Fin t → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (Matrix.of u)ᵀ
      have hspan_le : Submodule.span ℝ (Set.range u) ≤ LinearMap.range L_u := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        ext j
        simp [L_u, Matrix.toLin'_apply, Matrix.mulVec_single]
      have hfr_le : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ t := by
        calc Module.finrank ℝ (Submodule.span ℝ (Set.range u))
            ≤ Module.finrank ℝ (LinearMap.range L_u) := Submodule.finrank_mono hspan_le
          _ ≤ Module.finrank ℝ (Fin t → ℝ) := LinearMap.finrank_range_le L_u
          _ = t := Module.finrank_fin_fun ℝ
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfr_le
      omega
    have hvol0 : (volume : Measure (Fin d → ℝ)) (Submodule.span ℝ (Set.range u) : Set (Fin d → ℝ)) = 0 :=
      Measure.addHaar_submodule volume _ hspan_ne_top
    exact measure_mono_null hslice_sub (hac (Fin.last t) hvol0)

private lemma hasGaussianLaw_sub_const
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Ω → E} (hV : HasGaussianLaw V P) (c : E) :
    HasGaussianLaw (fun ω => V ω - c) P where
  aemeasurable := hV.aemeasurable.sub_const c
  isGaussian_map := by
    have := hV.isGaussian_map
    have hm : AEMeasurable (fun x : E => x - c) (P.map V) :=
      (continuous_sub_right c).measurable.aemeasurable
    have hmap : P.map (fun ω => V ω - c) = (P.map V).map (fun x : E => x - c) :=
      (AEMeasurable.map_map_of_aemeasurable hm hV.aemeasurable).symm
    rw [hmap]
    infer_instance

private lemma mulVec_clm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ∃ L : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ), ∀ x : Fin d → ℝ, L x = A *ᵥ x := by
  refine ⟨ContinuousLinearMap.pi fun a => ∑ b : Fin d, A a b • ContinuousLinearMap.proj b, ?_⟩
  intro x; ext a
  simp [Matrix.mulVec, dotProduct]

private lemma gaussian_whitening_iid_stdNormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {V : Ω → (Fin d → ℝ)}
    (hVm : Measurable V) (hVg : HasGaussianLaw V P) (hVpd : (Ch02.covMat P V).PosDef) :
    let S : Matrix (Fin d) (Fin d) ℝ := Ch02.covMat P V
    let μ : Fin d → ℝ := fun a => ∫ ω, V ω a ∂P
    let Q : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
    Q.PosDef ∧ Q * Q = S ∧ Qᵀ = Q ∧
      (∀ ω : Ω, V ω = Q *ᵥ (Q⁻¹ *ᵥ (V ω - μ)) + μ) ∧
      (∀ a : Fin d, Measurable (fun ω => (Q⁻¹ *ᵥ (V ω - μ)) a)) ∧
      (∀ a : Fin d, P.map (fun ω => (Q⁻¹ *ᵥ (V ω - μ)) a) = gaussianReal 0 1) ∧
      iIndepFun (fun a ω => (Q⁻¹ *ᵥ (V ω - μ)) a) P ∧
      P.map V ≪ (volume : Measure (Fin d → ℝ)) := by
  intro S μ Q
  have hQPD : Q.PosDef :=
    ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      hVpd.isStrictlyPositive).1).posDef
  have hQQ : Q * Q = S := CFC.sqrt_mul_sqrt_self S hVpd.posSemidef.nonneg
  have hQsymm : Qᵀ = Q := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hQPD.isHermitian
  have hQdet_pos : 0 < Q.det := hQPD.det_pos
  have hQdet_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet_pos.ne'
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet_unit
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet_unit
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    calc (Q⁻¹)ᵀ = (Q⁻¹)ᵀ * (Q * Q⁻¹) := by rw [hQQinv, Matrix.mul_one]
      _ = ((Q⁻¹)ᵀ * Qᵀ) * Q⁻¹ := by rw [hQsymm, Matrix.mul_assoc]
      _ = (Q * Q⁻¹)ᵀ * Q⁻¹ := by rw [Matrix.transpose_mul]
      _ = Q⁻¹ := by rw [hQQinv, Matrix.transpose_one, Matrix.one_mul]
  let Z : Ω → (Fin d → ℝ) := fun ω => Q⁻¹ *ᵥ (V ω - μ)
  have hrecon : ∀ ω : Ω, V ω = Q *ᵥ Z ω + μ := by
    intro ω
    dsimp [Z]
    rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec, sub_add_cancel]
  obtain ⟨LQinv, hLQinv⟩ := mulVec_clm Q⁻¹
  have hVg_sub : HasGaussianLaw (fun ω => V ω - μ) P := hasGaussianLaw_sub_const hVg μ
  have hZg : HasGaussianLaw Z P := by
    have heq : Z = fun ω => LQinv (V ω - μ) := by ext ω a; rw [hLQinv]
    rw [heq]; exact hVg_sub.map LQinv
  have hZm : Measurable Z := by
    have heq : Z = LQinv ∘ (fun ω => V ω - μ) := by ext ω a; simp [Z, hLQinv]
    rw [heq]; exact LQinv.continuous.measurable.comp (hVm.sub_const μ)
  have hZa_meas : ∀ a : Fin d, Measurable (fun ω => Z ω a) :=
    fun a => (measurable_pi_apply a).comp hZm
  have hV_mem2 : ∀ a : Fin d, MemLp (fun ω => V ω a) 2 P :=
    fun a => (hVg.eval a).memLp_two
  have hV_int : ∀ a : Fin d, Integrable (fun ω => V ω a) P :=
    fun a => (hVg.eval a).integrable
  have hVsub_mem2 : ∀ a : Fin d, MemLp (fun ω => V ω a - μ a) 2 P :=
    fun a => (hV_mem2 a).sub (memLp_const (μ a))
  have hZ_mean : ∀ a : Fin d, (∫ ω, Z ω a ∂P) = 0 := by
    intro a
    have hexp : (fun ω => Z ω a) = fun ω => ∑ c : Fin d, Q⁻¹ a c * (V ω c - μ c) := by
      ext ω; simp [Z, Matrix.mulVec, dotProduct]
    rw [hexp, integral_finsetSum Finset.univ
      (fun c _ => (show Integrable (fun ω => Q⁻¹ a c * (V ω c - μ c)) P from
        ((hV_int c).sub (integrable_const (μ c))).const_mul (Q⁻¹ a c)))]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_sub (hV_int c) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hZ_cov : ∀ a b : Fin d, cov[fun ω => Z ω a, fun ω => Z ω b; P] =
      (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
    intro a b
    have ha_eq : (fun ω => Z ω a) = fun ω => ∑ c : Fin d, Q⁻¹ a c * (V ω c - μ c) := by
      ext ω; simp [Z, Matrix.mulVec, dotProduct]
    have hb_eq : (fun ω => Z ω b) = fun ω => ∑ l : Fin d, Q⁻¹ b l * (V ω l - μ l) := by
      ext ω; simp [Z, Matrix.mulVec, dotProduct]
    rw [ha_eq, hb_eq, covariance_fun_sum_fun_sum
      (fun c => (hVsub_mem2 c).const_mul (Q⁻¹ a c))
      (fun l => (hVsub_mem2 l).const_mul (Q⁻¹ b l))]
    have hquad_mat : ∑ c : Fin d, ∑ l : Fin d,
        cov[fun ω => Q⁻¹ a c * (V ω c - μ c), fun ω => Q⁻¹ b l * (V ω l - μ l); P] =
        (Q⁻¹ * S * (Q⁻¹)ᵀ) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      conv_rhs =>
        arg 2; ext l
        rw [Finset.sum_mul]
      rw [eq_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_sub_const_left, covariance_sub_const_right]
      · change Q⁻¹ a c * S c l * Q⁻¹ b l = Q⁻¹ a c * (Q⁻¹ b l * S c l)
        ring
      · exact hV_int l
      · exact hV_int c
    have hwhitened : Q⁻¹ * S * (Q⁻¹)ᵀ = 1 := by
      rw [← hQQ, hQinv_symm]
      calc Q⁻¹ * (Q * Q) * Q⁻¹ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQinvQ, hQQinv, Matrix.mul_one]
    rw [hquad_mat, hwhitened]
  have hZ_ind : iIndepFun (fun a ω => Z ω a) P := by
    have hZg' : HasGaussianLaw (fun ω => (fun a => Z ω a)) P := hZg
    refine hZg'.iIndepFun_of_covariance_eq_zero fun a b hab => ?_
    rw [hZ_cov a b, Matrix.one_apply_ne hab]
  have hZ_law : ∀ a : Fin d, P.map (fun ω => Z ω a) = gaussianReal 0 1 := by
    intro a
    rw [(hZg.eval a).map_eq_gaussianReal, hZ_mean a]
    have hvar : Var[fun ω => Z ω a; P] = 1 := by
      rw [← covariance_self (hZa_meas a).aemeasurable, hZ_cov a a, Matrix.one_apply_eq]
    rw [hvar, Real.toNNReal_one]
  -- Absolute continuity of P.map V with respect to volume on Fin d → ℝ
  have hZ_pi : P.map Z = Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
    have hp := map_pi_eq_pi_of_iIndepFun hZa_meas hZ_ind
    simpa [hZ_law] using hp
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hZ_ac : P.map Z ≪ (volume : Measure (Fin d → ℝ)) := by
    rw [hZ_pi, pi_gaussianReal_eq_withDensity d hv1]
    exact withDensity_absolutelyContinuous _ _
  have hV_ac : P.map V ≪ (volume : Measure (Fin d → ℝ)) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hvolA => ?_
    let T_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' Q
    have hdet_ne : LinearMap.det T_lin ≠ 0 := by
      rw [LinearMap.det_toLin']; exact hQdet_pos.ne'
    have hT_meas : Measurable (fun z : Fin d → ℝ => Q *ᵥ z + μ) :=
      (T_lin.continuous_of_finiteDimensional.measurable).add_const μ
    have hV_comp : V = (fun z : Fin d → ℝ => Q *ᵥ z + μ) ∘ Z := by
      ext ω a; exact congr_fun (hrecon ω) a
    rw [hV_comp, ← Measure.map_map hT_meas hZm, Measure.map_apply hT_meas hA]
    have hpre_split : (fun z : Fin d → ℝ => Q *ᵥ z + μ) ⁻¹' A =
        T_lin ⁻¹' ((fun x : Fin d → ℝ => x + μ) ⁻¹' A) := rfl
    have hvol_shift : (volume : Measure (Fin d → ℝ)) ((fun x : Fin d → ℝ => x + μ) ⁻¹' A) = 0 := by
      rwa [measure_preimage_add_right]
    have hvol_pre : (volume : Measure (Fin d → ℝ)) ((fun z : Fin d → ℝ => Q *ᵥ z + μ) ⁻¹' A) = 0 := by
      rw [hpre_split, Measure.addHaar_preimage_linearMap volume hdet_ne, hvol_shift, mul_zero]
    exact hZ_ac hvol_pre
  exact ⟨hQPD, hQQ, hQsymm, hrecon, hZa_meas, hZ_law, hZ_ind, hV_ac⟩

private lemma ae_posDef_gram_of_gaussian_design
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Fin n → Ω → (Fin k → ℝ)}
    (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hindep : iIndepFun X P)
    (hident : ∀ i : Fin n, IdentDistrib (X i) (X ⟨0, by omega⟩) P P)
    (hgauss : HasGaussianLaw (X ⟨0, by omega⟩) P)
    (hdesign :
      (Ch02.covMat P (X ⟨0, by omega⟩)).PosDef ∨
        (2 ≤ k ∧ (∀ i : Fin n, ∀ ω : Ω, X i ω ⟨0, by omega⟩ = 1) ∧
          (Ch02.covMat P (fun ω (r : Fin (k - 1)) => X ⟨0, by omega⟩ ω ⟨r.1 + 1, by omega⟩)).PosDef)) :
    ∀ᵐ ω ∂P, ((Matrix.of fun i j => X i ω j)ᵀ * (Matrix.of fun i j => X i ω j)).PosDef := by
  rcases hdesign with hpd_full | ⟨hk2, h1, hpd_sub⟩
  · -- Case 1: Σ_{XX} ≻ 0 on all k coordinates
    have h0_ac : P.map (X ⟨0, by omega⟩) ≪ (volume : Measure (Fin k → ℝ)) :=
      (gaussian_whitening_iid_stdNormal (hX_meas _) hgauss hpd_full).2.2.2.2.2.2.2
    let Z : Fin k → Ω → (Fin k → ℝ) := fun r => X (Fin.castLE hkn r)
    have hZ_meas : ∀ r : Fin k, Measurable (Z r) := fun r => hX_meas (Fin.castLE hkn r)
    have hZ_ac : ∀ r : Fin k, P.map (Z r) ≪ (volume : Measure (Fin k → ℝ)) := by
      intro r
      rw [(hident (Fin.castLE hkn r)).map_eq]
      exact h0_ac
    have hZ_ind : iIndepFun Z P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let emb : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
      let sets' : Fin n → Set (Fin k → ℝ) := fun i =>
        if h : ∃ r : Fin k, Fin.castLE hkn r = i then sets (Classical.choose h) else Set.univ
      have hsets'_eq : ∀ r : Fin k, sets' (Fin.castLE hkn r) = sets r := by
        intro r
        have hex : ∃ r' : Fin k, Fin.castLE hkn r' = Fin.castLE hkn r := ⟨r, rfl⟩
        have hch : Classical.choose hex = r := Fin.castLE_injective hkn (Classical.choose_spec hex)
        simp only [sets', hex, ↓reduceDIte, hch]
      have hinter : (⋂ r ∈ S, Z r ⁻¹' sets r) = ⋂ i ∈ S.map emb, X i ⁻¹' sets' i := by
        ext ω; simp [Z, emb, hsets'_eq]
      have hsets'_meas : ∀ i ∈ S.map emb, MeasurableSet (sets' i) := by
        intro i hi
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
        change MeasurableSet (sets' (Fin.castLE hkn r))
        rw [hsets'_eq]; exact hsets r hr
      rw [hinter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep (S.map emb) hsets'_meas,
        Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => ?_
      change P (X (Fin.castLE hkn r) ⁻¹' sets' (Fin.castLE hkn r)) = P (Z r ⁻¹' sets r)
      rw [hsets'_eq]
    filter_upwards [ae_linearIndependent_of_iIndepFun_ac le_rfl hZ_meas hZ_ind hZ_ac] with ω hli
    refine (Ch03.posDef_transpose_mul_self_iff _).mpr ?_
    -- First k rows form an invertible k × k matrix `X_top`, so `X_top *ᵥ c = 0 ⇒ c = 0`
    let X_top : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j => Z r ω j
    have hinj_topT : Function.Injective X_topᵀ.mulVec := by
      rw [Fintype.linearIndependent_iff] at hli
      intro u v huv
      have hsub : X_topᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact huv
      have hsum : ∑ r : Fin k, (u - v) r • Z r ω = 0 := by
        ext j
        have hj := congr_fun hsub j
        simpa [X_top, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using hj
      ext r; exact sub_eq_zero.mp (hli (u - v) hsum r)
    have hpd_topT : (X_top * X_topᵀ).PosDef := by
      simpa [Matrix.transpose_transpose] using (Ch03.posDef_transpose_mul_self_iff X_topᵀ).mpr hinj_topT
    have hdet_top : X_top.det ≠ 0 := by
      have hd := hpd_topT.det_pos.ne'
      rw [Matrix.det_mul, Matrix.det_transpose] at hd
      exact left_ne_zero_of_mul hd
    have hdet_unit : IsUnit X_top.det := isUnit_iff_ne_zero.mpr hdet_top
    intro u v huv
    have htop_eq : X_top *ᵥ u = X_top *ᵥ v := by
      ext r
      exact congr_fun huv (Fin.castLE hkn r)
    calc u = (X_top⁻¹ * X_top) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
      _ = X_top⁻¹ *ᵥ (X_top *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = X_top⁻¹ *ᵥ (X_top *ᵥ v) := by rw [htop_eq]
      _ = (X_top⁻¹ * X_top) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = v := by rw [Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
  · -- Case 2: Intercept + nondegenerate (k - 1)-dimensional normal slope vector
    let d : ℕ := k - 1
    let projR : (Fin k → ℝ) →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.pi fun r : Fin d => ContinuousLinearMap.proj ⟨r.1 + 1, by omega⟩
    let R : Fin n → Ω → (Fin d → ℝ) := fun i ω => projR (X i ω)
    have hR_meas : ∀ i : Fin n, Measurable (R i) :=
      fun i => projR.continuous.measurable.comp (hX_meas i)
    have hR0_gauss : HasGaussianLaw (R ⟨0, by omega⟩) P := hgauss.map projR
    have hR0_ac : P.map (R ⟨0, by omega⟩) ≪ (volume : Measure (Fin d → ℝ)) :=
      (gaussian_whitening_iid_stdNormal (hR_meas _) hR0_gauss hpd_sub).2.2.2.2.2.2.2
    have hR_ind : iIndepFun R P :=
      hindep.comp (fun _ => projR) (fun _ => projR.continuous.measurable)
    let i₀ : Fin n := ⟨0, by omega⟩
    let idx : Fin d → Fin n := fun r => ⟨r.1 + 1, by omega⟩
    have hidx_inj : Function.Injective idx := by
      intro r₁ r₂ h; ext; exact Nat.add_right_cancel (Fin.ext_iff.mp h)
    have hidx_ne0 : ∀ r : Fin d, idx r ≠ i₀ := by
      intro r h; exact Nat.succ_ne_zero r.1 (Fin.ext_iff.mp h)
    let R_rest : Ω → (Fin d → (Fin d → ℝ)) := fun ω r => R (idx r) ω
    have hR_rest_meas : Measurable R_rest := measurable_pi_iff.mpr fun r => hR_meas (idx r)
    -- Independence of R i₀ and R_rest
    have hind_0_rest : IndepFun (R i₀) R_rest P := by
      let S₀ : Finset (Fin n) := {i₀}
      let S_rest : Finset (Fin n) := Finset.univ.image idx
      have hdisj : Disjoint S₀ S_rest := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        exact hidx_ne0 r hr
      have hsplit := hR_ind.indepFun_finset S₀ S_rest hdisj hR_meas
      let p₀ : (∀ j : S₀, Fin d → ℝ) → (Fin d → ℝ) := fun u => u ⟨i₀, by simp [S₀]⟩
      let p_rest : (∀ j : S_rest, Fin d → ℝ) → (Fin d → (Fin d → ℝ)) :=
        fun u r => u ⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩
      have hp₀ : Measurable p₀ := measurable_pi_apply (⟨i₀, by simp [S₀]⟩ : S₀)
      have hp_rest : Measurable p_rest := measurable_pi_iff.mpr fun r =>
        measurable_pi_apply (⟨idx r, Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩ : S_rest)
      exact hsplit.comp hp₀ hp_rest
    -- Also coordinates of R_rest are iIndepFun with law = P.map (R i₀) ≪ volume
    have hR_rest_iInd : iIndepFun (fun r ω => R (idx r) ω) P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let emb : Fin d ↪ Fin n := ⟨idx, hidx_inj⟩
      let sets' : Fin n → Set (Fin d → ℝ) := fun i =>
        if h : ∃ r : Fin d, idx r = i then sets (Classical.choose h) else Set.univ
      have hsets'_eq : ∀ r : Fin d, sets' (idx r) = sets r := by
        intro r
        have hex : ∃ r' : Fin d, idx r' = idx r := ⟨r, rfl⟩
        have hch : Classical.choose hex = r := hidx_inj (Classical.choose_spec hex)
        simp only [sets', hex, ↓reduceDIte, hch]
      have hinter : (⋂ r ∈ S, R (idx r) ⁻¹' sets r) = ⋂ i ∈ S.map emb, R i ⁻¹' sets' i := by
        ext ω; simp [emb, hsets'_eq]
      have hsets'_meas : ∀ i ∈ S.map emb, MeasurableSet (sets' i) := by
        intro i hi
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
        change MeasurableSet (sets' (idx r))
        rw [hsets'_eq]; exact hsets r hr
      rw [hinter, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hR_ind (S.map emb) hsets'_meas,
        Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => ?_
      change P (R (idx r) ⁻¹' sets' (idx r)) = P (R (idx r) ⁻¹' sets r)
      rw [hsets'_eq]
    -- For every fixed y₀ : Fin d → ℝ, fun r ω => R (idx r) ω - y₀ is iIndepFun and AC wrt volume
    have hshift_null : ∀ y₀ : Fin d → ℝ,
        (P.map R_rest) {u : Fin d → (Fin d → ℝ) | ¬ LinearIndependent ℝ (fun r => u r - y₀)} = 0 := by
      intro y₀
      let Z_y : Fin d → Ω → (Fin d → ℝ) := fun r ω => R (idx r) ω - y₀
      have hsub_y : Measurable (fun x : Fin d → ℝ => x - y₀) :=
        (continuous_sub_right y₀).measurable
      have hZy_meas : ∀ r : Fin d, Measurable (Z_y r) := fun r => (hR_meas (idx r)).sub_const y₀
      have hZy_ind : iIndepFun Z_y P :=
        hR_rest_iInd.comp (fun _ x => x - y₀) (fun _ => hsub_y)
      have hZy_ac : ∀ r : Fin d, P.map (Z_y r) ≪ (volume : Measure (Fin d → ℝ)) := by
        intro r
        refine Measure.AbsolutelyContinuous.mk fun A hA hvolA => ?_
        have hZr_eq : P.map (Z_y r) = (P.map (R i₀)).map (fun x => x - y₀) := by
          have h1 : P.map (R (idx r)) = P.map (R i₀) := by
            have hid := (hident (idx r)).comp projR.continuous.measurable
            exact hid.map_eq
          change P.map ((fun x => x - y₀) ∘ R (idx r)) = _
          rw [← Measure.map_map hsub_y (hR_meas (idx r)), h1]
        rw [hZr_eq, Measure.map_apply hsub_y hA]
        have hvol_pre : (volume : Measure (Fin d → ℝ)) ((fun x => x - y₀) ⁻¹' A) = 0 := by
          simp_rw [sub_eq_add_neg]
          rwa [measure_preimage_add_right]
        exact hR0_ac hvol_pre
      have hae := ae_linearIndependent_of_iIndepFun_ac le_rfl hZy_meas hZy_ind hZy_ac
      have hsub_meas : Measurable (fun u : Fin d → (Fin d → ℝ) => fun r => u r - y₀) :=
        (continuous_pi fun r => (continuous_apply r).sub continuous_const).measurable
      have hpre_sub : {u : Fin d → (Fin d → ℝ) | ¬ LinearIndependent ℝ (fun r => u r - y₀)} =
          (fun u : Fin d → (Fin d → ℝ) => fun r => u r - y₀) ⁻¹'
            {u : Fin d → (Fin d → ℝ) | ¬ LinearIndependent ℝ u} := rfl
      rw [hpre_sub, Measure.map_apply hR_rest_meas
        (hsub_meas (measurableSet_not_linearIndependent_rows d d))]
      exact MeasureTheory.ae_iff.mp hae
    -- Fubini over (R i₀, R_rest) shows LinearIndependent ℝ (fun r => R (idx r) ω - R i₀ ω) a.s.
    have hae_diff : ∀ᵐ ω ∂P, LinearIndependent ℝ (fun r : Fin d => R (idx r) ω - R i₀ ω) := by
      let bad2 : Set ((Fin d → ℝ) × (Fin d → (Fin d → ℝ))) :=
        (fun p => fun r => p.2 r - p.1) ⁻¹' {u : Fin d → (Fin d → ℝ) | ¬ LinearIndependent ℝ u}
      have hdiff_cont : Continuous
          (fun p : (Fin d → ℝ) × (Fin d → (Fin d → ℝ)) => fun r : Fin d => p.2 r - p.1) :=
        continuous_pi fun r => ((continuous_apply r).comp continuous_snd).sub continuous_fst
      have hbad2_meas : MeasurableSet bad2 :=
        hdiff_cont.measurable (measurableSet_not_linearIndependent_rows d d)
      have hprob0 : IsProbabilityMeasure (P.map (R i₀)) :=
        ⟨by rw [Measure.map_apply (hR_meas i₀) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hprob_rest : IsProbabilityMeasure (P.map R_rest) :=
        ⟨by rw [Measure.map_apply hR_rest_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hprod_eq : P.map (fun ω => (R i₀ ω, R_rest ω)) = (P.map (R i₀)).prod (P.map R_rest) :=
        (indepFun_iff_map_prod_eq_prod_map_map (hR_meas i₀).aemeasurable
          hR_rest_meas.aemeasurable).mp hind_0_rest
      rw [MeasureTheory.ae_iff]
      have hpre_eq : {ω : Ω | ¬ LinearIndependent ℝ (fun r : Fin d => R (idx r) ω - R i₀ ω)} =
          (fun ω => (R i₀ ω, R_rest ω)) ⁻¹' bad2 := rfl
      rw [hpre_eq, ← Measure.map_apply ((hR_meas i₀).prodMk hR_rest_meas) hbad2_meas,
        hprod_eq, Measure.prod_apply hbad2_meas]
      exact lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad2_meas) |>.mpr
        (ae_of_all _ hshift_null)
    filter_upwards [hae_diff] with ω hli_diff
    refine (Ch03.posDef_transpose_mul_self_iff _).mpr ?_
    -- If (X ω) *ᵥ c = 0, subtracting row i₀ from row idx r kills c 0 and forces slope coords = 0
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s => R (idx r) ω s - R i₀ ω s
    have hinj_DT : Function.Injective Dᵀ.mulVec := by
      rw [Fintype.linearIndependent_iff] at hli_diff
      intro u v huv
      have hsub : Dᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact huv
      have hsum : ∑ r : Fin d, (u - v) r • (R (idx r) ω - R i₀ ω) = 0 := by
        ext s
        have hs := congr_fun hsub s
        simpa [D, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, mul_comm] using hs
      ext r; exact sub_eq_zero.mp (hli_diff (u - v) hsum r)
    have hpd_DT : (D * Dᵀ).PosDef := by
      simpa [Matrix.transpose_transpose] using (Ch03.posDef_transpose_mul_self_iff Dᵀ).mpr hinj_DT
    have hdet_D : IsUnit D.det := isUnit_iff_ne_zero.mpr <| by
      have hd := hpd_DT.det_pos.ne'
      rw [Matrix.det_mul, Matrix.det_transpose] at hd
      exact left_ne_zero_of_mul hd
    intro u v huv
    let c : Fin k → ℝ := u - v
    have hXc : (Matrix.of fun i j => X i ω j) *ᵥ c = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact huv
    let c_slope : Fin d → ℝ := fun s => c ⟨s.1 + 1, by omega⟩
    -- Split any row's dot product into j = 0 plus s : Fin d
    have hrow_split : ∀ i : Fin n,
        ((Matrix.of fun i' j => X i' ω j) *ᵥ c) i =
          c ⟨0, by omega⟩ + ∑ s : Fin d, R i ω s * c_slope s := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      -- Use Finset.sum_erase_add at 0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)),
        h1 i ω, one_mul]
      congr 1
      refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by
          have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ h => by
          have h1a : a₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha₁).1 (Fin.ext h0)
          have h2a : a₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha₂).1 (Fin.ext h0)
          have heq := Fin.ext_iff.mp h
          dsimp at heq
          exact Fin.ext (by omega))
        (fun s _ => ⟨⟨s.1 + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h => Nat.succ_ne_zero s.1 (Fin.ext_iff.mp h), Finset.mem_univ _⟩,
          Fin.ext (Nat.add_sub_cancel s.1 1)⟩)
        (fun j hj => ?_)
      have hj0 : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hj_rec : (⟨j.1 - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hj0))
      change X i ω j * c j = X i ω ⟨j.1 - 1 + 1, _⟩ * c ⟨j.1 - 1 + 1, _⟩
      rw [hj_rec]
    have hDc0 : D *ᵥ c_slope = 0 := by
      ext r
      have hr := congr_fun hXc (idx r)
      have h0 := congr_fun hXc i₀
      rw [Pi.zero_apply, hrow_split (idx r)] at hr
      rw [Pi.zero_apply, hrow_split i₀] at h0
      have hdiff : ∑ s : Fin d, R (idx r) ω s * c_slope s - ∑ s : Fin d, R i₀ ω s * c_slope s = 0 := by
        linarith
      rw [← Finset.sum_sub_distrib] at hdiff
      simpa [D, Matrix.mulVec, dotProduct, sub_mul] using hdiff
    have hc_slope0 : c_slope = 0 := by
      calc c_slope = (D⁻¹ * D) *ᵥ c_slope := by rw [Matrix.nonsing_inv_mul _ hdet_D, Matrix.one_mulVec]
        _ = D⁻¹ *ᵥ (D *ᵥ c_slope) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hDc0, Matrix.mulVec_zero]
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      have h0 := congr_fun hXc i₀
      rw [Pi.zero_apply, hrow_split i₀, hc_slope0] at h0
      simpa using h0
    ext j
    by_cases hj : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hjeq]; exact sub_eq_zero.mp hc0
    · have hjeq : j = ⟨(j.1 - 1) + 1, by omega⟩ :=
        (Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hj))).symm
      have hs0 := congr_fun hc_slope0 ⟨j.1 - 1, by omega⟩
      dsimp [c_slope, c] at hs0
      rw [hjeq]; exact sub_eq_zero.mp hs0


private lemma measurable_matrix_det {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j : ι, Measurable (fun ω => M ω i j)) :
    Measurable (fun ω => (M ω).det) := by
  have heq : (fun ω => (M ω).det) =
      fun ω => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, M ω (σ i) i := by
    ext ω; exact Matrix.det_apply (M ω)
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM (σ i) i).const_smul (Equiv.Perm.sign σ : ℤ)

private lemma measurable_matrix_inv_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j : ι, Measurable (fun ω => M ω i j))
    (a b : ι) :
    Measurable (fun ω => (M ω)⁻¹ a b) := by
  have hdet_m : Measurable (fun ω => (M ω).det) := measurable_matrix_det hM
  have hadj_m : Measurable (fun ω => (M ω).adjugate a b) := by
    have heq : (fun ω => (M ω).adjugate a b) =
        fun ω => ((M ω)ᵀ.updateCol b (Pi.single a 1)).det := by
      ext ω
      rw [Matrix.adjugate_def, Matrix.of_apply, Matrix.cramer_apply]
    rw [heq]
    refine measurable_matrix_det fun r c => ?_
    by_cases hcb : c = b
    · subst hcb; simp only [Matrix.updateCol_self]; exact measurable_const
    · simp only [Matrix.updateCol_ne hcb, Matrix.transpose_apply]
      exact hM c r
  have hinv_eq : (fun ω => (M ω)⁻¹ a b) = fun ω => ((M ω).det)⁻¹ * (M ω).adjugate a b := by
    ext ω
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (measurable_inv.comp hdet_m).mul hadj_m

private lemma measurable_gram_inv_apply {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {X : Ω → Matrix ι κ ℝ}
    (hX : ∀ i a, Measurable (fun ω => X ω i a)) (a b : κ) :
    Measurable (fun ω => ((X ω)ᵀ * X ω)⁻¹ a b) := by
  refine measurable_matrix_inv_apply (fun c₁ c₂ => ?_) a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun i _ => (hX i c₁).mul (hX i c₂)

private lemma measurable_olsCoef_of_measurable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {Xmat : Ω → Matrix (Fin n) (Fin k) ℝ} {Yvec : Ω → Fin n → ℝ}
    (hX : Measurable Xmat) (hY : Measurable Yvec) :
    Measurable (fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω)) := by
  have hXe : ∀ (i : Fin n) (a : Fin k), Measurable (fun ω => Xmat ω i a) :=
    fun i a => (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hX)
  have hYe : ∀ i : Fin n, Measurable (fun ω => Yvec ω i) :=
    fun i => (measurable_pi_apply i).comp hY
  refine measurable_pi_iff.mpr fun j => ?_
  have heq : (fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω) j) =
      fun ω => ∑ l : Fin k, ((Xmat ω)ᵀ * Xmat ω)⁻¹ j l * ∑ i : Fin n, Xmat ω i l * Yvec ω i := by
    ext ω; simp [Ch03.olsCoef, Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.measurable_sum _ fun l _ =>
    (measurable_gram_inv_apply hXe j l).mul
      (Finset.measurable_sum _ fun i _ => (hXe i l).mul (hYe i))

private lemma rpow_add_le_two_rpow_mul_add {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hab_le : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax_nn : 0 ≤ max a b := le_max_of_le_left ha
  calc (a + b) ^ r ≤ (2 * max a b) ^ r :=
        Real.rpow_le_rpow (add_nonneg ha hb) hab_le hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow two_pos.le hmax_nn
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
        rcases max_choice a b with h | h <;> rw [h]
        · linarith [Real.rpow_nonneg hb r]
        · linarith [Real.rpow_nonneg ha r]

private lemma gaussian_obs_indep_design_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} [NeZero n] {Z : Fin n → Ω → ℝ × (Fin k → ℝ)} {β : Fin k → ℝ}
    {σ2 : ℝ} (hσ2 : 0 ≤ σ2)
    (h41 : Assumption4_1 P Z)
    (hce : P[fun ω => (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j |
      MeasurableSpace.comap (fun ω => (Z 0 ω).2) inferInstance] =ᵐ[P] 0)
    (hvar_e : Var[fun ω => (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j; P] = σ2)
    (hgauss : HasGaussianLaw
      (fun ω => ((Z 0 ω).2, (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j)) P) :
    let X : Fin n → Ω → (Fin k → ℝ) := fun i ω => (Z i ω).2
    let e : Fin n → Ω → ℝ := fun i ω => (Z i ω).1 - ∑ j : Fin k, (Z i ω).2 j * β j
    let Xmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i j => X i ω j
    let evec : Ω → Fin n → ℝ := fun ω i => e i ω
    (∀ i : Fin n, Measurable (X i)) ∧
      (∀ i : Fin n, Measurable (e i)) ∧
      iIndepFun X P ∧
      (∀ i : Fin n, IdentDistrib (X i) (X 0) P P) ∧
      HasGaussianLaw (X 0) P ∧
      iIndepFun e P ∧
      (∀ i : Fin n, P.map (e i) = gaussianReal 0 σ2.toNNReal) ∧
      IndepFun Xmat evec P := by
  intro X e Xmat evec
  have _ := hσ2
  have hX_meas : ∀ i : Fin n, Measurable (X i) :=
    fun i => measurable_snd.comp (h41.measurable i)
  let f_err : ℝ × (Fin k → ℝ) → ℝ := fun z => z.1 - ∑ j : Fin k, z.2 j * β j
  have hferr_meas : Measurable f_err :=
    (continuous_fst.sub (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul continuous_const)).measurable
  have he_meas : ∀ i : Fin n, Measurable (e i) := fun i => hferr_meas.comp (h41.measurable i)
  have hX_ind : iIndepFun X P := h41.indep.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have he_ind : iIndepFun e P := h41.indep.comp (fun _ => f_err) (fun _ => hferr_meas)
  have hX_ident : ∀ i : Fin n, IdentDistrib (X i) (X 0) P P :=
    fun i => (h41.identDistrib i).comp measurable_snd
  have he_ident : ∀ i : Fin n, IdentDistrib (e i) (e 0) P P :=
    fun i => (h41.identDistrib i).comp hferr_meas
  have hX0_gauss : HasGaussianLaw (X 0) P := hgauss.fst
  have he0_gauss : HasGaussianLaw (e 0) P := hgauss.snd
  -- Mean and cross-covariance of e 0 from E[e 0 | X 0] = 0
  have he0_int : Integrable (e 0) P := he0_gauss.integrable
  have he0_mean : (∫ ω, e 0 ω ∂P) = 0 := by
    rw [← integral_condExp (hX_meas 0).comap_le, integral_congr_ae hce]
    simp
  have he_law : ∀ i : Fin n, P.map (e i) = gaussianReal 0 σ2.toNNReal := by
    intro i
    rw [(he_ident i).map_eq, he0_gauss.map_eq_gaussianReal, he0_mean, hvar_e]
  -- Zero cross-covariance between X 0 · j and e 0 ⇒ IndepFun (X 0) (e 0) P
  have hcov0 : ∀ j : Fin k, cov[fun ω => X 0 ω j, e 0; P] = 0 := by
    intro j
    have hX0j_mem : MemLp (fun ω => X 0 ω j) 2 P := (hX0_gauss.eval j).memLp_two
    have he0_mem : MemLp (e 0) 2 P := he0_gauss.memLp_two
    have hmul_int : Integrable (fun ω => X 0 ω j * e 0 ω) P := hX0j_mem.integrable_mul he0_mem
    have hX0j_sm : StronglyMeasurable[MeasurableSpace.comap (X 0) inferInstance]
        (fun ω => X 0 ω j) := by
      have hm_j : Measurable[MeasurableSpace.comap (X 0) inferInstance] (fun ω => X 0 ω j) :=
        (@measurable_pi_apply (Fin k) (fun _ => ℝ) _ j).comp (Measurable.of_comap_le le_rfl)
      exact hm_j.stronglyMeasurable
    have hmul_int_zero : (∫ ω, X 0 ω j * e 0 ω ∂P) = 0 := by
      rw [← integral_condExp (hX_meas 0).comap_le]
      have hpull := condExp_mul_of_stronglyMeasurable_left hX0j_sm hmul_int he0_int
      have hae0 : P[fun ω => X 0 ω j * e 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0 := by
        filter_upwards [hpull, hce] with ω h1 h2
        simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
        change P[((fun ω' => X 0 ω' j) * e 0) | MeasurableSpace.comap (X 0) inferInstance] ω = 0
        rw [h1]
        dsimp only [X, e]
        rw [h2, mul_zero]
      rw [integral_congr_ae hae0]
      simp
    rw [covariance_eq_sub hX0j_mem he0_mem, he0_mean, mul_zero, sub_zero]
    exact hmul_int_zero
  have hind0 : IndepFun (X 0) (e 0) P := by
    let Y_unit : Unit → Ω → ℝ := fun _ => e 0
    have hg_pair : HasGaussianLaw (fun ω => (fun j : Fin k => X 0 ω j, fun _ : Unit => e 0 ω)) P := by
      let L : ((Fin k → ℝ) × ℝ) →L[ℝ] ((Fin k → ℝ) × (Unit → ℝ)) :=
        ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ)
          (ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      exact hgauss.map L
    have hind_eval := hg_pair.indepFun_of_covariance_eval (fun j _ => hcov0 j)
    have heval : e 0 = (fun u : Unit → ℝ => u ()) ∘ (fun ω (_ : Unit) => e 0 ω) := rfl
    rw [heval]
    exact hind_eval.comp measurable_id (measurable_pi_apply ())
  -- Joint product law across i : Fin n via arrowProdEquivProdArrow
  let pairFn : ℝ × (Fin k → ℝ) → (Fin k → ℝ) × ℝ := fun z => (z.2, f_err z)
  have hpairFn_meas : Measurable pairFn := measurable_snd.prodMk hferr_meas
  let W : Fin n → Ω → (Fin k → ℝ) × ℝ := fun i => pairFn ∘ Z i
  have hW_meas : ∀ i : Fin n, Measurable (W i) := fun i => hpairFn_meas.comp (h41.measurable i)
  have hW_ind : iIndepFun W P := h41.indep.comp (fun _ => pairFn) (fun _ => hpairFn_meas)
  have hW0_law : P.map (W 0) = (P.map (X 0)).prod (P.map (e 0)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX_meas 0).aemeasurable (he_meas 0).aemeasurable).mp hind0
  have hWi_law : ∀ i : Fin n, P.map (W i) = (P.map (X 0)).prod (P.map (e 0)) := by
    intro i
    rw [((h41.identDistrib i).comp hpairFn_meas).map_eq, hW0_law]
  have hW_pi : P.map (fun ω i => W i ω) =
      Measure.pi (fun _ : Fin n => (P.map (X 0)).prod (P.map (e 0))) := by
    rw [map_pi_eq_pi_of_iIndepFun hW_meas hW_ind]
    congr 1; funext i; exact hWi_law i
  have hprobX0 : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply (hX_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprobe0 : IsProbabilityMeasure (P.map (e 0)) :=
    ⟨by rw [Measure.map_apply (he_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpres := measurePreserving_arrowProdEquivProdArrow (Fin k → ℝ) ℝ (Fin n)
    (fun _ => P.map (X 0)) (fun _ => P.map (e 0))
  let Xrow : Ω → Fin n → (Fin k → ℝ) := fun ω i => X i ω
  have hXrow_meas : Measurable Xrow := measurable_pi_iff.mpr hX_meas
  have hevec_meas : Measurable evec := measurable_pi_iff.mpr he_meas
  have hXe_prod : P.map (fun ω => (Xrow ω, evec ω)) =
      (Measure.pi fun _ : Fin n => P.map (X 0)).prod (Measure.pi fun _ : Fin n => P.map (e 0)) := by
    have hcomp : (fun ω => (Xrow ω, evec ω)) =
        (MeasurableEquiv.arrowProdEquivProdArrow (Fin k → ℝ) ℝ (Fin n)) ∘ (fun ω i => W i ω) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.mpr hW_meas),
      hW_pi, hpres.map_eq]
  have hXrow_law : P.map Xrow = Measure.pi (fun _ : Fin n => P.map (X 0)) := by
    rw [map_pi_eq_pi_of_iIndepFun hX_meas hX_ind]
    congr 1; funext i; exact (hX_ident i).map_eq
  have hevec_law : P.map evec = Measure.pi (fun _ : Fin n => P.map (e 0)) := by
    rw [map_pi_eq_pi_of_iIndepFun he_meas he_ind]
    congr 1; funext i; exact (he_ident i).map_eq
  have hind_Xrow_evec : IndepFun Xrow evec P :=
    (indepFun_iff_map_prod_eq_prod_map_map hXrow_meas.aemeasurable hevec_meas.aemeasurable).mpr
      (by rw [hXe_prod, hXrow_law, hevec_law])
  have hof_meas : Measurable (Matrix.of : (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hind_Xmat_evec : IndepFun Xmat evec P :=
    hind_Xrow_evec.comp hof_meas measurable_id
  exact ⟨hX_meas, he_meas, hX_ind, hX_ident, hX0_gauss, he_ind, he_law, hind_Xmat_evec⟩

private lemma ols_norm_rpow_iff_diag_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {Xmat : Ω → Matrix (Fin n) (Fin k) ℝ} {Yvec evec : Ω → Fin n → ℝ} {β : Fin k → ℝ}
    (hXmat_meas : Measurable Xmat) (hYvec_meas : Measurable Yvec) (hevec_meas : Measurable evec)
    (hind_Xe : IndepFun Xmat evec P)
    (he_ind : iIndepFun (fun i ω => evec ω i) P)
    (he_law : ∀ i : Fin n, P.map (fun ω => evec ω i) = gaussianReal 0 σ2.toNNReal)
    (hY_eq : ∀ ω : Ω, Yvec ω = Xmat ω *ᵥ β + evec ω)
    (hXpd_ae : ∀ᵐ ω ∂P, ((Xmat ω)ᵀ * Xmat ω).PosDef) :
    Integrable (fun ω => ‖Ch03.olsCoef (Xmat ω) (Yvec ω)‖ ^ r) P ↔
      ∀ j : Fin k, Integrable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) P := by
  let βhat : Ω → Fin k → ℝ := fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω)
  have hβhat_meas : Measurable βhat := measurable_olsCoef_of_measurable hXmat_meas hYvec_meas
  have hnorm_meas : Measurable (fun v : Fin k → ℝ => ‖v‖ ^ r) :=
    (continuous_norm.rpow_const fun _ => Or.inr hr.le).measurable
  -- Step 1: ‖β̂‖^r integrable ↔ ‖β̂ - β‖^r integrable
  have hshift_iff : Integrable (fun ω => ‖βhat ω‖ ^ r) P ↔
      Integrable (fun ω => ‖βhat ω - β‖ ^ r) P := by
    constructor
    · intro hint
      have hdom : Integrable (fun ω => (2 : ℝ) ^ r * (‖βhat ω‖ ^ r + ‖β‖ ^ r)) P :=
        (hint.add (integrable_const _)).const_mul _
      refine Integrable.mono' hdom
        (hnorm_meas.comp (hβhat_meas.sub_const β)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (βhat ω) β) hr.le).trans
        (rpow_add_le_two_rpow_mul_add hr (norm_nonneg _) (norm_nonneg _))
    · intro hint
      have hdom : Integrable (fun ω => (2 : ℝ) ^ r * (‖βhat ω - β‖ ^ r + ‖β‖ ^ r)) P :=
        (hint.add (integrable_const _)).const_mul _
      refine Integrable.mono' hdom (hnorm_meas.comp hβhat_meas).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have htri : ‖βhat ω‖ ≤ ‖βhat ω - β‖ + ‖β‖ := by
        simpa using norm_add_le (βhat ω - β) β
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hr.le).trans
        (rpow_add_le_two_rpow_mul_add hr (norm_nonneg _) (norm_nonneg _))
  -- Step 2: ‖β̂ - β‖^r integrable ↔ ∀ j : Fin k, |β̂ j - β j|^r integrable
  have hcoord_iff : Integrable (fun ω => ‖βhat ω - β‖ ^ r) P ↔
      ∀ j : Fin k, Integrable (fun ω => |βhat ω j - β j| ^ r) P := by
    have habs_rpow_meas : Measurable (fun t : ℝ => |t| ^ r) :=
      (continuous_abs.rpow_const fun _ => Or.inr hr.le).measurable
    constructor
    · intro hint j
      refine Integrable.mono' hint
        (habs_rpow_meas.comp (((measurable_pi_apply j).comp hβhat_meas).sub_const (β j))).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (norm_le_pi_norm (βhat ω - β) j) hr.le
    · intro hall
      have hsum_int : Integrable (fun ω => ∑ j : Fin k, |βhat ω j - β j| ^ r) P :=
        integrable_finsetSum Finset.univ fun j _ => hall j
      refine Integrable.mono' hsum_int
        (hnorm_meas.comp (hβhat_meas.sub_const β)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      obtain ⟨j_max, _, hj_max⟩ :=
        Finset.exists_max_image Finset.univ (fun j : Fin k => |βhat ω j - β j|) Finset.univ_nonempty
      have hnorm_le : ‖βhat ω - β‖ ≤ |βhat ω j_max - β j_max| :=
        (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => hj_max j (Finset.mem_univ j)
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr.le).trans
        (Finset.single_le_sum (f := fun j : Fin k => |βhat ω j - β j| ^ r)
          (fun m _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j_max))
  rw [hshift_iff, hcoord_iff]
  -- Step 3: For each j : Fin k, Tonelli over IndepFun Xmat evec P + Gaussian moment theorem_5_4
  refine forall_congr' fun j => ?_
  let A_fn : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin n) ℝ := fun x => (xᵀ * x)⁻¹ * xᵀ
  have hid_entry : ∀ (i : Fin n) (b : Fin k),
      Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => x i b) :=
    fun i b => (measurable_pi_apply b).comp (measurable_pi_apply i)
  have hA_meas : Measurable A_fn := by
    dsimp [A_fn]
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun b _ =>
      (measurable_gram_inv_apply hid_entry a b).mul (hid_entry i b)
  let G : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ :=
    fun p => |∑ i : Fin n, A_fn p.1 j i * p.2 i| ^ r
  have hG_meas : Measurable G := by
    refine (continuous_abs.rpow_const fun _ => Or.inr hr.le).measurable.comp ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((measurable_pi_apply i).comp ((measurable_pi_apply j).comp (hA_meas.comp measurable_fst))).mul
      ((measurable_pi_apply i).comp measurable_snd))
  have hae_G : (fun ω => |βhat ω j - β j| ^ r) =ᵐ[P] fun ω => G (Xmat ω, evec ω) := by
    filter_upwards [hXpd_ae] with ω hpd
    dsimp [βhat, G, A_fn]
    rw [hY_eq ω, Ch03.olsCoef_linear_model hpd β (evec ω)]
    simp only [Pi.add_apply, add_sub_cancel_left]
    congr 2
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have hv_meas : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => ((xᵀ * x)⁻¹ j j) ^ (r / 2)) :=
    (measurable_gram_inv_apply hid_entry j j).pow_const (r / 2)
  rw [integrable_congr hae_G]
  -- Evaluate inner integral ∫⁻ u, ofReal (G (x, u)) ∂(P.map evec) for any x with (xᵀ * x).PosDef
  obtain ⟨hint_std, hval_std⟩ := Hansen_PSE.Ch05.theorem_5_4 hr
  set c_r : ℝ := (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2)
  have hcr_pos : 0 < c_r := by
    dsimp [c_r]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by positivity))
  have hstd_lint : (∫⁻ z : ℝ, ENNReal.ofReal (|z| ^ r) ∂(gaussianReal 0 1)) = ENNReal.ofReal c_r := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_std
      (ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg z) r), hval_std]
  have hinner_eval : ∀ x : Matrix (Fin n) (Fin k) ℝ, (xᵀ * x).PosDef →
      (∫⁻ u : Fin n → ℝ, ENNReal.ofReal (G (x, u)) ∂(P.map evec)) =
        ENNReal.ofReal (σ2 ^ (r / 2) * c_r) * ENNReal.ofReal (((xᵀ * x)⁻¹ j j) ^ (r / 2)) := by
    intro x hx_pd
    have hudet : IsUnit (xᵀ * x).det := (Matrix.isUnit_iff_isUnit_det _).mp hx_pd.isUnit
    have hinv_symm : ((xᵀ * x)⁻¹)ᵀ = (xᵀ * x)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hx_pd.inv.isHermitian
    let w : Fin n → ℝ := fun i => A_fn x j i
    have hw_sq : ∑ i : Fin n, (w i) ^ 2 = (xᵀ * x)⁻¹ j j := by
      have hprod : A_fn x * (A_fn x)ᵀ = (xᵀ * x)⁻¹ := by
        dsimp [A_fn]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm]
        calc (xᵀ * x)⁻¹ * xᵀ * (x * (xᵀ * x)⁻¹)
            = (xᵀ * x)⁻¹ * ((xᵀ * x) * (xᵀ * x)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = (xᵀ * x)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hudet, Matrix.mul_one]
      have hjj := congr_fun (congr_fun hprod j) j
      simpa [w, Matrix.mul_apply, Matrix.transpose_apply, sq] using hjj
    have hvjj_pos : 0 < (xᵀ * x)⁻¹ j j := by
      have hne0 : Pi.single (M := fun _ : Fin k => ℝ) j (1 : ℝ) ≠ 0 := fun h0 => by
        have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 j
        norm_num at h10
      simpa [star_trivial, Matrix.mulVec_single, dotProduct_single] using
        hx_pd.inv.dotProduct_mulVec_pos hne0
    let τ : ℝ := Real.sqrt (σ2 * (xᵀ * x)⁻¹ j j)
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (mul_pos hσ2 hvjj_pos)
    -- Show S_w(ω) := ∑ i, w i * evec ω i has law gaussianReal 0 ⟨τ^2, _⟩, so τ⁻¹ * S_w ~ N(0, 1)
    let S_w : Ω → ℝ := fun ω => ∑ i : Fin n, w i * evec ω i
    have he_gauss_i : ∀ i : Fin n, HasGaussianLaw (fun ω => w i * evec ω i) P := by
      intro i
      have hi : HasLaw (fun ω => evec ω i) (gaussianReal 0 σ2.toNNReal) P :=
        ⟨((measurable_pi_apply i).comp hevec_meas).aemeasurable, he_law i⟩
      exact (hi.hasGaussianLaw).fun_smul (w i)
    have hw_ind : iIndepFun (fun i ω => w i * evec ω i) P :=
      he_ind.comp (fun i t => w i * t) (fun i => measurable_const_mul (w i))
    have hSw_gauss : HasGaussianLaw S_w P := hw_ind.hasGaussianLaw_fun_sum he_gauss_i
    have hSw_meas : Measurable S_w :=
      Finset.measurable_sum _ fun i _ => (measurable_const_mul (w i)).comp
        ((measurable_pi_apply i).comp hevec_meas)
    have hei_m : ∀ i : Fin n, Measurable (fun ω => evec ω i) :=
      fun i => (measurable_pi_apply i).comp hevec_meas
    have hei_mean : ∀ i : Fin n, (∫ ω, evec ω i ∂P) = 0 := by
      intro i
      have hm := integral_map (μ := P) (hei_m i).aemeasurable aestronglyMeasurable_id
      simp only [id_eq] at hm
      rw [he_law i, integral_id_gaussianReal] at hm
      exact hm.symm
    have hei_var : ∀ i : Fin n, Var[fun ω => evec ω i; P] = σ2 := by
      intro i
      have hv := variance_map (μ := P) aemeasurable_id (hei_m i).aemeasurable
      rw [he_law i, variance_id_gaussianReal, Real.coe_toNNReal σ2 hσ2.le] at hv
      simpa using hv.symm
    have hSw_mean : (∫ ω, S_w ω ∂P) = 0 := by
      dsimp [S_w]
      rw [integral_finsetSum Finset.univ fun i _ => (he_gauss_i i).integrable]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, hei_mean i, mul_zero]
    have hSw_var : Var[S_w; P] = τ ^ 2 := by
      have hpair : Pairwise fun i₁ i₂ : Fin n =>
          IndepFun (fun ω => w i₁ * evec ω i₁) (fun ω => w i₂ * evec ω i₂) P :=
        fun i₁ i₂ hne => hw_ind.indepFun hne
      have hv_sum : Var[∑ i : Fin n, (fun ω => w i * evec ω i); P] =
          ∑ i : Fin n, Var[fun ω => w i * evec ω i; P] :=
        IndepFun.variance_sum (fun i _ => (he_gauss_i i).memLp_two) (fun i₁ _ i₂ _ h => hpair h)
      have hSw_fn : S_w = ∑ i : Fin n, (fun ω => w i * evec ω i) := by ext ω; simp [S_w]
      rw [hSw_fn, hv_sum]
      have hterms : ∀ i : Fin n, Var[fun ω => w i * evec ω i; P] = (w i) ^ 2 * σ2 := by
        intro i; rw [variance_const_mul, hei_var i]
      simp_rw [hterms, ← Finset.sum_mul, hw_sq]
      dsimp [τ]
      rw [Real.sq_sqrt (mul_pos hσ2 hvjj_pos).le, mul_comm]
    let Z_std : Ω → ℝ := fun ω => τ⁻¹ * S_w ω
    have hZ_std_gauss : HasGaussianLaw Z_std P := hSw_gauss.fun_smul τ⁻¹
    have hZ_std_law : P.map Z_std = gaussianReal 0 1 := by
      rw [hZ_std_gauss.map_eq_gaussianReal]
      have hm0 : (∫ ω, Z_std ω ∂P) = 0 := by
        dsimp [Z_std]; rw [integral_const_mul, hSw_mean, mul_zero]
      have hv1 : Var[Z_std; P] = 1 := by
        dsimp [Z_std]; rw [variance_const_mul, hSw_var, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hτ_pos.ne')]
      rw [hm0, hv1, Real.toNNReal_one]
    have habs_meas : Measurable (fun z : ℝ => ENNReal.ofReal (|z| ^ r)) :=
      ((continuous_abs.rpow_const fun _ => Or.inr hr.le).measurable).ennreal_ofReal
    have hlhs : (∫⁻ u : Fin n → ℝ, ENNReal.ofReal (G (x, u)) ∂(P.map evec)) =
        ∫⁻ ω : Ω, ENNReal.ofReal (|S_w ω| ^ r) ∂P := by
      have hg_u : Measurable (fun u : Fin n → ℝ => ENNReal.ofReal (G (x, u))) :=
        (hG_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [lintegral_map hg_u hevec_meas]
    rw [hlhs]
    have hSw_scale : ∀ ω : Ω, ENNReal.ofReal (|S_w ω| ^ r) =
        ENNReal.ofReal (τ ^ r) * ENNReal.ofReal (|Z_std ω| ^ r) := by
      intro ω
      have heq : S_w ω = τ * Z_std ω := by dsimp [Z_std]; rw [mul_inv_cancel_left₀ hτ_pos.ne']
      rw [heq, abs_mul, abs_of_pos hτ_pos, Real.mul_rpow hτ_pos.le (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hτ_pos.le _)]
    simp_rw [hSw_scale]
    rw [lintegral_const_mul _
      (show Measurable (fun ω => ENNReal.ofReal (|Z_std ω| ^ r)) from
        habs_meas.comp ((measurable_const_mul τ⁻¹).comp hSw_meas))]
    have hZ_std_m : Measurable Z_std := (measurable_const_mul τ⁻¹).comp hSw_meas
    have hmap_Z : (∫⁻ ω : Ω, ENNReal.ofReal (|Z_std ω| ^ r) ∂P) =
        ∫⁻ z : ℝ, ENNReal.ofReal (|z| ^ r) ∂(gaussianReal 0 1) := by
      rw [← hZ_std_law, lintegral_map habs_meas hZ_std_m]
    rw [hmap_Z, hstd_lint]
    have hτ_rpow : τ ^ r = σ2 ^ (r / 2) * ((xᵀ * x)⁻¹ j j) ^ (r / 2) := by
      dsimp [τ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hσ2.le hvjj_pos.le),
        show (1 / 2 : ℝ) * r = r / 2 from by ring,
        Real.mul_rpow hσ2.le hvjj_pos.le]
    rw [hτ_rpow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- Combine with Tonelli over (P.map Xmat).prod (P.map evec)
  have hprobX : IsProbabilityMeasure (P.map Xmat) :=
    ⟨by rw [Measure.map_apply hXmat_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprobe : IsProbabilityMeasure (P.map evec) :=
    ⟨by rw [Measure.map_apply hevec_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod_eq : P.map (fun ω => (Xmat ω, evec ω)) = (P.map Xmat).prod (P.map evec) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmat_meas.aemeasurable hevec_meas.aemeasurable).mp hind_Xe
  have hXpd_map : ∀ᵐ x ∂(P.map Xmat), (xᵀ * x).PosDef := by
    have hset : {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).PosDef} =
        {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).det ≠ 0} := by
      ext x; simp only [Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.det_pos.ne'
      · intro hne
        have hudet : IsUnit (xᵀ * x).det := isUnit_iff_ne_zero.mpr hne
        refine (Ch03.posDef_transpose_mul_self_iff x).mpr fun a b hab => ?_
        have hmul : (xᵀ * x) *ᵥ a = (xᵀ * x) *ᵥ b := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab]
        calc a = ((xᵀ * x)⁻¹ * (xᵀ * x)) *ᵥ a := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
          _ = (xᵀ * x)⁻¹ *ᵥ ((xᵀ * x) *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (xᵀ * x)⁻¹ *ᵥ ((xᵀ * x) *ᵥ b) := by rw [hmul]
          _ = ((xᵀ * x)⁻¹ * (xᵀ * x)) *ᵥ b := Matrix.mulVec_mulVec _ _ _
          _ = b := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
    have hdet_m : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => (xᵀ * x).det) :=
      measurable_matrix_det fun a b => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun m _ => (hid_entry m a).mul (hid_entry m b)
    have hm_set : MeasurableSet {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).PosDef} := by
      rw [hset]; exact hdet_m isOpen_ne.measurableSet
    exact (ae_map_iff hXmat_meas.aemeasurable hm_set).mpr hXpd_ae
  -- Express both Integrable conditions via finite lintegral < ⊤
  have hG_nn : ∀ ω : Ω, 0 ≤ G (Xmat ω, evec ω) :=
    fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hv_nn_ae : ∀ᵐ ω ∂P, 0 ≤ (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2) := by
    filter_upwards [hXpd_ae] with ω hpd
    have hne0 : Pi.single (M := fun _ : Fin k => ℝ) j (1 : ℝ) ≠ 0 := fun h0 => by
      have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 j
      norm_num at h10
    have hpos : 0 < ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j := by
      simpa [star_trivial, Matrix.mulVec_single, dotProduct_single] using
        hpd.inv.dotProduct_mulVec_pos hne0
    exact Real.rpow_nonneg hpos.le _
  have hlint_G_eq :
      (∫⁻ ω : Ω, ‖G (Xmat ω, evec ω)‖ₑ ∂P) =
        ENNReal.ofReal (σ2 ^ (r / 2) * c_r) *
          ∫⁻ ω : Ω, ‖(((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)‖ₑ ∂P := by
    have h1 : (∫⁻ ω : Ω, ‖G (Xmat ω, evec ω)‖ₑ ∂P) =
        ∫⁻ p, ENNReal.ofReal (G p) ∂((P.map Xmat).prod (P.map evec)) := by
      rw [← hprod_eq, lintegral_map hG_meas.ennreal_ofReal (hXmat_meas.prodMk hevec_meas)]
      exact lintegral_congr fun ω => Real.enorm_eq_ofReal (hG_nn ω)
    rw [h1, lintegral_prod _ hG_meas.ennreal_ofReal.aemeasurable]
    have hae_x : (fun x => ∫⁻ u, ENNReal.ofReal (G (x, u)) ∂(P.map evec)) =ᵐ[P.map Xmat]
        fun x => ENNReal.ofReal (σ2 ^ (r / 2) * c_r) * ENNReal.ofReal (((xᵀ * x)⁻¹ j j) ^ (r / 2)) := by
      filter_upwards [hXpd_map] with x hx
      exact hinner_eval x hx
    rw [lintegral_congr_ae hae_x, lintegral_const_mul _ hv_meas.ennreal_ofReal]
    congr 1
    rw [lintegral_map hv_meas.ennreal_ofReal hXmat_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hv_nn_ae] with ω hnn
    exact (Real.enorm_eq_ofReal hnn).symm
  have hK_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (σ2 ^ (r / 2) * c_r) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hσ2 _) hcr_pos)
  have hG_asm : AEStronglyMeasurable (fun ω => G (Xmat ω, evec ω)) P :=
    (hG_meas.comp (hXmat_meas.prodMk hevec_meas)).aestronglyMeasurable
  have hv_asm : AEStronglyMeasurable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) P :=
    (hv_meas.comp hXmat_meas).aestronglyMeasurable
  rw [Integrable, Integrable, and_iff_right hG_asm, and_iff_right hv_asm,
    HasFiniteIntegral, HasFiniteIntegral, hlint_G_eq]
  constructor
  · intro hlt
    rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, hJ⟩ | hK0 | hJ0
    · exact hJ
    · exact absurd hK0 hK_pos.ne'
    · rw [hJ0]; exact ENNReal.zero_lt_top
  · intro hJ
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ

private lemma exists_gaussian_col_orthog_decomp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (_hk : 1 ≤ k) {V : Ω → (Fin k → ℝ)} (hVg : HasGaussianLaw V P)
    (j : Fin k)
    (hcov_pos :
      (Ch02.covMat P V).PosDef ∨
        (2 ≤ k ∧ j ≠ ⟨0, by omega⟩ ∧ (∀ ω : Ω, V ω ⟨0, by omega⟩ = 1) ∧
          (Ch02.covMat P (fun ω (s : Fin (k - 1)) => V ω ⟨s.1 + 1, by omega⟩)).PosDef)) :
    ∃ (c₀ : ℝ) (γ : {l : Fin k // l ≠ j} → ℝ) (ω2 : ℝ),
      0 < ω2 ∧
      ((∀ a : Fin k, (∫ ω, V ω a ∂P) = 0) → c₀ = 0) ∧
      (∫ ω, (V ω j - c₀ - ∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1) ∂P) = 0 ∧
      Var[fun ω => V ω j - c₀ - ∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1; P] = ω2 ∧
      (∀ l : {l : Fin k // l ≠ j},
        cov[fun ω => V ω l.1, fun ω => V ω j - c₀ - ∑ m : {l : Fin k // l ≠ j}, γ m * V ω m.1; P] = 0) := by
  have hV_mem2 : ∀ a : Fin k, MemLp (fun ω => V ω a) 2 P := fun a => (hVg.eval a).memLp_two
  have hV_int : ∀ a : Fin k, Integrable (fun ω => V ω a) P := fun a => (hVg.eval a).integrable
  rcases hcov_pos with hpd_all | ⟨hk2, hj_ne0, hV0_one, hpd_slope⟩
  · -- Case 1: Full covariance matrix S = covMat P V is PosDef
    let S_sub : Matrix {l : Fin k // l ≠ j} {l : Fin k // l ≠ j} ℝ :=
      Matrix.of fun l m => cov[fun ω => V ω l.1, fun ω => V ω m.1; P]
    have hSsub_pd : S_sub.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u hu => ?_⟩
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext l m; simp [S_sub, covariance_comm]
      · let u' : Fin k → ℝ := fun a => if h : a = j then 0 else u ⟨a, h⟩
        have hu'_ne : u' ≠ 0 := by
          intro h0
          apply hu; ext l
          have hl := congr_fun h0 l.1
          simpa [u', l.2] using hl
        have hpos := hpd_all.dotProduct_mulVec_pos hu'_ne
        have heq_quad : star u ⬝ᵥ (S_sub *ᵥ u) = star u' ⬝ᵥ (Ch02.covMat P V *ᵥ u') := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, S_sub, Ch02.covMat, Matrix.of_apply]
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
          have hj0 : u' j = 0 := by simp [u']
          rw [hj0, zero_mul, add_zero]
          refine Finset.sum_bij (fun l _ => l.1)
            (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
            (fun l _ => ?_)
          have hul : u' l.1 = u l := by simp [u', l.2]
          rw [hul]; congr 1
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
          have hj0' : cov[fun ω => V ω l.1, fun ω => V ω j; P] * u' j = 0 := by rw [hj0, mul_zero]
          rw [hj0', add_zero]
          refine Finset.sum_bij (fun m _ => m.1)
            (fun m _ => Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun m _ => by simp [u', m.2])
        rwa [heq_quad]
    have hudet_sub : IsUnit S_sub.det := (Matrix.isUnit_iff_isUnit_det _).mp hSsub_pd.isUnit
    let s_vec : {l : Fin k // l ≠ j} → ℝ := fun l => cov[fun ω => V ω l.1, fun ω => V ω j; P]
    let γ : {l : Fin k // l ≠ j} → ℝ := S_sub⁻¹ *ᵥ s_vec
    have hSγ : S_sub *ᵥ γ = s_vec := by
      dsimp [γ]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet_sub, Matrix.one_mulVec]
    let c₀ : ℝ := (∫ ω, V ω j ∂P) - ∑ l : {l : Fin k // l ≠ j}, γ l * (∫ ω, V ω l.1 ∂P)
    let u₀ : Ω → ℝ := fun ω => V ω j - c₀ - ∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1
    have hc0_zero : (∀ a : Fin k, (∫ ω, V ω a ∂P) = 0) → c₀ = 0 := by
      intro h0; simp [c₀, h0]
    have hu0_mean : (∫ ω, u₀ ω ∂P) = 0 := by
      have hsum_int : Integrable (fun ω => ∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1) P :=
        integrable_finsetSum Finset.univ fun l _ => (hV_int l.1).const_mul (γ l)
      dsimp [u₀]
      rw [integral_sub (show Integrable (fun ω => V ω j - c₀) P from (hV_int j).sub (integrable_const c₀)) hsum_int,
        integral_sub (hV_int j) (integrable_const c₀), integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun l _ => (hV_int l.1).const_mul (γ l)]
      simp_rw [integral_const_mul]
      dsimp [c₀]; ring
    have hu0_orth : ∀ l : {l : Fin k // l ≠ j}, cov[fun ω => V ω l.1, u₀; P] = 0 := by
      intro l
      have hsum_mem : MemLp (fun ω => ∑ m : {l : Fin k // l ≠ j}, γ m * V ω m.1) 2 P :=
        memLp_finsetSum Finset.univ fun m _ => (hV_mem2 m.1).const_mul (γ m)
      have hu0_eq : u₀ = (fun ω => V ω j - c₀) - (fun ω => ∑ m, γ m * V ω m.1) := rfl
      rw [hu0_eq, covariance_sub_right (hV_mem2 l.1)
          (show MemLp (fun ω => V ω j - c₀) 2 P from (hV_mem2 j).sub (memLp_const c₀)) hsum_mem,
        covariance_sub_const_right (hV_int j) c₀,
        covariance_fun_sum_right (fun m => (hV_mem2 m.1).const_mul (γ m)) (hV_mem2 l.1)]
      have hsum_eq : ∑ m : {l : Fin k // l ≠ j}, cov[fun ω => V ω l.1, fun ω => γ m * V ω m.1; P] =
          (S_sub *ᵥ γ) l := by
        simp only [Matrix.mulVec, dotProduct, S_sub, Matrix.of_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [covariance_const_mul_right]; ring
      rw [hsum_eq, hSγ]; dsimp [s_vec]; ring
    have hvar_pos : 0 < Var[u₀; P] := by
      let w : Fin k → ℝ := fun a => if h : a = j then 1 else -γ ⟨a, h⟩
      have hw_ne : w ≠ 0 := fun h0 => by
        have h10 : (1 : ℝ) = 0 := by simpa [w] using congr_fun h0 j
        norm_num at h10
      have hu0_lin : u₀ = fun ω => (∑ a : Fin k, w a * V ω a) - c₀ := by
        ext ω; dsimp [u₀]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hjw : w j * V ω j = V ω j := by simp [w]
        rw [hjw]
        have hrest : ∑ a ∈ Finset.univ.erase j, w a * V ω a =
            -(∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_erase.mp ha).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext_iff.mp h)
            (fun l _ => ⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩, rfl⟩)
            (fun a ha => by
              have hne : a ≠ j := (Finset.mem_erase.mp ha).1
              simp [w, hne])
        rw [hrest]; ring
      have hvar_quad : Var[u₀; P] = star w ⬝ᵥ (Ch02.covMat P V *ᵥ w) := by
        rw [hu0_lin, variance_sub_const]
        · have hwV : ∀ a : Fin k, MemLp (fun ω => w a * V ω a) 2 P :=
            fun a => (hV_mem2 a).const_mul (w a)
          rw [← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun a _ => (hwV a).aemeasurable),
            covariance_fun_sum_fun_sum hwV hwV]
          simp only [star_trivial, dotProduct, Matrix.mulVec, Ch02.covMat, Matrix.of_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [covariance_const_mul_left, covariance_const_mul_right]; ring
        · exact (memLp_finsetSum Finset.univ fun a _ =>
            (hV_mem2 a).const_mul (w a)).aestronglyMeasurable
      rw [hvar_quad]
      exact hpd_all.dotProduct_mulVec_pos hw_ne
    exact ⟨c₀, γ, Var[u₀; P], hvar_pos, hc0_zero, hu0_mean, rfl, hu0_orth⟩
  · -- Case 2: Intercept at 0 + PosDef slope covariance, j ≠ 0
    let j₀ : Fin k := ⟨0, by omega⟩
    let T := {l : Fin k // l ≠ j ∧ l ≠ j₀}
    let S_T : Matrix T T ℝ := Matrix.of fun l m => cov[fun ω => V ω l.1, fun ω => V ω m.1; P]
    have hST_pd : S_T.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u hu => ?_⟩
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext l m; simp [S_T, covariance_comm]
      · let u_s : Fin (k - 1) → ℝ := fun s =>
          if h : (⟨s.1 + 1, by omega⟩ : Fin k) = j then 0
          else u ⟨⟨s.1 + 1, by omega⟩, h, fun h0 => Nat.succ_ne_zero s.1 (Fin.ext_iff.mp h0)⟩
        have hus_ne : u_s ≠ 0 := by
          intro h0; apply hu; ext l
          have hl0 : l.1.1 ≠ 0 := fun h => l.2.2 (Fin.ext h)
          let s : Fin (k - 1) := ⟨l.1.1 - 1, by omega⟩
          have hs_eq : (⟨s.1 + 1, by omega⟩ : Fin k) = l.1 :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hl0))
          have hs0 := congr_fun h0 s
          dsimp [u_s] at hs0
          have hne_j : (⟨s.1 + 1, by omega⟩ : Fin k) ≠ j := by rw [hs_eq]; exact l.2.1
          simp only [hne_j, ↓reduceDIte] at hs0
          have hsub_eq : (⟨⟨s.1 + 1, by omega⟩, hne_j,
              fun h0' => Nat.succ_ne_zero s.1 (Fin.ext_iff.mp h0')⟩ : T) = l := Subtype.ext hs_eq
          rwa [hsub_eq] at hs0
        have hpos := hpd_slope.dotProduct_mulVec_pos hus_ne
        let s_j : Fin (k - 1) := ⟨j.1 - 1, by
          have : j.1 ≠ 0 := fun h => hj_ne0 (Fin.ext h)
          omega⟩
        have hsj_eq : (⟨s_j.1 + 1, by omega⟩ : Fin k) = j := by
          have hj0' : j.1 ≠ 0 := fun h => hj_ne0 (Fin.ext h)
          exact Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hj0'))
        have hus_sj : u_s s_j = 0 := by simp [u_s, hsj_eq]
        have heq_quad : star u ⬝ᵥ (S_T *ᵥ u) =
            star u_s ⬝ᵥ (Ch02.covMat P (fun ω (s : Fin (k - 1)) => V ω ⟨s.1 + 1, by omega⟩) *ᵥ u_s) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, S_T, Ch02.covMat, Matrix.of_apply]
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ s_j), hus_sj, zero_mul, add_zero]
          refine Finset.sum_bij (fun l _ => ⟨l.1.1 - 1, by
              have : l.1.1 ≠ 0 := fun h => l.2.2 (Fin.ext h)
              omega⟩)
            (fun l _ => Finset.mem_erase.mpr ⟨fun h => l.2.1 (by
              have hl0 : l.1.1 ≠ 0 := fun h0 => l.2.2 (Fin.ext h0)
              have heq := Fin.ext_iff.mp h; dsimp [s_j] at heq
              have hj0' : j.1 ≠ 0 := fun h0 => hj_ne0 (Fin.ext h0)
              exact Fin.ext (by omega)), Finset.mem_univ _⟩)
            (fun a₁ _ a₂ _ h => by
              have h1 : a₁.1.1 ≠ 0 := fun h0 => a₁.2.2 (Fin.ext h0)
              have h2 : a₂.1.1 ≠ 0 := fun h0 => a₂.2.2 (Fin.ext h0)
              have heq := Fin.ext_iff.mp h; dsimp at heq
              exact Subtype.ext (Fin.ext (by omega)))
            (fun s hs => ⟨⟨⟨s.1 + 1, by omega⟩,
              fun hj_eq => (Finset.mem_erase.mp hs).1
                (Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp (hj_eq.trans hsj_eq.symm)))),
              fun h0 => Nat.succ_ne_zero s.1 (Fin.ext_iff.mp h0)⟩,
              Finset.mem_univ _, Fin.ext (Nat.add_sub_cancel s.1 1)⟩)
            (fun l _ => ?_)
          have hl0 : l.1.1 ≠ 0 := fun h0 => l.2.2 (Fin.ext h0)
          have hl_rec : (⟨l.1.1 - 1 + 1, by omega⟩ : Fin k) = l.1 :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hl0))
          have hus_l : u_s ⟨l.1.1 - 1, by omega⟩ = u l := by
            dsimp [u_s]
            have hnej : (⟨l.1.1 - 1 + 1, by omega⟩ : Fin k) ≠ j := by rw [hl_rec]; exact l.2.1
            simp only [hnej, ↓reduceDIte]
            congr 1; exact Subtype.ext hl_rec
          rw [hus_l]; congr 1
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ s_j), hus_sj, mul_zero, add_zero]
          refine Finset.sum_bij (fun m _ => ⟨m.1.1 - 1, by
              have : m.1.1 ≠ 0 := fun h0 => m.2.2 (Fin.ext h0)
              omega⟩)
            (fun m _ => Finset.mem_erase.mpr ⟨fun h => m.2.1 (by
              have hm0 : m.1.1 ≠ 0 := fun h0 => m.2.2 (Fin.ext h0)
              have hj0' : j.1 ≠ 0 := fun h0 => hj_ne0 (Fin.ext h0)
              have heq := Fin.ext_iff.mp h; dsimp [s_j] at heq
              exact Fin.ext (by omega)), Finset.mem_univ _⟩)
            (fun a₁ _ a₂ _ h => by
              have h1 : a₁.1.1 ≠ 0 := fun h0 => a₁.2.2 (Fin.ext h0)
              have h2 : a₂.1.1 ≠ 0 := fun h0 => a₂.2.2 (Fin.ext h0)
              have heq := Fin.ext_iff.mp h; dsimp at heq
              exact Subtype.ext (Fin.ext (by omega)))
            (fun s hs => ⟨⟨⟨s.1 + 1, by omega⟩,
              fun hj_eq => (Finset.mem_erase.mp hs).1
                (Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp (hj_eq.trans hsj_eq.symm)))),
              fun h0 => Nat.succ_ne_zero s.1 (Fin.ext_iff.mp h0)⟩,
              Finset.mem_univ _, Fin.ext (Nat.add_sub_cancel s.1 1)⟩)
            (fun m _ => ?_)
          have hm0 : m.1.1 ≠ 0 := fun h0 => m.2.2 (Fin.ext h0)
          have hm_rec : (⟨m.1.1 - 1 + 1, by omega⟩ : Fin k) = m.1 :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hm0))
          have hus_m : u_s ⟨m.1.1 - 1, by omega⟩ = u m := by
            dsimp [u_s]
            have hnej : (⟨m.1.1 - 1 + 1, by omega⟩ : Fin k) ≠ j := by rw [hm_rec]; exact m.2.1
            simp only [hnej, ↓reduceDIte]
            congr 1; exact Subtype.ext hm_rec
          rw [hus_m]
          change cov[fun ω => V ω l.1, fun ω => V ω m.1; P] * u m =
            cov[fun ω => V ω ⟨l.1.1 - 1 + 1, _⟩, fun ω => V ω ⟨m.1.1 - 1 + 1, _⟩; P] * u m
          rw [hl_rec, hm_rec]
        rwa [heq_quad]
    have hudet_T : IsUnit S_T.det := (Matrix.isUnit_iff_isUnit_det _).mp hST_pd.isUnit
    let s_T : T → ℝ := fun l => cov[fun ω => V ω l.1, fun ω => V ω j; P]
    let γ_T : T → ℝ := S_T⁻¹ *ᵥ s_T
    have hST_γ : S_T *ᵥ γ_T = s_T := by
      dsimp [γ_T]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet_T, Matrix.one_mulVec]
    let γ : {l : Fin k // l ≠ j} → ℝ := fun l =>
      if h0 : l.1 = j₀ then 0 else γ_T ⟨l.1, l.2, h0⟩
    let c₀ : ℝ := (∫ ω, V ω j ∂P) - ∑ l : {l : Fin k // l ≠ j}, γ l * (∫ ω, V ω l.1 ∂P)
    let u₀ : Ω → ℝ := fun ω => V ω j - c₀ - ∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1
    have hc0_zero : (∀ a : Fin k, (∫ ω, V ω a ∂P) = 0) → c₀ = 0 := by
      intro h0; simp [c₀, h0]
    have hu0_mean : (∫ ω, u₀ ω ∂P) = 0 := by
      have hsum_int : Integrable (fun ω => ∑ l : {l : Fin k // l ≠ j}, γ l * V ω l.1) P :=
        integrable_finsetSum Finset.univ fun l _ => (hV_int l.1).const_mul (γ l)
      dsimp [u₀]
      rw [integral_sub (show Integrable (fun ω => V ω j - c₀) P from
          (hV_int j).sub (integrable_const c₀)) hsum_int,
        integral_sub (hV_int j) (integrable_const c₀), integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun l _ => (hV_int l.1).const_mul (γ l)]
      simp_rw [integral_const_mul]
      dsimp [c₀]; ring
    have hu0_mem2 : MemLp u₀ 2 P :=
      ((hV_mem2 j).sub (memLp_const c₀)).sub
        (memLp_finsetSum Finset.univ fun l _ => (hV_mem2 l.1).const_mul (γ l))
    have hu0_orth : ∀ l : {l : Fin k // l ≠ j}, cov[fun ω => V ω l.1, u₀; P] = 0 := by
      intro l
      by_cases hl0 : l.1 = j₀
      · have hconst : (fun ω => V ω l.1) = fun _ => (1 : ℝ) := by
          ext ω; rw [hl0]; exact hV0_one ω
        rw [hconst, covariance_const_left]
      · have hsum_mem : MemLp (fun ω => ∑ m : {l : Fin k // l ≠ j}, γ m * V ω m.1) 2 P :=
          memLp_finsetSum Finset.univ fun m _ => (hV_mem2 m.1).const_mul (γ m)
        have hu0_eq : u₀ = (fun ω => V ω j - c₀) - (fun ω => ∑ m, γ m * V ω m.1) := rfl
        rw [hu0_eq, covariance_sub_right (hV_mem2 l.1)
          (show MemLp (fun ω => V ω j - c₀) 2 P from (hV_mem2 j).sub (memLp_const c₀)) hsum_mem,
          covariance_sub_const_right (hV_int j) c₀,
          covariance_fun_sum_right (fun m => (hV_mem2 m.1).const_mul (γ m)) (hV_mem2 l.1)]
        let lT : T := ⟨l.1, l.2, hl0⟩
        have hsum_eq : ∑ m : {l : Fin k // l ≠ j}, cov[fun ω => V ω l.1, fun ω => γ m * V ω m.1; P] =
            (S_T *ᵥ γ_T) lT := by
          simp only [Matrix.mulVec, dotProduct, S_T, Matrix.of_apply]
          let m₀ : {l : Fin k // l ≠ j} := ⟨j₀, hj_ne0.symm⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
          have hm0_zero : cov[fun ω => V ω l.1, fun ω => γ m₀ * V ω m₀.1; P] = 0 := by
            have hγ0 : γ m₀ = 0 := by simp [γ, m₀]
            simp [hγ0]
          rw [hm0_zero, zero_add]
          refine Finset.sum_bij (fun m hm =>
              (⟨m.1, m.2, fun h => (Finset.mem_erase.mp hm).1 (Subtype.ext h)⟩ : T))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congr_arg (fun t : T => t.1) h))
            (fun t _ => ⟨⟨t.1, t.2.1⟩,
              Finset.mem_erase.mpr ⟨fun h => t.2.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
              Subtype.ext rfl⟩)
            (fun m hm => ?_)
          have hm_ne0 : m.1 ≠ j₀ := fun h => (Finset.mem_erase.mp hm).1 (Subtype.ext h)
          have hγm : γ m = γ_T ⟨m.1, m.2, hm_ne0⟩ := by simp [γ, hm_ne0]
          rw [hγm, covariance_const_mul_right]
          dsimp [lT]; ring
        rw [hsum_eq, hST_γ]; dsimp [s_T, lT]; ring
    have hvar_pos : 0 < Var[u₀; P] := by
      let w_s : Fin (k - 1) → ℝ := fun s =>
        if h : (⟨s.1 + 1, by omega⟩ : Fin k) = j then 1
        else -γ ⟨⟨s.1 + 1, by omega⟩, h⟩
      let s_j : Fin (k - 1) := ⟨j.1 - 1, by
        have : j.1 ≠ 0 := fun h => hj_ne0 (Fin.ext h)
        omega⟩
      have hsj_eq : (⟨s_j.1 + 1, by omega⟩ : Fin k) = j := by
        have hj0' : j.1 ≠ 0 := fun h => hj_ne0 (Fin.ext h)
        exact Fin.ext (Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hj0'))
      have hws_ne : w_s ≠ 0 := fun h0 => by
        have h10 : (1 : ℝ) = 0 := by simpa [w_s, hsj_eq] using congr_fun h0 s_j
        norm_num at h10
      have hu0_lin : u₀ = fun ω =>
          (∑ s : Fin (k - 1), w_s s * V ω ⟨s.1 + 1, by omega⟩) - c₀ := by
        ext ω; dsimp [u₀]
        let m₀ : {l : Fin k // l ≠ j} := ⟨j₀, hj_ne0.symm⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
        have hm0_zero : γ m₀ * V ω m₀.1 = 0 := by simp [γ, m₀]
        rw [hm0_zero, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s_j)]
        have hws_sj : w_s s_j * V ω ⟨s_j.1 + 1, by omega⟩ = V ω j := by
          simp [w_s, hsj_eq]
        rw [hws_sj]
        have hrest : ∑ s ∈ Finset.univ.erase s_j, w_s s * V ω ⟨s.1 + 1, by omega⟩ =
            -(∑ l ∈ Finset.univ.erase m₀, γ l * V ω l.1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij
            (fun s hs => ⟨⟨s.1 + 1, by omega⟩, fun h => (Finset.mem_erase.mp hs).1
              (Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp (h.trans hsj_eq.symm))))⟩)
            (fun s _ => Finset.mem_erase.mpr ⟨fun h => Nat.succ_ne_zero s.1
              (Fin.ext_iff.mp (congr_arg Subtype.val h)), Finset.mem_univ _⟩)
            (fun s₁ _ s₂ _ h => Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp (congr_arg Subtype.val h))))
            (fun l hl => ⟨⟨l.1.1 - 1, by
                have hl0 : l.1.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hl).1 (Subtype.ext (Fin.ext h0))
                omega⟩,
              Finset.mem_erase.mpr ⟨fun h => l.2 (by
                have hl0 : l.1.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hl).1 (Subtype.ext (Fin.ext h0))
                have hj0' : j.1 ≠ 0 := fun h0 => hj_ne0 (Fin.ext h0)
                have heq := Fin.ext_iff.mp h; dsimp [s_j] at heq
                exact Fin.ext (by omega)), Finset.mem_univ _⟩,
              Subtype.ext (Fin.ext (by
                have hl0 : l.1.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hl).1 (Subtype.ext (Fin.ext h0))
                exact Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hl0)))⟩)
            (fun s hs => ?_)
          have hnej : (⟨s.1 + 1, by omega⟩ : Fin k) ≠ j := fun h => (Finset.mem_erase.mp hs).1
            (Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp (h.trans hsj_eq.symm))))
          simp [w_s, hnej]
        rw [hrest]; ring
      have hvar_quad : Var[u₀; P] =
          star w_s ⬝ᵥ (Ch02.covMat P (fun ω (s : Fin (k - 1)) => V ω ⟨s.1 + 1, by omega⟩) *ᵥ w_s) := by
        have hwV : ∀ s : Fin (k - 1),
            MemLp (fun ω => w_s s * V ω ⟨s.1 + 1, by omega⟩) 2 P :=
          fun s => (hV_mem2 _).const_mul (w_s s)
        rw [hu0_lin, variance_sub_const
          (memLp_finsetSum Finset.univ fun s _ => hwV s).aestronglyMeasurable,
          ← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun s _ => (hwV s).aemeasurable),
          covariance_fun_sum_fun_sum hwV hwV]
        simp only [star_trivial, dotProduct, Matrix.mulVec, Ch02.covMat, Matrix.of_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
      rw [hvar_quad]
      exact hpd_slope.dotProduct_mulVec_pos hws_ne
    exact ⟨c₀, γ, Var[u₀; P], hvar_pos, hc0_zero, hu0_mean, rfl, hu0_orth⟩

private lemma diag_inv_rpow_integrable_and_centered_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Fin n → Ω → (Fin k → ℝ)}
    (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_ind : iIndepFun X P)
    (hX_ident : ∀ i : Fin n, IdentDistrib (X i) (X ⟨0, by omega⟩) P P)
    (hX0_gauss : HasGaussianLaw (X ⟨0, by omega⟩) P)
    (hXpd_ae : ∀ᵐ ω ∂P, ((Matrix.of fun i a => X i ω a)ᵀ * (Matrix.of fun i a => X i ω a)).PosDef)
    (j : Fin k) {c₀ : ℝ} {γ : {l : Fin k // l ≠ j} → ℝ} {ω2 : ℝ} (hω2 : 0 < ω2)
    (hu0_mean : (∫ ω, (X ⟨0, by omega⟩ ω j - c₀ -
      ∑ l : {l : Fin k // l ≠ j}, γ l * X ⟨0, by omega⟩ ω l.1) ∂P) = 0)
    (hu0_var : Var[fun ω => X ⟨0, by omega⟩ ω j - c₀ -
      ∑ l : {l : Fin k // l ≠ j}, γ l * X ⟨0, by omega⟩ ω l.1; P] = ω2)
    (hu0_orth : ∀ l : {l : Fin k // l ≠ j},
      cov[fun ω => X ⟨0, by omega⟩ ω l.1,
        fun ω => X ⟨0, by omega⟩ ω j - c₀ -
          ∑ m : {l : Fin k // l ≠ j}, γ m * X ⟨0, by omega⟩ ω m.1; P] = 0) :
    let Xmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i a => X i ω a
    (∀ {r : ℝ}, 0 < r →
      (Integrable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) P ↔
        r < (n : ℝ) - (k : ℝ) + 1)) ∧
    (c₀ = 0 → 3 ≤ n - k + 1 →
      Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) P ∧
        (∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j ∂P) = (ω2 * ((n : ℝ) - (k : ℝ) - 1))⁻¹) := by
  intro Xmat
  let i₀ : Fin n := ⟨0, by omega⟩
  let ν : ℕ := n - k + 1
  have hν_ge1 : 1 ≤ ν := by omega
  let f_sub : (Fin k → ℝ) → ({l : Fin k // l ≠ j} → ℝ) := fun v l => v l.1
  let f_u : (Fin k → ℝ) → ℝ := fun v => v j - c₀ - ∑ l : {l : Fin k // l ≠ j}, γ l * v l.1
  have hf_sub_meas : Measurable f_sub :=
    measurable_pi_iff.mpr fun l => measurable_pi_apply l.1
  have hf_u_meas : Measurable f_u :=
    (((continuous_apply j).sub continuous_const).sub
      (continuous_finsetSum Finset.univ fun l _ =>
        continuous_const.mul (continuous_apply l.1))).measurable
  let X_sub : Ω → Matrix (Fin n) {l : Fin k // l ≠ j} ℝ :=
    fun ω => Matrix.of fun i l => X i ω l.1
  let uvec : Ω → Fin n → ℝ := fun ω i => f_u (X i ω)
  have hXsub_meas : Measurable X_sub :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l =>
      (measurable_pi_apply l.1).comp (hX_meas i)
  have hu_meas_i : ∀ i : Fin n, Measurable (fun ω => uvec ω i) :=
    fun i => hf_u_meas.comp (hX_meas i)
  have huvec_meas : Measurable uvec := measurable_pi_iff.mpr hu_meas_i
  -- Independence of f_sub (X i₀) and f_u (X i₀), hence IndepFun X_sub uvec P and iIndepFun uvec
  have hind0 : IndepFun (f_sub ∘ X i₀) (f_u ∘ X i₀) P := by
    let L_lin : (Fin k → ℝ) →L[ℝ] (({l : Fin k // l ≠ j} → ℝ) × (Unit → ℝ)) :=
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj l.1)
        (ContinuousLinearMap.pi fun _ : Unit =>
          ContinuousLinearMap.proj j -
            ∑ l : {l : Fin k // l ≠ j}, γ l • ContinuousLinearMap.proj l.1)
    let sh : ({l : Fin k // l ≠ j} → ℝ) × (Unit → ℝ) := (0, fun _ => c₀)
    have hg_pair : HasGaussianLaw
        (fun ω => (fun l : {l : Fin k // l ≠ j} => X i₀ ω l.1, fun _ : Unit => f_u (X i₀ ω))) P := by
      have heq : (fun ω => (fun l : {l : Fin k // l ≠ j} => X i₀ ω l.1, fun _ : Unit => f_u (X i₀ ω))) =
          fun ω => L_lin (X i₀ ω) - sh := by
        ext ω
        · simp [L_lin, sh]
        · simp [L_lin, sh, f_u]; ring
      rw [heq]
      exact hasGaussianLaw_sub_const (hX0_gauss.map L_lin) sh
    have hind_eval := hg_pair.indepFun_of_covariance_eval (fun l _ => hu0_orth l)
    have heval : (f_u ∘ X i₀) = (fun u : Unit → ℝ => u ()) ∘ (fun ω (_ : Unit) => f_u (X i₀ ω)) := rfl
    rw [heval]
    exact hind_eval.comp measurable_id (measurable_pi_apply ())
  have hu0_gauss : HasGaussianLaw (f_u ∘ X i₀) P := by
    let L_u : (Fin k → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj j - ∑ l : {l : Fin k // l ≠ j}, γ l • ContinuousLinearMap.proj l.1
    have heq : (f_u ∘ X i₀) = fun ω => L_u (X i₀ ω) - c₀ := by ext ω; simp [L_u, f_u]; ring
    rw [heq]; exact hasGaussianLaw_sub_const (hX0_gauss.map L_u) c₀
  have hu_ind : iIndepFun (fun i ω => uvec ω i) P :=
    hX_ind.comp (fun _ => f_u) (fun _ => hf_u_meas)
  have hu_law : ∀ i : Fin n, P.map (fun ω => uvec ω i) = gaussianReal 0 ω2.toNNReal := by
    intro i
    have hid_u : IdentDistrib (fun ω => uvec ω i) (f_u ∘ X i₀) P P :=
      (hX_ident i).comp hf_u_meas
    rw [hid_u.map_eq, hu0_gauss.map_eq_gaussianReal]
    change gaussianReal (∫ ω, f_u (X i₀ ω) ∂P)
      (Var[fun ω => X ⟨0, by omega⟩ ω j - c₀ -
        ∑ l : {l : Fin k // l ≠ j}, γ l * X ⟨0, by omega⟩ ω l.1; P]).toNNReal = _
    rw [hu0_mean, hu0_var]
  have hind_Xsub_uvec : IndepFun X_sub uvec P := by
    let pair_fn : (Fin k → ℝ) → ({l : Fin k // l ≠ j} → ℝ) × ℝ := fun v => (f_sub v, f_u v)
    have hpair_meas : Measurable pair_fn := hf_sub_meas.prodMk hf_u_meas
    let W_p : Fin n → Ω → ({l : Fin k // l ≠ j} → ℝ) × ℝ := fun i => pair_fn ∘ X i
    have hWp_meas : ∀ i : Fin n, Measurable (W_p i) := fun i => hpair_meas.comp (hX_meas i)
    have hWp_ind : iIndepFun W_p P := hX_ind.comp (fun _ => pair_fn) (fun _ => hpair_meas)
    have hWp0_law : P.map (W_p i₀) = (P.map (f_sub ∘ X i₀)).prod (P.map (f_u ∘ X i₀)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hf_sub_meas.comp (hX_meas i₀)).aemeasurable
        (hf_u_meas.comp (hX_meas i₀)).aemeasurable).mp hind0
    have hWpi_law : ∀ i : Fin n, P.map (W_p i) =
        (P.map (f_sub ∘ X i₀)).prod (P.map (f_u ∘ X i₀)) := by
      intro i; rw [((hX_ident i).comp hpair_meas).map_eq, hWp0_law]
    have hWp_pi : P.map (fun ω i => W_p i ω) =
        Measure.pi (fun _ : Fin n => (P.map (f_sub ∘ X i₀)).prod (P.map (f_u ∘ X i₀))) := by
      rw [map_pi_eq_pi_of_iIndepFun hWp_meas hWp_ind]
      congr 1; funext i; exact hWpi_law i
    have hprob1 : IsProbabilityMeasure (P.map (f_sub ∘ X i₀)) :=
      ⟨by rw [Measure.map_apply (hf_sub_meas.comp (hX_meas i₀)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hprob2 : IsProbabilityMeasure (P.map (f_u ∘ X i₀)) :=
      ⟨by rw [Measure.map_apply (hf_u_meas.comp (hX_meas i₀)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hpres := measurePreserving_arrowProdEquivProdArrow ({l : Fin k // l ≠ j} → ℝ) ℝ (Fin n)
      (fun _ => P.map (f_sub ∘ X i₀)) (fun _ => P.map (f_u ∘ X i₀))
    let Xsub_row : Ω → Fin n → ({l : Fin k // l ≠ j} → ℝ) := fun ω i => f_sub (X i ω)
    have hXsub_row_meas : Measurable Xsub_row := measurable_pi_iff.mpr fun i => hf_sub_meas.comp (hX_meas i)
    have hprod_both : P.map (fun ω => (Xsub_row ω, uvec ω)) =
        (Measure.pi fun _ : Fin n => P.map (f_sub ∘ X i₀)).prod
          (Measure.pi fun _ : Fin n => P.map (f_u ∘ X i₀)) := by
      have hcomp : (fun ω => (Xsub_row ω, uvec ω)) =
          (MeasurableEquiv.arrowProdEquivProdArrow ({l : Fin k // l ≠ j} → ℝ) ℝ (Fin n)) ∘
            (fun ω i => W_p i ω) := rfl
      rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.mpr hWp_meas),
        hWp_pi, hpres.map_eq]
    have h1_pi : P.map Xsub_row = Measure.pi (fun _ : Fin n => P.map (f_sub ∘ X i₀)) := by
      change P.map (fun ω i => (f_sub ∘ X i) ω) = _
      rw [map_pi_eq_pi_of_iIndepFun (fun i => hf_sub_meas.comp (hX_meas i))
        (hX_ind.comp (fun _ => f_sub) (fun _ => hf_sub_meas))]
      congr 1; funext i; exact ((hX_ident i).comp hf_sub_meas).map_eq
    have h2_pi : P.map uvec = Measure.pi (fun _ : Fin n => P.map (f_u ∘ X i₀)) := by
      rw [map_pi_eq_pi_of_iIndepFun hu_meas_i hu_ind]
      congr 1; funext i; exact ((hX_ident i).comp hf_u_meas).map_eq
    have hind_row : IndepFun Xsub_row uvec P :=
      (indepFun_iff_map_prod_eq_prod_map_map hXsub_row_meas.aemeasurable huvec_meas.aemeasurable).mpr
        (by rw [hprod_both, h1_pi, h2_pi])
    have hof_m : Measurable
        (Matrix.of : (Fin n → ({l : Fin k // l ≠ j} → ℝ)) → Matrix (Fin n) {l : Fin k // l ≠ j} ℝ) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l =>
        (measurable_pi_apply l).comp (measurable_pi_apply i)
    exact hind_row.comp hof_m measurable_id
  -- Quadratic form function Q(A, u) := (x_j(A, u) ⬝ᵥ (annih A *ᵥ x_j(A, u)))
  let xj_fn : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i => c₀ + (p.1 *ᵥ γ) i + p.2 i
  let Q_fn : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ × (Fin n → ℝ) → ℝ :=
    fun p => xj_fn p ⬝ᵥ (Ch03.annih p.1 *ᵥ xj_fn p)
  have hxj_eq : ∀ ω : Ω, xj_fn (X_sub ω, uvec ω) = fun i => X i ω j := by
    intro ω; ext i
    simp only [xj_fn, X_sub, uvec, f_u, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm (γ _)]
    ring
  have hAe_entry : ∀ (i : Fin n) (l : {l : Fin k // l ≠ j}),
      Measurable (fun A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ => A i l) :=
    fun i l => (measurable_pi_apply l).comp (measurable_pi_apply i)
  have hQ_meas : Measurable Q_fn := by
    have hxj_m : Measurable xj_fn := by
      refine measurable_pi_iff.mpr fun i => ?_
      have hm1 : Measurable (fun p : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ × (Fin n → ℝ) =>
          (p.1 *ᵥ γ) i) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun l _ =>
          ((hAe_entry i l).comp measurable_fst).mul_const (γ l)
      have hm2 : Measurable (fun p : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ × (Fin n → ℝ) => p.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact Measurable.add (Measurable.add measurable_const hm1) hm2
    have hannih_m : Measurable
        (fun A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ => Ch03.annih A) := by
      refine measurable_pi_iff.mpr fun i₁ => measurable_pi_iff.mpr fun i₂ => ?_
      have heq : (fun A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ => Ch03.annih A i₁ i₂) =
          fun A => (1 : Matrix (Fin n) (Fin n) ℝ) i₁ i₂ -
            ∑ l₁ : {l : Fin k // l ≠ j}, ∑ l₂ : {l : Fin k // l ≠ j},
              A i₁ l₁ * (Aᵀ * A)⁻¹ l₁ l₂ * A i₂ l₂ := by
        ext A
        simp only [Ch03.annih, Ch03.hat, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul]
        congr 1
        exact Finset.sum_comm
      rw [heq]
      refine measurable_const.sub (Finset.measurable_sum _ fun l₁ _ =>
        Finset.measurable_sum _ fun l₂ _ => ?_)
      exact ((hAe_entry i₁ l₁).mul (measurable_gram_inv_apply hAe_entry l₁ l₂)).mul (hAe_entry i₂ l₂)
    have hQ_eq : Q_fn = fun p =>
        ∑ i₁ : Fin n, xj_fn p i₁ * ∑ i₂ : Fin n, Ch03.annih p.1 i₁ i₂ * xj_fn p i₂ := by
      ext p; simp [Q_fn, dotProduct, Matrix.mulVec]
    rw [hQ_eq]
    refine Finset.measurable_sum _ fun i₁ _ =>
      ((measurable_pi_apply i₁).comp hxj_m).mul (Finset.measurable_sum _ fun i₂ _ => ?_)
    exact (((measurable_pi_apply i₂).comp ((measurable_pi_apply i₁).comp
      (hannih_m.comp measurable_fst))).mul ((measurable_pi_apply i₂).comp hxj_m))
  -- Almost-sure properties on X_sub and identity ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j = (Q_fn (X_sub ω, uvec ω))⁻¹
  have hXsub_pd_ae : ∀ᵐ ω ∂P, ((X_sub ω)ᵀ * X_sub ω).PosDef ∧
      0 < Q_fn (X_sub ω, uvec ω) ∧
      ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j = (Q_fn (X_sub ω, uvec ω))⁻¹ := by
    filter_upwards [hXpd_ae] with ω hpd
    obtain ⟨hsub_pd, hq_pos, hinv_eq⟩ := gram_inv_diag_eq_inv_quad_annih hpd j
    have hq_eq : Q_fn (X_sub ω, uvec ω) =
        (fun i => Xmat ω i j) ⬝ᵥ (Ch03.annih (X_sub ω) *ᵥ (fun i => Xmat ω i j)) := by
      dsimp [Q_fn]
      rw [hxj_eq ω]; rfl
    rw [hq_eq]
    exact ⟨hsub_pd, hq_pos, hinv_eq⟩
  have hprob_sub : IsProbabilityMeasure (P.map X_sub) :=
    ⟨by rw [Measure.map_apply hXsub_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob_u : IsProbabilityMeasure (P.map uvec) :=
    ⟨by rw [Measure.map_apply huvec_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod_sub_u : P.map (fun ω => (X_sub ω, uvec ω)) = (P.map X_sub).prod (P.map uvec) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXsub_meas.aemeasurable huvec_meas.aemeasurable).mp
      hind_Xsub_uvec
  have hA_pd_map : ∀ᵐ A ∂(P.map X_sub), (Aᵀ * A).PosDef := by
    have hset : {A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ | (Aᵀ * A).PosDef} =
        {A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ | (Aᵀ * A).det ≠ 0} := by
      ext A; simp only [Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.det_pos.ne'
      · intro hne
        have hudet : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.mpr hne
        refine (Ch03.posDef_transpose_mul_self_iff A).mpr fun a b hab => ?_
        have hmul : (Aᵀ * A) *ᵥ a = (Aᵀ * A) *ᵥ b := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab]
        calc a = ((Aᵀ * A)⁻¹ * (Aᵀ * A)) *ᵥ a := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
          _ = (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ b) := by rw [hmul]
          _ = ((Aᵀ * A)⁻¹ * (Aᵀ * A)) *ᵥ b := Matrix.mulVec_mulVec _ _ _
          _ = b := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
    have hdet_m : Measurable (fun A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ => (Aᵀ * A).det) :=
      measurable_matrix_det fun l₁ l₂ => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun i _ => (hAe_entry i l₁).mul (hAe_entry i l₂)
    have hm_set : MeasurableSet {A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ | (Aᵀ * A).PosDef} := by
      rw [hset]; exact hdet_m isOpen_ne.measurableSet
    exact (ae_map_iff hXsub_meas.aemeasurable hm_set).mpr (hXsub_pd_ae.mono fun _ h => h.1)
  -- Core representation of Q_fn (A, uvec ω) for fixed A with (Aᵀ * A).PosDef
  let σ_u : ℝ := Real.sqrt ω2
  have hσu_pos : 0 < σ_u := Real.sqrt_pos.mpr hω2
  have hσu_sq : σ_u ^ 2 = ω2 := Real.sq_sqrt hω2.le
  let Λ : ℝ := ω2⁻¹ * ((n : ℝ) * c₀ ^ 2)
  have hA_decomp : ∀ A : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ, (Aᵀ * A).PosDef →
      ∃ (m : Fin ν → ℝ) (W : Fin ν → Ω → ℝ),
        (∑ s : Fin ν, (m s) ^ 2 ≤ Λ) ∧
        (c₀ = 0 → m = 0) ∧
        (∀ s : Fin ν, Measurable (W s)) ∧
        (∀ s : Fin ν, P.map (W s) = gaussianReal 0 1) ∧
        iIndepFun W P ∧
        (∀ ω : Ω, Q_fn (A, uvec ω) = ω2 * ∑ s : Fin ν, (m s + W s ω) ^ 2) := by
    intro A hApd
    have hcard_sub : Fintype.card {l : Fin k // l ≠ j} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hrank_M : (Ch03.annih A).rank = ν := by
      rw [(Ch03.result_3_12_annihilator_properties_trace hApd).2.2.2, Fintype.card_fin, hcard_sub]
      dsimp [ν]; omega
    obtain ⟨V, hVVt, hVquad⟩ := symmetric_idempotent_orthonormal_rows
      (Ch03.annih_isHermitian A) (Ch03.annih_idempotent hApd) hrank_M
    let z₀ : Fin n → ℝ := fun _ => c₀
    let m : Fin ν → ℝ := fun s => σ_u⁻¹ * (V *ᵥ z₀) s
    let W : Fin ν → Ω → ℝ := fun s ω => σ_u⁻¹ * (V *ᵥ uvec ω) s
    have hm_zero : c₀ = 0 → m = 0 := by
      intro hc0; ext s; simp [m, z₀, hc0, Matrix.mulVec, dotProduct]
    have hm_bound : ∑ s : Fin ν, (m s) ^ 2 ≤ Λ := by
      have hmsq : ∑ s : Fin ν, (m s) ^ 2 = ω2⁻¹ * (z₀ ⬝ᵥ (Ch03.annih A *ᵥ z₀)) := by
        rw [hVquad z₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [m]; rw [mul_pow, inv_pow, hσu_sq]
      rw [hmsq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hω2.le)
      have hhat_nn := (Ch03.hat_posSemidef hApd).dotProduct_mulVec_nonneg z₀
      simp only [star_trivial] at hhat_nn
      have hsplit : z₀ ⬝ᵥ (Ch03.annih A *ᵥ z₀) + z₀ ⬝ᵥ (Ch03.hat A *ᵥ z₀) = (n : ℝ) * c₀ ^ 2 := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, Ch03.annih, sub_add_cancel, Matrix.one_mulVec]
        simp [z₀, dotProduct, sq]
      linarith
    have hW_meas : ∀ s : Fin ν, Measurable (W s) := fun s => by
      have hv_s : Measurable (fun ω => (V *ᵥ uvec ω) s) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun i _ => (hu_meas_i i).const_mul (V s i)
      exact hv_s.const_mul σ_u⁻¹
    -- Joint Gaussianity of W via linear map of uvec
    have hu_gauss_i : ∀ i : Fin n, HasGaussianLaw (fun ω => uvec ω i) P := fun i =>
      (HasLaw.mk (hu_meas_i i).aemeasurable (hu_law i)).hasGaussianLaw
    have huvec_gauss : HasGaussianLaw uvec P := hu_ind.hasGaussianLaw hu_gauss_i
    obtain ⟨LV, hLV⟩ := mulVec_clm (σ_u⁻¹ • V)
    have hW_gauss_vec : HasGaussianLaw (fun ω s => W s ω) P := by
      have heq : (fun ω s => W s ω) = LV ∘ uvec := by
        ext ω s; simp [W, hLV, Matrix.smul_mulVec]
      rw [heq]; exact huvec_gauss.map LV
    have hui_mean : ∀ i : Fin n, (∫ ω, uvec ω i ∂P) = 0 := by
      intro i
      have hm_eq := integral_map (μ := P) (hu_meas_i i).aemeasurable aestronglyMeasurable_id
      simp only [id_eq] at hm_eq
      rw [hu_law i, integral_id_gaussianReal] at hm_eq
      exact hm_eq.symm
    have hui_cov : ∀ i₁ i₂ : Fin n,
        cov[fun ω => uvec ω i₁, fun ω => uvec ω i₂; P] =
          (ω2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i₁ i₂ := by
      intro i₁ i₂
      by_cases h12 : i₁ = i₂
      · subst h12
        rw [covariance_self (hu_meas_i i₁).aemeasurable, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        have hv_eq := variance_map (μ := P) aemeasurable_id (hu_meas_i i₁).aemeasurable
        rw [hu_law i₁, variance_id_gaussianReal, Real.coe_toNNReal ω2 hω2.le] at hv_eq
        simpa using hv_eq.symm
      · rw [(hu_ind.indepFun h12).covariance_eq_zero (hu_gauss_i i₁).memLp_two
          (hu_gauss_i i₂).memLp_two, Matrix.smul_apply, Matrix.one_apply_ne h12, smul_zero]
    have hW_cov : ∀ s₁ s₂ : Fin ν,
        cov[W s₁, W s₂; P] = (1 : Matrix (Fin ν) (Fin ν) ℝ) s₁ s₂ := by
      intro s₁ s₂
      have hs₁ : W s₁ = fun ω => ∑ i : Fin n, (σ_u⁻¹ * V s₁ i) * uvec ω i := by
        ext ω; simp [W, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      have hs₂ : W s₂ = fun ω => ∑ i : Fin n, (σ_u⁻¹ * V s₂ i) * uvec ω i := by
        ext ω; simp [W, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hs₁, hs₂, covariance_fun_sum_fun_sum
        (fun i => (hu_gauss_i i).memLp_two.const_mul _)
        (fun i => (hu_gauss_i i).memLp_two.const_mul _)]
      have hcell : ∀ i₁ i₂ : Fin n,
          cov[fun ω => (σ_u⁻¹ * V s₁ i₁) * uvec ω i₁,
            fun ω => (σ_u⁻¹ * V s₂ i₂) * uvec ω i₂; P] =
            if i₁ = i₂ then V s₁ i₁ * V s₂ i₁ else 0 := by
        intro i₁ i₂
        rw [covariance_const_mul_left, covariance_const_mul_right, hui_cov i₁ i₂,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h12 : i₁ = i₂
        · subst h12
          simp only [↓reduceIte, mul_one]
          calc σ_u⁻¹ * V s₁ i₁ * (σ_u⁻¹ * V s₂ i₁ * ω2)
              = ((σ_u ^ 2)⁻¹ * ω2) * (V s₁ i₁ * V s₂ i₁) := by rw [← inv_pow]; ring
            _ = V s₁ i₁ * V s₂ i₁ := by rw [hσu_sq, inv_mul_cancel₀ hω2.ne', one_mul]
        · simp [h12]
      simp_rw [hcell]
      have hsum_diag : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if i₁ = i₂ then V s₁ i₁ * V s₂ i₁ else 0) = (V * Vᵀ) s₁ s₂ := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hsum_diag, hVVt]
    have hW_ind : iIndepFun W P :=
      hW_gauss_vec.iIndepFun_of_covariance_eq_zero fun s₁ s₂ hne => by
        rw [hW_cov s₁ s₂, Matrix.one_apply_ne hne]
    have hW_law : ∀ s : Fin ν, P.map (W s) = gaussianReal 0 1 := by
      intro s
      rw [(hW_gauss_vec.eval s).map_eq_gaussianReal]
      have hm0 : (∫ ω, W s ω ∂P) = 0 := by
        have hs_eq : W s = fun ω => ∑ i : Fin n, (σ_u⁻¹ * V s i) * uvec ω i := by
          ext ω; simp [W, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hs_eq, integral_finsetSum Finset.univ
          fun i _ => (hu_gauss_i i).integrable.const_mul _]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, hui_mean i, mul_zero]
      have hv1 : Var[W s; P] = 1 := by
        rw [← covariance_self (hW_meas s).aemeasurable, hW_cov s s, Matrix.one_apply_eq]
      rw [hm0, hv1, Real.toNNReal_one]
    -- Algebraic identity Q_fn (A, uvec ω) = ω2 * ∑ s, (m s + W s ω)^2
    have hQ_id : ∀ ω : Ω, Q_fn (A, uvec ω) = ω2 * ∑ s : Fin ν, (m s + W s ω) ^ 2 := by
      intro ω
      let y : Fin n → ℝ := xj_fn (A, uvec ω)
      let z : Fin n → ℝ := z₀ + uvec ω
      have hy_split : y = z + A *ᵥ γ := by
        ext i; dsimp [y, z, z₀, xj_fn]; ring
      have hMy_eq : Ch03.annih A *ᵥ y = Ch03.annih A *ᵥ z := by
        rw [hy_split, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Ch03.annih_mul_self_design hApd, Matrix.zero_mulVec, add_zero]
      have hquad_yz : y ⬝ᵥ (Ch03.annih A *ᵥ y) = z ⬝ᵥ (Ch03.annih A *ᵥ z) := by
        have hidem : Ch03.annih A * Ch03.annih A = Ch03.annih A := Ch03.annih_idempotent hApd
        have hsymm : (Ch03.annih A)ᵀ = Ch03.annih A := Ch03.annih_transpose A
        have hnorm_sq : ∀ v : Fin n → ℝ,
            v ⬝ᵥ (Ch03.annih A *ᵥ v) = (Ch03.annih A *ᵥ v) ⬝ᵥ (Ch03.annih A *ᵥ v) := by
          intro v
          conv_lhs => rw [← hidem, ← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec]
          have h1 : ∑ i : Fin n, v i * ∑ l : Fin n, Ch03.annih A i l * (Ch03.annih A *ᵥ v) l =
              ∑ l : Fin n, (∑ i : Fin n, Ch03.annih A l i * v i) * (Ch03.annih A *ᵥ v) l := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
            have hli : Ch03.annih A i l = Ch03.annih A l i := by
              have h := congr_fun (congr_fun hsymm l) i
              simpa [Matrix.transpose_apply] using h
            rw [hli]; ring
          exact h1
        rw [hnorm_sq y, hnorm_sq z, hMy_eq]
      dsimp [Q_fn]
      change y ⬝ᵥ (Ch03.annih A *ᵥ y) = _
      rw [hquad_yz, hVquad z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hVz : (V *ᵥ z) s = σ_u * (m s + W s ω) := by
        dsimp [z, m, W]
        rw [Matrix.mulVec_add, Pi.add_apply, mul_add, mul_inv_cancel_left₀ hσu_pos.ne',
          mul_inv_cancel_left₀ hσu_pos.ne']
      rw [hVz, mul_pow, hσu_sq]
    exact ⟨m, W, hm_bound, hm_zero, hW_meas, hW_law, hW_ind, hQ_id⟩
  -- Prove Part (a) and Part (b)
  refine ⟨?_, ?_⟩
  · intro r hr
    let f_r : ℝ → ℝ := fun q => if 0 < q then q ^ (-r / 2) else 0
    have hfr_meas : Measurable f_r :=
      Measurable.ite measurableSet_Ioi (measurable_id.pow_const (-r / 2)) measurable_const
    have hXmat_meas : Measurable Xmat :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
        (measurable_pi_apply a).comp (hX_meas i)
    have hv_meas : Measurable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) :=
      (measurable_gram_inv_apply
        (fun i a => (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hXmat_meas))
        j j).pow_const (r / 2)
    have hae_v_eq : (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) =ᵐ[P]
        fun ω => f_r (Q_fn (X_sub ω, uvec ω)) := by
      filter_upwards [hXsub_pd_ae] with ω ⟨_, hq_pos, hinv_eq⟩
      dsimp [f_r]
      rw [hinv_eq, ite_eq_left hq_pos, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, neg_div]
    rw [integrable_congr hae_v_eq]
    have hfr_nn : ∀ q : ℝ, 0 ≤ f_r q := fun q => by
      dsimp [f_r]; split_ifs with hq
      · exact Real.rpow_nonneg hq.le _
      · exact le_rfl
    have hlint_eq_prod :
        (∫⁻ ω, ‖f_r (Q_fn (X_sub ω, uvec ω))‖ₑ ∂P) =
          ∫⁻ A, (∫⁻ u, ENNReal.ofReal (f_r (Q_fn (A, u))) ∂(P.map uvec)) ∂(P.map X_sub) := by
      have hcomp_m : Measurable (fun p => ENNReal.ofReal (f_r (Q_fn p))) :=
        (hfr_meas.comp hQ_meas).ennreal_ofReal
      have h1 : (∫⁻ ω, ‖f_r (Q_fn (X_sub ω, uvec ω))‖ₑ ∂P) =
          ∫⁻ p, ENNReal.ofReal (f_r (Q_fn p)) ∂((P.map X_sub).prod (P.map uvec)) := by
        rw [← hprod_sub_u, lintegral_map hcomp_m (hXsub_meas.prodMk huvec_meas)]
        exact lintegral_congr fun ω => Real.enorm_eq_ofReal (hfr_nn _)
      rw [h1, lintegral_prod _ hcomp_m.aemeasurable]
    -- Sandwich the inner integral uniformly on {A | (Aᵀ * A).PosDef}
    set I_chi := ∫⁻ q, ENNReal.ofReal (f_r q) ∂(StatLean.MultipleTesting.chiSquared ν)
    let K₁ : ℝ := ω2 ^ (-r / 2) * (Real.exp (-Λ) * (2 : ℝ) ^ ((r - (ν : ℝ)) / 2))
    let K₂ : ℝ := ω2 ^ (-r / 2) * (Real.exp (Λ / 2) * (2 : ℝ) ^ (((ν : ℝ) - r) / 2))
    have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
    have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
    have hslice_sandwich : ∀ᵐ A ∂(P.map X_sub),
        ENNReal.ofReal K₁ * I_chi ≤
          (∫⁻ u, ENNReal.ofReal (f_r (Q_fn (A, u))) ∂(P.map uvec)) ∧
        (∫⁻ u, ENNReal.ofReal (f_r (Q_fn (A, u))) ∂(P.map uvec)) ≤
          ENNReal.ofReal K₂ * I_chi := by
      filter_upwards [hA_pd_map] with A hApd
      obtain ⟨m, W, hm_le, _, hW_meas, hW_law, hW_ind, hQ_id⟩ := hA_decomp A hApd
      have hpull : (∫⁻ u, ENNReal.ofReal (f_r (Q_fn (A, u))) ∂(P.map uvec)) =
          ENNReal.ofReal (ω2 ^ (-r / 2)) *
            ∫⁻ ω, ENNReal.ofReal (f_r (∑ s : Fin ν, (m s + W s ω) ^ 2)) ∂P := by
        have hmA : Measurable (fun u : Fin n → ℝ => ENNReal.ofReal (f_r (Q_fn (A, u)))) :=
          (hfr_meas.comp (hQ_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
        rw [lintegral_map hmA huvec_meas]
        have hhom : ∀ ω : Ω, ENNReal.ofReal (f_r (Q_fn (A, uvec ω))) =
            ENNReal.ofReal (ω2 ^ (-r / 2)) *
              ENNReal.ofReal (f_r (∑ s : Fin ν, (m s + W s ω) ^ 2)) := by
          intro ω
          rw [hQ_id ω, ← ENNReal.ofReal_mul (Real.rpow_nonneg hω2.le _)]
          congr 1; dsimp [f_r]
          by_cases hs : 0 < ∑ s : Fin ν, (m s + W s ω) ^ 2
          · have hωs : 0 < ω2 * ∑ s : Fin ν, (m s + W s ω) ^ 2 := mul_pos hω2 hs
            simp only [hωs, hs, ↓reduceIte]
            exact Real.mul_rpow hω2.le hs.le
          · have hωs : ¬ (0 < ω2 * ∑ s : Fin ν, (m s + W s ω) ^ 2) := fun h =>
              hs (pos_of_mul_pos_right h hω2.le)
            simp only [hωs, hs, ↓reduceIte, mul_zero]
        simp_rw [hhom]
        have hsum_m : Measurable
            (fun ω => ENNReal.ofReal (f_r (∑ s : Fin ν, (m s + W s ω) ^ 2))) :=
          (hfr_meas.comp (Finset.measurable_sum _ fun s _ =>
            ((measurable_const.add (hW_meas s)).pow_const 2))).ennreal_ofReal
        exact lintegral_const_mul _ hsum_m
      obtain ⟨hlb, hub⟩ :=
        lintegral_shifted_stdNormal_sum_sq_neg_rpow_sandwich hν_ge1 hr hm_le hW_meas hW_law hW_ind
      rw [hpull]
      constructor
      · calc ENNReal.ofReal K₁ * I_chi
            = ENNReal.ofReal (ω2 ^ (-r / 2)) *
                (ENNReal.ofReal (Real.exp (-Λ) * (2 : ℝ) ^ ((r - (ν : ℝ)) / 2)) * I_chi) := by
              dsimp [K₁]
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hω2.le _), mul_assoc]
          _ ≤ ENNReal.ofReal (ω2 ^ (-r / 2)) *
                ∫⁻ ω, ENNReal.ofReal (f_r (∑ s : Fin ν, (m s + W s ω) ^ 2)) ∂P :=
              mul_le_mul_of_nonneg_left hlb zero_le
      · calc ENNReal.ofReal (ω2 ^ (-r / 2)) *
                ∫⁻ ω, ENNReal.ofReal (f_r (∑ s : Fin ν, (m s + W s ω) ^ 2)) ∂P
            ≤ ENNReal.ofReal (ω2 ^ (-r / 2)) *
                (ENNReal.ofReal (Real.exp (Λ / 2) * (2 : ℝ) ^ (((ν : ℝ) - r) / 2)) * I_chi) :=
              mul_le_mul_of_nonneg_left hub zero_le
          _ = ENNReal.ofReal K₂ * I_chi := by
              dsimp [K₂]
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hω2.le _), mul_assoc]
    have htotal_lb : ENNReal.ofReal K₁ * I_chi ≤ ∫⁻ ω, ‖f_r (Q_fn (X_sub ω, uvec ω))‖ₑ ∂P := by
      rw [hlint_eq_prod]
      calc ENNReal.ofReal K₁ * I_chi
          = ∫⁻ _A, ENNReal.ofReal K₁ * I_chi ∂(P.map X_sub) := by simp
        _ ≤ ∫⁻ A, (∫⁻ u, ENNReal.ofReal (f_r (Q_fn (A, u))) ∂(P.map uvec)) ∂(P.map X_sub) :=
            lintegral_mono_ae (hslice_sandwich.mono fun _ h => h.1)
    have htotal_ub : (∫⁻ ω, ‖f_r (Q_fn (X_sub ω, uvec ω))‖ₑ ∂P) ≤ ENNReal.ofReal K₂ * I_chi := by
      rw [hlint_eq_prod]
      calc (∫⁻ A, (∫⁻ u, ENNReal.ofReal (f_r (Q_fn (A, u))) ∂(P.map uvec)) ∂(P.map X_sub))
          ≤ ∫⁻ _A, ENNReal.ofReal K₂ * I_chi ∂(P.map X_sub) :=
            lintegral_mono_ae (hslice_sandwich.mono fun _ h => h.2)
        _ = ENNReal.ofReal K₂ * I_chi := by simp
    have hcomp_asm : AEStronglyMeasurable (fun ω => f_r (Q_fn (X_sub ω, uvec ω))) P :=
      (hfr_meas.comp (hQ_meas.comp (hXsub_meas.prodMk huvec_meas))).aestronglyMeasurable
    rw [Integrable, and_iff_right hcomp_asm, HasFiniteIntegral]
    have hchi_iff := lintegral_chiSquared_neg_rpow_lt_top_iff hν_ge1 hr
    have hν_cast : (ν : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
      dsimp [ν]
      have hkn_le : k ≤ n + 1 := by omega
      have : (n - k + 1 : ℕ) = n + 1 - k := by omega
      rw [this, Nat.cast_sub hkn_le, Nat.cast_add, Nat.cast_one]
      ring
    rw [← hν_cast, ← hchi_iff]
    constructor
    · intro hlt
      have hmul_lt : ENNReal.ofReal K₁ * I_chi < ⊤ := lt_of_le_of_lt htotal_lb hlt
      have hK1_ne0 : ENNReal.ofReal K₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hK₁_pos).ne'
      rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hI⟩ | hK0 | hI0
      · exact hI
      · exact absurd hK0 hK1_ne0
      · change I_chi < ⊤
        rw [hI0]; exact ENNReal.zero_lt_top
    · intro hI_lt
      refine lt_of_le_of_lt htotal_ub ?_
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_lt
  · -- Part (b): c₀ = 0 and 3 ≤ ν ⇒ exact inverted chi-squared expectation (ω2 * (n - k - 1))⁻¹
    intro hc0 hν3
    -- First show P.map (fun ω => ω2⁻¹ * Q_fn (X_sub ω, uvec ω)) = chiSquared ν
    let Q_norm : Ω → ℝ := fun ω => ω2⁻¹ * Q_fn (X_sub ω, uvec ω)
    have hQn_meas : Measurable Q_norm :=
      (measurable_const_mul ω2⁻¹).comp (hQ_meas.comp (hXsub_meas.prodMk huvec_meas))
    have hQn_law : P.map Q_norm = StatLean.MultipleTesting.chiSquared ν := by
      ext B hB
      let g_B : Matrix (Fin n) {l : Fin k // l ≠ j} ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
        (fun p => ω2⁻¹ * Q_fn p) ⁻¹' B |>.indicator (fun _ => 1)
      have hgB_meas : Measurable g_B :=
        measurable_const.indicator (((measurable_const_mul ω2⁻¹).comp hQ_meas) hB)
      rw [Measure.map_apply hQn_meas hB]
      have hlhs : P (Q_norm ⁻¹' B) =
          ∫⁻ A, (∫⁻ u, g_B (A, u) ∂(P.map uvec)) ∂(P.map X_sub) := by
        have h1 : P (Q_norm ⁻¹' B) = ∫⁻ ω, g_B (X_sub ω, uvec ω) ∂P := by
          rw [← lintegral_indicator_one (hQn_meas hB)]
          refine lintegral_congr fun ω => ?_
          by_cases hω : Q_norm ω ∈ B <;> simp [g_B, Q_norm, hω]
        rw [h1, ← lintegral_map hgB_meas (hXsub_meas.prodMk huvec_meas), hprod_sub_u,
          lintegral_prod _ hgB_meas.aemeasurable]
      rw [hlhs]
      have hslice_chi : ∀ᵐ A ∂(P.map X_sub),
          (∫⁻ u, g_B (A, u) ∂(P.map uvec)) = (StatLean.MultipleTesting.chiSquared ν) B := by
        filter_upwards [hA_pd_map] with A hApd
        obtain ⟨m, W, _, hm_zero, hW_meas, hW_law, hW_ind, hQ_id⟩ := hA_decomp A hApd
        have hm0 : m = 0 := hm_zero hc0
        have hW_chi : P.map (fun ω => ∑ s : Fin ν, (W s ω) ^ 2) =
            StatLean.MultipleTesting.chiSquared ν :=
          StatLean.MultipleTesting.map_sum_sq_eq_chiSquared hν_ge1 P W hW_meas hW_law hW_ind
        have hm_u : Measurable (fun u : Fin n → ℝ => g_B (A, u)) :=
          hgB_meas.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_map hm_u huvec_meas]
        have hpt : (fun ω => g_B (A, uvec ω)) =
            ((fun ω => ∑ s : Fin ν, (W s ω) ^ 2) ⁻¹' B).indicator 1 := by
          ext ω
          have hq : ω2⁻¹ * Q_fn (A, uvec ω) = ∑ s : Fin ν, (W s ω) ^ 2 := by
            rw [hQ_id ω, hm0, inv_mul_cancel_left₀ hω2.ne']
            exact Finset.sum_congr rfl fun s _ => by simp
          dsimp [g_B]
          by_cases hmem : ∑ s : Fin ν, (W s ω) ^ 2 ∈ B <;> simp [hq, hmem]
        rw [hpt, lintegral_indicator_one
          ((Finset.measurable_sum _ fun s _ => (hW_meas s).pow_const 2) hB),
          ← hW_chi, Measure.map_apply
          (Finset.measurable_sum _ fun s _ => (hW_meas s).pow_const 2) hB]
      rw [lintegral_congr_ae hslice_chi]
      simp
    -- Now use integral_inv_chiSquared hν3
    obtain ⟨hint_chi, hval_chi⟩ := integral_inv_chiSquared hν3
    have hint_Qn_inv : Integrable (fun ω => (Q_norm ω)⁻¹) P :=
      (integrable_map_measure measurable_inv.aestronglyMeasurable hQn_meas.aemeasurable).mp
        (by rwa [hQn_law])
    have hae_diag_eq : (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) =ᵐ[P]
        fun ω => ω2⁻¹ * (Q_norm ω)⁻¹ := by
      filter_upwards [hXsub_pd_ae] with ω ⟨_, _, hinv_eq⟩
      rw [hinv_eq]
      dsimp [Q_norm]
      rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hω2.ne']
    have hint_diag : Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) P :=
      (hint_Qn_inv.const_mul ω2⁻¹).congr hae_diag_eq.symm
    refine ⟨hint_diag, ?_⟩
    rw [integral_congr_ae hae_diag_eq, integral_const_mul]
    have hmap_int := integral_map (μ := P) hQn_meas.aemeasurable measurable_inv.aestronglyMeasurable
    rw [← hmap_int, hQn_law, hval_chi]
    have hν_sub2 : (ν : ℝ) - 2 = (n : ℝ) - (k : ℝ) - 1 := by
      dsimp [ν]
      have hkn_le : k ≤ n + 1 := by omega
      have : (n - k + 1 : ℕ) = n + 1 - k := by omega
      rw [this, Nat.cast_sub hkn_le, Nat.cast_add, Nat.cast_one]
      ring
    rw [hν_sub2, ← mul_inv]

/-- ECON Theorem 4.3.
Kinal's (1980) exact moment-existence theorem for the ordinary least squares estimator: in the
linear regression model with i.i.d. observations (`Assumption 4.1`), conditional mean zero error
`P[e_0 | σ(X_0)] =ᵐ[P] 0`, positive error variance `Var[e_0; P] = σ2 > 0`, jointly Gaussian
`(X_0, e_0)`, `1 ≤ k ≤ n`, `0 ≤ r`, and at least one nondegenerate stochastic normal regressor
(either `(covMat P X_0).PosDef`, or `2 ≤ k` with an intercept column `X_{i,0} = 1` and
`(covMat P X_{0,-0}).PosDef`), `𝔼[‖β̂‖^r] < ∞` holds if and only if `r < n - k + 1`. -/
theorem theorem_4_3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {Z : Fin n → Ω → ℝ × (Fin k → ℝ)} {β : Fin k → ℝ} {σ2 : ℝ} (hσ2 : 0 < σ2)
    (h41 : Assumption4_1 P Z)
    (hce : P[fun ω => (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j |
      MeasurableSpace.comap (fun ω => (Z 0 ω).2) inferInstance] =ᵐ[P] 0)
    (hvar_e : Var[fun ω => (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j; P] = σ2)
    (hgauss : HasGaussianLaw
      (fun ω => ((Z 0 ω).2, (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j)) P)
    (hdesign :
      (Ch02.covMat P (fun ω => (Z 0 ω).2)).PosDef ∨
        (2 ≤ k ∧ (∀ i : Fin n, ∀ ω : Ω, (Z i ω).2 ⟨0, by omega⟩ = 1) ∧
          (Ch02.covMat P (fun ω (s : Fin (k - 1)) => (Z 0 ω).2 ⟨s.1 + 1, by omega⟩)).PosDef)) :
    let Xmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i j => (Z i ω).2 j
    let Yvec : Ω → Fin n → ℝ := fun ω i => (Z i ω).1
    Integrable (fun ω => ‖Ch03.olsCoef (Xmat ω) (Yvec ω)‖ ^ r) P ↔
      r < (n : ℝ) - (k : ℝ) + 1 := by
  intro Xmat Yvec
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [Real.rpow_zero]
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    exact ⟨fun _ => by linarith, fun _ => integrable_const 1⟩
  · obtain ⟨hX_meas, he_meas, hX_ind, hX_ident, hX0_gauss, he_ind, he_law, hind_Xe⟩ :=
      gaussian_obs_indep_design_error hσ2.le h41 hce hvar_e hgauss
    let X : Fin n → Ω → (Fin k → ℝ) := fun i ω => (Z i ω).2
    let evec : Ω → Fin n → ℝ := fun ω i => (Z i ω).1 - ∑ j : Fin k, (Z i ω).2 j * β j
    have hzero_eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    have hXpd_ae : ∀ᵐ ω ∂P, ((Xmat ω)ᵀ * Xmat ω).PosDef :=
      ae_posDef_gram_of_gaussian_design hk hkn hX_meas hX_ind
        (by simpa only [hzero_eq] using hX_ident)
        (by simpa only [hzero_eq] using hX0_gauss)
        (by simpa only [hzero_eq] using hdesign)
    have hXmat_meas : Measurable Xmat :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        (measurable_pi_apply j).comp (hX_meas i)
    have hYvec_meas : Measurable Yvec :=
      measurable_pi_iff.mpr fun i => measurable_fst.comp (h41.measurable i)
    have hevec_meas : Measurable evec := measurable_pi_iff.mpr he_meas
    have hY_eq : ∀ ω : Ω, Yvec ω = Xmat ω *ᵥ β + evec ω := by
      intro ω; ext i
      simp [Yvec, Xmat, evec, Matrix.mulVec, dotProduct]
    rw [ols_norm_rpow_iff_diag_rpow hk hr_pos hσ2 hXmat_meas hYvec_meas hevec_meas
      hind_Xe he_ind he_law hY_eq hXpd_ae]
    rcases hdesign with hpd_all | ⟨hk2, h1, hpd_slope⟩
    · -- Case 1: Σ_{XX} ≻ 0 for all k regressors
      have hj_iff : ∀ j : Fin k,
          Integrable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) P ↔
            r < (n : ℝ) - (k : ℝ) + 1 := by
        intro j
        obtain ⟨c₀, γ, ω2, hω2, _, hu0_m, hu0_v, hu0_o⟩ :=
          exists_gaussian_col_orthog_decomp hk hX0_gauss j (Or.inl hpd_all)
        exact (diag_inv_rpow_integrable_and_centered_law hk hkn hX_meas hX_ind
          (by simpa only [hzero_eq] using hX_ident)
          (by simpa only [hzero_eq] using hX0_gauss)
          hXpd_ae j hω2
          (by simpa only [hzero_eq] using hu0_m)
          (by simpa only [hzero_eq] using hu0_v)
          (by simpa only [hzero_eq] using hu0_o)).1 hr_pos
      exact ⟨fun hall => (hj_iff ⟨0, by omega⟩).mp (hall ⟨0, by omega⟩),
        fun hlt j => (hj_iff j).mpr hlt⟩
    · -- Case 2: Intercept at 0 + nondegenerate normal slopes (2 ≤ k)
      let j₀ : Fin k := ⟨0, by omega⟩
      let j₁ : Fin k := ⟨1, by omega⟩
      have hj₁_ne : j₁ ≠ j₀ := by intro h; exact one_ne_zero (Fin.ext_iff.mp h)
      have hj_slope_iff : ∀ j : Fin k, j ≠ j₀ →
          (Integrable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j j) ^ (r / 2)) P ↔
            r < (n : ℝ) - (k : ℝ) + 1) := by
        intro j hj_ne
        obtain ⟨c₀, γ, ω2, hω2, _, hu0_m, hu0_v, hu0_o⟩ :=
          exists_gaussian_col_orthog_decomp hk hX0_gauss j
            (Or.inr ⟨hk2, hj_ne, h1 0, hpd_slope⟩)
        exact (diag_inv_rpow_integrable_and_centered_law hk hkn hX_meas hX_ind
          (by simpa only [hzero_eq] using hX_ident)
          (by simpa only [hzero_eq] using hX0_gauss)
          hXpd_ae j hω2
          (by simpa only [hzero_eq] using hu0_m)
          (by simpa only [hzero_eq] using hu0_v)
          (by simpa only [hzero_eq] using hu0_o)).1 hr_pos
      constructor
      · intro hall
        exact (hj_slope_iff j₁ hj₁_ne).mp (hall j₁)
      · intro hlt j
        by_cases hj0 : j = j₀
        · subst hj0
          -- Bound V_{00} via Brick 3 and independence of X_dem and Xbar
          have hn1 : 1 ≤ n := by omega
          let Xbar : Ω → ({l : Fin k // l ≠ j₀} → ℝ) :=
            fun ω l => (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω l.1
          let X_dem : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i l =>
            if h : l = j₀ then 1 else X i ω l - Xbar ω ⟨l, h⟩
          -- Joint Gaussianity of X_all(ω) := fun i => X i ω
          have hXi_gauss : ∀ i : Fin n, HasGaussianLaw (X i) P := fun i => by
            have : IsGaussian (P.map (X 0)) := hX0_gauss.isGaussian_map
            exact (HasLaw.mk (hX_meas i).aemeasurable (hX_ident i).map_eq).hasGaussianLaw
          have hXall_gauss : HasGaussianLaw (fun ω i => X i ω) P :=
            hX_ind.hasGaussianLaw hXi_gauss
          -- Express (X_dem_flat, Xbar) as continuous linear map + constant of X_all
          let p_row : Fin n → ((Fin n → Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :=
            fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin k → ℝ) i
          let p_col : Fin k → ((Fin k → ℝ) →L[ℝ] ℝ) :=
            fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a
          let L_dem : (Fin n → Fin k → ℝ) →L[ℝ] ((Fin n × Fin k → ℝ) × ({l : Fin k // l ≠ j₀} → ℝ)) :=
            ContinuousLinearMap.prod
              (ContinuousLinearMap.pi fun p : Fin n × Fin k =>
                if _ : p.2 = j₀ then 0
                else (p_col p.2).comp (p_row p.1) -
                  (n : ℝ)⁻¹ • ∑ i : Fin n, (p_col p.2).comp (p_row i))
              (ContinuousLinearMap.pi fun l : {l : Fin k // l ≠ j₀} =>
                (n : ℝ)⁻¹ • ∑ i : Fin n, (p_col l.1).comp (p_row i))
          let c_dem : (Fin n × Fin k → ℝ) × ({l : Fin k // l ≠ j₀} → ℝ) :=
            (fun p => if p.2 = j₀ then -1 else 0, 0)
          have hpair_gauss : HasGaussianLaw
              (fun ω => (fun p : Fin n × Fin k => X_dem ω p.1 p.2, fun l => Xbar ω l)) P := by
            have heq : (fun ω => (fun p : Fin n × Fin k => X_dem ω p.1 p.2, fun l => Xbar ω l)) =
                fun ω => L_dem (fun i => X i ω) - c_dem := by
              ext ω
              · rename_i p
                by_cases hp : p.2 = j₀
                · simp [X_dem, L_dem, p_row, p_col, c_dem, hp]
                · simp [X_dem, Xbar, L_dem, p_row, p_col, c_dem, hp]
              · simp [Xbar, L_dem, p_row, p_col, c_dem]
            rw [heq]
            exact hasGaussianLaw_sub_const (hXall_gauss.map L_dem) c_dem
          have hcov_dem_bar : ∀ (p : Fin n × Fin k) (m : {l : Fin k // l ≠ j₀}),
              cov[fun ω => X_dem ω p.1 p.2, fun ω => Xbar ω m; P] = 0 := by
            intro p m
            by_cases hp : p.2 = j₀
            · have hconst : (fun ω => X_dem ω p.1 p.2) = fun _ => (1 : ℝ) := by
                ext ω; simp [X_dem, hp]
              rw [hconst, covariance_const_left]
            · let l_p : {l : Fin k // l ≠ j₀} := ⟨p.2, hp⟩
              have hX_mem2 : ∀ (i : Fin n) (a : Fin k), MemLp (fun ω => X i ω a) 2 P :=
                fun i a => ((hXi_gauss i).eval a).memLp_two
              have hbar_mem2 : ∀ l : {l : Fin k // l ≠ j₀}, MemLp (fun ω => Xbar ω l) 2 P :=
                fun l => (memLp_finsetSum Finset.univ fun i _ => hX_mem2 i l.1).const_mul (n : ℝ)⁻¹
              have hdem_eq : (fun ω => X_dem ω p.1 p.2) =
                  (fun ω => X p.1 ω l_p.1) - (fun ω => Xbar ω l_p) := by
                ext ω; simp [X_dem, hp, l_p]
              rw [hdem_eq, covariance_sub_left (hX_mem2 p.1 l_p.1) (hbar_mem2 l_p) (hbar_mem2 m)]
              -- Both cov[X p.1 · l_p, Xbar · m] and cov[Xbar · l_p, Xbar · m] equal n⁻¹ * cov[X 0 · l_p, X 0 · m]
              have hcov_i_j : ∀ (i₁ i₂ : Fin n) (a b : Fin k),
                  cov[fun ω => X i₁ ω a, fun ω => X i₂ ω b; P] =
                    if i₁ = i₂ then cov[fun ω => X 0 ω a, fun ω => X 0 ω b; P] else 0 := by
                intro i₁ i₂ a b
                by_cases h12 : i₁ = i₂
                · subst h12; simp only [↓reduceIte]
                  -- IdentDistrib (X i₁) (X 0) preserves covariance of coordinates
                  have hid_ab : IdentDistrib
                      (fun ω => (X i₁ ω a, X i₁ ω b)) (fun ω => (X 0 ω a, X 0 ω b)) P P :=
                    (hX_ident i₁).comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
                  rw [covariance_eq_sub (hX_mem2 i₁ a) (hX_mem2 i₁ b),
                    covariance_eq_sub (hX_mem2 0 a) (hX_mem2 0 b)]
                  have hm_a : (∫ ω, X i₁ ω a ∂P) = ∫ ω, X 0 ω a ∂P :=
                    ((hX_ident i₁).comp (measurable_pi_apply a)).integral_eq
                  have hm_b : (∫ ω, X i₁ ω b ∂P) = ∫ ω, X 0 ω b ∂P :=
                    ((hX_ident i₁).comp (measurable_pi_apply b)).integral_eq
                  have hm_ab : (∫ ω, X i₁ ω a * X i₁ ω b ∂P) = ∫ ω, X 0 ω a * X 0 ω b ∂P :=
                    (hid_ab.comp (measurable_fst.mul measurable_snd)).integral_eq
                  rw [hm_a, hm_b]; exact congrArg (· - _) hm_ab
                · simp only [h12, ↓reduceIte]
                  exact ((hX_ind.indepFun h12).comp (measurable_pi_apply a)
                    (measurable_pi_apply b)).covariance_eq_zero (hX_mem2 i₁ a) (hX_mem2 i₂ b)
              have h1_cov : cov[fun ω => X p.1 ω l_p.1, fun ω => Xbar ω m; P] =
                  (n : ℝ)⁻¹ * cov[fun ω => X 0 ω l_p.1, fun ω => X 0 ω m.1; P] := by
                dsimp [Xbar]
                rw [covariance_const_mul_right,
                  covariance_fun_sum_right (fun i => hX_mem2 i m.1) (hX_mem2 p.1 l_p.1)]
                congr 1
                rw [Finset.sum_congr rfl fun i _ => hcov_i_j p.1 i l_p.1 m.1]
                simp
              have h2_cov : cov[fun ω => Xbar ω l_p, fun ω => Xbar ω m; P] =
                  (n : ℝ)⁻¹ * cov[fun ω => X 0 ω l_p.1, fun ω => X 0 ω m.1; P] := by
                dsimp [Xbar]
                rw [covariance_const_mul_left, covariance_const_mul_right,
                  covariance_fun_sum_fun_sum (fun i => hX_mem2 i l_p.1) (fun i => hX_mem2 i m.1)]
                have hsum_eq : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
                    cov[fun ω => X i₁ ω l_p.1, fun ω => X i₂ ω m.1; P]) =
                    (n : ℝ) * cov[fun ω => X 0 ω l_p.1, fun ω => X 0 ω m.1; P] := by
                  trans ∑ i₁ : Fin n, ∑ i₂ : Fin n,
                      if i₁ = i₂ then cov[fun ω => X 0 ω l_p.1, fun ω => X 0 ω m.1; P] else 0
                  · exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
                      hcov_i_j i₁ i₂ l_p.1 m.1
                  · simp [nsmul_eq_mul]
                have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
                rw [hsum_eq, inv_mul_cancel_left₀ hn_ne]
              rw [h1_cov, h2_cov, sub_self]
          have hind_dem_bar_flat := hpair_gauss.indepFun_of_covariance_eval hcov_dem_bar
          let unflat : (Fin n × Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ :=
            fun u => Matrix.of fun i a => u (i, a)
          have hunflat_meas : Measurable unflat :=
            measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => measurable_pi_apply (i, a)
          have hind_dem_bar : IndepFun X_dem Xbar P := by
            have heq_dem : X_dem = unflat ∘ (fun ω (p : Fin n × Fin k) => X_dem ω p.1 p.2) := by
              ext ω i a; simp [unflat, X_dem]
            rw [heq_dem]
            exact hind_dem_bar_flat.comp hunflat_meas measurable_id
          -- Define A_rv and B_rv as measurable functions of X_dem and Xbar respectively
          let f_A : Matrix (Fin n) (Fin k) ℝ → ℝ :=
            fun D => max 0 (∑ l : {l : Fin k // l ≠ j₀}, (Dᵀ * D)⁻¹ l.1 l.1) ^ (r / 2)
          let f_B : ({l : Fin k // l ≠ j₀} → ℝ) → ℝ :=
            fun b => (∑ l : {l : Fin k // l ≠ j₀}, (b l) ^ 2) ^ (r / 2)
          have hfA_meas : Measurable f_A := by
            have hsum_m : Measurable
                (fun D : Matrix (Fin n) (Fin k) ℝ => ∑ l : {l : Fin k // l ≠ j₀}, (Dᵀ * D)⁻¹ l.1 l.1) :=
              Finset.measurable_sum _ fun l _ =>
                measurable_gram_inv_apply
                  (fun i a => (measurable_pi_apply a).comp (measurable_pi_apply i)) l.1 l.1
            exact (measurable_const.max hsum_m).pow_const (r / 2)
          have hfB_meas : Measurable f_B :=
            (Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).pow_const 2).pow_const (r / 2)
          have hind_AB : IndepFun (f_A ∘ X_dem) (f_B ∘ Xbar) P :=
            hind_dem_bar.comp hfA_meas hfB_meas
          -- Show f_A ∘ X_dem is integrable using invariance ((X_demᵀ * X_dem)⁻¹ l l = (Xmatᵀ * Xmat)⁻¹ l l)
          have hint_A : Integrable (f_A ∘ X_dem) P := by
            have hdom_A : Integrable
                (fun ω => ((k : ℝ) ^ (r / 2)) *
                  ∑ l : {l : Fin k // l ≠ j₀}, (((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1) ^ (r / 2)) P :=
              (integrable_finsetSum Finset.univ fun l _ =>
                (hj_slope_iff l.1 l.2).mpr hlt).const_mul _
            have hXdem_meas : Measurable X_dem := by
              refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => ?_
              by_cases ha : a = j₀
              · subst ha; simp [X_dem, measurable_const]
              · simp only [X_dem, Matrix.of_apply, ha, ↓reduceDIte]
                exact ((measurable_pi_apply a).comp (hX_meas i)).sub
                  ((measurable_const_mul (n : ℝ)⁻¹).comp
                    (Finset.measurable_sum _ fun m _ => (measurable_pi_apply a).comp (hX_meas m)))
            refine Integrable.mono' hdom_A (hfA_meas.comp hXdem_meas).aestronglyMeasurable ?_
            filter_upwards [hXpd_ae] with ω hpd
            obtain ⟨hXdem_pd, hdiag_eq, _⟩ :=
              intercept_gram_inv_zero_bound_and_demean hn1 hk2 hpd (fun i => h1 i ω)
            dsimp [Function.comp_apply, f_A]
            have hpos_l : ∀ l : {l : Fin k // l ≠ j₀}, 0 < ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1 := by
              intro l
              have hne0 : Pi.single (M := fun _ : Fin k => ℝ) l.1 (1 : ℝ) ≠ 0 := fun h0 => by
                have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 l.1
                norm_num at h10
              simpa [star_trivial, Matrix.mulVec_single, dotProduct_single] using
                hpd.inv.dotProduct_mulVec_pos hne0
            have hsum_eq_l : ∑ l : {l : Fin k // l ≠ j₀}, ((X_dem ω)ᵀ * X_dem ω)⁻¹ l.1 l.1 =
                ∑ l : {l : Fin k // l ≠ j₀}, ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1 :=
              Finset.sum_congr rfl fun l _ => (hdiag_eq l).symm
            have hsum_nn : 0 ≤ ∑ l : {l : Fin k // l ≠ j₀}, ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1 :=
              Finset.sum_nonneg fun l _ => (hpos_l l).le
            rw [hsum_eq_l, max_eq_right hsum_nn, abs_of_nonneg (Real.rpow_nonneg hsum_nn _)]
            have : Nonempty {l : Fin k // l ≠ j₀} := ⟨⟨j₁, hj₁_ne⟩⟩
            obtain ⟨l_max, _, hl_max⟩ := Finset.exists_max_image Finset.univ
              (fun l : {l : Fin k // l ≠ j₀} => ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1) Finset.univ_nonempty
            have hsum_le : ∑ l : {l : Fin k // l ≠ j₀}, ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1 ≤
                (k : ℝ) * ((Xmat ω)ᵀ * Xmat ω)⁻¹ l_max.1 l_max.1 := by
              calc ∑ l : {l : Fin k // l ≠ j₀}, ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1
                  ≤ ∑ _l : {l : Fin k // l ≠ j₀}, ((Xmat ω)ᵀ * Xmat ω)⁻¹ l_max.1 l_max.1 :=
                    Finset.sum_le_sum fun l _ => hl_max l (Finset.mem_univ l)
                _ = (Fintype.card {l : Fin k // l ≠ j₀} : ℝ) *
                      ((Xmat ω)ᵀ * Xmat ω)⁻¹ l_max.1 l_max.1 := by simp [nsmul_eq_mul]
                _ ≤ (k : ℝ) * ((Xmat ω)ᵀ * Xmat ω)⁻¹ l_max.1 l_max.1 := by
                    refine mul_le_mul_of_nonneg_right ?_ (hpos_l l_max).le
                    exact_mod_cast (Fintype.card_subtype_le (fun l : Fin k => l ≠ j₀)).trans_eq
                      (Fintype.card_fin k)
            calc (∑ l : {l : Fin k // l ≠ j₀}, ((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1) ^ (r / 2)
                ≤ ((k : ℝ) * ((Xmat ω)ᵀ * Xmat ω)⁻¹ l_max.1 l_max.1) ^ (r / 2) :=
                  Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
              _ = ((k : ℝ) ^ (r / 2)) * (((Xmat ω)ᵀ * Xmat ω)⁻¹ l_max.1 l_max.1) ^ (r / 2) :=
                  Real.mul_rpow (by positivity) (hpos_l l_max).le
              _ ≤ ((k : ℝ) ^ (r / 2)) *
                    ∑ l : {l : Fin k // l ≠ j₀}, (((Xmat ω)ᵀ * Xmat ω)⁻¹ l.1 l.1) ^ (r / 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact Finset.single_le_sum (fun m _ => Real.rpow_nonneg (hpos_l m).le _)
                    (Finset.mem_univ l_max)
          -- Show f_B ∘ Xbar is integrable via HasGaussianLaw.memLp on Xbar
          have hint_B : Integrable (f_B ∘ Xbar) P := by
            have hXbar_gauss : HasGaussianLaw Xbar P := hpair_gauss.snd
            let p_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
            have hp_ne0 : (p_nn : ℝ≥0∞) ≠ 0 := by
              intro h0
              have hc : (p_nn : ℝ) = 0 := by exact_mod_cast h0
              exact hr_pos.ne' hc
            have hmem_bar : MemLp Xbar (p_nn : ℝ≥0∞) P := hXbar_gauss.memLp ENNReal.coe_ne_top
            have hnorm_int := hmem_bar.integrable_norm_rpow hp_ne0 ENNReal.coe_ne_top
            have hdom_B : Integrable (fun ω => ((k : ℝ) ^ (r / 2)) * ‖Xbar ω‖ ^ (p_nn : ℝ≥0∞).toReal) P :=
              hnorm_int.const_mul _
            have hXbar_meas : Measurable Xbar := measurable_pi_iff.mpr fun l =>
              (measurable_const_mul (n : ℝ)⁻¹).comp
                (Finset.measurable_sum _ fun i _ => (measurable_pi_apply l.1).comp (hX_meas i))
            refine Integrable.mono' hdom_B (hfB_meas.comp hXbar_meas).aestronglyMeasurable
              (ae_of_all _ fun ω => ?_)
            have hptr : (p_nn : ℝ≥0∞).toReal = r := rfl
            rw [hptr]
            dsimp [Function.comp_apply, f_B]
            have hsum_nn : 0 ≤ ∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2 :=
              Finset.sum_nonneg fun l _ => sq_nonneg _
            rw [abs_of_nonneg (Real.rpow_nonneg hsum_nn _)]
            have hsum_le : ∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2 ≤ (k : ℝ) * ‖Xbar ω‖ ^ 2 := by
              calc ∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2
                  ≤ ∑ _l : {l : Fin k // l ≠ j₀}, ‖Xbar ω‖ ^ 2 := by
                    refine Finset.sum_le_sum fun l _ => ?_
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (Xbar ω) l) 2
                _ = (Fintype.card {l : Fin k // l ≠ j₀} : ℝ) * ‖Xbar ω‖ ^ 2 := by simp [nsmul_eq_mul]
                _ ≤ (k : ℝ) * ‖Xbar ω‖ ^ 2 := by
                    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                    exact_mod_cast (Fintype.card_subtype_le (fun l : Fin k => l ≠ j₀)).trans_eq
                      (Fintype.card_fin k)
            calc (∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2) ^ (r / 2)
                ≤ ((k : ℝ) * ‖Xbar ω‖ ^ 2) ^ (r / 2) :=
                  Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
              _ = ((k : ℝ) ^ (r / 2)) * (‖Xbar ω‖ ^ 2) ^ (r / 2) :=
                  Real.mul_rpow (by positivity) (sq_nonneg _)
              _ = ((k : ℝ) ^ (r / 2)) * ‖Xbar ω‖ ^ r := by
                  congr 1
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
                  congr 1; ring
          have hint_AB : Integrable (fun ω => (f_A ∘ X_dem) ω * (f_B ∘ Xbar) ω) P :=
            hind_AB.integrable_mul hint_A hint_B
          -- Dominate (((Xmat ω)ᵀ * Xmat ω)⁻¹ j₀ j₀) ^ (r / 2)
          have hdom_0 : Integrable
              (fun ω => (2 : ℝ) ^ (r / 2) *
                ((2 * (n : ℝ)⁻¹) ^ (r / 2) +
                  ((k : ℝ) ^ (r / 2)) * ((f_A ∘ X_dem) ω * (f_B ∘ Xbar) ω))) P :=
            ((integrable_const _).add (hint_AB.const_mul _)).const_mul _
          have hv0_meas : Measurable (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ j₀ j₀) ^ (r / 2)) :=
            (measurable_gram_inv_apply
              (fun i a => (measurable_pi_apply a).comp ((measurable_pi_apply i).comp hXmat_meas))
              j₀ j₀).pow_const (r / 2)
          refine Integrable.mono' hdom_0 hv0_meas.aestronglyMeasurable ?_
          filter_upwards [hXpd_ae] with ω hpd
          obtain ⟨hXdem_pd, _, hv0_bound⟩ :=
            intercept_gram_inv_zero_bound_and_demean hn1 hk2 hpd (fun i => h1 i ω)
          have hv0_pos : 0 < ((Xmat ω)ᵀ * Xmat ω)⁻¹ j₀ j₀ := by
            have hne0 : Pi.single (M := fun _ : Fin k => ℝ) j₀ (1 : ℝ) ≠ 0 := fun h0 => by
              have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 j₀
              norm_num at h10
            simpa [star_trivial, Matrix.mulVec_single, dotProduct_single] using
              hpd.inv.dotProduct_mulVec_pos hne0
          have hXdem_pd' : ((X_dem ω)ᵀ * X_dem ω).PosDef := hXdem_pd
          have hA_nn : 0 ≤ ∑ l : {l : Fin k // l ≠ j₀}, ((X_dem ω)ᵀ * X_dem ω)⁻¹ l.1 l.1 := by
            refine Finset.sum_nonneg fun l _ => ?_
            have hne0 : Pi.single (M := fun _ : Fin k => ℝ) l.1 (1 : ℝ) ≠ 0 := fun h0 => by
              have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 l.1
              norm_num at h10
            have hpos : 0 < ((X_dem ω)ᵀ * X_dem ω)⁻¹ l.1 l.1 := by
              simpa [star_trivial, Matrix.mulVec_single, dotProduct_single] using
                hXdem_pd'.inv.dotProduct_mulVec_pos hne0
            exact hpos.le
          have hB_nn : 0 ≤ ∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv0_pos.le _)]
          have hr2_pos : 0 < r / 2 := by positivity
          calc (((Xmat ω)ᵀ * Xmat ω)⁻¹ j₀ j₀) ^ (r / 2)
              ≤ (2 * (n : ℝ)⁻¹ +
                  (k : ℝ) * (∑ l : {l : Fin k // l ≠ j₀}, ((X_dem ω)ᵀ * X_dem ω)⁻¹ l.1 l.1) *
                    (∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2)) ^ (r / 2) :=
                Real.rpow_le_rpow hv0_pos.le hv0_bound hr2_pos.le
            _ ≤ (2 : ℝ) ^ (r / 2) *
                  ((2 * (n : ℝ)⁻¹) ^ (r / 2) +
                    ((k : ℝ) * (∑ l : {l : Fin k // l ≠ j₀}, ((X_dem ω)ᵀ * X_dem ω)⁻¹ l.1 l.1) *
                      (∑ l : {l : Fin k // l ≠ j₀}, (Xbar ω l) ^ 2)) ^ (r / 2)) :=
                rpow_add_le_two_rpow_mul_add hr2_pos (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (r / 2) *
                  ((2 * (n : ℝ)⁻¹) ^ (r / 2) +
                    ((k : ℝ) ^ (r / 2)) * ((f_A ∘ X_dem) ω * (f_B ∘ Xbar) ω)) := by
                congr 2
                dsimp [Function.comp_apply, f_A, f_B]
                rw [max_eq_right hA_nn, mul_assoc, Real.mul_rpow (by positivity) (mul_nonneg hA_nn hB_nn),
                  Real.mul_rpow hA_nn hB_nn]
        · exact (hj_slope_iff j hj0).mpr hlt

-- Helper: Inverted-Wishart expectation E[(Xᵀ * X)⁻¹] = (n - k - 1)⁻¹ • Σ_{XX}⁻¹ for centred Gaussian X
private lemma integral_gram_inv_centred_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk : 1 ≤ k) (hnk : 1 < n - k)
    {X : Fin n → Ω → (Fin k → ℝ)}
    (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_ind : iIndepFun X P)
    (hX_ident : ∀ i : Fin n, IdentDistrib (X i) (X ⟨0, by omega⟩) P P)
    (hX0_gauss : HasGaussianLaw (X ⟨0, by omega⟩) P)
    (hS_pd : (Ch02.covMat P (X ⟨0, by omega⟩)).PosDef)
    (hmean0 : ∀ j : Fin k, (∫ ω, X ⟨0, by omega⟩ ω j ∂P) = 0) :
    let Xmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i j => X i ω j
    (∀ a b : Fin k, Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) P) ∧
      (Matrix.of fun a b : Fin k => ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P) =
        ((n : ℝ) - (k : ℝ) - 1)⁻¹ • (Ch02.covMat P (X ⟨0, by omega⟩))⁻¹ := by
  intro Xmat
  have hkn : k ≤ n := by omega
  have hν3 : 3 ≤ n - k + 1 := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  set S : Matrix (Fin k) (Fin k) ℝ := Ch02.covMat P (X i₀)
  obtain ⟨hQPD, hQQ, hQsymm, hrecon0, hZa0_meas, hZa0_law, hZa0_ind, _⟩ :=
    gaussian_whitening_iid_stdNormal (hX_meas i₀) hX0_gauss hS_pd
  set Q : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S
  have hQdet_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQPD.det_pos.ne'
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet_unit
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet_unit
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    calc (Q⁻¹)ᵀ = (Q⁻¹)ᵀ * (Q * Q⁻¹) := by rw [hQQinv, Matrix.mul_one]
      _ = ((Q⁻¹)ᵀ * Qᵀ) * Q⁻¹ := by rw [hQsymm, Matrix.mul_assoc]
      _ = (Q * Q⁻¹)ᵀ * Q⁻¹ := by rw [Matrix.transpose_mul]
      _ = Q⁻¹ := by rw [hQQinv, Matrix.transpose_one, Matrix.one_mul]
  -- Define whitened rows Z_row i ω := Q⁻¹ *ᵥ X i ω ~ i.i.d. N(0, I_k)
  let Z_row : Fin n → Ω → (Fin k → ℝ) := fun i ω => Q⁻¹ *ᵥ X i ω
  obtain ⟨LQinv, hLQinv⟩ := mulVec_clm Q⁻¹
  have hZ_meas : ∀ i : Fin n, Measurable (Z_row i) := fun i => by
    have heq : Z_row i = LQinv ∘ X i := by ext ω a; simp [Z_row, hLQinv]
    rw [heq]; exact LQinv.continuous.measurable.comp (hX_meas i)
  have hZ_ind : iIndepFun Z_row P := by
    have heq : Z_row = fun i => LQinv ∘ X i := by ext i ω a; simp [Z_row, hLQinv]
    rw [heq]; exact hX_ind.comp (fun _ => LQinv) (fun _ => LQinv.continuous.measurable)
  have hZ_ident : ∀ i : Fin n, IdentDistrib (Z_row i) (Z_row i₀) P P := fun i => by
    have heq1 : Z_row i = LQinv ∘ X i := by ext ω a; simp [Z_row, hLQinv]
    have heq0 : Z_row i₀ = LQinv ∘ X i₀ := by ext ω a; simp [Z_row, hLQinv]
    rw [heq1, heq0]; exact (hX_ident i).comp LQinv.continuous.measurable
  have hZ0_gauss : HasGaussianLaw (Z_row i₀) P := by
    have heq0 : Z_row i₀ = fun ω => LQinv (X i₀ ω) := by ext ω a; simp [Z_row, hLQinv]
    rw [heq0]; exact hX0_gauss.map LQinv
  have hμ0 : (fun a : Fin k => ∫ ω, X i₀ ω a ∂P) = 0 := funext hmean0
  have hZ0_pi : P.map (Z_row i₀) = Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
    have heq : Z_row i₀ = fun ω => Q⁻¹ *ᵥ (X i₀ ω - (fun a => ∫ ω', X i₀ ω' a ∂P)) := by
      rw [hμ0]; ext ω a; simp [Z_row]
    rw [heq, map_pi_eq_pi_of_iIndepFun hZa0_meas hZa0_ind]
    congr 1; funext a; exact hZa0_law a
  have hZ0_coord_law : ∀ a : Fin k, P.map (fun ω => Z_row i₀ ω a) = gaussianReal 0 1 := by
    intro a
    have heq : (fun ω => Z_row i₀ ω a) = fun ω => (Q⁻¹ *ᵥ (X i₀ ω - (fun b => ∫ ω', X i₀ ω' b ∂P))) a := by
      rw [hμ0]; ext ω; simp [Z_row]
    rw [heq]; exact hZa0_law a
  have hZ0_coord_ind : iIndepFun (fun a ω => Z_row i₀ ω a) P := by
    have heq : (fun a ω => Z_row i₀ ω a) =
        fun a ω => (Q⁻¹ *ᵥ (X i₀ ω - (fun b => ∫ ω', X i₀ ω' b ∂P))) a := by
      rw [hμ0]; ext a ω; simp [Z_row]
    rw [heq]; exact hZa0_ind
  have hZa_m : ∀ a : Fin k, Measurable (fun ω => Z_row i₀ ω a) :=
    fun a => (measurable_pi_apply a).comp (hZ_meas i₀)
  have hZ0_cov : Ch02.covMat P (Z_row i₀) = 1 := by
    ext a b; simp only [Ch02.covMat, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, covariance_self (hZa_m a).aemeasurable]
      have hv := variance_map (μ := P) aemeasurable_id (hZa_m a).aemeasurable
      rw [hZ0_coord_law a, variance_id_gaussianReal] at hv
      simpa using hv.symm
    · rw [Matrix.one_apply_ne hab]
      exact (hZ0_coord_ind.indepFun hab).covariance_eq_zero
        (hZ0_gauss.eval a).memLp_two (hZ0_gauss.eval b).memLp_two
  have hZ0_cov_pd : (Ch02.covMat P (Z_row i₀)).PosDef := by
    rw [hZ0_cov]; exact Matrix.PosDef.one
  let Zmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i a => Z_row i ω a
  have hZpd_ae : ∀ᵐ ω ∂P, ((Zmat ω)ᵀ * Zmat ω).PosDef :=
    ae_posDef_gram_of_gaussian_design hk hkn hZ_meas hZ_ind hZ_ident hZ0_gauss (Or.inl hZ0_cov_pd)
  -- Diagonal entries of (Zmatᵀ * Zmat)⁻¹: integrable with mean (n - k - 1)⁻¹
  have hZ_diag : ∀ a : Fin k,
      Integrable (fun ω => ((Zmat ω)ᵀ * Zmat ω)⁻¹ a a) P ∧
        (∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a a ∂P) = ((n : ℝ) - (k : ℝ) - 1)⁻¹ := by
    intro a
    have hm0_a : (∫ ω, (Z_row i₀ ω a - 0 -
        ∑ l : {l : Fin k // l ≠ a}, (0 : ℝ) * Z_row i₀ ω l.1) ∂P) = 0 := by
      simp only [sub_zero, zero_mul, Finset.sum_const_zero]
      have hm := integral_map (μ := P) (hZa_m a).aemeasurable aestronglyMeasurable_id
      simp only [id_eq] at hm
      rw [hZ0_coord_law a, integral_id_gaussianReal] at hm
      exact hm.symm
    have hv1_a : Var[fun ω => Z_row i₀ ω a - 0 -
        ∑ l : {l : Fin k // l ≠ a}, (0 : ℝ) * Z_row i₀ ω l.1; P] = 1 := by
      simp only [sub_zero, zero_mul, Finset.sum_const_zero]
      have hv := variance_map (μ := P) aemeasurable_id (hZa_m a).aemeasurable
      rw [hZ0_coord_law a, variance_id_gaussianReal] at hv
      simpa using hv.symm
    have horth_a : ∀ l : {l : Fin k // l ≠ a},
        cov[fun ω => Z_row i₀ ω l.1,
          fun ω => Z_row i₀ ω a - 0 -
            ∑ m : {l : Fin k // l ≠ a}, (0 : ℝ) * Z_row i₀ ω m.1; P] = 0 := by
      intro l
      simp only [sub_zero, zero_mul, Finset.sum_const_zero]
      exact (hZ0_coord_ind.indepFun l.2).covariance_eq_zero
        (hZ0_gauss.eval l.1).memLp_two (hZ0_gauss.eval a).memLp_two
    have hres := (diag_inv_rpow_integrable_and_centered_law hk hkn hZ_meas hZ_ind hZ_ident
      hZ0_gauss hZpd_ae a (γ := fun _ => 0) one_pos hm0_a hv1_a horth_a).2 rfl hν3
    simpa [one_mul] using hres
  -- Off-diagonal entries of (Zmatᵀ * Zmat)⁻¹: integrable (by SPD AM-GM) and mean 0 (by sign-flip)
  have hZmat_meas : Measurable Zmat :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
      (measurable_pi_apply a).comp (hZ_meas i)
  have hZinv_entry_meas : ∀ a b : Fin k,
      Measurable (fun Z_m : Matrix (Fin n) (Fin k) ℝ => (Z_mᵀ * Z_m)⁻¹ a b) :=
    fun a b => measurable_gram_inv_apply
      (fun i c => (measurable_pi_apply c).comp (measurable_pi_apply i)) a b
  have hZ_int_all : ∀ a b : Fin k, Integrable (fun ω => ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b) P := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact (hZ_diag a).1
    · have hdom : Integrable
          (fun ω => (((Zmat ω)ᵀ * Zmat ω)⁻¹ a a + ((Zmat ω)ᵀ * Zmat ω)⁻¹ b b) / 2) P :=
        ((hZ_diag a).1.add (hZ_diag b).1).div_const 2
      refine Integrable.mono' hdom ((hZinv_entry_meas a b).comp hZmat_meas).aestronglyMeasurable ?_
      filter_upwards [hZpd_ae] with ω hpd
      have hinv_psd : ((Zmat ω)ᵀ * Zmat ω)⁻¹.PosSemidef := hpd.inv.posSemidef
      have hinv_symm : (((Zmat ω)ᵀ * Zmat ω)⁻¹)ᵀ = ((Zmat ω)ᵀ * Zmat ω)⁻¹ := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hpd.inv.isHermitian
      set M := ((Zmat ω)ᵀ * Zmat ω)⁻¹
      have hsym : M b a = M a b := by
        have h := congr_fun (congr_fun hinv_symm a) b
        simpa [M, Matrix.transpose_apply] using h
      -- Evaluate M on Pi.single a 1 ± Pi.single b 1 ≥ 0
      have hplus := hinv_psd.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) + Pi.single b 1)
      have hminus := hinv_psd.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) - Pi.single b 1)
      simp only [star_trivial] at hplus hminus
      change 0 ≤ (Pi.single a (1 : ℝ) + Pi.single b 1) ⬝ᵥ (M *ᵥ (Pi.single a 1 + Pi.single b 1)) at hplus
      change 0 ≤ (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ (M *ᵥ (Pi.single a 1 - Pi.single b 1)) at hminus
      rw [Matrix.mulVec_add, Matrix.mulVec_single, Matrix.mulVec_single, MulOpposite.op_one,
        one_smul, one_smul, add_dotProduct, dotProduct_add, dotProduct_add] at hplus
      simp only [single_dotProduct, one_mul, Matrix.col_apply, hsym] at hplus
      rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single, MulOpposite.op_one,
        one_smul, one_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hminus
      simp only [single_dotProduct, one_mul, Matrix.col_apply, hsym] at hminus
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hZ_offdiag_zero : ∀ a b : Fin k, a ≠ b →
      (∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b ∂P) = 0 := by
    intro a b hab
    let D_a : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun l => if l = a then -1 else 1
    have hDa_sq : D_a * D_a = 1 := by
      ext l₁ l₂; by_cases h12 : l₁ = l₂
      · subst h12; by_cases hla : l₁ = a <;> simp [D_a, hla]
      · simp [D_a, h12]
    have hDa_symm : D_aᵀ = D_a := Matrix.diagonal_transpose _
    let uDa : (Matrix (Fin k) (Fin k) ℝ)ˣ := ⟨D_a, D_a, hDa_sq, hDa_sq⟩
    have hDa_det : IsUnit D_a.det := (Matrix.isUnit_iff_isUnit_det _).mp uDa.isUnit
    have hDa_inv : D_a⁻¹ = D_a := by
      calc D_a⁻¹ = D_a⁻¹ * (D_a * D_a) := by rw [hDa_sq, Matrix.mul_one]
        _ = (D_a⁻¹ * D_a) * D_a := (Matrix.mul_assoc _ _ _).symm
        _ = D_a := by rw [Matrix.nonsing_inv_mul _ hDa_det, Matrix.one_mul]
    -- Law invariance: P.map (fun ω => Zmat ω * D_a) = P.map Zmat
    let flip_row : (Fin k → ℝ) → (Fin k → ℝ) := fun v l => (if l = a then -1 else 1) * v l
    have hflip_row_meas : Measurable flip_row :=
      measurable_pi_iff.mpr fun l => (measurable_const_mul _).comp (measurable_pi_apply l)
    have hflip_1d : ∀ l : Fin k,
        (gaussianReal 0 1).map (fun t : ℝ => (if l = a then (-1 : ℝ) else 1) * t) = gaussianReal 0 1 := by
      intro l
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; ext; by_cases hla : l = a <;> simp [hla]
    have hflip_pi : (Measure.pi fun _ : Fin k => gaussianReal 0 1).map flip_row =
        Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hflip_row_meas (MeasurableSet.univ_pi hs)]
      have hpre : flip_row ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun l => (fun t : ℝ => (if l = a then (-1 : ℝ) else 1) * t) ⁻¹' s l) := by
        ext v; simp [flip_row]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Measure.map_apply (measurable_const_mul _) (hs l), hflip_1d l]
    have hZmat_flip_law : P.map (fun ω => Zmat ω * D_a) = P.map Zmat := by
      let Zrow_all : Ω → Fin n → (Fin k → ℝ) := fun ω i => Z_row i ω
      let Zflip_all : Ω → Fin n → (Fin k → ℝ) := fun ω i => flip_row (Z_row i ω)
      have h1_pi : P.map Zrow_all = Measure.pi (fun _ : Fin n => P.map (Z_row i₀)) := by
        rw [map_pi_eq_pi_of_iIndepFun hZ_meas hZ_ind]
        congr 1; funext i; exact (hZ_ident i).map_eq
      have h2_pi : P.map Zflip_all = Measure.pi (fun _ : Fin n => P.map (Z_row i₀)) := by
        change P.map (fun ω i => (flip_row ∘ Z_row i) ω) = _
        rw [map_pi_eq_pi_of_iIndepFun (fun i => hflip_row_meas.comp (hZ_meas i))
          (hZ_ind.comp (fun _ => flip_row) (fun _ => hflip_row_meas))]
        congr 1; funext i
        have hi : P.map (flip_row ∘ Z_row i) = (P.map (Z_row i)).map flip_row :=
          (Measure.map_map hflip_row_meas (hZ_meas i)).symm
        change P.map (flip_row ∘ Z_row i) = _
        rw [hi, (hZ_ident i).map_eq, hZ0_pi, hflip_pi]
      have hof_m : Measurable (Matrix.of : (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ) :=
        measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l =>
          (measurable_pi_apply l).comp (measurable_pi_apply i)
      have hZrow_all_m : Measurable Zrow_all := measurable_pi_iff.mpr hZ_meas
      have hZflip_all_m : Measurable Zflip_all :=
        measurable_pi_iff.mpr fun i => hflip_row_meas.comp (hZ_meas i)
      have hZ_eq : Zmat = Matrix.of ∘ Zrow_all := rfl
      have hZf_eq : (fun ω => Zmat ω * D_a) = Matrix.of ∘ Zflip_all := by
        ext ω i l
        simp [Zmat, D_a, Zflip_all, flip_row, mul_comm]
      rw [hZf_eq, hZ_eq,
        ← Measure.map_map hof_m hZflip_all_m,
        ← Measure.map_map hof_m hZrow_all_m,
        h1_pi, h2_pi]
    have hflip_entry : ∀ Z_m : Matrix (Fin n) (Fin k) ℝ,
        (((Z_m * D_a)ᵀ * (Z_m * D_a))⁻¹) a b = -((Z_mᵀ * Z_m)⁻¹ a b) := by
      intro Z_m
      have hgram : (Z_m * D_a)ᵀ * (Z_m * D_a) = D_a * (Z_mᵀ * Z_m) * D_a := by
        rw [Matrix.transpose_mul, hDa_symm]; simp only [Matrix.mul_assoc]
      rw [hgram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDa_inv]
      have hba : b ≠ a := hab.symm
      simp [D_a, hba]
    have hm_da : Measurable (fun ω => Zmat ω * D_a) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l => ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun c _ =>
        (((measurable_pi_apply c).comp (hZ_meas i)).mul_const (D_a c l))
    have heq_neg : (∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b ∂P) =
        -(∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b ∂P) := by
      have hmap1 := integral_map (μ := P) hZmat_meas.aemeasurable (hZinv_entry_meas a b).aestronglyMeasurable
      have hmap2 := integral_map (μ := P) hm_da.aemeasurable (hZinv_entry_meas a b).aestronglyMeasurable
      calc (∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b ∂P)
          = ∫ Z_m, (Z_mᵀ * Z_m)⁻¹ a b ∂(P.map Zmat) := hmap1.symm
        _ = ∫ Z_m, (Z_mᵀ * Z_m)⁻¹ a b ∂(P.map fun ω => Zmat ω * D_a) := by rw [hZmat_flip_law]
        _ = ∫ ω, (((Zmat ω * D_a)ᵀ * (Zmat ω * D_a))⁻¹) a b ∂P := hmap2
        _ = ∫ ω, -(((Zmat ω)ᵀ * Zmat ω)⁻¹ a b) ∂P := by simp_rw [hflip_entry]
        _ = -(∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b ∂P) := integral_neg _
    linarith
  have hZ_mean_mat : (Matrix.of fun a b : Fin k => ∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ a b ∂P) =
      ((n : ℝ) - (k : ℝ) - 1)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, mul_one, (hZ_diag a).2]
    · rw [Matrix.one_apply_ne hab, mul_zero, hZ_offdiag_zero a b hab]
  -- Relate (Xmat ω)ᵀ * Xmat ω to Q * ((Zmat ω)ᵀ * Zmat ω) * Q
  have hXZ_rel : ∀ ω : Ω, Xmat ω = Zmat ω * Q := by
    intro ω; ext i a
    have hrow : X i ω = Q *ᵥ Z_row i ω := by
      dsimp [Z_row]; rw [Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
    have ha := congr_fun hrow a
    simp only [Matrix.mulVec, dotProduct] at ha
    dsimp only [Xmat]
    rw [Matrix.of_apply, ha]
    simp only [Matrix.mul_apply, Zmat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hqa : Q a c = Q c a := by
      have h := congr_fun (congr_fun hQsymm c) a
      simpa [Matrix.transpose_apply] using h
    rw [hqa, mul_comm]
  have hXinv_rel : ∀ ω : Ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ = Q⁻¹ * ((Zmat ω)ᵀ * Zmat ω)⁻¹ * Q⁻¹ := by
    intro ω
    have hgram : (Xmat ω)ᵀ * Xmat ω = Q * ((Zmat ω)ᵀ * Zmat ω) * Q := by
      rw [hXZ_rel ω, Matrix.transpose_mul, hQsymm]; simp only [Matrix.mul_assoc]
    rw [hgram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hX_int_all : ∀ a b : Fin k, Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) P := by
    intro a b
    have hexp : (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) =
        fun ω => ∑ c₁ : Fin k, ∑ c₂ : Fin k,
          (Q⁻¹ a c₁ * Q⁻¹ c₂ b) * ((Zmat ω)ᵀ * Zmat ω)⁻¹ c₁ c₂ := by
      ext ω; rw [hXinv_rel ω]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun c₁ _ =>
      integrable_finsetSum Finset.univ fun c₂ _ => (hZ_int_all c₁ c₂).const_mul _
  refine ⟨hX_int_all, ?_⟩
  ext a b
  have hexp : (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) =
      fun ω => ∑ c₁ : Fin k, ∑ c₂ : Fin k,
        (Q⁻¹ a c₁ * Q⁻¹ c₂ b) * ((Zmat ω)ᵀ * Zmat ω)⁻¹ c₁ c₂ := by
    ext ω; rw [hXinv_rel ω]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
  simp only [Matrix.of_apply]
  rw [hexp, integral_finsetSum Finset.univ fun c₁ _ =>
    integrable_finsetSum Finset.univ fun c₂ _ => (hZ_int_all c₁ c₂).const_mul _]
  have hinner_sum : (∑ c₁ : Fin k, ∫ ω, ∑ c₂ : Fin k,
      (Q⁻¹ a c₁ * Q⁻¹ c₂ b) * ((Zmat ω)ᵀ * Zmat ω)⁻¹ c₁ c₂ ∂P) =
      (Q⁻¹ * (Matrix.of fun c₁ c₂ : Fin k => ∫ ω, ((Zmat ω)ᵀ * Zmat ω)⁻¹ c₁ c₂ ∂P) * Q⁻¹) a b := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun c₂ _ => (hZ_int_all c₁ c₂).const_mul _]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [integral_const_mul]; ring
  rw [hinner_sum, hZ_mean_mat, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hQinv_sq : Q⁻¹ * Q⁻¹ = S⁻¹ := by rw [← Matrix.mul_inv_rev, hQQ]
  rw [hQinv_sq]

/-- ECON Result (4.7 unconditional OLS moments).
Unconditional moments of the ordinary least squares estimator in the `Theorem 4.3` Gaussian
regression setting:
1. If `k < n`, `β̂` is integrable and unconditionally unbiased (`∫ β̂ ∂P = β`) by the Law of Iterated
   Expectations (`integral_condExp`).
2. If `1 < n - k`, each coordinate `β̂ · j` belongs to `L²(P)`, `(Xᵀ * X)⁻¹` is entrywise integrable,
   `Var[c ⬝ᵥ β̂; P] = ∫ c ⬝ᵥ (((Xᵀ * X)⁻¹ * (Xᵀ * (σ2 • 1) * X) * (Xᵀ * X)⁻¹) *ᵥ c) ∂P`, and the
   homoskedastic unconditional covariance matrix equals `σ2 • 𝔼[(Xᵀ * X)⁻¹]`.
3. Under a centred no-intercept Gaussian design (`1 < n - k`, `(covMat P X_0).PosDef`, and
   `∫ X_0 · j ∂P = 0`), the exact inverted-Wishart expectation is
   `𝔼[(Xᵀ * X)⁻¹] = (n - k - 1)⁻¹ • (covMat P X_0)⁻¹`, yielding
   `covMat P β̂ = (σ2 * (n - k - 1)⁻¹) • (covMat P X_0)⁻¹`. -/
theorem result_4_7_unconditional_ols_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k ≤ n)
    {Z : Fin n → Ω → ℝ × (Fin k → ℝ)} {β : Fin k → ℝ} {σ2 : ℝ} (hσ2 : 0 < σ2)
    (h41 : Assumption4_1 P Z)
    (hce : P[fun ω => (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j |
      MeasurableSpace.comap (fun ω => (Z 0 ω).2) inferInstance] =ᵐ[P] 0)
    (hvar_e : Var[fun ω => (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j; P] = σ2)
    (hgauss : HasGaussianLaw
      (fun ω => ((Z 0 ω).2, (Z 0 ω).1 - ∑ j : Fin k, (Z 0 ω).2 j * β j)) P)
    (hdesign :
      (Ch02.covMat P (fun ω => (Z 0 ω).2)).PosDef ∨
        (2 ≤ k ∧ (∀ i : Fin n, ∀ ω : Ω, (Z i ω).2 ⟨0, by omega⟩ = 1) ∧
          (Ch02.covMat P (fun ω (s : Fin (k - 1)) => (Z 0 ω).2 ⟨s.1 + 1, by omega⟩)).PosDef)) :
    let Xmat : Ω → Matrix (Fin n) (Fin k) ℝ := fun ω => Matrix.of fun i j => (Z i ω).2 j
    let Yvec : Ω → Fin n → ℝ := fun ω i => (Z i ω).1
    let βhat : Ω → Fin k → ℝ := fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω)
    (k < n → Integrable βhat P ∧ (∫ ω, βhat ω ∂P) = β) ∧
    (1 < n - k →
      (∀ j : Fin k, MemLp (fun ω => βhat ω j) 2 P) ∧
      (∀ a b : Fin k, Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) P) ∧
      (∀ c : Fin k → ℝ,
        Var[fun ω => c ⬝ᵥ βhat ω; P] =
          ∫ ω, c ⬝ᵥ ((((Xmat ω)ᵀ * Xmat ω)⁻¹ *
            ((Xmat ω)ᵀ * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Xmat ω) *
              ((Xmat ω)ᵀ * Xmat ω)⁻¹) *ᵥ c) ∂P) ∧
      Ch02.covMat P βhat =
        σ2 • Matrix.of (fun a b : Fin k => ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P)) ∧
    (1 < n - k → (Ch02.covMat P (fun ω => (Z 0 ω).2)).PosDef →
      (∀ j : Fin k, (∫ ω, (Z 0 ω).2 j ∂P) = 0) →
      (Matrix.of fun a b : Fin k => ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P) =
        ((n : ℝ) - (k : ℝ) - 1)⁻¹ • (Ch02.covMat P (fun ω => (Z 0 ω).2))⁻¹ ∧
      Ch02.covMat P βhat =
        (σ2 * ((n : ℝ) - (k : ℝ) - 1)⁻¹) • (Ch02.covMat P (fun ω => (Z 0 ω).2))⁻¹) := by
  intro Xmat Yvec βhat
  obtain ⟨hX_meas, he_meas, hX_ind, hX_ident, hX0_gauss, he_ind, he_law, hind_Xe⟩ :=
    gaussian_obs_indep_design_error hσ2.le h41 hce hvar_e hgauss
  let X : Fin n → Ω → (Fin k → ℝ) := fun i ω => (Z i ω).2
  let evec : Ω → Fin n → ℝ := fun ω i => (Z i ω).1 - ∑ j : Fin k, (Z i ω).2 j * β j
  have hzero_eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  have hXpd_ae : ∀ᵐ ω ∂P, ((Xmat ω)ᵀ * Xmat ω).PosDef :=
    ae_posDef_gram_of_gaussian_design hk hkn hX_meas hX_ind
      (by simpa only [hzero_eq] using hX_ident)
      (by simpa only [hzero_eq] using hX0_gauss)
      (by simpa only [hzero_eq] using hdesign)
  have hXmat_meas : Measurable Xmat :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (hX_meas i)
  have hYvec_meas : Measurable Yvec :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (h41.measurable i)
  have hevec_meas : Measurable evec := measurable_pi_iff.mpr he_meas
  have hβhat_meas : Measurable βhat :=
    measurable_olsCoef_of_measurable hXmat_meas hYvec_meas
  have hY_eq : ∀ ω : Ω, Yvec ω = Xmat ω *ᵥ β + evec ω := by
    intro ω; ext i; simp [Yvec, Xmat, evec, Matrix.mulVec, dotProduct]
  have hprobX : IsProbabilityMeasure (P.map Xmat) :=
    ⟨by rw [Measure.map_apply hXmat_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprobe : IsProbabilityMeasure (P.map evec) :=
    ⟨by rw [Measure.map_apply hevec_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod_Xe : P.map (fun ω => (Xmat ω, evec ω)) = (P.map Xmat).prod (P.map evec) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXmat_meas.aemeasurable hevec_meas.aemeasurable).mp hind_Xe
  have hei_mean : ∀ i : Fin n, (∫ u, u i ∂(P.map evec)) = 0 := by
    intro i
    rw [integral_map hevec_meas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    have hm := integral_map (μ := P) (he_meas i).aemeasurable aestronglyMeasurable_id
    simp only [id_eq] at hm
    rw [he_law i, integral_id_gaussianReal] at hm
    exact hm.symm
  have hei_L2_map : ∀ i : Fin n, MemLp (fun u : Fin n → ℝ => u i) 2 (P.map evec) := by
    intro i
    have hg : HasGaussianLaw (fun ω => evec ω i) P :=
      (HasLaw.mk (he_meas i).aemeasurable (he_law i)).hasGaussianLaw
    exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      hevec_meas.aemeasurable).mpr hg.memLp_two
  have hei_cov_map : ∀ i₁ i₂ : Fin n,
      cov[fun u : Fin n → ℝ => u i₁, fun u : Fin n → ℝ => u i₂; P.map evec] =
        (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i₁ i₂ := by
    intro i₁ i₂
    have hmap_cov : cov[fun u : Fin n → ℝ => u i₁, fun u : Fin n → ℝ => u i₂; P.map evec] =
        cov[fun ω => evec ω i₁, fun ω => evec ω i₂; P] := by
      rw [covariance_eq_sub (hei_L2_map i₁) (hei_L2_map i₂)]
      have hg1 : HasGaussianLaw (fun ω => evec ω i₁) P :=
        (HasLaw.mk (he_meas i₁).aemeasurable (he_law i₁)).hasGaussianLaw
      have hg2 : HasGaussianLaw (fun ω => evec ω i₂) P :=
        (HasLaw.mk (he_meas i₂).aemeasurable (he_law i₂)).hasGaussianLaw
      rw [covariance_eq_sub hg1.memLp_two hg2.memLp_two, hei_mean i₁, hei_mean i₂, mul_zero, sub_zero]
      have hm1 : (∫ ω, evec ω i₁ ∂P) = 0 := by
        have h := hei_mean i₁
        rwa [integral_map hevec_meas.aemeasurable (measurable_pi_apply i₁).aestronglyMeasurable] at h
      rw [hm1, zero_mul, sub_zero]
      exact integral_map hevec_meas.aemeasurable
        ((measurable_pi_apply i₁).mul (measurable_pi_apply i₂)).aestronglyMeasurable
    rw [hmap_cov]
    by_cases h12 : i₁ = i₂
    · subst h12
      rw [covariance_self (he_meas i₁).aemeasurable, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      have hv := variance_map (μ := P) aemeasurable_id (he_meas i₁).aemeasurable
      rw [he_law i₁, variance_id_gaussianReal, Real.coe_toNNReal σ2 hσ2.le] at hv
      simpa using hv.symm
    · have hg1 : HasGaussianLaw (fun ω => evec ω i₁) P :=
        (HasLaw.mk (he_meas i₁).aemeasurable (he_law i₁)).hasGaussianLaw
      have hg2 : HasGaussianLaw (fun ω => evec ω i₂) P :=
        (HasLaw.mk (he_meas i₂).aemeasurable (he_law i₂)).hasGaussianLaw
      rw [(he_ind.indepFun h12).covariance_eq_zero hg1.memLp_two hg2.memLp_two,
        Matrix.smul_apply, Matrix.one_apply_ne h12, smul_zero]
  -- Helper linear-error map g_lin (x, u) := ((xᵀ * x)⁻¹ * xᵀ) *ᵥ u
  let A_fn : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin n) ℝ := fun x => (xᵀ * x)⁻¹ * xᵀ
  have hA_meas : Measurable A_fn := by
    have hxe : ∀ (m : Fin n) (c : Fin k), Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => x m c) :=
      fun m c => (measurable_pi_apply c).comp (measurable_pi_apply m)
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun i => ?_
    simp only [A_fn, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun b _ =>
      (measurable_gram_inv_apply hxe a b).mul (hxe i b)
  let g_lin : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → (Fin k → ℝ) :=
    fun p j => ∑ i : Fin n, A_fn p.1 j i * p.2 i
  have hg_lin_meas : ∀ j : Fin k, Measurable (fun p => g_lin p j) := fun j =>
    Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp ((measurable_pi_apply j).comp (hA_meas.comp measurable_fst))).mul
        ((measurable_pi_apply i).comp measurable_snd))
  have hae_βhat_err : ∀ j : Fin k, (fun ω => βhat ω j - β j) =ᵐ[P] fun ω => g_lin (Xmat ω, evec ω) j := by
    intro j
    filter_upwards [hXpd_ae] with ω hpd
    dsimp [βhat, g_lin, A_fn]
    rw [hY_eq ω, Ch03.olsCoef_linear_model hpd β (evec ω)]
    simp only [Pi.add_apply, add_sub_cancel_left]
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  -- Clause 1: k < n ⇒ Integrable βhat P ∧ ∫ βhat ∂P = β (via Law of Iterated Expectations)
  have hpart1 : k < n → Integrable βhat P ∧ (∫ ω, βhat ω ∂P) = β := by
    intro hkn_lt
    have hr1_lt : (1 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn_lt
      linarith
    have hint_norm1 : Integrable (fun ω => ‖βhat ω‖ ^ (1 : ℝ)) P :=
      (theorem_4_3 hk hkn zero_le_one hσ2 h41 hce hvar_e hgauss hdesign).mpr hr1_lt
    have hint_βhat : Integrable βhat P := by
      refine Integrable.mono' hint_norm1 hβhat_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.rpow_one]
    have hint_coord : ∀ j : Fin k, Integrable (fun ω => βhat ω j) P :=
      integrable_pi_iff.mp hint_βhat
    -- Conditional expectation P[βhat · j - β j | σ(Xmat)] =ᵐ[P] 0 via Fubini on rectangles
    have hce_err : ∀ j : Fin k,
        P[fun ω => βhat ω j - β j | MeasurableSpace.comap Xmat inferInstance] =ᵐ[P] 0 := by
      intro j
      have hj_err_int : Integrable (fun ω => βhat ω j - β j) P :=
        (hint_coord j).sub (integrable_const (β j))
      have hg_int_prod : Integrable (fun p => g_lin p j) ((P.map Xmat).prod (P.map evec)) := by
        rw [← hprod_Xe]
        exact (integrable_map_measure (hg_lin_meas j).aestronglyMeasurable
          (hXmat_meas.prodMk hevec_meas).aemeasurable).mpr (hj_err_int.congr (hae_βhat_err j))
      refine (ae_eq_condExp_of_forall_setIntegral_eq hXmat_meas.comap_le hj_err_int
        (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_zero.aestronglyMeasurable).symm
      rintro s ⟨B, hB, rfl⟩ _
      simp only [integral_zero]
      symm
      have hset_congr : ∫ ω in Xmat ⁻¹' B, (βhat ω j - β j) ∂P =
          ∫ ω, (B.indicator (fun _ => (1 : ℝ)) (Xmat ω)) * g_lin (Xmat ω, evec ω) j ∂P := by
        rw [← integral_indicator (hXmat_meas hB)]
        refine integral_congr_ae ?_
        filter_upwards [hae_βhat_err j] with ω hω
        by_cases hx : Xmat ω ∈ B <;> simp [hx, hω]
      rw [hset_congr]
      let h_ind : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ :=
        fun p => B.indicator (fun _ => (1 : ℝ)) p.1 * g_lin p j
      have hhind_meas : Measurable h_ind :=
        ((measurable_const.indicator hB).comp measurable_fst).mul (hg_lin_meas j)
      have hhind_int : Integrable h_ind ((P.map Xmat).prod (P.map evec)) := by
        refine Integrable.mono' hg_int_prod.norm hhind_meas.aestronglyMeasurable
          (ae_of_all _ fun p => ?_)
        dsimp [h_ind]
        by_cases hp : p.1 ∈ B
        · simp only [hp, Set.indicator_of_mem, one_mul, le_rfl]
        · simp only [hp, not_false_eq_true, Set.indicator_of_notMem, zero_mul, abs_zero, abs_nonneg]
      have hpull_map := integral_map (μ := P) (hXmat_meas.prodMk hevec_meas).aemeasurable
        hhind_meas.aestronglyMeasurable
      change (∫ ω, h_ind (Xmat ω, evec ω) ∂P) = 0
      rw [← hpull_map, hprod_Xe, integral_prod h_ind hhind_int]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      dsimp only [h_ind]
      rw [integral_const_mul]
      dsimp only [g_lin]
      rw [integral_finsetSum Finset.univ
        fun i _ => ((hei_L2_map i).integrable one_le_two).const_mul _]
      have hsum0 : (∑ i : Fin n, ∫ u, A_fn x j i * u i ∂(P.map evec)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, hei_mean i, mul_zero]
      rw [hsum0, mul_zero]; rfl
    refine ⟨hint_βhat, ?_⟩
    ext j
    have hproj_int : (∫ ω, βhat ω ∂P) j = ∫ ω, βhat ω j ∂P :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).integral_comp_comm hint_βhat).symm
    rw [hproj_int]
    -- Apply Law of Iterated Expectations (integral_condExp) to βhat · j - β j
    have hdiff0 : (∫ ω, (βhat ω j - β j) ∂P) = 0 := by
      rw [← integral_condExp hXmat_meas.comap_le, integral_congr_ae (hce_err j)]
      simp
    rw [integral_sub (hint_coord j) (integrable_const (β j)), integral_const,
      probReal_univ, one_smul] at hdiff0
    exact sub_eq_zero.mp hdiff0
  -- Clause 2: 1 < n - k ⇒ MemLp 2, Integrable (XᵀX)⁻¹, scalar variance & matrix covMat = σ2 • E[(XᵀX)⁻¹]
  have hpart2 : 1 < n - k →
      (∀ j : Fin k, MemLp (fun ω => βhat ω j) 2 P) ∧
      (∀ a b : Fin k, Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) P) ∧
      (∀ c : Fin k → ℝ,
        Var[fun ω => c ⬝ᵥ βhat ω; P] =
          ∫ ω, c ⬝ᵥ ((((Xmat ω)ᵀ * Xmat ω)⁻¹ *
            ((Xmat ω)ᵀ * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Xmat ω) *
              ((Xmat ω)ᵀ * Xmat ω)⁻¹) *ᵥ c) ∂P) ∧
      Ch02.covMat P βhat =
        σ2 • Matrix.of (fun a b : Fin k => ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P) := by
    intro hnk_gt1
    have hkn_lt : k < n := by omega
    obtain ⟨_, hmean_β⟩ := hpart1 hkn_lt
    have hr2_lt : (2 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show k + 2 ≤ n by omega)
      linarith
    have hint_norm2 : Integrable (fun ω => ‖βhat ω‖ ^ (2 : ℝ)) P :=
      (theorem_4_3 hk hkn zero_le_two hσ2 h41 hce hvar_e hgauss hdesign).mpr hr2_lt
    have hmem2_coord : ∀ j : Fin k, MemLp (fun ω => βhat ω j) 2 P := by
      intro j
      have hβj_m : Measurable (fun ω => βhat ω j) := (measurable_pi_apply j).comp hβhat_meas
      rw [memLp_two_iff_integrable_sq_norm hβj_m.aestronglyMeasurable]
      refine Integrable.mono' hint_norm2
        ((hβj_m.norm).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.rpow_two]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm (βhat ω) j) zero_le_two
    -- Diagonal integrability of (XᵀX)⁻¹ from ols_norm_rpow_iff_diag_rpow at r = 2, then off-diagonal by SPD AM-GM
    have hdiag_int : ∀ a : Fin k, Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a a) P := by
      have hall := (ols_norm_rpow_iff_diag_rpow hk two_pos hσ2 hXmat_meas hYvec_meas hevec_meas
        hind_Xe he_ind he_law hY_eq hXpd_ae).mp hint_norm2
      intro a
      simpa [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one] using hall a
    have hinv_entry_meas : ∀ a b : Fin k,
        Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => (xᵀ * x)⁻¹ a b) :=
      fun a b => measurable_gram_inv_apply
        (fun m c => (measurable_pi_apply c).comp (measurable_pi_apply m)) a b
    have hinv_int_all : ∀ a b : Fin k, Integrable (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) P := by
      intro a b
      by_cases hab : a = b
      · subst hab; exact hdiag_int a
      · have hdom : Integrable
            (fun ω => (((Xmat ω)ᵀ * Xmat ω)⁻¹ a a + ((Xmat ω)ᵀ * Xmat ω)⁻¹ b b) / 2) P :=
          ((hdiag_int a).add (hdiag_int b)).div_const 2
        refine Integrable.mono' hdom ((hinv_entry_meas a b).comp hXmat_meas).aestronglyMeasurable ?_
        filter_upwards [hXpd_ae] with ω hpd
        have hinv_psd : ((Xmat ω)ᵀ * Xmat ω)⁻¹.PosSemidef := hpd.inv.posSemidef
        have hinv_symm : (((Xmat ω)ᵀ * Xmat ω)⁻¹)ᵀ = ((Xmat ω)ᵀ * Xmat ω)⁻¹ := by
          rw [← conjTranspose_eq_transpose_of_trivial]; exact hpd.inv.isHermitian
        set M := ((Xmat ω)ᵀ * Xmat ω)⁻¹
        have hsym : M b a = M a b := by
          have h := congr_fun (congr_fun hinv_symm a) b
          simpa [M, Matrix.transpose_apply] using h
        have hplus := hinv_psd.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) + Pi.single b 1)
        have hminus := hinv_psd.dotProduct_mulVec_nonneg (Pi.single a (1 : ℝ) - Pi.single b 1)
        simp only [star_trivial] at hplus hminus
        change 0 ≤ (Pi.single a (1 : ℝ) + Pi.single b 1) ⬝ᵥ (M *ᵥ (Pi.single a 1 + Pi.single b 1)) at hplus
        change 0 ≤ (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ (M *ᵥ (Pi.single a 1 - Pi.single b 1)) at hminus
        rw [Matrix.mulVec_add, Matrix.mulVec_single, Matrix.mulVec_single, MulOpposite.op_one,
          one_smul, one_smul, add_dotProduct, dotProduct_add, dotProduct_add] at hplus
        simp only [single_dotProduct, one_mul, Matrix.col_apply, hsym] at hplus
        rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single, MulOpposite.op_one,
          one_smul, one_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hminus
        simp only [single_dotProduct, one_mul, Matrix.col_apply, hsym] at hminus
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
    -- Compute covMat P βhat = σ2 • E[(XᵀX)⁻¹] via Fubini over (P.map Xmat).prod (P.map evec)
    have hcov_entry : ∀ a b : Fin k,
        cov[fun ω => βhat ω a, fun ω => βhat ω b; P] =
          σ2 * ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P := by
      intro a b
      have hmean_a : (∫ ω, βhat ω a ∂P) = β a := by
        have hp : (∫ ω, βhat ω ∂P) a = ∫ ω, βhat ω a ∂P :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a).integral_comp_comm
            (integrable_pi_iff.mpr fun j => (hmem2_coord j).integrable one_le_two)).symm
        rw [← hp, hmean_β]
      have hmean_b : (∫ ω, βhat ω b ∂P) = β b := by
        have hp : (∫ ω, βhat ω ∂P) b = ∫ ω, βhat ω b ∂P :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) b).integral_comp_comm
            (integrable_pi_iff.mpr fun j => (hmem2_coord j).integrable one_le_two)).symm
        rw [← hp, hmean_β]
      have hcov_def : cov[fun ω => βhat ω a, fun ω => βhat ω b; P] =
          ∫ ω, (βhat ω a - β a) * (βhat ω b - β b) ∂P := by
        rw [ProbabilityTheory.covariance, hmean_a, hmean_b]
      rw [hcov_def]
      have hae_prod_g : (fun ω => (βhat ω a - β a) * (βhat ω b - β b)) =ᵐ[P]
          fun ω => g_lin (Xmat ω, evec ω) a * g_lin (Xmat ω, evec ω) b := by
        filter_upwards [hae_βhat_err a, hae_βhat_err b] with ω ha hb
        rw [ha, hb]
      rw [integral_congr_ae hae_prod_g]
      let h_ab : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) → ℝ :=
        fun p => g_lin p a * g_lin p b
      have hhab_meas : Measurable h_ab := (hg_lin_meas a).mul (hg_lin_meas b)
      have hhab_int_P : Integrable (fun ω => h_ab (Xmat ω, evec ω)) P :=
        (((hmem2_coord a).sub (memLp_const (β a))).integrable_mul
          ((hmem2_coord b).sub (memLp_const (β b)))).congr hae_prod_g
      have hhab_int_prod : Integrable h_ab ((P.map Xmat).prod (P.map evec)) := by
        rw [← hprod_Xe]
        exact (integrable_map_measure hhab_meas.aestronglyMeasurable
          (hXmat_meas.prodMk hevec_meas).aemeasurable).mpr hhab_int_P
      have hpull_ab := integral_map (μ := P) (hXmat_meas.prodMk hevec_meas).aemeasurable
        hhab_meas.aestronglyMeasurable
      change (∫ ω, h_ab (Xmat ω, evec ω) ∂P) = _
      rw [← hpull_ab, hprod_Xe, integral_prod h_ab hhab_int_prod]
      -- For fixed x with (xᵀ * x).PosDef, inner integral over u equals σ2 * (xᵀ * x)⁻¹ a b
      have hXpd_map : ∀ᵐ x ∂(P.map Xmat), (xᵀ * x).PosDef := by
        have hset : {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).PosDef} =
            {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).det ≠ 0} := by
          ext x; simp only [Set.mem_ofPred_eq]
          constructor
          · exact fun h => h.det_pos.ne'
          · intro hne
            have hudet : IsUnit (xᵀ * x).det := isUnit_iff_ne_zero.mpr hne
            refine (Ch03.posDef_transpose_mul_self_iff x).mpr fun v₁ v₂ hv => ?_
            have hmul : (xᵀ * x) *ᵥ v₁ = (xᵀ * x) *ᵥ v₂ := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
            calc v₁ = ((xᵀ * x)⁻¹ * (xᵀ * x)) *ᵥ v₁ := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
              _ = (xᵀ * x)⁻¹ *ᵥ ((xᵀ * x) *ᵥ v₁) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (xᵀ * x)⁻¹ *ᵥ ((xᵀ * x) *ᵥ v₂) := by rw [hmul]
              _ = ((xᵀ * x)⁻¹ * (xᵀ * x)) *ᵥ v₂ := Matrix.mulVec_mulVec _ _ _
              _ = v₂ := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
        have hdet_m : Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => (xᵀ * x).det) := by
          have hxe' : ∀ (m : Fin n) (c : Fin k), Measurable (fun x : Matrix (Fin n) (Fin k) ℝ => x m c) :=
            fun m c => (measurable_pi_apply c).comp (measurable_pi_apply m)
          refine measurable_matrix_det fun c₁ c₂ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.measurable_sum _ fun m _ => (hxe' m c₁).mul (hxe' m c₂)
        have hm_set : MeasurableSet {x : Matrix (Fin n) (Fin k) ℝ | (xᵀ * x).PosDef} := by
          rw [hset]; exact hdet_m isOpen_ne.measurableSet
        exact (ae_map_iff hXmat_meas.aemeasurable hm_set).mpr hXpd_ae
      have hslice_ab : (fun x => ∫ u, h_ab (x, u) ∂(P.map evec)) =ᵐ[P.map Xmat]
          fun x => σ2 * (xᵀ * x)⁻¹ a b := by
        filter_upwards [hXpd_map] with x hx_pd
        have hudet : IsUnit (xᵀ * x).det := (Matrix.isUnit_iff_isUnit_det _).mp hx_pd.isUnit
        have hinv_symm : ((xᵀ * x)⁻¹)ᵀ = (xᵀ * x)⁻¹ := by
          rw [← conjTranspose_eq_transpose_of_trivial]; exact hx_pd.inv.isHermitian
        -- Compute integral of (∑ i, A_fn x a i * u i) * (∑ j, A_fn x b j * u j) via covariance
        have hlin_mean0 : ∀ c : Fin k, (∫ u, g_lin (x, u) c ∂(P.map evec)) = 0 := by
          intro c; dsimp [g_lin]
          rw [integral_finsetSum Finset.univ fun i _ =>
            ((hei_L2_map i).integrable one_le_two).const_mul _]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [integral_const_mul, hei_mean i, mul_zero]
        have hlin_L2 : ∀ c : Fin k, MemLp (fun u => g_lin (x, u) c) 2 (P.map evec) := fun c => by
          dsimp only [g_lin]
          exact memLp_finsetSum Finset.univ fun i _ => (hei_L2_map i).const_mul (A_fn x c i)
        have hint_eq_cov : (∫ u, h_ab (x, u) ∂(P.map evec)) =
            cov[fun u => g_lin (x, u) a, fun u => g_lin (x, u) b; P.map evec] := by
          rw [covariance_eq_sub (hlin_L2 a) (hlin_L2 b), hlin_mean0 a, hlin_mean0 b,
            mul_zero, sub_zero]
          rfl
        rw [hint_eq_cov]
        dsimp [g_lin]
        rw [covariance_fun_sum_fun_sum
          (fun i => (hei_L2_map i).const_mul (A_fn x a i))
          (fun i => (hei_L2_map i).const_mul (A_fn x b i))]
        have hcell : ∀ i₁ i₂ : Fin n,
            cov[fun u : Fin n → ℝ => A_fn x a i₁ * u i₁,
              fun u : Fin n → ℝ => A_fn x b i₂ * u i₂; P.map evec] =
              if i₁ = i₂ then σ2 * (A_fn x a i₁ * A_fn x b i₁) else 0 := by
          intro i₁ i₂
          rw [covariance_const_mul_left, covariance_const_mul_right, hei_cov_map i₁ i₂,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases h12 : i₁ = i₂
          · subst h12; simp [mul_comm, mul_left_comm]
          · simp [h12]
        simp_rw [hcell]
        have hsum_diag : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if i₁ = i₂ then σ2 * (A_fn x a i₁ * A_fn x b i₁) else 0) =
            σ2 * (A_fn x * (A_fn x)ᵀ) a b := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
        have hAAt : A_fn x * (A_fn x)ᵀ = (xᵀ * x)⁻¹ := by
          dsimp [A_fn]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm]
          calc (xᵀ * x)⁻¹ * xᵀ * (x * (xᵀ * x)⁻¹)
              = (xᵀ * x)⁻¹ * ((xᵀ * x) * (xᵀ * x)⁻¹) := by simp only [Matrix.mul_assoc]
            _ = (xᵀ * x)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hudet, Matrix.mul_one]
        rw [hsum_diag, hAAt]
      rw [integral_congr_ae hslice_ab, integral_const_mul,
        integral_map hXmat_meas.aemeasurable (hinv_entry_meas a b).aestronglyMeasurable]
    have hcovMat_eq : Ch02.covMat P βhat =
        σ2 • Matrix.of (fun a b : Fin k => ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P) := by
      ext a b
      simp only [Ch02.covMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact hcov_entry a b
    -- Scalar variance formula `Var[c ⬝ᵥ βhat; P]`
    have hvar_c : ∀ c : Fin k → ℝ,
        Var[fun ω => c ⬝ᵥ βhat ω; P] =
          ∫ ω, c ⬝ᵥ ((((Xmat ω)ᵀ * Xmat ω)⁻¹ *
            ((Xmat ω)ᵀ * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Xmat ω) *
              ((Xmat ω)ᵀ * Xmat ω)⁻¹) *ᵥ c) ∂P := by
      intro c
      have hc_mem : ∀ a : Fin k, MemLp (fun ω => c a * βhat ω a) 2 P :=
        fun a => (hmem2_coord a).const_mul (c a)
      have hdot_eq : (fun ω => c ⬝ᵥ βhat ω) = fun ω => ∑ a : Fin k, c a * βhat ω a := by
        ext ω; simp [dotProduct]
      rw [hdot_eq, ← covariance_self
        (Finset.aemeasurable_fun_sum Finset.univ fun a _ => (hc_mem a).aemeasurable),
        covariance_fun_sum_fun_sum hc_mem hc_mem]
      have hlhs : ∑ a : Fin k, ∑ b : Fin k,
          cov[fun ω => c a * βhat ω a, fun ω => c b * βhat ω b; P] =
          ∑ a : Fin k, ∑ b : Fin k,
            (c a * c b * σ2) * ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [covariance_const_mul_left, covariance_const_mul_right, hcov_entry a b]; ring
      rw [hlhs]
      have hae_rhs : (fun ω => c ⬝ᵥ ((((Xmat ω)ᵀ * Xmat ω)⁻¹ *
          ((Xmat ω)ᵀ * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Xmat ω) *
            ((Xmat ω)ᵀ * Xmat ω)⁻¹) *ᵥ c)) =ᵐ[P]
          fun ω => ∑ a : Fin k, ∑ b : Fin k,
            (c a * c b * σ2) * ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b := by
        filter_upwards [hXpd_ae] with ω hpd
        have hudet : IsUnit ((Xmat ω)ᵀ * Xmat ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
        have hsimp : ((Xmat ω)ᵀ * Xmat ω)⁻¹ *
            ((Xmat ω)ᵀ * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Xmat ω) *
              ((Xmat ω)ᵀ * Xmat ω)⁻¹ = σ2 • ((Xmat ω)ᵀ * Xmat ω)⁻¹ := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.nonsing_inv_mul _ hudet, Matrix.one_mul]
        rw [hsimp]
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [integral_congr_ae hae_rhs, integral_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => (hinv_int_all a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum Finset.univ fun b _ => (hinv_int_all a b).const_mul _]
      exact Finset.sum_congr rfl fun b _ => (integral_const_mul _ _).symm
    exact ⟨hmem2_coord, hinv_int_all, hvar_c, hcovMat_eq⟩
  -- Clause 3: Centred no-intercept Gaussian inverted-Wishart mean (n - k - 1)⁻¹ • Σ_{XX}⁻¹
  refine ⟨hpart1, hpart2, ?_⟩
  intro hnk_gt1 hS_pd hmean0
  obtain ⟨_, _, _, hcovMat_eq⟩ := hpart2 hnk_gt1
  obtain ⟨_, hinv_mean⟩ := integral_gram_inv_centred_gaussian hk hnk_gt1 hX_meas hX_ind
    (by simpa only [hzero_eq] using hX_ident)
    (by simpa only [hzero_eq] using hX0_gauss)
    (by simpa only [hzero_eq] using hS_pd)
    (by simpa only [hzero_eq] using hmean0)
  have hinv_mean' : (Matrix.of fun a b : Fin k => ∫ ω, ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b ∂P) =
      ((n : ℝ) - (k : ℝ) - 1)⁻¹ • (Ch02.covMat P (fun ω => (Z 0 ω).2))⁻¹ := by
    simpa only [hzero_eq] using hinv_mean
  refine ⟨hinv_mean', ?_⟩
  rw [hcovMat_eq, hinv_mean', smul_smul]

/-- ECON Result (4.7 unconditional OLS moments).
General heteroskedastic Law of Total Variance companion for OLS (`CondVar.lean`): for any random
design `Xmat : Ω → Matrix (Fin n) (Fin k) ℝ` and outcome `Yvec : Ω → Fin n → ℝ` such that
`β̂ = olsCoef Xmat Yvec` has `L²(P)` coordinates, is conditionally unbiased
(`P[β̂ · j | σ(Xmat)] =ᵐ[P] fun _ => β j`), and satisfies the conditional variance identity
`condVar (σ(Xmat)) (c ⬝ᵥ β̂) P =ᵐ[P] fun ω => c ⬝ᵥ (((XᵀX)⁻¹ * (Xᵀ * D ω * X) * (XᵀX)⁻¹) *ᵥ c)`,
the unconditional variance of `c ⬝ᵥ β̂` equals
`∫ ω, c ⬝ᵥ (((XᵀX)⁻¹ * (Xᵀ * D ω * X) * (XᵀX)⁻¹) *ᵥ c) ∂P`. -/
theorem result_4_7_total_variance_heteroskedastic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} {Xmat : Ω → Matrix (Fin n) (Fin k) ℝ} {Yvec : Ω → Fin n → ℝ}
    {β : Fin k → ℝ} {D : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXmat_meas : Measurable Xmat)
    (hL2 : ∀ j : Fin k, MemLp (fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω) j) 2 P)
    (hce : ∀ j : Fin k,
      P[fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω) j |
        MeasurableSpace.comap Xmat inferInstance] =ᵐ[P] fun _ => β j)
    (hcondVar : ∀ c : Fin k → ℝ,
      condVar (MeasurableSpace.comap Xmat inferInstance)
        (fun ω => c ⬝ᵥ Ch03.olsCoef (Xmat ω) (Yvec ω)) P =ᵐ[P]
        fun ω => c ⬝ᵥ ((((Xmat ω)ᵀ * Xmat ω)⁻¹ *
          ((Xmat ω)ᵀ * D ω * Xmat ω) * ((Xmat ω)ᵀ * Xmat ω)⁻¹) *ᵥ c))
    (c : Fin k → ℝ) :
    Var[fun ω => c ⬝ᵥ Ch03.olsCoef (Xmat ω) (Yvec ω); P] =
      ∫ ω, c ⬝ᵥ ((((Xmat ω)ᵀ * Xmat ω)⁻¹ *
        ((Xmat ω)ᵀ * D ω * Xmat ω) * ((Xmat ω)ᵀ * Xmat ω)⁻¹) *ᵥ c) ∂P := by
  let mX := MeasurableSpace.comap Xmat inferInstance
  have hmX_le : mX ≤ _ := hXmat_meas.comap_le
  let S_c : Ω → ℝ := fun ω => c ⬝ᵥ Ch03.olsCoef (Xmat ω) (Yvec ω)
  have hSc_eq : S_c = fun ω => ∑ j : Fin k, c j * Ch03.olsCoef (Xmat ω) (Yvec ω) j := by
    ext ω; simp [S_c, dotProduct]
  have hSc_L2 : MemLp S_c 2 P := by
    rw [hSc_eq]
    exact memLp_finsetSum Finset.univ fun j _ => (hL2 j).const_mul (c j)
  -- Law of Total Variance: `P[condVar mX S_c P] + Var[P[S_c | mX]; P] = Var[S_c; P]`
  have hltv := ProbabilityTheory.integral_condVar_add_variance_condExp hmX_le hSc_L2
  -- Show `P[S_c | mX] =ᵐ[P] fun _ => c ⬝ᵥ β`, so `Var[P[S_c | mX]; P] = 0`
  have hce_Sc : P[S_c | mX] =ᵐ[P] fun _ => c ⬝ᵥ β := by
    rw [hSc_eq]
    have hsum_ce := condExp_finsetSum (μ := P) (m := mX)
      (s := Finset.univ)
      (f := fun j ω => c j * Ch03.olsCoef (Xmat ω) (Yvec ω) j)
      (fun j _ => ((hL2 j).integrable one_le_two).const_mul (c j))
    have hterm_ce : ∀ j : Fin k,
        P[fun ω => c j * Ch03.olsCoef (Xmat ω) (Yvec ω) j | mX] =ᵐ[P]
          fun _ => c j * β j := by
      intro j
      filter_upwards [condExp_smul (c j) (fun ω => Ch03.olsCoef (Xmat ω) (Yvec ω) j) mX,
        hce j] with ω hsm hj
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      exact hsm.trans (congrArg (c j * ·) hj)
    have hfn_eq : (fun ω => ∑ j : Fin k, c j * Ch03.olsCoef (Xmat ω) (Yvec ω) j) =
        ∑ j : Fin k, (fun ω => c j * Ch03.olsCoef (Xmat ω) (Yvec ω) j) := by
      ext ω; simp
    filter_upwards [hsum_ce, ae_all_iff.mpr hterm_ce] with ω hs ht
    rw [hfn_eq, hs]
    simp only [Finset.sum_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ => ht j
  have hvar_ce_zero : Var[P[S_c | mX]; P] = 0 := by
    rw [variance_congr hce_Sc, ← covariance_self aemeasurable_const, covariance_const_left]
  rw [hvar_ce_zero, add_zero] at hltv
  rw [← hltv]
  exact integral_congr_ae (hcondVar c)

/-! ### Modern Gauss-Markov, BLUE, Correlated OLS, and Modern GLS (Sections 4.8-4.9) -/

/-- ECON Theorem 4.4.
Unrestricted finite-variance linear conditional-expectation model class `𝒫(X)` for fixed design
`X : Matrix (Fin n) (Fin k) ℝ`, consisting of probability laws `Q` on `Fin n → ℝ` with `L²(Q)`
coordinates and mean vector `X *ᵥ b` for some `b : Fin k → ℝ`. -/
def cefClass {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Set (Measure (Fin n → ℝ)) :=
  {Q | IsProbabilityMeasure Q ∧ (∀ i : Fin n, MemLp (fun y => y i) 2 Q) ∧
    ∃ b : Fin k → ℝ, ∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i}

/-- ECON Result (4.9 GLS moments and efficiency).
Generalized least squares (GLS) coefficient estimator
`β̃_gls = (Xᵀ * S⁻¹ * X)⁻¹ *ᵥ ((Xᵀ * S⁻¹) *ᵥ Y)` (4.22). -/
def glsCoef {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin n → ℝ) : Fin k → ℝ :=
  (Xᵀ * S⁻¹ * X)⁻¹ *ᵥ ((Xᵀ * S⁻¹) *ᵥ Y)

private lemma posDef_transpose_inv_mul_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : X.rank = k) (hS : S.PosDef) :
    (Xᵀ * S⁻¹ * X).PosDef := by
  have hinj : Function.Injective X.mulVec :=
    (Ch03.posDef_transpose_mul_self_iff X).mp (posDef_gram_of_rank_eq hX)
  have hSinv : S⁻¹.PosDef := hS.inv
  have hSinv_T : (S⁻¹)ᵀ = S⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSinv.isHermitian
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, hSinv_T, Matrix.mul_assoc]
  · have hXv : X *ᵥ v ≠ 0 := fun h0 => hv (hinj (by rw [h0, Matrix.mulVec_zero]))
    have hdot : star v ⬝ᵥ ((Xᵀ * S⁻¹ * X) *ᵥ v) =
        star (X *ᵥ v) ⬝ᵥ (S⁻¹ *ᵥ (X *ᵥ v)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hdot]
    exact hSinv.dotProduct_mulVec_pos hXv

private lemma covMat_posSemidef_of_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ι → ℝ}
    (hZ : ∀ j : ι, MemLp (fun ω => Z ω j) 2 P) :
    (Ch02.covMat P Z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b; simp [Ch02.covMat, covariance_comm]
  · simp only [star_trivial]
    have hvar : Var[fun ω => ∑ j : ι, c j * Z ω j; P] =
        c ⬝ᵥ ((Ch02.covMat P Z) *ᵥ c) := by
      have hcZ : ∀ j : ι, MemLp (fun ω => c j * Z ω j) 2 P := fun j => (hZ j).const_mul (c j)
      rw [← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
          (hcZ j).aemeasurable),
        covariance_fun_sum_fun_sum hcZ hcZ]
      simp only [dotProduct, Matrix.mulVec, Ch02.covMat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]; ring
    linarith [variance_nonneg (fun ω => ∑ j : ι, c j * Z ω j) P]

/-- ECON Result (4.9 GLS moments and efficiency).
If `S.PosDef` and `X.rank = k`, then `(Xᵀ * S⁻¹ * X).PosDef`, and under any probability measure `Q`
on `Fin n → ℝ` with `L²(Q)` coordinates, mean `X *ᵥ β`, and covariance `σ2 • S`, the GLS estimator
`glsCoef X S` has mean `β` (4.23) and covariance matrix `σ2 • (Xᵀ * S⁻¹ * X)⁻¹` (4.24). -/
theorem result_4_9_gls_moments_efficiency {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q] {β : Fin k → ℝ} {σ2 : ℝ}
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    (hmean : ∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ β) i)
    (hcov : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; Q] = (σ2 • S) i j) :
    (Xᵀ * S⁻¹ * X).PosDef ∧
      (∫ y, glsCoef X S y ∂Q) = β ∧
      Ch02.covMat Q (glsCoef X S) = σ2 • (Xᵀ * S⁻¹ * X)⁻¹ := by
  have hXSX : (Xᵀ * S⁻¹ * X).PosDef := posDef_transpose_inv_mul_self hX hS
  have hudet : IsUnit (Xᵀ * S⁻¹ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXSX.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hS_T : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  have hSinv_T : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_T]
  have hXSX_inv_T : ((Xᵀ * S⁻¹ * X)⁻¹)ᵀ = (Xᵀ * S⁻¹ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul, hSinv_T, Matrix.mul_assoc]
  let G : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹)
  have hG_apply : ∀ y : Fin n → ℝ, glsCoef X S y = G *ᵥ y := by
    intro y; dsimp [glsCoef, G]; rw [Matrix.mulVec_mulVec]
  have hGX : G * X = 1 := by
    dsimp [G]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hudet]
  have hint : ∀ i : Fin n, Integrable (fun y => y i) Q := fun i => (hL2 i).integrable one_le_two
  have hcoord_int : ∀ j : Fin k, Integrable (fun y => glsCoef X S y j) Q := by
    intro j
    have : (fun y : Fin n → ℝ => glsCoef X S y j) = fun y => ∑ i : Fin n, G j i * y i := by
      ext y; rw [hG_apply]; simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact integrable_finsetSum Finset.univ fun i _ => (hint i).const_mul (G j i)
  have hmean_gls : (∫ y, glsCoef X S y ∂Q) = β := by
    ext j
    rw [eval_integral_pi_real hcoord_int j]
    have : (fun y : Fin n → ℝ => glsCoef X S y j) = fun y => ∑ i : Fin n, G j i * y i := by
      ext y; rw [hG_apply]; simp [Matrix.mulVec, dotProduct]
    rw [this, integral_finsetSum Finset.univ fun i _ => (hint i).const_mul (G j i)]
    simp_rw [integral_const_mul, hmean]
    change (G *ᵥ (X *ᵥ β)) j = β j
    rw [Matrix.mulVec_mulVec, hGX, Matrix.one_mulVec]
  refine ⟨hXSX, hmean_gls, ?_⟩
  ext a b
  simp only [Ch02.covMat, Matrix.of_apply, hG_apply]
  rw [result_4_6_covariance_linear_transformation G hL2 hcov a b]
  have hGT : Gᵀ = S⁻¹ * X * (Xᵀ * S⁻¹ * X)⁻¹ := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSinv_T,
      hXSX_inv_T, Matrix.mul_assoc]
  have hprod : G * (σ2 • S) * Gᵀ = σ2 • (Xᵀ * S⁻¹ * X)⁻¹ := by
    rw [hGT]; dsimp [G]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹) * S * (S⁻¹ * X * (Xᵀ * S⁻¹ * X)⁻¹)
        = (Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * (S⁻¹ * S)) * (S⁻¹ * X * (Xᵀ * S⁻¹ * X)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹ * X) * (Xᵀ * S⁻¹ * X)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (Xᵀ * S⁻¹ * X)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mul]
  rw [hprod]

/-- ECON Result (4.9 GLS moments and efficiency).
GLS is unbiased under every law with integrable coordinates and mean `X *ᵥ b` (no covariance
assumption), so it belongs to the unbiased class of `Theorem 4.5`. -/
theorem result_4_9_gls_moments_efficiency_unbiased {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {Q : Measure (Fin n → ℝ)} {b : Fin k → ℝ}
    (hint : ∀ i : Fin n, Integrable (fun y => y i) Q)
    (hmean : ∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) (j : Fin k) :
    Integrable (fun y => glsCoef X S y j) Q ∧ (∫ y, glsCoef X S y j ∂Q) = b j := by
  have hinj : Function.Injective X.mulVec :=
    (Ch03.posDef_transpose_mul_self_iff X).mp
      ((Ch03.posDef_transpose_mul_self_iff_rank X).mpr (by simpa using hX))
  have hXSX : (Xᵀ * S⁻¹ * X).PosDef := by
    have h := hS.inv.conjTranspose_mul_mul_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hudet : IsUnit (Xᵀ * S⁻¹ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXSX.isUnit
  let G : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹)
  have hGX : G * X = 1 := by
    dsimp [G]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hudet]
  have hfun : (fun y : Fin n → ℝ => glsCoef X S y j) = fun y => ∑ i : Fin n, G j i * y i := by
    ext y
    have : glsCoef X S y = G *ᵥ y := by dsimp [glsCoef, G]; rw [Matrix.mulVec_mulVec]
    rw [this]; rfl
  rw [hfun]
  refine ⟨integrable_finsetSum Finset.univ fun i _ => (hint i).const_mul (G j i), ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ => (hint i).const_mul (G j i)]
  simp_rw [integral_const_mul, hmean]
  change (G *ᵥ (X *ᵥ b)) j = b j
  rw [Matrix.mulVec_mulVec, hGX, Matrix.one_mulVec]

/-- ECON Theorem 4.5.
Modern Generalized Least Squares (GLS) efficiency bound over the unrestricted finite-variance
linear CEF class `cefClass X`: if `X.rank = k`, `bt` is measurable and unbiased across `cefClass X`,
and at `P0` (`∀ i, MemLp (· i) 2 P0`, mean `X *ᵥ β0`, covariance `σ2 • S` with `S.PosDef` and
`0 < σ2`) `bt` has `L²(P0)` coordinates, then `σ2 • (Xᵀ * S⁻¹ * X)⁻¹ ≤ Ch02.covMat P0 bt`. -/
theorem theorem_4_5 {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {P0 : Measure (Fin n → ℝ)} [IsProbabilityMeasure P0] {β0 : Fin k → ℝ}
    (hL2_Y : ∀ i : Fin n, MemLp (fun y => y i) 2 P0)
    (hmean0 : ∀ i : Fin n, (∫ y, y i ∂P0) = (X *ᵥ β0) i)
    (hcov0 : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; P0] = (σ2 • S) i j)
    {bt : (Fin n → ℝ) → Fin k → ℝ} (_hbt_meas : Measurable bt)
    (hunb : ∀ Q ∈ cefClass X, ∀ b : Fin k → ℝ, (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
      ∀ j : Fin k, Integrable (fun y => bt y j) Q ∧ (∫ y, bt y j ∂Q) = b j)
    (hbt_L2 : ∀ j : Fin k, MemLp (fun y => bt y j) 2 P0) :
    σ2 • (Xᵀ * S⁻¹ * X)⁻¹ ≤ Ch02.covMat P0 bt := by
  rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
  · rw [Matrix.le_iff]
    have h0 : Ch02.covMat P0 bt - σ2 • (Xᵀ * S⁻¹ * X)⁻¹ = 0 := by ext a; exact Fin.elim0 a
    rw [h0]; exact Matrix.PosSemidef.zero
  have hP0_mem : P0 ∈ cefClass X := ⟨inferInstance, hL2_Y, ⟨β0, hmean0⟩⟩
  have hbt_mean0 : ∀ j : Fin k, (∫ y, bt y j ∂P0) = β0 j :=
    fun j => (hunb P0 hP0_mem β0 hmean0 j).2
  let e : (Fin n → ℝ) → Fin n → ℝ := fun y => y - X *ᵥ β0
  have he_L2 : ∀ i : Fin n, MemLp (fun y => e y i) 2 P0 :=
    fun i => (hL2_Y i).sub (memLp_const _)
  have he_int : ∀ i : Fin n, Integrable (fun y => e y i) P0 :=
    fun i => (he_L2 i).integrable one_le_two
  have he_mean0 : ∀ i : Fin n, (∫ y, e y i ∂P0) = 0 := by
    intro i
    change (∫ y, (y i - (X *ᵥ β0) i) ∂P0) = 0
    rw [integral_sub ((hL2_Y i).integrable one_le_two) (integrable_const _), hmean0 i,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have he_prod : ∀ i j : Fin n, (∫ y, e y i * e y j ∂P0) = (σ2 • S) i j := by
    intro i j
    rw [← hcov0 i j, covariance]
    simp [e, hmean0 i, hmean0 j]
  let cseq : ℕ → ℝ := fun m => (m : ℝ) + 1
  let Aseq : ℕ → Set (Fin n → ℝ) := fun m => {y | ‖e y‖ ≤ cseq m}
  have hA_meas : ∀ m : ℕ, MeasurableSet (Aseq m) := fun m =>
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
      |>.measurableSet
  let φ : ℕ → (Fin n → ℝ) → Fin n → ℝ := fun m y i => (Aseq m).indicator (fun y' => e y' i) y
  let μseq : ℕ → Fin n → ℝ := fun m i => ∫ y, φ m y i ∂P0
  let ψ : ℕ → (Fin n → ℝ) → Fin n → ℝ := fun m y i => φ m y i - μseq m i
  have hφ_meas : ∀ (m : ℕ) (i : Fin n), Measurable (fun y => φ m y i) := fun m i =>
    ((measurable_pi_apply i).sub measurable_const).indicator (hA_meas m)
  have hψ_meas : ∀ (m : ℕ) (i : Fin n), Measurable (fun y => ψ m y i) := fun m i =>
    (hφ_meas m i).sub measurable_const
  have hφ_bound : ∀ (m : ℕ) (y : Fin n → ℝ) (i : Fin n), |φ m y i| ≤ cseq m := by
    intro m y i
    by_cases hy : y ∈ Aseq m
    · dsimp only [φ]; rw [Set.indicator_of_mem hy]
      exact (norm_le_pi_norm (e y) i).trans hy
    · dsimp only [φ, cseq]; rw [Set.indicator_of_notMem hy, abs_zero]
      positivity
  have hφ_int : ∀ (m : ℕ) (i : Fin n), Integrable (fun y => φ m y i) P0 :=
    fun m i => (he_int i).indicator (hA_meas m)
  have hμ_bound : ∀ (m : ℕ) (i : Fin n), |μseq m i| ≤ cseq m := by
    intro m i
    calc |μseq m i| ≤ ∫ y, |φ m y i| ∂P0 := abs_integral_le_integral_abs
      _ ≤ ∫ _y, cseq m ∂P0 :=
          integral_mono (hφ_int m i).abs (integrable_const _) (fun y => hφ_bound m y i)
      _ = cseq m := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hψ_bound : ∀ (m : ℕ) (y : Fin n → ℝ) (i : Fin n), |ψ m y i| ≤ 2 * cseq m := by
    intro m y i
    calc |φ m y i - μseq m i| ≤ |φ m y i| + |μseq m i| := abs_sub _ _
      _ ≤ cseq m + cseq m := add_le_add (hφ_bound m y i) (hμ_bound m i)
      _ = 2 * cseq m := by ring
  have hψ_int : ∀ (m : ℕ) (i : Fin n), Integrable (fun y => ψ m y i) P0 :=
    fun m i => (hφ_int m i).sub (integrable_const _)
  have hψ_mean0 : ∀ (m : ℕ) (i : Fin n), (∫ y, ψ m y i ∂P0) = 0 := by
    intro m i
    dsimp [ψ, μseq]
    rw [integral_sub (hφ_int m i) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  let Sseq : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun m => Matrix.of fun i j => ∫ y, e y i * φ m y j ∂P0
  have heψ_int : ∀ (m : ℕ) (i j : Fin n), Integrable (fun y => e y i * ψ m y j) P0 := by
    intro m i j
    have heφ : Integrable (fun y => e y i * φ m y j) P0 := by
      have : (fun y => e y i * φ m y j) = (Aseq m).indicator (fun y => e y i * e y j) := by
        ext y; by_cases hy : y ∈ Aseq m <;> simp [φ, hy]
      rw [this]
      exact ((he_L2 i).integrable_mul (he_L2 j)).indicator (hA_meas m)
    have hsub : (fun y => e y i * ψ m y j) =
        fun y => e y i * φ m y j - e y i * μseq m j := by ext y; dsimp [ψ]; ring
    rw [hsub]; exact heφ.sub ((he_int i).mul_const _)
  have heψ_eq : ∀ (m : ℕ) (i j : Fin n), (∫ y, e y i * ψ m y j ∂P0) = Sseq m i j := by
    intro m i j
    have heφ : Integrable (fun y => e y i * φ m y j) P0 := by
      have : (fun y => e y i * φ m y j) = (Aseq m).indicator (fun y => e y i * e y j) := by
        ext y; by_cases hy : y ∈ Aseq m <;> simp [φ, hy]
      rw [this]
      exact ((he_L2 i).integrable_mul (he_L2 j)).indicator (hA_meas m)
    have hsub : (fun y => e y i * ψ m y j) =
        fun y => e y i * φ m y j - e y i * μseq m j := by ext y; dsimp [ψ]; ring
    rw [hsub, integral_sub heφ ((he_int i).mul_const _), integral_mul_const, he_mean0 i,
      zero_mul, sub_zero]
    rfl
  have hA_ev : ∀ y : Fin n → ℝ, ∀ᶠ m : ℕ in atTop, y ∈ Aseq m := by
    intro y
    rw [eventually_atTop]
    refine ⟨⌈‖e y‖⌉₊, fun m hm => ?_⟩
    show ‖e y‖ ≤ (m : ℝ) + 1
    have h1 : ‖e y‖ ≤ (⌈‖e y‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖e y‖⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hSseq_tendsto : Tendsto Sseq atTop (𝓝 (σ2 • S)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [Sseq, Matrix.of_apply]
    rw [← he_prod i j]
    refine tendsto_integral_of_dominated_convergence
      (fun y => |e y i * e y j|)
      (fun m => ((he_int i).aestronglyMeasurable.mul (hφ_meas m j).aestronglyMeasurable))
      (((he_L2 i).integrable_mul (he_L2 j)).abs)
      (fun m => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ Aseq m
      · simp [φ, hy]
      · simp [φ, hy]; positivity
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hA_ev y] with m hm
      simp [φ, hm]
  have hσ2S_pd : (σ2 • S).PosDef := hS.smul hσ2
  have hdet_pos : 0 < (σ2 • S).det := hσ2S_pd.det_pos
  have hcont_det : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by fun_prop
  have hdet_tendsto : Tendsto (fun m => (Sseq m).det) atTop (𝓝 (σ2 • S).det) :=
    (hcont_det.tendsto _).comp hSseq_tendsto
  have hdet_ev_ne : ∀ᶠ m : ℕ in atTop, (Sseq m).det ≠ 0 :=
    hdet_tendsto.eventually (isOpen_ne.mem_nhds hdet_pos.ne')
  have hcont_adj : Continuous (Matrix.adjugate :
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.adjugate_apply]
    fun_prop
  have hSinv_tendsto : Tendsto (fun m => (Sseq m)⁻¹) atTop (𝓝 (σ2 • S)⁻¹) := by
    have hadj := (hcont_adj.tendsto _).comp hSseq_tendsto
    have hinv_det : Tendsto (fun m => ((Sseq m).det)⁻¹) atTop (𝓝 ((σ2 • S).det)⁻¹) :=
      hdet_tendsto.inv₀ hdet_pos.ne'
    have hsmul : Tendsto (fun m => ((Sseq m).det)⁻¹ • (Sseq m).adjugate) atTop
        (𝓝 (((σ2 • S).det)⁻¹ • (σ2 • S).adjugate)) := hinv_det.smul hadj
    have hev_eq : (fun m => ((Sseq m).det)⁻¹ • (Sseq m).adjugate) =ᶠ[atTop]
        fun m => (Sseq m)⁻¹ := by
      filter_upwards [hdet_ev_ne] with m _hm
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hlim_eq : ((σ2 • S).det)⁻¹ • (σ2 • S).adjugate = (σ2 • S)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [← hlim_eq]
    exact hsmul.congr' hev_eq
  let d_bt : (Fin n → ℝ) → Fin k → ℝ := fun y a => bt y a - β0 a
  have hdbt_L2 : ∀ a : Fin k, MemLp (fun y => d_bt y a) 2 P0 :=
    fun a => (hbt_L2 a).sub (memLp_const _)
  have hdbt_int : ∀ a : Fin k, Integrable (fun y => d_bt y a) P0 :=
    fun a => (hdbt_L2 a).integrable one_le_two
  have hdbt_mean0 : ∀ a : Fin k, (∫ y, d_bt y a ∂P0) = 0 := by
    intro a
    change (∫ y, (bt y a - β0 a) ∂P0) = 0
    rw [integral_sub ((hbt_L2 a).integrable one_le_two) (integrable_const _), hbt_mean0 a,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  let Cseq : ℕ → Matrix (Fin k) (Fin n) ℝ :=
    fun m => Matrix.of fun a l => ∫ y, d_bt y a * φ m y l ∂P0
  let Cinf : Matrix (Fin k) (Fin n) ℝ :=
    Matrix.of fun a l => ∫ y, d_bt y a * e y l ∂P0
  have hdbt_ψ_eq : ∀ (m : ℕ) (a : Fin k) (l : Fin n),
      (∫ y, d_bt y a * ψ m y l ∂P0) = Cseq m a l := by
    intro m a l
    have hdφ : Integrable (fun y => d_bt y a * φ m y l) P0 := by
      have : (fun y => d_bt y a * φ m y l) = (Aseq m).indicator (fun y => d_bt y a * e y l) := by
        ext y; by_cases hy : y ∈ Aseq m <;> simp [φ, hy]
      rw [this]
      exact ((hdbt_L2 a).integrable_mul (he_L2 l)).indicator (hA_meas m)
    have hsub : (fun y => d_bt y a * ψ m y l) =
        fun y => d_bt y a * φ m y l - d_bt y a * μseq m l := by ext y; dsimp [ψ]; ring
    rw [hsub, integral_sub hdφ ((hdbt_int a).mul_const _), integral_mul_const, hdbt_mean0 a,
      zero_mul, sub_zero]
    rfl
  have hCseq_tendsto : Tendsto Cseq atTop (𝓝 Cinf) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun l => ?_
    simp only [Cseq, Cinf, Matrix.of_apply]
    refine tendsto_integral_of_dominated_convergence
      (fun y => |d_bt y a * e y l|)
      (fun m => (hdbt_int a).aestronglyMeasurable.mul (hφ_meas m l).aestronglyMeasurable)
      (((hdbt_L2 a).integrable_mul (he_L2 l)).abs)
      (fun m => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ Aseq m
      · simp [φ, hy]
      · simp [φ, hy]; positivity
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hA_ev y] with m hm
      simp [φ, hm]
  have htilt_id : ∀ m : ℕ, (Sseq m).det ≠ 0 →
      Cseq m * (Sseq m)⁻¹ * X = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    intro m hm_det
    have hm_unit : IsUnit (Sseq m).det := isUnit_iff_ne_zero.mpr hm_det
    let W : Matrix (Fin n) (Fin k) ℝ := (Sseq m)⁻¹ * X
    let B : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin k, |W i j|
    have hB_pos : 0 < B := by
      dsimp [B]
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin k, |W i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hc_pos : 0 < cseq m := by dsimp [cseq]; positivity
    let r : ℝ := (4 * cseq m * B)⁻¹
    have hr_pos : 0 < r := by positivity
    have hlin_δ : ∀ δ : Fin k → ℝ, (∀ j : Fin k, |δ j| ≤ r) →
        ((Cseq m * W) *ᵥ δ) = δ := by
      intro δ hδ
      let u : Fin n → ℝ := W *ᵥ δ
      let w_real : (Fin n → ℝ) → ℝ := fun y => 1 + ∑ l : Fin n, ψ m y l * u l
      have hw_meas : Measurable w_real :=
        measurable_const.add (Finset.measurable_sum Finset.univ fun l _ =>
          (hψ_meas m l).mul_const (u l))
      have hw_bounds : ∀ y : Fin n → ℝ, 1 / 2 ≤ w_real y ∧ w_real y ≤ 3 / 2 := by
        intro y
        have hsum_abs : |∑ l : Fin n, ψ m y l * u l| ≤ 1 / 2 := by
          calc |∑ l : Fin n, ψ m y l * u l|
              ≤ ∑ l : Fin n, |ψ m y l * u l| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ l : Fin n, (2 * cseq m) * (∑ j : Fin k, |W l j| * r) := by
                refine Finset.sum_le_sum fun l _ => ?_
                rw [abs_mul]
                have hu_abs : |u l| ≤ ∑ j : Fin k, |W l j| * r := by
                  dsimp [u, Matrix.mulVec, dotProduct]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun j _ => ?_)
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (hδ j) (abs_nonneg _)
                exact mul_le_mul (hψ_bound m y l) hu_abs (abs_nonneg _) (by positivity)
            _ = (2 * cseq m * r) * (∑ l : Fin n, ∑ j : Fin k, |W l j|) := by
                simp_rw [← Finset.sum_mul]
                rw [← Finset.mul_sum, ← Finset.sum_mul]
                ring
            _ ≤ (2 * cseq m * r) * B := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                dsimp [B]; linarith
            _ = 1 / 2 := by
                dsimp [r]
                field_simp [hc_pos.ne', hB_pos.ne']
                ring
        have habs := abs_le.mp hsum_abs
        dsimp [w_real]
        exact ⟨by linarith, by linarith⟩
      let w_nn : (Fin n → ℝ) → ℝ≥0 := fun y => (w_real y).toNNReal
      have hwnn_meas : Measurable w_nn := hw_meas.real_toNNReal
      have hwnn_coe : ∀ y : Fin n → ℝ, (w_nn y : ℝ) = w_real y := fun y =>
        Real.coe_toNNReal _ (by linarith [(hw_bounds y).1])
      let Q : Measure (Fin n → ℝ) := P0.withDensity (fun y => (w_nn y : ℝ≥0∞))
      have hQ_int_iff : ∀ f : (Fin n → ℝ) → ℝ, Integrable f P0 → Integrable f Q := by
        intro f hf
        rw [integrable_withDensity_iff_integrable_smul hwnn_meas]
        refine Integrable.mono' (hf.norm.const_mul (3 / 2))
          (hwnn_meas.coe_nnreal_real.aestronglyMeasurable.smul hf.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [NNReal.smul_def, hwnn_coe y, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by linarith [(hw_bounds y).1])]
        exact mul_le_mul_of_nonneg_right (hw_bounds y).2 (abs_nonneg _)
      have hQ_integral : ∀ f : (Fin n → ℝ) → ℝ, (∫ y, f y ∂Q) = ∫ y, w_real y * f y ∂P0 := by
        intro f
        rw [integral_withDensity_eq_integral_smul hwnn_meas]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [NNReal.smul_def, hwnn_coe y, smul_eq_mul]
      have hw_int : Integrable w_real P0 :=
        (integrable_const 1).add (integrable_finsetSum Finset.univ fun l _ =>
          (hψ_int m l).mul_const (u l))
      have hw_mean1 : (∫ y, w_real y ∂P0) = 1 := by
        dsimp [w_real]
        rw [integral_add (integrable_const 1)
          (integrable_finsetSum Finset.univ fun l _ => (hψ_int m l).mul_const (u l)),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_finsetSum Finset.univ fun l _ => (hψ_int m l).mul_const (u l)]
        have hsum0 : ∑ l : Fin n, (∫ y, ψ m y l * u l ∂P0) = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [integral_mul_const, hψ_mean0 m l, zero_mul]
        rw [hsum0, add_zero]
      have hQ_prob : IsProbabilityMeasure Q := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hcoe : (fun y => (w_nn y : ℝ≥0∞)) = fun y => ENNReal.ofReal (w_real y) := by
          ext y; rw [← hwnn_coe y, ENNReal.ofReal_coe_nnreal]
        have hw_nonneg : ∀ᵐ y ∂P0, (0 : ℝ) ≤ w_real y :=
          ae_of_all _ fun y => by linarith [(hw_bounds y).1]
        rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nonneg,
          hw_mean1, ENNReal.ofReal_one]
      have hQ_L2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q := by
        intro i
        rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
        exact hQ_int_iff _ (hL2_Y i).integrable_sq
      have hQ_mean : ∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ (β0 + δ)) i := by
        intro i
        rw [hQ_integral]
        have hy_split : ∀ y : Fin n → ℝ, w_real y * y i =
            (w_real y * (X *ᵥ β0) i + e y i) + ∑ l : Fin n, (e y i * ψ m y l) * u l := by
          intro y
          have hyi : y i = (X *ᵥ β0) i + e y i := by dsimp [e]; ring
          rw [hyi]; dsimp [w_real]
          have hmul_sum : (∑ l : Fin n, ψ m y l * u l) * e y i =
              ∑ l : Fin n, (e y i * ψ m y l) * u l := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring
          linarith
        simp_rw [hy_split]
        have hint_sum : Integrable (fun y => ∑ l : Fin n, (e y i * ψ m y l) * u l) P0 :=
          integrable_finsetSum Finset.univ fun l _ => (heψ_int m i l).mul_const (u l)
        rw [integral_add (f := fun y => w_real y * (X *ᵥ β0) i + e y i)
              ((hw_int.mul_const _).add (he_int i)) hint_sum,
          integral_add (f := fun y => w_real y * (X *ᵥ β0) i) (hw_int.mul_const _) (he_int i),
          integral_mul_const, hw_mean1, one_mul, he_mean0 i, add_zero,
          integral_finsetSum Finset.univ fun l _ => (heψ_int m i l).mul_const (u l)]
        have hsum_eq : ∑ l : Fin n, (∫ y, (e y i * ψ m y l) * u l ∂P0) = (X *ᵥ δ) i := by
          simp_rw [integral_mul_const, heψ_eq m i]
          change ((Sseq m) *ᵥ u) i = (X *ᵥ δ) i
          dsimp only [u, W]
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hm_unit, Matrix.one_mul]
        rw [hsum_eq, Matrix.mulVec_add, Pi.add_apply]
      have hQ_mem : Q ∈ cefClass X := ⟨hQ_prob, hQ_L2, ⟨β0 + δ, hQ_mean⟩⟩
      ext a
      have hunb_Q := (hunb Q hQ_mem (β0 + δ) hQ_mean a).2
      rw [hQ_integral, Pi.add_apply] at hunb_Q
      have hbt_split : ∀ y : Fin n → ℝ, w_real y * bt y a =
          (w_real y * β0 a + d_bt y a) + ∑ l : Fin n, (d_bt y a * ψ m y l) * u l := by
        intro y
        have hba : bt y a = β0 a + d_bt y a := by dsimp [d_bt]; ring
        rw [hba]; dsimp [w_real]
        have hmul_sum : (∑ l : Fin n, ψ m y l * u l) * d_bt y a =
            ∑ l : Fin n, (d_bt y a * ψ m y l) * u l := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        linarith
      have hdψ_int : ∀ l : Fin n, Integrable (fun y => (d_bt y a * ψ m y l) * u l) P0 := by
        intro l
        have hdφ : Integrable (fun y => d_bt y a * φ m y l) P0 := by
          have : (fun y => d_bt y a * φ m y l) =
              (Aseq m).indicator (fun y => d_bt y a * e y l) := by
            ext y; by_cases hy : y ∈ Aseq m <;> simp [φ, hy]
          rw [this]
          exact ((hdbt_L2 a).integrable_mul (he_L2 l)).indicator (hA_meas m)
        have hdψ0 : Integrable (fun y => d_bt y a * ψ m y l) P0 := by
          have hsub : (fun y => d_bt y a * ψ m y l) =
              fun y => d_bt y a * φ m y l - d_bt y a * μseq m l := by ext y; dsimp [ψ]; ring
          rw [hsub]
          exact hdφ.sub ((hdbt_int a).mul_const _)
        exact hdψ0.mul_const (u l)
      simp_rw [hbt_split] at hunb_Q
      rw [integral_add (f := fun y => w_real y * β0 a + d_bt y a)
            ((hw_int.mul_const _).add (hdbt_int a))
            (integrable_finsetSum Finset.univ fun l _ => hdψ_int l),
          integral_add (f := fun y => w_real y * β0 a) (hw_int.mul_const _) (hdbt_int a),
          integral_mul_const, hw_mean1, one_mul, hdbt_mean0 a, add_zero,
          integral_finsetSum Finset.univ fun l _ => hdψ_int l] at hunb_Q
      have hδa : ∑ l : Fin n, (∫ y, (d_bt y a * ψ m y l) * u l ∂P0) = δ a := by linarith
      rw [← hδa]
      simp_rw [integral_mul_const, hdbt_ψ_eq m a]
      change ((Cseq m * W) *ᵥ δ) a = ((Cseq m) *ᵥ u) a
      rw [← Matrix.mulVec_mulVec]
    ext a b
    let δb : Fin k → ℝ := r • Pi.single b 1
    have hδb : ∀ j : Fin k, |δb j| ≤ r := by
      intro j
      dsimp [δb]
      by_cases hjb : j = b
      · subst hjb; simp [abs_of_pos hr_pos]
      · simp [Pi.single_eq_of_ne hjb, hr_pos.le]
    have hid_b := congr_fun (hlin_δ δb hδb) a
    dsimp [δb] at hid_b
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hid_b
    have hcancel := mul_left_cancel₀ hr_pos.ne' hid_b
    dsimp [W] at hcancel
    rw [← Matrix.mul_assoc] at hcancel
    by_cases hab : a = b
    · subst hab; simpa [Matrix.one_apply] using hcancel
    · simpa [Matrix.one_apply, hab, Pi.single_eq_of_ne hab] using hcancel
  have hprod_tendsto : Tendsto (fun m => Cseq m * (Sseq m)⁻¹ * X) atTop
      (𝓝 (Cinf * (σ2 • S)⁻¹ * X)) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp only [Matrix.mul_apply]
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    refine Tendsto.mul_const (X r b) ?_
    refine tendsto_finsetSum Finset.univ fun l _ => ?_
    have hCa : Tendsto (fun m => Cseq m a l) atTop (𝓝 (Cinf a l)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hCseq_tendsto a)) l
    have hSl : Tendsto (fun m => (Sseq m)⁻¹ l r) atTop (𝓝 ((σ2 • S)⁻¹ l r)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hSinv_tendsto l)) r
    exact hCa.mul hSl
  have hconst1 : Tendsto (fun m => Cseq m * (Sseq m)⁻¹ * X) atTop
      (𝓝 (1 : Matrix (Fin k) (Fin k) ℝ)) :=
    tendsto_const_nhds.congr' (by filter_upwards [hdet_ev_ne] with m hm; exact (htilt_id m hm).symm)
  have hlim_id : Cinf * (σ2 • S)⁻¹ * X = (1 : Matrix (Fin k) (Fin k) ℝ) :=
    tendsto_nhds_unique hprod_tendsto hconst1
  have hσ2S_inv : (σ2 • S)⁻¹ = σ2⁻¹ • S⁻¹ := by
    let u : ℝˣ := Units.mk0 σ2 hσ2.ne'
    have hudetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
    change (u • S)⁻¹ = _
    rw [Matrix.inv_smul' _ u hudetS]
    change ((u⁻¹ : ℝˣ) : ℝ) • S⁻¹ = _
    simp [u]
  rw [hσ2S_inv, Matrix.mul_smul, Matrix.smul_mul] at hlim_id
  have hCSX : Cinf * S⁻¹ * X = σ2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    calc Cinf * S⁻¹ * X = (σ2 * σ2⁻¹) • (Cinf * S⁻¹ * X) := by
          rw [mul_inv_cancel₀ hσ2.ne', one_smul]
      _ = σ2 • (σ2⁻¹ • (Cinf * S⁻¹ * X)) := mul_smul _ _ _
      _ = σ2 • 1 := by rw [hlim_id]
  obtain ⟨_hXSX, _hgls_mean, hgls_cov⟩ :=
    result_4_9_gls_moments_efficiency hX hS hL2_Y hmean0 hcov0
  let b_gls := glsCoef X S
  let G : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹)
  have hS_T : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  have hSinv_T : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_T]
  have hXSX_inv_T : ((Xᵀ * S⁻¹ * X)⁻¹)ᵀ = (Xᵀ * S⁻¹ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul, hSinv_T, Matrix.mul_assoc]
  have hGT : Gᵀ = S⁻¹ * X * (Xᵀ * S⁻¹ * X)⁻¹ := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSinv_T, hXSX_inv_T, Matrix.mul_assoc]
  have hgls_L2 : ∀ j : Fin k, MemLp (fun y => b_gls y j) 2 P0 := by
    intro j
    have : (fun y : Fin n → ℝ => b_gls y j) = fun y => ∑ l : Fin n, G j l * y l := by
      ext y; dsimp [b_gls, glsCoef, G]; rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact memLp_finsetSum Finset.univ fun l _ => (hL2_Y l).const_mul (G j l)
  have hCinf_cov : ∀ (a : Fin k) (l : Fin n),
      Cinf a l = cov[fun y => bt y a, fun y => y l; P0] := by
    intro a l
    simp only [Cinf, Matrix.of_apply, covariance, d_bt, e, Pi.sub_apply, hbt_mean0 a, hmean0 l]
  have hcross_cov : ∀ a b : Fin k,
      cov[fun y => bt y a, fun y => b_gls y b; P0] = (σ2 • (Xᵀ * S⁻¹ * X)⁻¹) a b := by
    intro a b
    have hlin : (fun y : Fin n → ℝ => b_gls y b) = fun y => ∑ l : Fin n, G b l * y l := by
      ext y; dsimp [b_gls, glsCoef, G]; rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
    rw [hlin, covariance_fun_sum_right (fun l => (hL2_Y l).const_mul (G b l)) (hbt_L2 a)]
    have hsum_eq : ∑ l : Fin n, cov[fun y => bt y a, fun y => G b l * y l; P0] =
        (Cinf * Gᵀ) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [covariance_const_mul_right, ← hCinf_cov a l]; ring
    rw [hsum_eq, hGT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCSX,
      Matrix.smul_mul, Matrix.one_mul]
  let Δ : (Fin n → ℝ) → Fin k → ℝ := fun y j => bt y j - b_gls y j
  have hΔ_L2 : ∀ j : Fin k, MemLp (fun y => Δ y j) 2 P0 :=
    fun j => (hbt_L2 j).sub (hgls_L2 j)
  have hdiff_eq : Ch02.covMat P0 bt - σ2 • (Xᵀ * S⁻¹ * X)⁻¹ = Ch02.covMat P0 Δ := by
    ext a b
    rw [Matrix.sub_apply]
    dsimp only [Ch02.covMat, Matrix.of_apply]
    have h1 := covariance_sub_left (hbt_L2 a) (hgls_L2 a) (hΔ_L2 b)
    have h2 := covariance_sub_right (hbt_L2 a) (hbt_L2 b) (hgls_L2 b)
    have h3 := covariance_sub_right (hgls_L2 a) (hbt_L2 b) (hgls_L2 b)
    have hcb : cov[fun y => b_gls y a, fun y => bt y b; P0] = (σ2 • (Xᵀ * S⁻¹ * X)⁻¹) a b := by
      rw [covariance_comm, hcross_cov b a]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← Matrix.transpose_apply (Xᵀ * S⁻¹ * X)⁻¹, hXSX_inv_T]
    have hgg : cov[fun y => b_gls y a, fun y => b_gls y b; P0] =
        (σ2 • (Xᵀ * S⁻¹ * X)⁻¹) a b := by
      have := congr_fun (congr_fun hgls_cov a) b
      simpa [Ch02.covMat] using this
    have hΔa : (fun y => Δ y a) = (fun y => bt y a) - (fun y => b_gls y a) := rfl
    have hΔb : (fun y => Δ y b) = (fun y => bt y b) - (fun y => b_gls y b) := rfl
    rw [hΔa, hΔb]
    rw [hΔb] at h1
    rw [h1, h2, h3, hcross_cov a b, hcb, hgg]
    ring
  rw [Matrix.le_iff, hdiff_eq]
  exact covMat_posSemidef_of_memLp hΔ_L2

/-- ECON Theorem 4.5.
Equality case of the modern GLS bound: under the hypotheses of `theorem_4_5`, the covariance of the
unbiased estimator `bt` at `P0` equals the bound `σ2 • (Xᵀ * S⁻¹ * X)⁻¹` if and only if
`bt = glsCoef X S` `P0`-a.s. -/
theorem theorem_4_5_eq_iff {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {P0 : Measure (Fin n → ℝ)} [IsProbabilityMeasure P0] {β0 : Fin k → ℝ}
    (hL2_Y : ∀ i : Fin n, MemLp (fun y => y i) 2 P0)
    (hmean0 : ∀ i : Fin n, (∫ y, y i ∂P0) = (X *ᵥ β0) i)
    (hcov0 : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; P0] = (σ2 • S) i j)
    {bt : (Fin n → ℝ) → Fin k → ℝ} (hbt_meas : Measurable bt)
    (hunb : ∀ Q ∈ cefClass X, ∀ b : Fin k → ℝ, (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
      ∀ j : Fin k, Integrable (fun y => bt y j) Q ∧ (∫ y, bt y j ∂Q) = b j)
    (hbt_L2 : ∀ j : Fin k, MemLp (fun y => bt y j) 2 P0) :
    Ch02.covMat P0 bt = σ2 • (Xᵀ * S⁻¹ * X)⁻¹ ↔ bt =ᵐ[P0] glsCoef X S := by
  obtain ⟨_, _, hgls_cov⟩ := result_4_9_gls_moments_efficiency hX hS hL2_Y hmean0 hcov0
  have hgls_unb : ∀ Q ∈ cefClass X, ∀ b : Fin k → ℝ,
      (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
      ∀ j : Fin k, Integrable (fun y => glsCoef X S y j) Q ∧ (∫ y, glsCoef X S y j ∂Q) = b j := by
    intro Q hQ b hb j
    have : IsProbabilityMeasure Q := hQ.1
    exact result_4_9_gls_moments_efficiency_unbiased hX hS
      (fun i => (hQ.2.1 i).integrable one_le_two) hb j
  have hg_fun : ∀ j : Fin k, (fun y : Fin n → ℝ => glsCoef X S y j) =
      fun y => ∑ i : Fin n, ((Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹)) j i * y i := by
    intro j; ext y
    have : glsCoef X S y = ((Xᵀ * S⁻¹ * X)⁻¹ * (Xᵀ * S⁻¹)) *ᵥ y := by
      dsimp only [glsCoef]; rw [Matrix.mulVec_mulVec]
    rw [this]; rfl
  have hg_L2 : ∀ j : Fin k, MemLp (fun y => glsCoef X S y j) 2 P0 := by
    intro j; rw [hg_fun j]
    exact memLp_finsetSum Finset.univ fun i _ => (hL2_Y i).const_mul _
  have hg_meas : Measurable (glsCoef X S) := by
    refine measurable_pi_iff.mpr fun j => ?_
    rw [hg_fun j]
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
  have hdiag_cov : ∀ f : (Fin n → ℝ) → Fin k → ℝ, (∀ j, MemLp (fun y => f y j) 2 P0) →
      ∀ j, Ch02.covMat P0 f j j = Var[fun y => f y j; P0] := by
    intro f hf j
    simp only [Ch02.covMat, Matrix.of_apply]
    exact covariance_self (hf j).aemeasurable
  have hP0 : P0 ∈ cefClass X := ⟨inferInstance, hL2_Y, ⟨β0, hmean0⟩⟩
  constructor
  · intro hcovbt
    let h : (Fin n → ℝ) → Fin k → ℝ := fun y => (1 / 2 : ℝ) • (bt y + glsCoef X S y)
    have hh_j : ∀ j : Fin k, (fun y => h y j) =
        fun y => (1 / 2 : ℝ) * (bt y j + glsCoef X S y j) := fun j => rfl
    have hh_meas : Measurable h := measurable_pi_iff.mpr fun j => by
      rw [hh_j j]
      exact (((measurable_pi_apply j).comp hbt_meas).add
        ((measurable_pi_apply j).comp hg_meas)).const_mul _
    have hh_L2 : ∀ j : Fin k, MemLp (fun y => h y j) 2 P0 := fun j => by
      rw [hh_j j]; exact ((hbt_L2 j).add (hg_L2 j)).const_mul _
    have hh_unb : ∀ Q ∈ cefClass X, ∀ b : Fin k → ℝ,
        (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
        ∀ j : Fin k, Integrable (fun y => h y j) Q ∧ (∫ y, h y j ∂Q) = b j := by
      intro Q hQ b hb j
      obtain ⟨hi1, hm1⟩ := hunb Q hQ b hb j
      obtain ⟨hi2, hm2⟩ := hgls_unb Q hQ b hb j
      rw [hh_j j]
      refine ⟨(hi1.add hi2).const_mul _, ?_⟩
      rw [integral_const_mul, integral_add hi1 hi2, hm1, hm2]; ring
    have hle := theorem_4_5 hX hS hσ2 hL2_Y hmean0 hcov0 hh_meas hh_unb hh_L2
    have hcoord : ∀ j : Fin k, ∀ᵐ y ∂P0, bt y j = glsCoef X S y j := by
      intro j
      have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := j)
      rw [Matrix.sub_apply, hdiag_cov h hh_L2 j, hh_j j] at hdiag
      have hvB : Var[fun y => bt y j; P0] = (σ2 • (Xᵀ * S⁻¹ * X)⁻¹) j j := by
        rw [← hdiag_cov bt hbt_L2 j, hcovbt]
      have hvG : Var[fun y => glsCoef X S y j; P0] = (σ2 • (Xᵀ * S⁻¹ * X)⁻¹) j j := by
        rw [← hdiag_cov (glsCoef X S) hg_L2 j, hgls_cov]
      have e1 : Var[fun y => (1 / 2 : ℝ) * (bt y j + glsCoef X S y j); P0] =
          (1 / 2 : ℝ) ^ 2 * Var[fun y => bt y j + glsCoef X S y j; P0] :=
        variance_const_mul (1 / 2 : ℝ) (fun y => bt y j + glsCoef X S y j) P0
      have e2 : Var[fun y => bt y j + glsCoef X S y j; P0] =
          Var[fun y => bt y j; P0] + 2 * cov[fun y => bt y j, fun y => glsCoef X S y j; P0] +
            Var[fun y => glsCoef X S y j; P0] :=
        variance_fun_add (hbt_L2 j) (hg_L2 j)
      have e3 : Var[fun y => bt y j - glsCoef X S y j; P0] =
          Var[fun y => bt y j; P0] - 2 * cov[fun y => bt y j, fun y => glsCoef X S y j; P0] +
            Var[fun y => glsCoef X S y j; P0] :=
        variance_fun_sub (hbt_L2 j) (hg_L2 j)
      have hnn := variance_nonneg (fun y => bt y j - glsCoef X S y j) P0
      have hvar0 : Var[fun y => bt y j - glsCoef X S y j; P0] = 0 := by
        have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        rw [e1, e2, hvB, hvG, h14] at hdiag
        rw [e3, hvB, hvG] at hnn ⊢
        linarith
      have hmem : MemLp (fun y => bt y j - glsCoef X S y j) 2 P0 := (hbt_L2 j).sub (hg_L2 j)
      have hae := ae_eq_integral_of_variance_eq_zero hmem hvar0
      have hint0 : (∫ y, (bt y j - glsCoef X S y j) ∂P0) = 0 := by
        rw [integral_sub ((hbt_L2 j).integrable one_le_two) ((hg_L2 j).integrable one_le_two),
          (hunb P0 hP0 β0 hmean0 j).2, (hgls_unb P0 hP0 β0 hmean0 j).2, sub_self]
      filter_upwards [hae] with y hy
      have h0 : bt y j - glsCoef X S y j = 0 := hy.trans hint0
      exact sub_eq_zero.mp h0
    filter_upwards [ae_all_iff.mpr hcoord] with y hy
    funext j
    exact hy j
  · intro hae
    rw [← hgls_cov]
    ext a b
    simp only [Ch02.covMat, Matrix.of_apply]
    have hcongr : ∀ {U U' W W' : (Fin n → ℝ) → ℝ}, U =ᵐ[P0] U' → W =ᵐ[P0] W' →
        cov[U, W; P0] = cov[U', W'; P0] := by
      intro U U' W W' hU hW
      have h1 : (∫ y, U y ∂P0) = ∫ y, U' y ∂P0 := integral_congr_ae hU
      have h2 : (∫ y, W y ∂P0) = ∫ y, W' y ∂P0 := integral_congr_ae hW
      simp only [covariance, h1, h2]
      exact integral_congr_ae (by filter_upwards [hU, hW] with y h3 h4; rw [h3, h4])
    refine hcongr ?_ ?_
    · filter_upwards [hae] with y hy; exact congrFun hy a
    · filter_upwards [hae] with y hy; exact congrFun hy b

/-- ECON Theorem 4.4.
Modern Gauss-Markov theorem over the unrestricted finite-variance linear CEF class `cefClass X`:
if `X.rank = k`, `bt` is measurable and unbiased across `cefClass X`, and at `P0`
(`∀ i, MemLp (· i) 2 P0`, mean `X *ᵥ β0`, spherical covariance `σ2 • 1` with `0 < σ2`) `bt` has
`L²(P0)` coordinates, then `σ2 • (Xᵀ * X)⁻¹ ≤ Ch02.covMat P0 bt`. -/
theorem theorem_4_4 {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {P0 : Measure (Fin n → ℝ)} [IsProbabilityMeasure P0] {β0 : Fin k → ℝ}
    (hL2_Y : ∀ i : Fin n, MemLp (fun y => y i) 2 P0)
    (hmean0 : ∀ i : Fin n, (∫ y, y i ∂P0) = (X *ᵥ β0) i)
    (hcov0 : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; P0] =
      (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    {bt : (Fin n → ℝ) → Fin k → ℝ} (hbt_meas : Measurable bt)
    (hunb : ∀ Q ∈ cefClass X, ∀ b : Fin k → ℝ, (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
      ∀ j : Fin k, Integrable (fun y => bt y j) Q ∧ (∫ y, bt y j ∂Q) = b j)
    (hbt_L2 : ∀ j : Fin k, MemLp (fun y => bt y j) 2 P0) :
    σ2 • (Xᵀ * X)⁻¹ ≤ Ch02.covMat P0 bt := by
  have h45 := theorem_4_5 hX Matrix.PosDef.one hσ2 hL2_Y hmean0 hcov0 hbt_meas hunb hbt_L2
  have hone_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rwa [hone_inv, Matrix.mul_one] at h45

/-- ECON Theorem 4.4.
Equality case of the modern Gauss-Markov bound: under the hypotheses of `theorem_4_4`,
`covMat P0 bt = σ2 • (Xᵀ * X)⁻¹` if and only if `bt = olsCoef X` `P0`-a.s. (OLS is the unique
best unbiased estimator). -/
theorem theorem_4_4_eq_iff {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) {σ2 : ℝ} (hσ2 : 0 < σ2)
    {P0 : Measure (Fin n → ℝ)} [IsProbabilityMeasure P0] {β0 : Fin k → ℝ}
    (hL2_Y : ∀ i : Fin n, MemLp (fun y => y i) 2 P0)
    (hmean0 : ∀ i : Fin n, (∫ y, y i ∂P0) = (X *ᵥ β0) i)
    (hcov0 : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; P0] =
      (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    {bt : (Fin n → ℝ) → Fin k → ℝ} (hbt_meas : Measurable bt)
    (hunb : ∀ Q ∈ cefClass X, ∀ b : Fin k → ℝ, (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
      ∀ j : Fin k, Integrable (fun y => bt y j) Q ∧ (∫ y, bt y j ∂Q) = b j)
    (hbt_L2 : ∀ j : Fin k, MemLp (fun y => bt y j) 2 P0) :
    Ch02.covMat P0 bt = σ2 • (Xᵀ * X)⁻¹ ↔ bt =ᵐ[P0] Ch03.olsCoef X := by
  have h45 := theorem_4_5_eq_iff hX Matrix.PosDef.one hσ2 hL2_Y hmean0 hcov0 hbt_meas hunb hbt_L2
  have hone_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hgls : glsCoef X 1 = Ch03.olsCoef X := by
    funext y; simp only [glsCoef, Ch03.olsCoef, hone_inv, Matrix.mul_one]
  rwa [hone_inv, Matrix.mul_one, hgls] at h45

/-- ECON Result (4.8 best linear unbiased estimator).
Classical Gauss-Markov (BLUE) theorem: for fixed `X` with `X.rank = k`, homoskedastic covariance
`cov(Y) = σ2 • 1` under `Q`, and any linear estimator `y ↦ Aᵀ *ᵥ y` (`A : Matrix (Fin n) (Fin k) ℝ`)
with `Aᵀ * X = 1`, `Ch02.covMat Q (fun y => Aᵀ *ᵥ y) = σ2 • (Aᵀ * A)` and
`σ2 • (Xᵀ * X)⁻¹ ≤ σ2 • (Aᵀ * A)` (4.14), with strict uniqueness `A = X * (Xᵀ * X)⁻¹` when `0 < σ2`. -/
theorem result_4_8_best_linear_unbiased_estimator {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q] {σ2 : ℝ}
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    (hcov : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; Q] =
      (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    {A : Matrix (Fin n) (Fin k) ℝ} (hAX : Aᵀ * X = 1) :
    Ch02.covMat Q (fun y => Aᵀ *ᵥ y) = σ2 • (Aᵀ * A) ∧
      σ2 • (Xᵀ * X)⁻¹ ≤ σ2 • (Aᵀ * A) ∧
      (0 < σ2 → (σ2 • (Aᵀ * A) = σ2 • (Xᵀ * X)⁻¹ ↔ A = X * (Xᵀ * X)⁻¹)) := by
  have hXpd := posDef_gram_of_rank_eq hX
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  have hinv_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcovA : Ch02.covMat Q (fun y => Aᵀ *ᵥ y) = σ2 • (Aᵀ * A) := by
    ext a b
    simp only [Ch02.covMat, Matrix.of_apply]
    rw [result_4_6_covariance_linear_transformation Aᵀ hL2 hcov a b,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  let C : Matrix (Fin n) (Fin k) ℝ := A - X * (Xᵀ * X)⁻¹
  have hXtC : Xᵀ * C = 0 := by
    dsimp [C]
    have hXtA : Xᵀ * A = 1 := by
      have := congr_arg Matrix.transpose hAX
      simpa [Matrix.transpose_mul] using this
    rw [Matrix.mul_sub, hXtA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hudet, sub_self]
  have hCtX : Cᵀ * X = 0 := by
    have := congr_arg Matrix.transpose hXtC
    simpa [Matrix.transpose_mul] using this
  have hdiff : Aᵀ * A - (Xᵀ * X)⁻¹ = Cᵀ * C := by
    have hA_eq : A = C + X * (Xᵀ * X)⁻¹ := by dsimp [C]; abel
    rw [hA_eq, Matrix.transpose_add, Matrix.transpose_mul, hinv_symm,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h1 : Cᵀ * (X * (Xᵀ * X)⁻¹) = 0 := by
      rw [← Matrix.mul_assoc, hCtX, Matrix.zero_mul]
    have h2 : (Xᵀ * X)⁻¹ * Xᵀ * C = 0 := by
      rw [Matrix.mul_assoc, hXtC, Matrix.mul_zero]
    have h3 : (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹) = (Xᵀ * X)⁻¹ := by
      calc (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹)
          = (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * X)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (Xᵀ * X)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hudet, Matrix.one_mul]
    rw [h1, h2, h3, add_zero, zero_add, add_sub_cancel_right]
  have hCtC_psd : (Cᵀ * C).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self C
  have hle : σ2 • (Xᵀ * X)⁻¹ ≤ σ2 • (Aᵀ * A) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hk0 : k = 0 := by
        have := Matrix.rank_le_card_height X
        simp at this; omega
      subst hk0
      rw [Matrix.le_iff]
      have h0 : σ2 • (Aᵀ * A) - σ2 • (Xᵀ * X)⁻¹ = 0 := by ext a; exact Fin.elim0 a
      rw [h0]; exact Matrix.PosSemidef.zero
    · have hσ2_nn : 0 ≤ σ2 := by
        have h00 := hcov ⟨0, hn⟩ ⟨0, hn⟩
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        rw [← h00, covariance_self (hL2 ⟨0, hn⟩).aemeasurable]
        exact variance_nonneg _ _
      rw [Matrix.le_iff, ← smul_sub, hdiff]
      exact hCtC_psd.smul hσ2_nn
  refine ⟨hcovA, hle, fun hσ2_pos => ?_⟩
  constructor
  · intro heq
    have hsub0 : σ2 • (Aᵀ * A - (Xᵀ * X)⁻¹) = 0 := by rw [smul_sub, heq, sub_self]
    rw [hdiff] at hsub0
    have hCtC0 : Cᵀ * C = 0 := (smul_eq_zero.mp hsub0).resolve_left hσ2_pos.ne'
    have hC0 : C = 0 := by
      ext i j
      have hdiag := congr_fun (congr_fun hCtC0 j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hdiag
      have hsq : ∑ m : Fin n, (C m j) ^ 2 = 0 := by simpa [sq] using hdiag
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg (C m j))).mp hsq
      exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    exact sub_eq_zero.mp hC0
  · intro hA_eq
    have hC0 : C = 0 := sub_eq_zero.mpr hA_eq
    have hd0 : Aᵀ * A - (Xᵀ * X)⁻¹ = 0 := by rw [hdiff, hC0, Matrix.transpose_zero, Matrix.zero_mul]
    rw [sub_eq_zero.mp hd0]

/-- ECON Result (4.8 best linear unbiased estimator).
The book's "if and only if": a linear estimator `y ↦ Aᵀ *ᵥ y` is unbiased for every coefficient
`b` under every law with integrable coordinates and mean `X *ᵥ b` exactly when `Aᵀ * X = 1`. -/
theorem result_4_8_best_linear_unbiased_estimator_unbiased_iff {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    (∀ (b : Fin k → ℝ) (Q : Measure (Fin n → ℝ)), IsProbabilityMeasure Q →
      (∀ i : Fin n, Integrable (fun y => y i) Q) →
      (∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ b) i) →
      (∫ y, Aᵀ *ᵥ y ∂Q) = b) ↔ Aᵀ * X = 1 := by
  constructor
  · intro h
    rw [Matrix.ext_iff_mulVec]
    intro v
    have hv := h v (Measure.dirac (X *ᵥ v)) inferInstance
      (fun i => integrable_dirac enorm_lt_top)
      (fun i => by rw [integral_dirac])
    rw [integral_dirac] at hv
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    exact hv
  · intro hAX b Q _hQ hint hmean
    have hcoord : ∀ j : Fin k, (fun y : Fin n → ℝ => (Aᵀ *ᵥ y) j) =
        fun y => ∑ i : Fin n, Aᵀ j i * y i := fun j => funext fun y => rfl
    have hcoord_int : ∀ j : Fin k, Integrable (fun y : Fin n → ℝ => (Aᵀ *ᵥ y) j) Q := by
      intro j; rw [hcoord j]
      exact integrable_finsetSum Finset.univ fun i _ => (hint i).const_mul _
    have hf_pi : Integrable (fun y : Fin n → ℝ => Aᵀ *ᵥ y) Q := integrable_pi_iff.mpr hcoord_int
    ext j
    have heval : (∫ y, Aᵀ *ᵥ y ∂Q) j = ∫ y, (Aᵀ *ᵥ y) j ∂Q :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).integral_comp_comm
        hf_pi).symm
    rw [heval, hcoord j, integral_finsetSum Finset.univ fun i _ => (hint i).const_mul _]
    simp_rw [integral_const_mul, hmean]
    change (Aᵀ *ᵥ (X *ᵥ b)) j = b j
    rw [Matrix.mulVec_mulVec, hAX, Matrix.one_mulVec]

/-- ECON Result (4.9 OLS moments with correlated errors).
Under fixed `X` with `X.rank = k`, `L²(Q)` coordinates, mean `X *ᵥ β`, and correlated error
covariance `cov(Y) = σ2 • S`, OLS is unbiased (`∫ olsCoef X y ∂Q = β`, (4.20)) and has covariance
matrix `σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * S * X) * (Xᵀ * X)⁻¹)` (4.21). -/
theorem result_4_9_ols_moments_correlated_errors {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {S : Matrix (Fin n) (Fin n) ℝ} {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    {β : Fin k → ℝ} {σ2 : ℝ}
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    (hmean : ∀ i : Fin n, (∫ y, y i ∂Q) = (X *ᵥ β) i)
    (hcov : ∀ i j : Fin n, cov[fun y => y i, fun y => y j; Q] = (σ2 • S) i j) :
    (∫ y, Ch03.olsCoef X y ∂Q) = β ∧
      Ch02.covMat Q (Ch03.olsCoef X) =
        σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * S * X) * (Xᵀ * X)⁻¹) := by
  refine ⟨theorem_4_1 hX (fun i => (hL2 i).integrable one_le_two) hmean, ?_⟩
  ext a b
  simp only [Ch02.covMat, Matrix.of_apply]
  rw [(theorem_4_2 hX hL2 hcov).1 a b]
  simp [Matrix.mul_smul, Matrix.smul_mul]

end Hansen_METRICS.Ch04
