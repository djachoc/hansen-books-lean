import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Ch02.MGFAndCumulants
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
Chapter 8, Central Limit Theory: Constant Limits, Scaled-Mean Moments, and MGF Continuity.

Formalizes Sections 8.2-8.5 of Hansen (2022), *Probability and Statistics for Economists*:
* `result_8_2_convergence_constant`: Equivalence between convergence in distribution to a constant
  `c` and convergence in probability (`∀ ε > 0, P_n {ε ≤ ‖Z_n - c‖} → 0`), plus the single-space
  `TendstoInMeasure` corollary `result_8_2_convergence_constant_inMeasure`.
* `result_8_4_moments_scaled_sample_mean`: Convergence of the `r`-th moment (`r ≥ 1`) of the
  standardized sample mean `(√n)⁻¹ (∑_{k<n} X_k - n μ)` to `∫ x^r d(gaussianReal 0 σ²)` under
  `MemLp (X 0) (max r 2) P`, proved for arbitrary `r ≥ 1` via exact cancellation of singleton and
  pair-partition terms against an i.i.d. Gaussian reference sequence on `Measure.infinitePi`.
* `theorem_8_1`: Curtiss's MGF continuity theorem (`mgf (Z n) (P n) t → mgf Z₀ P' t` on `(-t₀, t₀)`
  with eventual exponential integrability implies `TendstoInDistribution Z atTop Z₀ P P'`).
* `result_8_5_cumulant_generating_function`: CGF identity
  `cgf Z_n P t = n * cgf (X_0 - μ) P (t / √n)` for the standardized sample mean.
* `theorem_8_2`: Pointwise MGF convergence `mgf Z_n P t → exp(t² σ² / 2)` under
  `0 ∈ interior (integrableExpSet (X 0) P)`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real BoundedContinuousFunction
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch08

open Hansen_PSE.Common

/-! ### Section 8.2: Convergence to a Constant -/

/-- PSE Result (8.2 convergence to a constant).
A sequence `Z_n` of `E`-valued random variables (`E` a Borel normed group) converges in
distribution to the constant `c` if and only if `P_n {ω | ε ≤ ‖Z_n ω - c‖} → 0` for every `ε > 0`. -/
theorem result_8_2_convergence_constant
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → E} (hZ : ∀ n, AEMeasurable (Z n) (P n)) (c : E) :
    TendstoInDistribution Z atTop (fun _ : Ω' => c) P P' ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n) {ω | ε ≤ ‖Z n ω - c‖}) atTop (𝓝 0) := by
  have : ∀ n, IsProbabilityMeasure ((P n).map (Z n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hZ n)
  have : IsProbabilityMeasure (P'.map (fun _ : Ω' => c)) :=
    isProbabilityMeasure_map_of_aemeasurable aemeasurable_const
  let μs : ℕ → ProbabilityMeasure E := fun n => ⟨(P n).map (Z n), inferInstance⟩
  let μ₀ : ProbabilityMeasure E := ⟨P'.map (fun _ : Ω' => c), inferInstance⟩
  constructor
  · intro h ε hε
    let F : Set E := {z : E | ε ≤ ‖z - c‖}
    have hF_closed : IsClosed F :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hcF : c ∉ F := by simp [F, not_le.mpr hε]
    have hμ₀F : (μ₀ : Measure E) F = 0 := by
      change (P'.map (fun _ : Ω' => c)) F = 0
      rw [Measure.map_apply measurable_const hF_closed.measurableSet]
      have hpre : (fun _ : Ω' => c) ⁻¹' F = ∅ := by ext ω'; simp [hcF]
      rw [hpre, measure_empty]
    have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF_closed
    rw [hμ₀F] at hls
    have hmap : (fun n => (μs n : Measure E) F) = fun n => (P n) {ω | ε ≤ ‖Z n ω - c‖} :=
      funext fun n => Measure.map_apply_of_aemeasurable (hZ n) hF_closed.measurableSet
    rw [hmap] at hls
    exact tendsto_of_le_liminf_of_limsup_le zero_le hls
  · intro h
    refine ⟨hZ, aemeasurable_const, ?_⟩
    change Tendsto μs atTop (𝓝 μ₀)
    refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le fun F hF => ?_
    by_cases hc : c ∈ F
    · rw [← ENNReal.coe_le_coe,
        ENNReal.ofNNReal_limsup (isBoundedUnder_of_eventually_le (a := 1)
          (Eventually.of_forall fun _ => by simp)),
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      have hm : (μ₀ : Measure E) F = 1 := by
        change (P'.map (fun _ : Ω' => c)) F = 1
        rw [Measure.map_apply measurable_const hF.measurableSet]
        have hpre : (fun _ : Ω' => c) ⁻¹' F = Set.univ := by ext ω'; simp [hc]
        rw [hpre, measure_univ]
      rw [hm]
      have hall : ∀ n, (ENNReal.ofNNReal ∘ fun j => μs j F) n ≤ 1 := by
        intro n
        simp only [Function.comp_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        exact prob_le_one
      exact (limsup_le_limsup (Eventually.of_forall hall)).trans (by simp)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl c hc
      have hsub : F ⊆ {z : E | ε ≤ ‖z - c‖} := by
        intro z hzF
        by_contra hlt
        have hzb : z ∈ Metric.ball c ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact not_le.mp hlt
        exact hball hzb hzF
      have hlim0 : Tendsto (fun n => μs n F) atTop (𝓝 0) := by
        have hF_en : Tendsto (fun n => (μs n : Measure E) F) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
            (fun _ => zero_le) fun n => ?_
          calc (μs n : Measure E) F
              ≤ (μs n : Measure E) {z : E | ε ≤ ‖z - c‖} := measure_mono hsub
            _ = (P n) {ω | ε ≤ ‖Z n ω - c‖} :=
                Measure.map_apply_of_aemeasurable (hZ n)
                  (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
        have hnn := (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hF_en
        rw [ENNReal.toNNReal_zero] at hnn
        exact hnn.congr fun _ => rfl
      rw [hlim0.limsup_eq]
      exact zero_le

/-- PSE Result (8.2 convergence to a constant).
Single-probability-space `TendstoInMeasure` version of `result_8_2_convergence_constant`:
`Z_n` converges in distribution to `c` iff `TendstoInMeasure P Z atTop (fun _ => c)`. -/
theorem result_8_2_convergence_constant_inMeasure
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → E} (hZ : ∀ n, AEMeasurable (Z n) P) (c : E) :
    TendstoInDistribution Z atTop (fun _ : Ω' => c) (fun _ => P) P' ↔
      TendstoInMeasure P Z atTop (fun _ => c) := by
  rw [result_8_2_convergence_constant hZ c, tendstoInMeasure_iff_norm]

/-! ### Section 8.4: Moments of the Scaled Sample Mean -/

private lemma abs_prod_le_one_add_sum_pow {m : ℕ} (z : Fin m → ℝ) (s : Finset (Fin m)) :
    |∏ r ∈ s, z r| ≤ 1 + ∑ r : Fin m, |z r| ^ m := by
  classical
  have hsum_nn : 0 ≤ ∑ r : Fin m, |z r| ^ m :=
    Finset.sum_nonneg fun r _ => pow_nonneg (abs_nonneg _) m
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hsum_nn]
  · set M : ℝ := s.sup' hs (fun r => |z r|)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hs (fun r => |z r|)
    have hM_eq : M = |z r₀| := hr₀
    have hM_nn : 0 ≤ M := hM_eq ▸ abs_nonneg _
    have hprod_le : |∏ r ∈ s, z r| ≤ M ^ #s := by
      rw [Finset.abs_prod]
      calc (∏ r ∈ s, |z r|) ≤ ∏ _r ∈ s, M := by
            gcongr with r hr
            exact Finset.le_sup' (fun k => |z k|) hr
        _ = M ^ #s := Finset.prod_const M
    rcases le_total M 1 with hM1 | hM1
    · linarith [hprod_le, pow_le_one₀ (n := #s) hM_nn hM1]
    · have hcard : #s ≤ m := (Finset.card_le_univ s).trans (by simp)
      have hpow : M ^ #s ≤ M ^ m := pow_le_pow_right₀ hM1 hcard
      have hsingle : M ^ m ≤ ∑ r : Fin m, |z r| ^ m := by
        rw [hM_eq]
        exact Finset.single_le_sum (f := fun r : Fin m => |z r| ^ m)
          (fun r _ => pow_nonneg (abs_nonneg (z r)) m) (Finset.mem_univ r₀)
      linarith

private lemma integrable_subprod_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n r : ℕ} (_hr : 1 ≤ r)
    {U : Fin n → Ω → ℝ} (hU_Lp : ∀ j : Fin n, MemLp (U j) (r : ℝ≥0∞) P)
    (idx : Fin r → Fin n) (s : Finset (Fin r)) :
    Integrable (fun ω => ∏ t ∈ s, U (idx t) ω) P := by
  have hpow_int : ∀ t : Fin r, Integrable (fun ω => |U (idx t) ω| ^ r) P := by
    intro t
    have h := (hU_Lp (idx t)).integrable_norm_rpow (by positivity : (r : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top r)
    simpa [Real.norm_eq_abs] using h
  have hdom : Integrable (fun ω => 1 + ∑ t : Fin r, |U (idx t) ω| ^ r) P :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun t _ => hpow_int t)
  refine hdom.mono'
    (Finset.aestronglyMeasurable_fun_prod s fun t _ => (hU_Lp (idx t)).aestronglyMeasurable)
    (ae_of_all P fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_le_one_add_sum_pow (fun t => U (idx t) ω) s

private lemma integral_prod_iid_eq_prod_fibers {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    {U : Fin n → Ω → ℝ} (hindU : iIndepFun U P)
    (hidU : ∀ j : Fin n, IdentDistrib (U j) (U ⟨0, hn⟩) P P)
    (hU_Lp : ∀ j : Fin n, MemLp (U j) (r : ℝ≥0∞) P)
    (idx : Fin r → Fin n) :
    (∫ ω, (∏ t : Fin r, U (idx t) ω) ∂P) =
      ∏ j ∈ Finset.univ.image idx,
        ∫ ω, U ⟨0, hn⟩ ω ^ #(Finset.univ.filter (fun t : Fin r => idx t = j)) ∂P := by
  classical
  let c : Fin n → ℕ := fun j => #(Finset.univ.filter (fun t : Fin r => idx t = j))
  suffices ∀ A : Finset (Fin n), A ⊆ Finset.univ.image idx →
      (∫ ω, (∏ t ∈ Finset.univ.filter (fun t => idx t ∈ A), U (idx t) ω) ∂P) =
        ∏ j ∈ A, ∫ ω, U ⟨0, hn⟩ ω ^ c j ∂P by
    have hall : Finset.univ.filter (fun t : Fin r => idx t ∈ Finset.univ.image idx) = Finset.univ := by
      ext t; simp
    simpa [hall, c] using this (Finset.univ.image idx) Finset.Subset.rfl
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    intro hsub
    have hA_sub : A ⊆ Finset.univ.image idx := (Finset.subset_insert a A).trans hsub
    let s_a : Finset (Fin r) := Finset.univ.filter (fun t => idx t = a)
    let s_A : Finset (Fin r) := Finset.univ.filter (fun t => idx t ∈ A)
    have hdisj_s : Disjoint s_a s_A := by
      rw [Finset.disjoint_left]
      intro t hta htA
      simp only [s_a, s_A, Finset.mem_filter, Finset.mem_univ, true_and] at hta htA
      exact ha (hta ▸ htA)
    have hunion : Finset.univ.filter (fun t => idx t ∈ insert a A) = s_a ∪ s_A := by
      ext t; simp [s_a, s_A]
    have hsplit : ∀ ω,
        (∏ t ∈ Finset.univ.filter (fun t => idx t ∈ insert a A), U (idx t) ω) =
          (∏ t ∈ s_a, U (idx t) ω) * (∏ t ∈ s_A, U (idx t) ω) := fun ω => by
      rw [hunion, Finset.prod_union hdisj_s]
    have hsa_eq : ∀ ω, (∏ t ∈ s_a, U (idx t) ω) = U a ω ^ c a := fun ω => by
      have hcongr : ∏ t ∈ s_a, U (idx t) ω = ∏ _t ∈ s_a, U a ω :=
        Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      rw [hcongr, Finset.prod_const]
    have hdisj_fin : Disjoint ({a} : Finset (Fin n)) A := Finset.disjoint_singleton_left.mpr ha
    have hind_vec : IndepFun (fun ω (j : ({a} : Finset (Fin n))) => U j ω)
        (fun ω (j : A) => U j ω) P :=
      hindU.indepFun_finset₀ {a} A hdisj_fin fun j => (hU_Lp j).aemeasurable
    let φ₁ : (({a} : Finset (Fin n)) → ℝ) → ℝ :=
      fun u => (u ⟨a, Finset.mem_singleton_self a⟩) ^ c a
    let φ₂ : (A → ℝ) → ℝ :=
      fun v => ∏ t ∈ s_A.attach, v ⟨idx t.1, (Finset.mem_filter.mp t.2).2⟩
    have hφ₁_meas : Measurable φ₁ := (measurable_pi_apply _).pow_const (c a)
    have hφ₂_meas : Measurable φ₂ := Finset.measurable_prod _ fun _ _ => measurable_pi_apply _
    have hind_att : IndepFun (fun ω => U a ω ^ c a)
        (fun ω => ∏ t ∈ s_A.attach, U (idx t.1) ω) P :=
      hind_vec.comp hφ₁_meas hφ₂_meas
    have hatt_eq : (fun ω => ∏ t ∈ s_A.attach, U (idx t.1) ω) =
        fun ω => ∏ t ∈ s_A, U (idx t) ω := by
      ext ω; exact Finset.prod_attach s_A (fun t => U (idx t) ω)
    have hind_prod : IndepFun (fun ω => U a ω ^ c a) (fun ω => ∏ t ∈ s_A, U (idx t) ω) P := by
      rwa [hatt_eq] at hind_att
    have ha_asm : AEStronglyMeasurable (fun ω => U a ω ^ c a) P := by
      simp_rw [← hsa_eq]
      exact (integrable_subprod_of_memLp hr hU_Lp idx s_a).aestronglyMeasurable
    have hA_asm : AEStronglyMeasurable (fun ω => ∏ t ∈ s_A, U (idx t) ω) P :=
      (integrable_subprod_of_memLp hr hU_Lp idx s_A).aestronglyMeasurable
    have hid_pow : (∫ ω, U a ω ^ c a ∂P) = ∫ ω, U ⟨0, hn⟩ ω ^ c a ∂P :=
      ((hidU a).comp (measurable_id.pow_const (c a))).integral_eq
    simp_rw [hsplit, hsa_eq]
    rw [hind_prod.integral_fun_mul_eq_mul_integral ha_asm hA_asm,
      hid_pow, ih hA_sub, Finset.prod_insert ha]

private lemma card_bad_tuples_le {n r d : ℕ} (_hn : 0 < n) (hr : 1 ≤ r) (_hd : 1 ≤ d) :
    #((Finset.univ : Finset (Fin r → Fin n)).filter
        (fun idx => #(Finset.univ.image idx) ≤ d)) ≤ n ^ d * d ^ r := by
  classical
  let Φ : (Fin d → Fin n) × (Fin r → Fin d) → (Fin r → Fin n) := fun p t => p.1 (p.2 t)
  have hsub : (Finset.univ : Finset (Fin r → Fin n)).filter
      (fun idx => #(Finset.univ.image idx) ≤ d) ⊆ Finset.univ.image Φ := by
    intro idx hidx
    have hcard : #(Finset.univ.image idx) ≤ d := (Finset.mem_filter.mp hidx).2
    let S : Finset (Fin n) := Finset.univ.image idx
    let e := S.equivFin
    let g : Fin d → Fin n := fun k =>
      if hk : k.1 < #S then (e.symm ⟨k.1, hk⟩).1 else idx ⟨0, by omega⟩
    let f : Fin r → Fin d := fun t =>
      ⟨(e ⟨idx t, Finset.mem_image_of_mem idx (Finset.mem_univ t)⟩).1,
        lt_of_lt_of_le (e ⟨idx t, Finset.mem_image_of_mem idx (Finset.mem_univ t)⟩).2 hcard⟩
    refine Finset.mem_image.mpr ⟨(g, f), Finset.mem_univ _, ?_⟩
    ext t
    have hmem_t : idx t ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ t)
    have hk_lt : (e ⟨idx t, hmem_t⟩).1 < #S := (e ⟨idx t, hmem_t⟩).2
    have hsymm : e.symm ⟨(e ⟨idx t, hmem_t⟩).1, hk_lt⟩ = ⟨idx t, hmem_t⟩ := by simp
    dsimp only [Φ, g, f]
    split_ifs with hk
    · exact congrArg Fin.val (congrArg Subtype.val hsymm)
    · exact False.elim (hk hk_lt)
  calc #((Finset.univ : Finset (Fin r → Fin n)).filter (fun idx => #(Finset.univ.image idx) ≤ d))
      ≤ #(Finset.univ.image Φ) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset ((Fin d → Fin n) × (Fin r → Fin d))) := Finset.card_image_le
    _ = n ^ d * d ^ r := by simp [Fintype.card_prod]

/-- PSE Result (8.4 moments of the scaled sample mean).
For any integer `r ≥ 1` and i.i.d. real random variables `X_i` satisfying
`MemLp (X 0) ((max r 2 : ℕ) : ℝ≥0∞) P`, the `r`-th moment of the standardized sample mean
`Z_n = (√n)⁻¹ (∑_{k<n} X_k - n P[X_0])` converges as `n → ∞` to the `r`-th moment of
`gaussianReal 0 (Var[X 0; P]).toNNReal`. -/
theorem result_8_4_moments_scaled_sample_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {r : ℕ} (hr : 1 ≤ r) (hLp : MemLp (X 0) ((max r 2 : ℕ) : ℝ≥0∞) P) :
    Tendsto (fun (n : ℕ) =>
        ∫ ω, ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) ^ r ∂P)
      atTop (𝓝 (∫ x, x ^ r ∂(gaussianReal 0 (Var[X 0; P]).toNNReal))) := by
  classical
  set μ : ℝ := P[X 0]
  set σ2 : ℝ := Var[X 0; P]
  have hσ2_nn : 0 ≤ σ2 := variance_nonneg (X 0) P
  set v : ℝ≥0 := σ2.toNNReal
  have hv_coe : (v : ℝ) = σ2 := Real.coe_toNNReal σ2 hσ2_nn
  have hX0_L2 : MemLp (X 0) 2 P :=
    hLp.mono_exponent (by exact_mod_cast le_max_right r 2)
  have hX0_Lr : MemLp (X 0) (r : ℝ≥0∞) P :=
    hLp.mono_exponent (by exact_mod_cast le_max_left r 2)
  let Y : ℕ → Ω → ℝ := fun k ω => X k ω - μ
  have hindY : iIndepFun Y P :=
    hindep.comp (fun _ x => x - μ) (fun _ => measurable_sub_const μ)
  have hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k => (hident k).comp (measurable_sub_const μ)
  have hY_Lr : ∀ k, MemLp (Y k) (r : ℝ≥0∞) P :=
    fun k => ((hident k).symm.memLp_snd hX0_Lr).sub (memLp_const μ)
  have hY0_mean : (∫ ω, Y 0 ω ∂P) = 0 := by
    dsimp [Y, μ]
    rw [integral_sub (hX0_L2.integrable one_le_two) (integrable_const _)]
    simp
  have hY0_sq : (∫ ω, Y 0 ω ^ 2 ∂P) = σ2 := by
    dsimp [Y, μ, σ2]
    exact (variance_eq_integral hX0_L2.aemeasurable).symm
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 v)
  let G : ℕ → (ℕ → ℝ) → ℝ := fun k u => u k
  have hG_mp : ∀ k, MeasurePreserving (G k) Q (gaussianReal 0 v) :=
    fun k => measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 v) k
  have hG_law : ∀ k, HasLaw (G k) (gaussianReal 0 v) Q :=
    fun k => ⟨(measurable_pi_apply k).aemeasurable, (hG_mp k).map_eq⟩
  have hindG : iIndepFun G Q :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 v)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hidG : ∀ k, IdentDistrib (G k) (G 0) Q Q := fun k =>
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hG_law k).map_eq.trans (hG_law 0).map_eq.symm⟩
  have hG_Lr : ∀ k, MemLp (G k) (r : ℝ≥0∞) Q := by
    intro k
    have hid_G : MemLp (id : ℝ → ℝ) ((r : ℝ≥0) : ℝ≥0∞) (gaussianReal 0 v) :=
      memLp_id_gaussianReal (r : ℝ≥0)
    rw [← (hG_law k).map_eq] at hid_G
    exact (memLp_map_measure_iff hid_G.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp hid_G
  have hG0_mean : (∫ u, G 0 u ∂Q) = 0 := by
    have hm := integral_map (μ := Q) (measurable_pi_apply 0).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) (Q.map (G 0)))
    dsimp only [id_eq] at hm
    rw [(hG_law 0).map_eq, integral_id_gaussianReal] at hm
    exact hm.symm
  have hG0_sq : (∫ u, G 0 u ^ 2 ∂Q) = σ2 := by
    have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
    have hm := integral_map (μ := Q) (measurable_pi_apply 0).aemeasurable
      ((continuous_pow 2).aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ => x ^ 2) (Q.map (G 0)))
    rw [(hG_law 0).map_eq, hvar, hv_coe] at hm
    exact hm.symm
  have hG_sum_law : ∀ m : ℕ, HasLaw (fun u => ∑ k ∈ Finset.range m, G k u)
      (gaussianReal 0 ((m : ℝ≥0) * v)) Q := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
        gaussianReal_zero_var]
      exact ⟨aemeasurable_const, Measure.map_const Q (0 : ℝ) |>.trans (by simp)⟩
    | succ m ih =>
      have hdisj : Disjoint (Finset.range m) ({m} : Finset ℕ) := by simp
      have hind_vec : IndepFun (fun u (k : Finset.range m) => G k.1 u)
          (fun u (k : ({m} : Finset ℕ)) => G k.1 u) Q :=
        hindG.indepFun_finset₀ (Finset.range m) {m} hdisj
          fun k => (measurable_pi_apply k).aemeasurable
      let ψ₁ : (Finset.range m → ℝ) → ℝ := fun a => ∑ k ∈ (Finset.range m).attach, a k
      let ψ₂ : (({m} : Finset ℕ) → ℝ) → ℝ := fun b => b ⟨m, Finset.mem_singleton_self m⟩
      have hψ₁ : Measurable ψ₁ := Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
      have hψ₂ : Measurable ψ₂ := measurable_pi_apply _
      have hind_att : IndepFun (fun u => ∑ k ∈ (Finset.range m).attach, G k.1 u) (G m) Q :=
        hind_vec.comp hψ₁ hψ₂
      have hatt : (fun u => ∑ k ∈ (Finset.range m).attach, G k.1 u) =
          fun u => ∑ k ∈ Finset.range m, G k u := by
        ext u; exact Finset.sum_attach (Finset.range m) (fun k => G k u)
      have hind_step : IndepFun (fun u => ∑ k ∈ Finset.range m, G k u) (G m) Q := by
        rwa [hatt] at hind_att
      have hmap_add := gaussianReal_add_gaussianReal_of_indepFun hind_step ih (hG_law m)
      have hfun_eq : (fun u => ∑ k ∈ Finset.range (m + 1), G k u) =
          (fun u => ∑ k ∈ Finset.range m, G k u) + G m := by
        ext u; exact Finset.sum_range_succ (fun k => G k u) m
      refine ⟨(ih.aemeasurable.add (measurable_pi_apply m).aemeasurable).congr
        (ae_of_all _ fun u => (congrFun hfun_eq u).symm), ?_⟩
      rw [hfun_eq, hmap_add, zero_add]
      congr 1
      push_cast; ring
  have hW_moment : ∀ {n : ℕ}, 1 ≤ n →
      (∫ u, ((Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, G k u) ^ r ∂Q) =
        ∫ x, x ^ r ∂(gaussianReal 0 v) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlaw_W := gaussianReal_const_mul (hG_sum_law n) (Real.sqrt n)⁻¹
    have h0 : (Real.sqrt n)⁻¹ * 0 = 0 := mul_zero _
    have hv_eq : NNReal.mk (((Real.sqrt n)⁻¹) ^ 2) (sq_nonneg _) * ((n : ℝ≥0) * v) = v := by
      apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, inv_pow,
        Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [h0, hv_eq] at hlaw_W
    rw [← integral_map hlaw_W.aemeasurable ((continuous_pow r).aestronglyMeasurable),
      hlaw_W.map_eq]
  have hpow_le : ∀ (y : ℝ) (k : ℕ), k ≤ r → |y ^ k| ≤ 1 + |y| ^ r := by
    intro y k hk
    rw [abs_pow]
    rcases le_total |y| 1 with hy1 | hy1
    · linarith [pow_le_one₀ (n := k) (abs_nonneg y) hy1, pow_nonneg (abs_nonneg y) r]
    · linarith [pow_le_pow_right₀ hy1 hk]
  have hY0_abs_int : Integrable (fun ω => |Y 0 ω| ^ r) P := by
    simpa [Real.norm_eq_abs] using
      (hY_Lr 0).integrable_norm_rpow (by positivity : (r : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top r)
  have hG0_abs_int : Integrable (fun u => |G 0 u| ^ r) Q := by
    simpa [Real.norm_eq_abs] using
      (hG_Lr 0).integrable_norm_rpow (by positivity : (r : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top r)
  set K_mom : ℝ := max (1 + ∫ ω, |Y 0 ω| ^ r ∂P) (1 + ∫ u, |G 0 u| ^ r ∂Q)
  have hK_ge1 : 1 ≤ K_mom := by
    have hnn : 0 ≤ ∫ ω, |Y 0 ω| ^ r ∂P := integral_nonneg fun ω => pow_nonneg (abs_nonneg _) r
    exact (by linarith : 1 ≤ 1 + ∫ ω, |Y 0 ω| ^ r ∂P).trans (le_max_left _ _)
  have hmom_bound_Y : ∀ {k : ℕ}, k ≤ r → |∫ ω, Y 0 ω ^ k ∂P| ≤ K_mom := by
    intro k hk
    calc |∫ ω, Y 0 ω ^ k ∂P|
        ≤ ∫ ω, |Y 0 ω ^ k| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (1 + |Y 0 ω| ^ r) ∂P := by
          refine integral_mono ?_ ((integrable_const 1).add hY0_abs_int)
            fun ω => hpow_le (Y 0 ω) k hk
          refine ((integrable_const (1 : ℝ)).add hY0_abs_int).mono'
            (((continuous_pow k).comp_aestronglyMeasurable (hY_Lr 0).aestronglyMeasurable).norm)
            (ae_of_all P fun ω => ?_)
          simp only [Real.norm_eq_abs, abs_abs]
          exact hpow_le (Y 0 ω) k hk
      _ = 1 + ∫ ω, |Y 0 ω| ^ r ∂P := by
          rw [integral_add (integrable_const 1) hY0_abs_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ K_mom := le_max_left _ _
  have hmom_bound_G : ∀ {k : ℕ}, k ≤ r → |∫ u, G 0 u ^ k ∂Q| ≤ K_mom := by
    intro k hk
    calc |∫ u, G 0 u ^ k ∂Q|
        ≤ ∫ u, |G 0 u ^ k| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ u, (1 + |G 0 u| ^ r) ∂Q := by
          refine integral_mono ?_ ((integrable_const 1).add hG0_abs_int)
            fun u => hpow_le (G 0 u) k hk
          refine ((integrable_const (1 : ℝ)).add hG0_abs_int).mono'
            (((continuous_pow k).comp_aestronglyMeasurable (hG_Lr 0).aestronglyMeasurable).norm)
            (ae_of_all Q fun u => ?_)
          simp only [Real.norm_eq_abs, abs_abs]
          exact hpow_le (G 0 u) k hk
      _ = 1 + ∫ u, |G 0 u| ^ r ∂Q := by
          rw [integral_add (integrable_const 1) hG0_abs_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ K_mom := le_max_right _ _
  set d : ℕ := (r - 1) / 2
  set C_const : ℝ := (d ^ r : ℝ) * (2 * K_mom ^ r)
  have hlim_zero : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ * C_const) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
      have hb_le : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hb_le
    simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).mul_const C_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hlim_zero.eventually (Metric.ball_mem_nhds 0 hε)]
    with n hn hball
  rw [Real.dist_eq] at hball ⊢
  simp only [sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))
    (by positivity : 0 ≤ C_const))] at hball
  refine lt_of_le_of_lt ?_ hball
  rw [← hW_moment hn]
  let Yfin : Fin n → Ω → ℝ := fun j => Y j.1
  let Gfin : Fin n → (ℕ → ℝ) → ℝ := fun j => G j.1
  have hindYf : iIndepFun Yfin P := hindY.precomp Fin.val_injective
  have hindGf : iIndepFun Gfin Q := hindG.precomp Fin.val_injective
  have hidYf : ∀ j : Fin n, IdentDistrib (Yfin j) (Yfin ⟨0, hn⟩) P P := fun j => hidY j.1
  have hidGf : ∀ j : Fin n, IdentDistrib (Gfin j) (Gfin ⟨0, hn⟩) Q Q := fun j => hidG j.1
  have hYf_Lr : ∀ j : Fin n, MemLp (Yfin j) (r : ℝ≥0∞) P := fun j => hY_Lr j.1
  have hGf_Lr : ∀ j : Fin n, MemLp (Gfin j) (r : ℝ≥0∞) Q := fun j => hG_Lr j.1
  have hZY_eq : ∀ ω, ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) ^ r =
      ((Real.sqrt n)⁻¹) ^ r * ∑ idx : Fin r → Fin n, ∏ t : Fin r, Yfin (idx t) ω := by
    intro ω
    have hsum : ∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ = ∑ j : Fin n, Yfin j ω := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
      simp [Yfin, Y, Finset.sum_sub_distrib]
    rw [hsum, mul_pow]
    congr 1
    have hp := Fintype.prod_sum (fun (_ : Fin r) (j : Fin n) => Yfin j ω)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    exact hp
  have hWG_eq : ∀ u, ((Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, G k u) ^ r =
      ((Real.sqrt n)⁻¹) ^ r * ∑ idx : Fin r → Fin n, ∏ t : Fin r, Gfin (idx t) u := by
    intro u
    rw [← Fin.sum_univ_eq_sum_range (fun k => G k u) n, mul_pow]
    congr 1
    have hp := Fintype.prod_sum (fun (_ : Fin r) (j : Fin n) => Gfin j u)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    exact hp
  simp_rw [hZY_eq, hWG_eq]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ
      (fun idx _ => integrable_subprod_of_memLp hr hYf_Lr idx Finset.univ),
    integral_finsetSum Finset.univ
      (fun idx _ => integrable_subprod_of_memLp hr hGf_Lr idx Finset.univ),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) r)]
  let D : (Fin r → Fin n) → ℝ := fun idx =>
    (∫ ω, (∏ t : Fin r, Yfin (idx t) ω) ∂P) - (∫ u, (∏ t : Fin r, Gfin (idx t) u) ∂Q)
  change ((Real.sqrt n)⁻¹) ^ r * |∑ idx : Fin r → Fin n, D idx| ≤ _
  let Bad : Finset (Fin r → Fin n) :=
    Finset.univ.filter (fun idx => #(Finset.univ.image idx) ≤ d)
  have hD_zero_outside : ∀ idx : Fin r → Fin n, idx ∉ Bad → D idx = 0 := by
    intro idx hnot
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    dsimp [D]
    rw [integral_prod_iid_eq_prod_fibers hn hr hindYf hidYf hYf_Lr idx,
      integral_prod_iid_eq_prod_fibers hn hr hindGf hidGf hGf_Lr idx]
    change (∏ j ∈ Finset.univ.image idx, ∫ ω, Y 0 ω ^ #(Finset.univ.filter (fun t => idx t = j)) ∂P) -
      (∏ j ∈ Finset.univ.image idx, ∫ u, G 0 u ^ #(Finset.univ.filter (fun t => idx t = j)) ∂Q) = 0
    let S := Finset.univ.image idx
    have hS_gt : d < #S := hnot
    let c : Fin n → ℕ := fun j => #(Finset.univ.filter (fun t => idx t = j))
    have hsum_c : ∑ j ∈ S, c j = r := by
      have hf := Finset.card_biUnion (s := S) (t := fun j => Finset.univ.filter (fun t => idx t = j))
        fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun t ht1 ht2 =>
          hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
      have hun : S.biUnion (fun j => Finset.univ.filter (fun t => idx t = j)) = Finset.univ := by
        ext t; simp [S]
      rw [hun, Finset.card_univ, Fintype.card_fin] at hf
      exact hf.symm
    by_cases hsingle : ∃ j ∈ S, c j = 1
    · obtain ⟨j₀, hj₀S, hj₀1⟩ := hsingle
      have h1 : (∏ j ∈ S, ∫ ω, Y 0 ω ^ c j ∂P) = 0 :=
        Finset.prod_eq_zero hj₀S (by simp [hj₀1, hY0_mean])
      have h2 : (∏ j ∈ S, ∫ u, G 0 u ^ c j ∂Q) = 0 :=
        Finset.prod_eq_zero hj₀S (by simp [hj₀1, hG0_mean])
      rw [h1, h2, sub_self]
    · have hc_ge2 : ∀ j ∈ S, 2 ≤ c j := by
        intro j hjS
        obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hjS
        have hpos : 1 ≤ c (idx t₀) := Finset.card_pos.mpr ⟨t₀, by simp⟩
        have hne1 : c (idx t₀) ≠ 1 := fun h1 => hsingle ⟨idx t₀, hjS, h1⟩
        omega
      have hc_eq2 : ∀ j ∈ S, c j = 2 := by
        by_contra hnot2
        push Not at hnot2
        obtain ⟨j₀, hj₀S, hne2⟩ := hnot2
        have hj₀3 : 3 ≤ c j₀ := by
          have := hc_ge2 j₀ hj₀S
          omega
        have hsum_ge : 2 * #S + 1 ≤ r := by
          rw [← hsum_c, ← Finset.add_sum_erase S c hj₀S]
          have herase : 2 * (#S - 1) ≤ ∑ j ∈ S.erase j₀, c j := by
            calc 2 * (#S - 1) = ∑ _j ∈ S.erase j₀, 2 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hj₀S, smul_eq_mul, mul_comm]
              _ ≤ ∑ j ∈ S.erase j₀, c j :=
                  Finset.sum_le_sum fun j hj => hc_ge2 j (Finset.mem_of_mem_erase hj)
          have hS_pos : 1 ≤ #S := Finset.card_pos.mpr ⟨j₀, hj₀S⟩
          omega
        omega
      have hprodY : (∏ j ∈ S, ∫ ω, Y 0 ω ^ c j ∂P) = σ2 ^ #S := by
        rw [Finset.prod_congr rfl fun j hj => by rw [hc_eq2 j hj, hY0_sq], Finset.prod_const]
      have hprodG : (∏ j ∈ S, ∫ u, G 0 u ^ c j ∂Q) = σ2 ^ #S := by
        rw [Finset.prod_congr rfl fun j hj => by rw [hc_eq2 j hj, hG0_sq], Finset.prod_const]
      rw [hprodY, hprodG, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ Bad) (fun idx _ hnot => hD_zero_outside idx hnot)]
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hBad_empty : Bad = ∅ := by
      ext idx
      simp only [Bad, hd0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact Finset.card_pos.mpr ⟨idx ⟨0, by omega⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩
    rw [hBad_empty, Finset.sum_empty, abs_zero, mul_zero]
    positivity
  · have hD_bound : ∀ idx ∈ Bad, |D idx| ≤ 2 * K_mom ^ r := by
      intro idx _
      dsimp [D]
      rw [integral_prod_iid_eq_prod_fibers hn hr hindYf hidYf hYf_Lr idx,
        integral_prod_iid_eq_prod_fibers hn hr hindGf hidGf hGf_Lr idx]
      let S := Finset.univ.image idx
      let c : Fin n → ℕ := fun j => #(Finset.univ.filter (fun t => idx t = j))
      have hc_le : ∀ j ∈ S, c j ≤ r := fun j _ =>
        (Finset.card_le_univ _).trans (by simp)
      have hS_le : #S ≤ r := (Finset.card_image_le).trans (by simp)
      have hbY : |∏ j ∈ S, ∫ ω, Y 0 ω ^ c j ∂P| ≤ K_mom ^ r := by
        rw [Finset.abs_prod]
        calc (∏ j ∈ S, |∫ ω, Y 0 ω ^ c j ∂P|)
            ≤ ∏ _j ∈ S, K_mom := by
                gcongr with j hj
                exact hmom_bound_Y (hc_le j hj)
          _ = K_mom ^ #S := Finset.prod_const K_mom
          _ ≤ K_mom ^ r := pow_le_pow_right₀ hK_ge1 hS_le
      have hbG : |∏ j ∈ S, ∫ u, G 0 u ^ c j ∂Q| ≤ K_mom ^ r := by
        rw [Finset.abs_prod]
        calc (∏ j ∈ S, |∫ u, G 0 u ^ c j ∂Q|)
            ≤ ∏ _j ∈ S, K_mom := by
                gcongr with j hj
                exact hmom_bound_G (hc_le j hj)
          _ = K_mom ^ #S := Finset.prod_const K_mom
          _ ≤ K_mom ^ r := pow_le_pow_right₀ hK_ge1 hS_le
      linarith [abs_sub (∏ j ∈ S, ∫ ω, Y 0 ω ^ c j ∂P) (∏ j ∈ S, ∫ u, G 0 u ^ c j ∂Q)]
    have hsum_le : |∑ idx ∈ Bad, D idx| ≤ (n ^ d * d ^ r : ℝ) * (2 * K_mom ^ r) := by
      calc |∑ idx ∈ Bad, D idx|
          ≤ ∑ idx ∈ Bad, |D idx| := Finset.abs_sum_le_sum_abs D Bad
        _ ≤ ∑ _idx ∈ Bad, (2 * K_mom ^ r) := Finset.sum_le_sum hD_bound
        _ = (#Bad : ℝ) * (2 * K_mom ^ r) := by simp
        _ ≤ ((n ^ d * d ^ r : ℕ) : ℝ) * (2 * K_mom ^ r) := by
            gcongr
            exact_mod_cast card_bad_tuples_le hn hr hd_pos
        _ = (n ^ d * d ^ r : ℝ) * (2 * K_mom ^ r) := by push_cast; ring
    have hsn_ge1 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hsn_pos : 0 < Real.sqrt n := lt_of_lt_of_le one_pos hsn_ge1
    have h2d_le : 2 * d ≤ r - 1 := Nat.mul_div_le (r - 1) 2
    have hnd_le : (n : ℝ) ^ d ≤ Real.sqrt n ^ (r - 1) := by
      have hsq : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt (by positivity)).symm
      nth_rw 1 [hsq]
      rw [← pow_mul]
      exact pow_le_pow_right₀ hsn_ge1 h2d_le
    have hscale_inv : ((Real.sqrt n)⁻¹) ^ r * Real.sqrt n ^ (r - 1) = (Real.sqrt n)⁻¹ := by
      have hr_split : r = (r - 1) + 1 := by omega
      nth_rw 1 [hr_split]
      rw [pow_add, pow_one, mul_comm (((Real.sqrt n)⁻¹) ^ (r - 1)) (Real.sqrt n)⁻¹,
        mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (r - 1) hsn_pos.ne'), mul_one]
    calc ((Real.sqrt n)⁻¹) ^ r * |∑ idx ∈ Bad, D idx|
        ≤ ((Real.sqrt n)⁻¹) ^ r * ((n ^ d * d ^ r : ℝ) * (2 * K_mom ^ r)) := by gcongr
      _ = (((Real.sqrt n)⁻¹) ^ r * (n : ℝ) ^ d) * C_const := by dsimp [C_const]; ring
      _ ≤ (((Real.sqrt n)⁻¹) ^ r * Real.sqrt n ^ (r - 1)) * C_const := by gcongr
      _ = (Real.sqrt n)⁻¹ * C_const := by rw [hscale_inv]

/-- PSE Result (8.4 moments of the scaled sample mean).
Variant of `result_8_4_moments_scaled_sample_mean` phrased with `max (r : ℝ≥0∞) 2` directly in
`ℝ≥0∞`. -/
theorem result_8_4_moments_scaled_sample_mean_max
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {r : ℕ} (hr : 1 ≤ r) (hLp : MemLp (X 0) (max (r : ℝ≥0∞) 2) P) :
    Tendsto (fun (n : ℕ) =>
        ∫ ω, ((Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) ^ r ∂P)
      atTop (𝓝 (∫ x, x ^ r ∂(gaussianReal 0 (Var[X 0; P]).toNNReal))) := by
  refine result_8_4_moments_scaled_sample_mean hindep hident hr (hLp.mono_exponent ?_)
  rcases le_total r 2 with hr2 | hr2
  · rw [max_eq_right hr2]
    exact (by norm_num : ((2 : ℕ) : ℝ≥0∞) = 2).trans_le (le_max_right _ _)
  · rw [max_eq_left hr2]
    exact le_max_left _ _

/-! ### Section 8.5: Curtiss MGF Continuity Theorem, Scaled CGF, and MGF CLT -/

/-- PSE Theorem 8.1.
Curtiss's MGF Continuity Theorem: if `t₀ > 0`, `exp(t * Z_n)` is eventually integrable for every
`|t| < t₀`, `exp(t * Z₀)` is integrable for every `|t| < t₀`, and `mgf (Z n) (P n) t → mgf Z₀ P' t`
for every `|t| < t₀`, then `Z_n` converges in distribution to `Z₀`. -/
theorem theorem_8_1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) (P n)) (hZ₀ : AEMeasurable Z₀ P')
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (_hint₀ : ∀ t, |t| < t₀ → Integrable (fun ω' => Real.exp (t * Z₀ ω')) P')
    (hint_n : ∀ t, |t| < t₀ → ∀ᶠ n in atTop, Integrable (fun ω => Real.exp (t * Z n ω)) (P n))
    (hlim : ∀ t, |t| < t₀ → Tendsto (fun n => mgf (Z n) (P n) t) atTop (𝓝 (mgf Z₀ P' t))) :
    TendstoInDistribution Z atTop Z₀ P P' := by
  have : ∀ n, IsProbabilityMeasure ((P n).map (Z n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hZ n)
  have : IsProbabilityMeasure (P'.map Z₀) :=
    isProbabilityMeasure_map_of_aemeasurable hZ₀
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(P n).map (Z n), inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨P'.map Z₀, inferInstance⟩
  refine ⟨hZ, hZ₀, ?_⟩
  change Tendsto μs atTop (𝓝 μ₀)
  set δ : ℝ := t₀ / 2
  have hδ_pos : 0 < δ := half_pos ht₀
  have hδ_lt : |δ| < t₀ := by rw [abs_of_pos hδ_pos]; exact half_lt_self ht₀
  have hnegδ_lt : |-δ| < t₀ := by rw [abs_neg]; exact hδ_lt
  set C_tail : ℝ := (mgf Z₀ P' δ + 1) + (mgf Z₀ P' (-δ) + 1)
  have hev_δ : ∀ᶠ n in atTop,
      Integrable (fun ω => Real.exp (δ * Z n ω)) (P n) ∧
      Integrable (fun ω => Real.exp ((-δ) * Z n ω)) (P n) ∧
      mgf (Z n) (P n) δ + mgf (Z n) (P n) (-δ) ≤ C_tail := by
    have h1 := (hlim δ hδ_lt).eventually
      (Iio_mem_nhds (by linarith : mgf Z₀ P' δ < mgf Z₀ P' δ + 1))
    have h2 := (hlim (-δ) hnegδ_lt).eventually
      (Iio_mem_nhds (by linarith : mgf Z₀ P' (-δ) < mgf Z₀ P' (-δ) + 1))
    filter_upwards [hint_n δ hδ_lt, hint_n (-δ) hnegδ_lt, h1, h2] with n hi1 hi2 hm1 hm2
    exact ⟨hi1, hi2, by dsimp [C_tail]; linarith [hm1.le, hm2.le]⟩
  have htight_range : IsTightMeasureSet (Set.range (fun n => (P n).map (Z n))) := by
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
    have hexp_lim : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-δ * r) * C_tail))
        atTop (𝓝 0) := by
      have hneg : Tendsto (fun r : ℝ => -δ * r) atTop atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hδ_pos tendsto_id)).congr fun r => by simp [neg_mul]
      have hreal : Tendsto (fun r : ℝ => Real.exp (-δ * r) * C_tail) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const C_tail
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with r _hr
    have hev_r : ∀ᶠ n in atTop,
        ((P n).map (Z n)) {x : ℝ | r < ‖x‖} ≤ ENNReal.ofReal (Real.exp (-δ * r) * C_tail) := by
      filter_upwards [hev_δ] with n ⟨hi1, hi2, hsum⟩
      have hopen : MeasurableSet {x : ℝ | r < ‖x‖} :=
        measurableSet_lt measurable_const continuous_norm.measurable
      rw [Measure.map_apply_of_aemeasurable (hZ n) hopen]
      have hsub : {ω | r < ‖Z n ω‖} ⊆ {ω | r ≤ Z n ω} ∪ {ω | r ≤ -Z n ω} := by
        intro ω hω
        change r < |Z n ω| at hω
        rcases lt_abs.mp hω with h1 | h2
        · exact Or.inl h1.le
        · exact Or.inr h2.le
      have hm1 : (P n).real {ω | r ≤ Z n ω} ≤ Real.exp (-δ * r) * mgf (Z n) (P n) δ :=
        measure_ge_le_exp_mul_mgf r hδ_pos.le hi1
      have hi2' : Integrable (fun ω => Real.exp (δ * (-Z n ω))) (P n) := by
        have hfn : (fun ω => Real.exp (δ * (-Z n ω))) = fun ω => Real.exp ((-δ) * Z n ω) := by
          ext ω; congr 1; ring
        rwa [hfn]
      have hm2 : (P n).real {ω | r ≤ -Z n ω} ≤ Real.exp (-δ * r) * mgf (-Z n) (P n) δ :=
        measure_ge_le_exp_mul_mgf r hδ_pos.le hi2'
      rw [mgf_neg] at hm2
      have hreal_bound : (P n).real {ω | r < ‖Z n ω‖} ≤ Real.exp (-δ * r) * C_tail := by
        calc (P n).real {ω | r < ‖Z n ω‖}
            ≤ (P n).real ({ω | r ≤ Z n ω} ∪ {ω | r ≤ -Z n ω}) := measureReal_mono hsub
          _ ≤ (P n).real {ω | r ≤ Z n ω} + (P n).real {ω | r ≤ -Z n ω} := measureReal_union_le _ _
          _ ≤ Real.exp (-δ * r) * (mgf (Z n) (P n) δ + mgf (Z n) (P n) (-δ)) := by linarith
          _ ≤ Real.exp (-δ * r) * C_tail :=
              mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      rw [measureReal_def] at hreal_bound
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
      exact ENNReal.ofReal_le_ofReal hreal_bound
    exact (limsup_le_limsup hev_r).trans (by simp)
  have htight_P : IsTightMeasureSet
      {(↑(ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μs} := by
    convert htight_range using 1
    ext ρ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨μs n, ⟨n, rfl⟩, rfl⟩
  have hcompact : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight_P
  have hseqcompact : IsSeqCompact (closure (Set.range μs)) := hcompact.isSeqCompact
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν_lim, _hν_mem, ms, hms_mono, hms_conv⟩ :=
    hseqcompact fun k => subset_closure ⟨ns k, rfl⟩
  refine ⟨ms, ?_⟩
  suffices ν_lim = μ₀ by rwa [this] at hms_conv
  apply Subtype.ext
  change (ν_lim : Measure ℝ) = P'.map Z₀
  have hnk_top : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms_mono.tendsto_atTop
  have h_sub_mgf : ∀ s ∈ Ioo (-(t₀ / 3)) (t₀ / 3),
      Integrable (fun x : ℝ => Real.exp (s * x)) (ν_lim : Measure ℝ) ∧
        mgf id (ν_lim : Measure ℝ) s = mgf Z₀ P' s := by
    intro s hs
    have hs_abs : |s| < t₀ / 3 := abs_lt.mpr hs
    have hs_lt : |s| < t₀ := by linarith
    have h2s_lt : |2 * s| < t₀ := by rw [abs_mul, abs_of_pos two_pos]; linarith
    let g_trunc : ℝ → ℝ → ℝ := fun M x => min (Real.exp (s * x)) M
    have hg_cont : ∀ M : ℝ, Continuous (g_trunc M) := fun M =>
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).min continuous_const
    have hg_tendsto : ∀ {M : ℝ}, 0 < M →
        Tendsto (fun k => ∫ x, g_trunc M x ∂(μs (ns (ms k)) : Measure ℝ)) atTop
          (𝓝 (∫ x, g_trunc M x ∂(ν_lim : Measure ℝ))) := by
      intro M hM
      let f_bcf : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨g_trunc M, hg_cont M⟩ M fun x y => by
        dsimp
        have hx0 : 0 ≤ g_trunc M x := le_min (Real.exp_pos _).le hM.le
        have hy0 : 0 ≤ g_trunc M y := le_min (Real.exp_pos _).le hM.le
        have hxM : g_trunc M x ≤ M := min_le_right _ _
        have hyM : g_trunc M y ≤ M := min_le_right _ _
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hms_conv) f_bcf
    have h_trunc_le : ∀ {M : ℝ}, 0 < M →
        (∫ x, g_trunc M x ∂(ν_lim : Measure ℝ)) ≤ mgf Z₀ P' s := by
      intro M hM
      have hle_ev : ∀ᶠ k in atTop,
          (∫ x, g_trunc M x ∂(μs (ns (ms k)) : Measure ℝ)) ≤
            mgf (Z (ns (ms k))) (P (ns (ms k))) s := by
        filter_upwards [hnk_top.eventually (hint_n s hs_lt)] with k hik
        change (∫ x, g_trunc M x ∂((P (ns (ms k))).map (Z (ns (ms k))))) ≤ _
        rw [integral_map (hZ (ns (ms k))) (hg_cont M).aestronglyMeasurable]
        refine integral_mono ?_ hik fun ω => min_le_left _ _
        refine Integrable.of_bound
          ((hg_cont M).aestronglyMeasurable.comp_aemeasurable (hZ (ns (ms k)))) M
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le hM.le)]
        exact min_le_right _ _
      exact le_of_tendsto_of_tendsto (hg_tendsto hM) ((hlim s hs_lt).comp hnk_top) hle_ev
    have h_int_ν : Integrable (fun x : ℝ => Real.exp (s * x)) (ν_lim : Measure ℝ) := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
        ?_⟩
      let G_seq : ℕ → ℝ → ℝ≥0∞ := fun m x => ENNReal.ofReal (g_trunc ((m : ℝ) + 1) x)
      have hmono : Monotone G_seq := by
        intro a b hab x
        exact ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hab 1))
      have hsup : ∀ x : ℝ, (⨆ m : ℕ, G_seq m x) = ‖Real.exp (s * x)‖ₑ := by
        intro x
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine le_antisymm (iSup_le fun m => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
        obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (s * x))
        calc ENNReal.ofReal (Real.exp (s * x))
            = G_seq m x := by
              dsimp [G_seq, g_trunc]
              congr 1
              exact (min_eq_left (by linarith)).symm
          _ ≤ ⨆ k : ℕ, G_seq k x := le_iSup (fun k => G_seq k x) m
      change (∫⁻ x, ‖Real.exp (s * x)‖ₑ ∂(ν_lim : Measure ℝ)) < ⊤
      simp_rw [← hsup]
      rw [lintegral_iSup (fun m => (hg_cont ((m : ℝ) + 1)).measurable.ennreal_ofReal) hmono]
      refine lt_of_le_of_lt (b := ENNReal.ofReal (mgf Z₀ P' s))
        (iSup_le fun m => ?_) ENNReal.ofReal_lt_top
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hg_int_m : Integrable (g_trunc ((m : ℝ) + 1)) (ν_lim : Measure ℝ) := by
        refine Integrable.of_bound (hg_cont _).aestronglyMeasurable ((m : ℝ) + 1)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le hm_pos.le)]
        exact min_le_right _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int_m
        (ae_of_all _ fun x => le_min (Real.exp_pos _).le hm_pos.le)]
      exact ENNReal.ofReal_le_ofReal (h_trunc_le hm_pos)
    refine ⟨h_int_ν, ?_⟩
    have h_dct : Tendsto (fun m : ℕ => ∫ x, g_trunc ((m : ℝ) + 1) x ∂(ν_lim : Measure ℝ))
        atTop (𝓝 (mgf id (ν_lim : Measure ℝ) s)) := by
      change Tendsto _ atTop (𝓝 (∫ x, Real.exp (s * x) ∂(ν_lim : Measure ℝ)))
      refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (s * x))
        (fun m => (hg_cont ((m : ℝ) + 1)).aestronglyMeasurable) h_int_ν
        (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le (by positivity))]
        exact min_le_left _ _
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (s * x))
        filter_upwards [eventually_ge_atTop N] with m hm
        have hle : Real.exp (s * x) ≤ (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        exact (min_eq_left hle).symm
    set B₂ : ℝ := mgf Z₀ P' (2 * s) + 1
    have h_gap : ∀ m : ℕ,
        0 ≤ mgf Z₀ P' s - ∫ x, g_trunc ((m : ℝ) + 1) x ∂(ν_lim : Measure ℝ) ∧
          mgf Z₀ P' s - ∫ x, g_trunc ((m : ℝ) + 1) x ∂(ν_lim : Measure ℝ) ≤
            B₂ / ((m : ℝ) + 1) := by
      intro m
      set M : ℝ := (m : ℝ) + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨sub_nonneg.mpr (h_trunc_le hM_pos), ?_⟩
      have hev_k : ∀ᶠ k in atTop,
          mgf (Z (ns (ms k))) (P (ns (ms k))) s -
            (∫ x, g_trunc M x ∂(μs (ns (ms k)) : Measure ℝ)) ≤ B₂ / M := by
        have h2s_bound := ((hlim (2 * s) h2s_lt).comp hnk_top).eventually
          (Iio_mem_nhds (by dsimp [B₂]; linarith : mgf Z₀ P' (2 * s) < B₂))
        filter_upwards [hnk_top.eventually (hint_n s hs_lt),
          hnk_top.eventually (hint_n (2 * s) h2s_lt), h2s_bound] with k his hi2s hb2s
        set n := ns (ms k)
        have hmap_g : (∫ x, g_trunc M x ∂(μs n : Measure ℝ)) =
            ∫ ω, g_trunc M (Z n ω) ∂(P n) := by
          change (∫ x, g_trunc M x ∂((P n).map (Z n))) = _
          exact integral_map (hZ n) (hg_cont M).aestronglyMeasurable
        have hg_int_n : Integrable (fun ω => g_trunc M (Z n ω)) (P n) := by
          refine Integrable.of_bound
            ((hg_cont M).aestronglyMeasurable.comp_aemeasurable (hZ n)) M
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le hM_pos.le)]
          exact min_le_right _ _
        rw [hmap_g, mgf, ← integral_sub his hg_int_n]
        have hpt : ∀ ω, Real.exp (s * Z n ω) - g_trunc M (Z n ω) ≤
            Real.exp ((2 * s) * Z n ω) / M := by
          intro ω
          set u := Real.exp (s * Z n ω)
          have hu_pos : 0 < u := Real.exp_pos _
          have hu2 : Real.exp ((2 * s) * Z n ω) = u ^ 2 := by
            dsimp [u]
            rw [sq, ← Real.exp_add]
            congr 1; ring
          rw [hu2]
          dsimp [g_trunc]
          rcases le_or_gt u M with huM | hMu
          · rw [min_eq_left huM, sub_self]
            positivity
          · rw [min_eq_right hMu.le]
            have h1 : u - M ≤ u := by linarith
            have h2 : u ≤ u ^ 2 / M := by
              rw [le_div_iff₀ hM_pos]
              nlinarith
            linarith
        calc (∫ ω, (Real.exp (s * Z n ω) - g_trunc M (Z n ω)) ∂(P n))
            ≤ ∫ ω, (Real.exp ((2 * s) * Z n ω) / M) ∂(P n) :=
              integral_mono (his.sub hg_int_n) (hi2s.div_const M) hpt
          _ = mgf (Z n) (P n) (2 * s) / M := by rw [integral_div]; rfl
          _ ≤ B₂ / M := div_le_div_of_nonneg_right hb2s.le hM_pos.le
      exact le_of_tendsto (((hlim s hs_lt).comp hnk_top).sub (hg_tendsto hM_pos)) hev_k
    have hB₂_div : Tendsto (fun m : ℕ => B₂ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiff_zero : Tendsto (fun m : ℕ =>
        mgf Z₀ P' s - ∫ x, g_trunc ((m : ℝ) + 1) x ∂(ν_lim : Measure ℝ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB₂_div
        (fun m => (h_gap m).1) (fun m => (h_gap m).2)
    have hdiff_lim : Tendsto (fun m : ℕ =>
        mgf Z₀ P' s - ∫ x, g_trunc ((m : ℝ) + 1) x ∂(ν_lim : Measure ℝ)) atTop
        (𝓝 (mgf Z₀ P' s - mgf id (ν_lim : Measure ℝ) s)) :=
      tendsto_const_nhds.sub h_dct
    linarith [tendsto_nhds_unique hdiff_lim hdiff_zero]
  have hmap_id : (ν_lim : Measure ℝ).map id = P'.map Z₀ :=
    Hansen_PSE.Ch02.result_2_23_mgf_characterizes_distribution aemeasurable_id hZ₀
      (by linarith : 0 < t₀ / 3)
      (fun s hs => (h_sub_mgf s hs).1)
      (fun s hs => (h_sub_mgf s hs).2)
  simpa using hmap_id

/-- PSE Theorem 8.1.
Curtiss's MGF Continuity Theorem with only the limit MGF assumed finite: if `t₀ > 0`,
`exp(t * Z₀)` is integrable for every `|t| < t₀`, and `mgf (Z n) (P n) t → mgf Z₀ P' t` for every
`|t| < t₀`, then `Z_n ⇝ Z₀` (eventual integrability of `exp(t * Z_n)` follows). -/
theorem theorem_8_1_of_integrable_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) (P n)) (hZ₀ : AEMeasurable Z₀ P')
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hint₀ : ∀ t, |t| < t₀ → Integrable (fun ω' => Real.exp (t * Z₀ ω')) P')
    (hlim : ∀ t, |t| < t₀ → Tendsto (fun n => mgf (Z n) (P n) t) atTop (𝓝 (mgf Z₀ P' t))) :
    TendstoInDistribution Z atTop Z₀ P P' := by
  refine theorem_8_1 hZ hZ₀ ht₀ hint₀ (fun t ht => ?_) hlim
  have hpos : 0 < mgf Z₀ P' t := mgf_pos (hint₀ t ht)
  filter_upwards [(hlim t ht).eventually (lt_mem_nhds hpos)] with n hn
  exact mgf_pos_iff.mp hn

/-- PSE Result (8.5 cumulant generating function of the scaled mean).
For i.i.d. random variables `X_i` and centered `Y_0 = X_0 - P[X_0]`, the cumulant generating
function of the standardized sample mean `Z_n = (√n)⁻¹ (∑_{k<n} X_k - n P[X_0])` satisfies
`cgf Z_n P t = n * cgf Y_0 P (t / √n)`. -/
theorem result_8_5_cumulant_generating_function
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (n : ℕ) (t : ℝ)
    (_ht : t / Real.sqrt n ∈ integrableExpSet (fun ω => X 0 ω - P[X 0]) P) :
    cgf (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) P t =
      (n : ℝ) * cgf (fun ω => X 0 ω - P[X 0]) P (t / Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cgf]
  · set μ : ℝ := P[X 0]
    let Y : ℕ → Ω → ℝ := fun k ω => X k ω - μ
    have hindY : iIndepFun Y P :=
      hindep.comp (fun _ x => x - μ) (fun _ => measurable_sub_const μ)
    have hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
      fun k => (hident k).comp (measurable_sub_const μ)
    have hY_aem : ∀ k, AEMeasurable (Y k) P :=
      fun k => (hidY k).aemeasurable_fst
    have hZ_eq : (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) =
        fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, Y k) ω := by
      ext ω
      simp [Y, Finset.sum_apply, Finset.sum_sub_distrib]
    rw [hZ_eq, cgf, mgf_const_mul]
    have harg : (Real.sqrt n)⁻¹ * t = t / Real.sqrt n := by ring
    rw [harg, mgf_sum_of_identDistrib₀ hY_aem hindY
      (fun i _ j _ => (hidY i).trans (hidY j).symm) (Finset.mem_range.mpr hn),
      Finset.card_range, Real.log_pow, cgf]

/-- PSE Result (8.5 cumulant generating function of the scaled mean).
Specialization of `result_8_5_cumulant_generating_function` assuming membership in the interior
of `integrableExpSet`. -/
theorem result_8_5_cumulant_generating_function_interior
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (n : ℕ) (t : ℝ)
    (ht : t / Real.sqrt n ∈ interior (integrableExpSet (fun ω => X 0 ω - P[X 0]) P)) :
    cgf (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) P t =
      (n : ℝ) * cgf (fun ω => X 0 ω - P[X 0]) P (t / Real.sqrt n) :=
  result_8_5_cumulant_generating_function hindep hident n t (interior_subset ht)

/-- PSE Theorem 8.2.
If `X_i` are i.i.d. with `0 ∈ interior (integrableExpSet (X 0) P)`, then for every `t ∈ ℝ`,
the moment generating function of the standardized sample mean
`Z_n = (√n)⁻¹ (∑_{k<n} X_k - n P[X_0])` converges to `exp(t² Var[X_0] / 2)`. -/
theorem theorem_8_2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hexp : 0 ∈ interior (integrableExpSet (X 0) P)) (t : ℝ) :
    Tendsto (fun (n : ℕ) =>
        mgf (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) P t)
      atTop (𝓝 (Real.exp (t ^ 2 * Var[X 0; P] / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  set μ : ℝ := P[X 0]
  set σ2 : ℝ := Var[X 0; P]
  let Y0 : Ω → ℝ := fun ω => X 0 ω - μ
  have hY0_exp : 0 ∈ interior (integrableExpSet Y0 P) := by
    have heq : integrableExpSet Y0 P = integrableExpSet (X 0) P := by
      simpa [Y0, sub_eq_add_neg] using Hansen_PSE.Common.integrableExpSet_add_const (X 0) P (-μ)
    rwa [heq]
  have hX0_int : Integrable (X 0) P := integrable_of_mem_interior_integrableExpSet hexp
  have hY0_mean : P[Y0] = 0 := by
    dsimp [Y0, μ]
    rw [integral_sub hX0_int (integrable_const _)]
    simp
  have hY0_var : Var[Y0; P] = σ2 := by
    dsimp [Y0, σ2]
    simpa [sub_eq_add_neg] using variance_add_const hX0_int.aestronglyMeasurable (-μ)
  have hK2_zero : iteratedDeriv 2 (cgf Y0 P) 0 = σ2 := by
    rw [← Hansen_PSE.Common.cumulant, Hansen_PSE.Common.cumulant_two hY0_exp, hY0_var]
  have hK2_cont : ContinuousAt (iteratedDeriv 2 (cgf Y0 P)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cgf.iterated_deriv 2 0 hY0_exp).continuousAt
  have hnegY0_exp : 0 ∈ interior (integrableExpSet (-Y0) P) := by
    have heq : integrableExpSet (-Y0) P = (fun s : ℝ => -s) ⁻¹' integrableExpSet Y0 P := by
      ext s
      simp only [integrableExpSet, Set.mem_ofPred_eq, Pi.neg_apply, Set.mem_preimage]
      have hfn : (fun ω => Real.exp (s * -Y0 ω)) = fun ω => Real.exp (-s * Y0 ω) := by
        ext ω; congr 1; ring
      rw [hfn]
    rw [heq]
    exact (isOpen_interior.preimage continuous_neg).subset_interior_iff.mpr
      (preimage_mono interior_subset) (by simpa using hY0_exp)
  have hnegY0_mean : P[-Y0] = 0 := by
    change ∫ ω, -Y0 ω ∂P = 0
    rw [integral_neg, hY0_mean, neg_zero]
  have hcgf_neg_d2 : ∀ {u : ℝ},
      u ∈ interior (integrableExpSet (-Y0) P) →
      -u ∈ interior (integrableExpSet Y0 P) →
      iteratedDeriv 2 (cgf (-Y0) P) u = iteratedDeriv 2 (cgf Y0 P) (-u) := by
    intro u hu hnu
    rw [iteratedDeriv_two_cgf hu, iteratedDeriv_two_cgf hnu, deriv_cgf hu, deriv_cgf hnu, mgf_neg]
    simp only [Pi.neg_apply]
    have hnum2 : (∫ ω, (-Y0 ω) ^ 2 * Real.exp (u * -Y0 ω) ∂P) =
        ∫ ω, Y0 ω ^ 2 * Real.exp (-u * Y0 ω) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [show u * -Y0 ω = -u * Y0 ω from by ring]
      ring
    have hnum1 : (∫ ω, -Y0 ω * Real.exp (u * -Y0 ω) ∂P) =
        -(∫ ω, Y0 ω * Real.exp (-u * Y0 ω) ∂P) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [show u * -Y0 ω = -u * Y0 ω from by ring]
      ring
    rw [hnum2, hnum1]
    ring
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds hY0_exp) (isOpen_interior.mem_nhds hnegY0_exp))
  set r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hIcc_Y0 : Icc (-r₀) r₀ ⊆ interior (integrableExpSet Y0 P) := fun s hs => by
    have hball : s ∈ Metric.ball (0 : ℝ) r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp [r₀] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hr₁_sub hball).1
  have hIcc_negY0 : Icc 0 r₀ ⊆ interior (integrableExpSet (-Y0) P) := fun s hs => by
    have hball : s ∈ Metric.ball (0 : ℝ) r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp [r₀] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hr₁_sub hball).2
  have hsn_zero : Tendsto (fun n : ℕ => t / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
      have hb_le : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hb_le
    exact tendsto_const_nhds.div_atTop hsqrt_top
  have hcgf_tendsto : Tendsto (fun n : ℕ =>
      cgf (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) P t)
      atTop (𝓝 (t ^ 2 * σ2 / 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (t ^ 2 / 2) := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp hK2_cont (ε / (t ^ 2 / 2)) hε'
    set η : ℝ := min r₀ δ
    have hη_pos : 0 < η := lt_min hr₀_pos hδ_pos
    filter_upwards [eventually_ge_atTop 1,
      hsn_zero.eventually (Metric.ball_mem_nhds 0 hη_pos)] with n hn hsn_ball
    rw [Real.dist_eq, sub_zero] at hsn_ball
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    set s : ℝ := t / Real.sqrt n
    have hs_ne : s ≠ 0 := div_ne_zero ht0 hsn_pos.ne'
    have hs_abs_r₀ : |s| < r₀ := hsn_ball.trans_le (min_le_left _ _)
    have hs_abs_δ : |s| < δ := hsn_ball.trans_le (min_le_right _ _)
    have hs_int : s ∈ integrableExpSet Y0 P :=
      interior_subset (hIcc_Y0 ⟨(abs_lt.mp hs_abs_r₀).1.le, (abs_lt.mp hs_abs_r₀).2.le⟩)
    rw [result_8_5_cumulant_generating_function hindep hident n t hs_int]
    have hexists_u : ∃ ustar : ℝ, |ustar| < δ ∧
        cgf Y0 P s = iteratedDeriv 2 (cgf Y0 P) ustar * s ^ 2 / 2 := by
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have hneg_pos : 0 < -s := neg_pos.mpr hs_neg
        have hsub_neg : Icc 0 (-s) ⊆ interior (integrableExpSet (-Y0) P) :=
          fun u hu => hIcc_negY0 ⟨hu.1, hu.2.trans (by linarith [(abs_lt.mp hs_abs_r₀).1])⟩
        obtain ⟨u, hu_mem, hu_eq⟩ :=
          exists_cgf_eq_iteratedDeriv_two_cgf_mul hneg_pos hnegY0_mean hsub_neg
        have hu_int1 : u ∈ interior (integrableExpSet (-Y0) P) :=
          hsub_neg ⟨hu_mem.1.le, hu_mem.2.le⟩
        have hu_int2 : -u ∈ interior (integrableExpSet Y0 P) :=
          hIcc_Y0 ⟨by linarith [hu_mem.2, (abs_lt.mp hs_abs_r₀).1],
            by linarith [hu_mem.1, hr₀_pos]⟩
        refine ⟨-u, ?_, ?_⟩
        · rw [abs_neg, abs_of_pos hu_mem.1]
          exact hu_mem.2.trans (by rwa [abs_of_neg hs_neg] at hs_abs_δ)
        · have h1 : cgf Y0 P s = cgf (-Y0) P (-s) := by rw [cgf_neg, neg_neg]
          rw [h1, hu_eq, hcgf_neg_d2 hu_int1 hu_int2, neg_sq]
      · have hsub_pos : Icc 0 s ⊆ interior (integrableExpSet Y0 P) :=
          fun u hu => hIcc_Y0 ⟨by linarith [hu.1, hr₀_pos], hu.2.trans (abs_lt.mp hs_abs_r₀).2.le⟩
        obtain ⟨u, hu_mem, hu_eq⟩ :=
          exists_cgf_eq_iteratedDeriv_two_cgf_mul hs_pos hY0_mean hsub_pos
        refine ⟨u, ?_, hu_eq⟩
        rw [abs_of_pos hu_mem.1]
        exact hu_mem.2.trans (by rwa [abs_of_pos hs_pos] at hs_abs_δ)
    obtain ⟨ustar, hustar_δ, hustar_eq⟩ := hexists_u
    have hns2 : (n : ℝ) * s ^ 2 = t ^ 2 := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    have hrew : (n : ℝ) * cgf Y0 P s = iteratedDeriv 2 (cgf Y0 P) ustar * (t ^ 2 / 2) := by
      rw [hustar_eq]
      calc (n : ℝ) * (iteratedDeriv 2 (cgf Y0 P) ustar * s ^ 2 / 2)
          = iteratedDeriv 2 (cgf Y0 P) ustar * ((n : ℝ) * s ^ 2) / 2 := by ring
        _ = iteratedDeriv 2 (cgf Y0 P) ustar * (t ^ 2 / 2) := by rw [hns2]; ring
    rw [hrew, Real.dist_eq]
    have hdiff : iteratedDeriv 2 (cgf Y0 P) ustar * (t ^ 2 / 2) - t ^ 2 * σ2 / 2 =
        (iteratedDeriv 2 (cgf Y0 P) ustar - σ2) * (t ^ 2 / 2) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < t ^ 2 / 2)]
    have hK_dist : |iteratedDeriv 2 (cgf Y0 P) ustar - σ2| < ε / (t ^ 2 / 2) := by
      have hd0 : dist ustar 0 < δ := by simpa [Real.dist_eq] using hustar_δ
      simpa [Real.dist_eq, hK2_zero] using hδ_cont hd0
    calc |iteratedDeriv 2 (cgf Y0 P) ustar - σ2| * (t ^ 2 / 2)
        < (ε / (t ^ 2 / 2)) * (t ^ 2 / 2) :=
          mul_lt_mul_of_pos_right hK_dist (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity : t ^ 2 / 2 ≠ 0)
  have hexp_tendsto : Tendsto (fun n : ℕ =>
      Real.exp (cgf (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) P t))
      atTop (𝓝 (Real.exp (t ^ 2 * σ2 / 2))) :=
    (Real.continuous_exp.tendsto _).comp hcgf_tendsto
  refine hexp_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    hsn_zero.eventually (Metric.ball_mem_nhds 0 hr₀_pos)] with n hn hsn_ball
  rw [Real.dist_eq, sub_zero] at hsn_ball
  have hs_int : t / Real.sqrt n ∈ integrableExpSet Y0 P :=
    interior_subset (hIcc_Y0 ⟨(abs_lt.mp hsn_ball).1.le, (abs_lt.mp hsn_ball).2.le⟩)
  let Y : ℕ → Ω → ℝ := fun k ω => X k ω - μ
  have hindY : iIndepFun Y P :=
    hindep.comp (fun _ x => x - μ) (fun _ => measurable_sub_const μ)
  have hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k => (hident k).comp (measurable_sub_const μ)
  have hY_aem : ∀ k, AEMeasurable (Y k) P := fun k => (hidY k).aemeasurable_fst
  have hZ_eq : (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) =
      fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, Y k) ω := by
    ext ω; simp [Y, Finset.sum_apply, Finset.sum_sub_distrib]
  have hmgf_pos : 0 < mgf
      (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) P t := by
    rw [hZ_eq, mgf_const_mul, show (Real.sqrt n)⁻¹ * t = t / Real.sqrt n from by ring,
      mgf_sum_of_identDistrib₀ hY_aem hindY (fun i _ j _ => (hidY i).trans (hidY j).symm)
        (Finset.mem_range.mpr hn), Finset.card_range]
    exact pow_pos (mgf_pos hs_int) n
  exact Real.exp_log hmgf_pos

end Hansen_PSE.Ch08
