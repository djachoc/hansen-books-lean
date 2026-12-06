import Hansen_PSE.Ch10.HessianAndCramerRao
import Hansen_PSE.Common.UniformLLN
import Hansen_PSE.Common.TendstoInMeasure
import Hansen_PSE.Common.StochasticOrder
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch08.StochasticOrders

/-!
Chapter 10, Sections 10.12-10.13 & 10.18: Consistency and Classical First-Order Likelihood Asymptotics.

Formalizes `Result (10.18 consistency for the pseudo-true parameter)`, `Theorem 10.8`,
`Result (10.13 first-order likelihood expansion)`, and
`Result (10.13 classical MLE normal approximation)` of Hansen (2022),
*Probability and Statistics for Economists*, together with reusable matrix convergence-in-measure
and compact plug-in ULLN lemmas shared with Sections 10.15 and 10.19.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace Hansen_PSE.Ch10

open Hansen_PSE.Common Hansen_PSE.Ch08 AsymptoticStatistics

/-! ### Reusable Matrix `TendstoInMeasure` and Compact Plug-In ULLN Lemmas -/

/-- PSE Theorem 10.11.
The `L²` operator norm of an `m × m` real matrix is bounded by the `L¹` sum of its entries. -/
lemma opNorm_le_sum_abs {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ ≤ ∑ a : Fin m, ∑ b : Fin m, |A a b| := by
  have hcstar : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = ‖A‖ := Matrix.cstar_norm_def A
  rw [← hcstar]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) fun v => ?_
  have hw_le : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ∑ a : Fin m, |w.ofLp a| := by
    intro w
    have hw_eq : w = ∑ a : Fin m, w.ofLp a • EuclideanSpace.single a 1 := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hw_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have he1 : ‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ ≤ 1 := by simp
    exact (mul_le_mul_of_nonneg_left he1 (abs_nonneg _)).trans_eq (mul_one _)
  refine (hw_le _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp a =
      ∑ b : Fin m, A a b * v.ofLp b := by
    change (A *ᵥ v.ofLp) a = _
    simp [mulVec, dotProduct]
  rw [hcoord, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v b)) (abs_nonneg _)

/-- PSE Theorem 10.11.
Continuity of matrix entry projection `A ↦ A a b` wrt the `L²` operator norm. -/
lemma continuous_matrix_entry {m : ℕ} (a b : Fin m) :
    Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => A a b) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε, hε, fun B hB => ?_⟩
  rw [Real.dist_eq]
  have h1 : |B a b - A a b| = |(B - A) a b| := rfl
  rw [h1]
  exact (entry_abs_le_opNorm (B - A) a b).trans_lt (by simpa [dist_eq_norm] using hB)

/-- PSE Theorem 10.11.
Entrywise characterization of convergence in probability for `m × m` matrices: `M_seq →_p M₀`
if and only if `M_seq · a b →_p M₀ a b` for all `a, b : Fin m`. -/
theorem tendstoInMeasure_matrix_iff_entry
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {l : Filter ι} {M_seq : ι → Ω → Matrix (Fin m) (Fin m) ℝ}
    {M₀ : Matrix (Fin m) (Fin m) ℝ} :
    TendstoInMeasure μ M_seq l (fun _ => M₀) ↔
      ∀ a b : Fin m, TendstoInMeasure μ (fun n ω => M_seq n ω a b) l (fun _ => M₀ a b) := by
  refine ⟨fun h a b => tendstoInMeasure_comp_continuousAt_const
    (continuous_matrix_entry a b).continuousAt h, fun h => ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hempty : ∀ n, {ω : Ω | ε ≤ ‖M_seq n ω - M₀‖} = ∅ := by
      intro n
      ext ω
      have h0 : M_seq n ω - M₀ = 0 := Subsingleton.elim _ _
      simp only [Set.mem_ofPred_eq, h0, norm_zero, Set.mem_empty_iff_false, iff_false]
      linarith
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hm_real : (0 : ℝ) < (m : ℝ) * (m : ℝ) := by positivity
    let δ : ℝ := ε / ((m : ℝ) * (m : ℝ))
    have hδ : 0 < δ := div_pos hε hm_real
    have hsum : Tendsto (fun n => ∑ p : Fin m × Fin m,
        μ {ω | δ ≤ |M_seq n ω p.1 p.2 - M₀ p.1 p.2|}) l (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _p : Fin m × Fin m, (0 : ℝ≥0∞) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun p _ => ?_
      simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp (h p.1 p.2)) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans
      (measure_iUnion_fintype_le μ (fun p : Fin m × Fin m =>
        {ω | δ ≤ |M_seq n ω p.1 p.2 - M₀ p.1 p.2|}))
    rw [Set.mem_iUnion]
    by_contra hnot
    have hall : ∀ a b : Fin m, |M_seq n ω a b - M₀ a b| < δ :=
      fun a b => not_le.mp fun hab => hnot ⟨(a, b), hab⟩
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    have hlt_sum : (∑ a : Fin m, ∑ b : Fin m, |(M_seq n ω - M₀) a b|) <
        ∑ _a : Fin m, ∑ _b : Fin m, δ := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => ?_
      exact hall a b
    have hrhs : (∑ _a : Fin m, ∑ _b : Fin m, δ) = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
      field_simp [hm_real.ne']
    have hnorm_le := opNorm_le_sum_abs (M_seq n ω - M₀)
    have hge : ε ≤ ‖M_seq n ω - M₀‖ := hω
    linarith

/-- PSE Theorem 10.17.
Plug-in ULLN on a closed ball `B₀ = closedBall θ_star r₀`: if `g` is measurable in `x`,
`Q`-a.e. continuous on `B₀`, and dominated by `M_env ∈ L¹(Q)`, and `θ_hat →_p θ_star`, then
`θ ↦ ∫ g θ ∂Q` is continuous on `B₀` and `n⁻¹ ∑_{i<n} g(θ_hat_n, X_i) →_p ∫ g θ_star ∂Q`. -/
theorem tendstoInMeasure_plugin_closedBall
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} {θ_star : EuclideanSpace ℝ (Fin m)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ}
    (hg_meas : ∀ θ ∈ Metric.closedBall θ_star r₀, Measurable (g θ))
    (hg_cont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => g θ x) (Metric.closedBall θ_star r₀))
    {M_env : 𝒳 → ℝ} (hM_int : Integrable M_env Q)
    (hg_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.closedBall θ_star r₀, |g θ x| ≤ M_env x)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ_star)) :
    ContinuousOn (fun θ => ∫ x, g θ x ∂Q) (Metric.closedBall θ_star r₀) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω => ⨆ θ : Metric.closedBall θ_star r₀,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|)
      atTop (fun _ => (0 : ℝ)) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω))
      atTop (fun _ => ∫ x, g θ_star x ∂Q) := by
  set B₀ := Metric.closedBall θ_star r₀
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall θ_star r₀
  have hθ_star_B₀ : θ_star ∈ B₀ := Metric.mem_closedBall_self hr₀.le
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hM_P : Integrable (fun ω => M_env (X 0 ω)) P := by
    rw [← hQ] at hM_int
    exact (integrable_map_measure hM_int.aestronglyMeasurable hX0_aem).mp hM_int
  have hbd_map : ∀ᵐ x ∂(P.map (X 0)), ∀ θ ∈ B₀, ‖g θ x‖ ≤ M_env x := by
    rw [hQ]
    filter_upwards [hg_bd] with x hx θ hθ
    rw [Real.norm_eq_abs]; exact hx θ hθ
  have hct_map : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (fun θ => g θ x) B₀ := by
    rwa [hQ]
  have hint_eq : ∀ θ ∈ B₀, (∫ ω, g θ (X 0 ω) ∂P) = ∫ x, g θ x ∂Q := by
    intro θ hθ
    rw [← hQ]
    exact (integral_map hX0_aem (hg_meas θ hθ).aestronglyMeasurable).symm
  have hG₀_cont_P : ContinuousOn (fun θ => ∫ ω, g θ (X 0 ω) ∂P) B₀ :=
    continuousOn_expected_moment hX0_aem (m := fun x θ => g θ x) hg_meas hM_P
      ((ae_forall_iid_of_ae_map hident hbd_map).mono fun ω hω => hω 0)
      ((ae_forall_iid_of_ae_map hident hct_map).mono fun ω hω => hω 0)
  have hG₀_cont : ContinuousOn (fun θ => ∫ x, g θ x ∂Q) B₀ :=
    hG₀_cont_P.congr fun θ hθ => (hint_eq θ hθ).symm
  obtain ⟨_, _, hU_inm_P⟩ := uniform_lln_compact hindep hident hB₀_comp
    (m := fun x θ => g θ x) hg_meas hM_P hbd_map hct_map
  have hU_eq : (fun (n : ℕ) ω => ⨆ θ : B₀,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) =
      fun (n : ℕ) ω => ⨆ θ : B₀,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ ω', g θ.1 (X 0 ω') ∂P‖ := by
    ext n ω
    refine iSup_congr fun θ => ?_
    rw [hint_eq θ.1 θ.2, smul_eq_mul, Real.norm_eq_abs]
  have hU_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => ⨆ θ : B₀,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|)
      atTop (fun _ => (0 : ℝ)) := by
    rwa [hU_eq]
  refine ⟨hG₀_cont, hU_inm, ?_⟩
  -- Plug-in convergence at `θ_hat n ω`:
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hcont_at : ContinuousAt (fun θ => ∫ x, g θ x ∂Q) θ_star :=
    hG₀_cont.continuousAt (Metric.closedBall_mem_nhds θ_star hr₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
  set δ : ℝ := min r₀ δ₁
  have hδ_pos : 0 < δ := lt_min hr₀ hδ₁_pos
  have hae_bd_all := ae_forall_iid_of_ae_map hident hbd_map
  have hnull_bad : P {ω | ¬ (∀ i : ℕ, ∀ θ ∈ B₀, ‖g θ (X i ω)‖ ≤ M_env (X i ω))} = 0 :=
    mem_ae_iff.mp hae_bd_all
  have ht_θ := (tendstoInMeasure_iff_dist.mp hθ_consist) δ hδ_pos
  have ht_U := (tendstoInMeasure_iff_norm.mp hU_inm) (ε / 2) (half_pos hε)
  have ht_sum : Tendsto (fun n =>
      P {ω | δ ≤ dist (θ_hat n ω) θ_star} +
      P {ω | ε / 2 ≤ ‖(⨆ θ : B₀,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) - 0‖})
      atTop (𝓝 0) := by
    simpa using ht_θ.add ht_U
  have hG₀_bdd : ∀ θ ∈ B₀, |∫ x, g θ x ∂Q| ≤ ∫ x, M_env x ∂Q := by
    intro θ hθ
    have hg_int_θ : Integrable (g θ) Q := by
      refine hM_int.mono' (hg_meas θ hθ).aestronglyMeasurable ?_
      filter_upwards [hg_bd] with x hx
      simpa [Real.norm_eq_abs] using hx θ hθ
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hg_int_θ.norm hM_int (hg_bd.mono fun x hx => by
        simpa [Real.norm_eq_abs] using hx θ hθ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
    (fun _ => zero_le) fun n => ?_
  have hsub : {ω : Ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω) -
      ∫ x, g θ_star x ∂Q‖} ⊆
      {ω | ¬ (∀ i : ℕ, ∀ θ ∈ B₀, ‖g θ (X i ω)‖ ≤ M_env (X i ω))} ∪
      ({ω | δ ≤ dist (θ_hat n ω) θ_star} ∪
        {ω | ε / 2 ≤ ‖(⨆ θ : B₀,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) - 0‖}) := by
    intro ω hω
    by_contra hnot
    rcases not_or.mp hnot with ⟨hgood_ω, hrest⟩
    rcases not_or.mp hrest with ⟨hd_lt, hU_lt⟩
    simp only [Set.mem_ofPred_eq, not_not] at hgood_ω
    have hdist_lt : dist (θ_hat n ω) θ_star < δ := not_le.mp hd_lt
    have hθ_in_B₀ : θ_hat n ω ∈ B₀ :=
      Metric.mem_closedBall.mpr (hdist_lt.le.trans (min_le_left _ _))
    have hU_lt' : (⨆ θ : B₀,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) < ε / 2 := by
      have h1 : ‖(⨆ θ : B₀,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) - 0‖ < ε / 2 :=
        not_le.mp hU_lt
      rw [sub_zero, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans_lt h1
    have hbdd_n : BddAbove (Set.range fun θ : B₀ =>
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) := by
      refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M_env (X i ω)) 0) +
          |∫ x, M_env x ∂Q|, ?_⟩
      rintro _ ⟨θ, rfl⟩
      have h1 := abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω)) (∫ x, g θ.1 x ∂Q)
      rw [abs_mul] at h1
      have h2 : |∑ i ∈ Finset.range n, g θ.1 (X i ω)| ≤
          ∑ i ∈ Finset.range n, max (M_env (X i ω)) 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]
          exact (hgood_ω i θ.1 θ.2).trans (le_max_left _ _))
      have h3 : |(n : ℝ)⁻¹| * |∑ i ∈ Finset.range n, g θ.1 (X i ω)| ≤
          |(n : ℝ)⁻¹| * ∑ i ∈ Finset.range n, max (M_env (X i ω)) 0 :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : |∫ x, g θ.1 x ∂Q| ≤ |∫ x, M_env x ∂Q| :=
        (hG₀_bdd θ.1 θ.2).trans (le_abs_self _)
      dsimp only
      linarith
    have hdev1 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω) -
        ∫ x, g (θ_hat n ω) x ∂Q| < ε / 2 :=
      (le_ciSup hbdd_n ⟨θ_hat n ω, hθ_in_B₀⟩).trans_lt hU_lt'
    have hdev2 : |(∫ x, g (θ_hat n ω) x ∂Q) - ∫ x, g θ_star x ∂Q| < ε / 2 := by
      have hd₁ : dist (θ_hat n ω) θ_star < δ₁ := hdist_lt.trans_le (min_le_right _ _)
      simpa [Real.dist_eq] using hδ₁_ball hd₁
    have htri : ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω) -
        ∫ x, g θ_star x ∂Q‖ < ε := by
      rw [Real.norm_eq_abs]
      have hsplit : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω) -
          ∫ x, g θ_star x ∂Q =
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω) -
            ∫ x, g (θ_hat n ω) x ∂Q) +
          ((∫ x, g (θ_hat n ω) x ∂Q) - ∫ x, g θ_star x ∂Q) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact not_lt_of_ge hω htri
  calc P {ω : Ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ_hat n ω) (X i ω) -
        ∫ x, g θ_star x ∂Q‖}
      ≤ P {ω | ¬ (∀ i : ℕ, ∀ θ ∈ B₀, ‖g θ (X i ω)‖ ≤ M_env (X i ω))} +
          (P {ω | δ ≤ dist (θ_hat n ω) θ_star} +
            P {ω | ε / 2 ≤ ‖(⨆ θ : B₀,
              |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) - 0‖}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ = P {ω | δ ≤ dist (θ_hat n ω) θ_star} +
          P {ω | ε / 2 ≤ ‖(⨆ θ : B₀,
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g θ.1 (X i ω) - ∫ x, g θ.1 x ∂Q|) - 0‖} := by
        rw [hnull_bad, zero_add]

/-! ### Consistency of QMLE and MLE (`Result 10.18` & `Theorem 10.8`) -/

/-- PSE Result (10.18 consistency for the pseudo-true parameter).
Consistency of the Quasi-Maximum Likelihood Estimator on a compact parameter space `Θ`:
for an i.i.d. sample with arbitrary true distribution `Q = P.map (X 0)`, if `θ ↦ log f(θ, x)` is
`Q`-a.e. continuous on `Θ` and dominated by `G ∈ L¹(Q)`, `θ_star ∈ Θ` uniquely maximizes
`ℓ(θ) = E_Q[log f(θ, X)]` over `Θ`, and `θ_hat n ω ∈ Θ` maximizes `ℓ̄_n` on `Θ`, then
`θ_hat →_p θ_star`. -/
theorem result_10_18_consistency_pseudo_true_parameter
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star : θ_star ∈ Θ)
    (_hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ_star →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ_star)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    TendstoInMeasure P θ_hat atTop (fun _ => θ_star) := by
  have : Nonempty Θ := ⟨⟨θ_star, hθ_star⟩⟩
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let g : 𝒳 → EuclideanSpace ℝ (Fin m) → ℝ := fun x θ => Real.log (M.density θ x)
  have hg_meas : ∀ θ ∈ Θ, Measurable (fun x => g x θ) :=
    fun θ _ => Real.measurable_log.comp (M.density_meas θ)
  have hG_P : Integrable (fun ω => G (X 0 ω)) P := by
    rw [← hQ] at hG_int
    exact (integrable_map_measure hG_int.aestronglyMeasurable hX0_aem).mp hG_int
  have hbd_map : ∀ᵐ x ∂(P.map (X 0)), ∀ θ ∈ Θ, ‖g x θ‖ ≤ G x := by
    rw [hQ]
    filter_upwards [hG_bd] with x hx θ hθ
    rw [Real.norm_eq_abs]; exact hx θ hθ
  have hct_map : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (g x) Θ := by rwa [hQ]
  have hℓ_eq : ∀ θ ∈ Θ, (∫ ω, g (X 0 ω) θ ∂P) = expectedLogLik M.density Q θ := by
    intro θ hθ
    unfold expectedLogLik
    rw [← hQ]
    exact (integral_map hX0_aem (hg_meas θ hθ).aestronglyMeasurable).symm
  have hae_bd_all := ae_forall_iid_of_ae_map hident hbd_map
  have hae_ct_all := ae_forall_iid_of_ae_map hident hct_map
  have hℓ_cont_P : ContinuousOn (fun θ => ∫ ω, g (X 0 ω) θ ∂P) Θ :=
    continuousOn_expected_moment hX0_aem hg_meas hG_P
      (hae_bd_all.mono fun ω hω => hω 0) (hae_ct_all.mono fun ω hω => hω 0)
  have hℓ_cont : ContinuousOn (expectedLogLik M.density Q) Θ :=
    hℓ_cont_P.congr fun θ hθ => (hℓ_eq θ hθ).symm
  have hℓ_bdd : ∀ θ ∈ Θ, |expectedLogLik M.density Q θ| ≤ ∫ x, G x ∂Q := by
    intro θ hθ
    have hint_θ : Integrable (fun x => Real.log (M.density θ x)) Q :=
      hG_int.mono' (hg_meas θ hθ).aestronglyMeasurable
        (hG_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ hθ)
    unfold expectedLogLik
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_θ.norm hG_int
        (hG_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ hθ))
  obtain ⟨_, _, hU_inm⟩ := uniform_lln_compact hindep hident hΘ_comp hg_meas hG_P hbd_map hct_map
  set U_seq : ℕ → Ω → ℝ := fun n ω =>
    ⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ.1 - ∫ ω', g (X 0 ω') θ.1 ∂P‖
  have hnull_bad : P {ω | ¬ (∀ i : ℕ, ∀ θ ∈ Θ, ‖g (X i ω) θ‖ ≤ G (X i ω))} = 0 :=
    mem_ae_iff.mp hae_bd_all
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin m)) := Θ ∩ {θ | ε ≤ dist θ θ_star}
  have hK_comp : IsCompact K :=
    hΘ_comp.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases Set.eq_empty_or_nonempty K with hK_emp | hK_ne
  · have hempty : ∀ n, {ω : Ω | ε ≤ dist (θ_hat n ω) θ_star} = ∅ := by
      intro n
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hd
      have hmem : θ_hat n ω ∈ K := ⟨hθ_mem n ω, hd⟩
      rw [hK_emp] at hmem
      exact hmem
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  · obtain ⟨θ₁, hθ₁_K, hθ₁_max⟩ :=
      hK_comp.exists_isMaxOn hK_ne (hℓ_cont.mono Set.inter_subset_left)
    have hθ₁_ne : θ₁ ≠ θ_star := by
      intro heq
      have hd : ε ≤ dist θ₁ θ_star := hθ₁_K.2
      rw [heq, dist_self] at hd
      linarith
    have hgap : expectedLogLik M.density Q θ₁ < expectedLogLik M.density Q θ_star :=
      huniq θ₁ hθ₁_K.1 hθ₁_ne
    set η : ℝ := (expectedLogLik M.density Q θ_star - expectedLogLik M.density Q θ₁) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have ht_U := (tendstoInMeasure_iff_norm.mp hU_inm) η hη_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_U
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n _hn1
    have hsub : ∀ᵐ ω ∂P, ω ∈ {ω : Ω | ε ≤ dist (θ_hat n ω) θ_star} → ω ∈
        {ω | ¬ (∀ i : ℕ, ∀ θ ∈ Θ, ‖g (X i ω) θ‖ ≤ G (X i ω))} ∪
        {ω | η ≤ ‖U_seq n ω - 0‖} := by
      filter_upwards [hmax n] with ω hmaxω hω
      by_contra hnot
      rcases not_or.mp hnot with ⟨hgood_ω, hU_lt⟩
      simp only [Set.mem_ofPred_eq, not_not] at hgood_ω
      have hUn_lt : U_seq n ω < η := by
        have h1 : ‖U_seq n ω - 0‖ < η := not_le.mp hU_lt
        rw [sub_zero, Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans_lt h1
      have hbdd_n : BddAbove (Set.range fun θ : Θ =>
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ.1 - ∫ ω', g (X 0 ω') θ.1 ∂P‖) := by
        refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (G (X i ω)) 0) +
            |∫ x, G x ∂Q|, ?_⟩
        rintro _ ⟨θ, rfl⟩
        dsimp only
        rw [hℓ_eq θ.1 θ.2, smul_eq_mul, Real.norm_eq_abs]
        have h1 := abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ.1)
          (expectedLogLik M.density Q θ.1)
        rw [abs_mul] at h1
        have h2 : |∑ i ∈ Finset.range n, g (X i ω) θ.1| ≤
            ∑ i ∈ Finset.range n, max (G (X i ω)) 0 :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [← Real.norm_eq_abs]
            exact (hgood_ω i θ.1 θ.2).trans (le_max_left _ _))
        have h3 : |(n : ℝ)⁻¹| * |∑ i ∈ Finset.range n, g (X i ω) θ.1| ≤
            |(n : ℝ)⁻¹| * ∑ i ∈ Finset.range n, max (G (X i ω)) 0 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have h4 : |expectedLogLik M.density Q θ.1| ≤ |∫ x, G x ∂Q| :=
          (hℓ_bdd θ.1 θ.2).trans (le_abs_self _)
        linarith
      have hpt : ∀ θ : Θ,
          |sampleAvgLogLik M.density X n ω θ.1 - expectedLogLik M.density Q θ.1| < η := by
        intro θ
        have hle := (le_ciSup hbdd_n θ).trans_lt hUn_lt
        rwa [hℓ_eq θ.1 θ.2, smul_eq_mul, Real.norm_eq_abs] at hle
      have hmem_K : θ_hat n ω ∈ K := ⟨hθ_mem n ω, hω⟩
      have hℓ_le : expectedLogLik M.density Q (θ_hat n ω) ≤ expectedLogLik M.density Q θ₁ :=
        hθ₁_max hmem_K
      have h1 := (abs_lt.mp (hpt ⟨θ_hat n ω, hθ_mem n ω⟩)).2
      have h2 := (abs_lt.mp (hpt ⟨θ_star, hθ_star⟩)).1
      have hmax_le : sampleAvgLogLik M.density X n ω θ_star ≤
          sampleAvgLogLik M.density X n ω (θ_hat n ω) :=
        hmaxω hθ_star
      dsimp [η] at h1 h2
      linarith
    calc P {ω : Ω | ε ≤ dist (θ_hat n ω) θ_star}
        ≤ P {ω | ¬ (∀ i : ℕ, ∀ θ ∈ Θ, ‖g (X i ω) θ‖ ≤ G (X i ω))} +
            P {ω | η ≤ ‖U_seq n ω - 0‖} :=
          (measure_mono_ae hsub).trans (measure_union_le _ _)
      _ = P {ω | η ≤ ‖U_seq n ω - 0‖} := by rw [hnull_bad, zero_add]

/-- PSE Theorem 10.8.
Consistency of the Maximum Likelihood Estimator on a compact parameter space `Θ`:
special case of `result_10_18_consistency_pseudo_true_parameter` (correct specification is not
required for the consistency proof). -/
theorem theorem_10_8
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (_hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    TendstoInMeasure P θ_hat atTop (fun _ => θ₀) :=
  result_10_18_consistency_pseudo_true_parameter hindep hident hQ M hΘ_comp hθ₀ hf_pos hcont
    hG_int hG_bd huniq hθ_mem hmax

/-- PSE Result (10.18 consistency for the pseudo-true parameter).
Consistency for a density positive throughout the parameter set on a common conull set.
The empirical maximum condition is imposed almost surely for each sample size. -/
theorem result_10_18_consistency_pseudo_true_parameter_of_nonneg
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star : θ_star ∈ Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ_star →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ_star)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    TendstoInMeasure P θ_hat atTop (fun _ => θ_star) := by
  let M' : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)) :=
    { density := fun θ x => Real.exp (Real.log (M.density θ x))
      density_meas := fun θ =>
        Real.measurable_exp.comp (Real.measurable_log.comp (M.density_meas θ))
      density_nonneg := fun θ x => (Real.exp_pos _).le }
  have hlog : ∀ θ x, Real.log (M'.density θ x) = Real.log (M.density θ x) :=
    fun θ x => Real.log_exp _
  have hℓ : expectedLogLik M'.density Q = expectedLogLik M.density Q := by
    funext θ
    unfold expectedLogLik
    simp only [hlog]
  have hS : ∀ n ω, sampleAvgLogLik M'.density X n ω = sampleAvgLogLik M.density X n ω := by
    intro n ω
    funext θ
    unfold sampleAvgLogLik sampleLogLik
    simp only [hlog]
  refine result_10_18_consistency_pseudo_true_parameter hindep hident hQ M' hΘ_comp hθ_star
    (fun θ x => Real.exp_pos _) ?_ hG_int ?_ ?_ hθ_mem ?_
  · filter_upwards [hpos_Q, hcont] with x hpos hx
    exact hx.congr fun θ hθ => by
      change Real.log (Real.exp (Real.log (M.density θ x))) = Real.log (M.density θ x)
      rw [Real.exp_log (hpos θ hθ)]
  · filter_upwards [hG_bd] with x hx θ hθ
    rw [hlog θ x]
    exact hx θ hθ
  · rw [hℓ]
    exact huniq
  · intro n
    filter_upwards [hmax n] with ω hω
    rw [hS n ω]
    exact hω

/-- PSE Theorem 10.8.
MLE consistency on compact `Θ` when the likelihood is positive throughout `Θ` on a
common conull set under the observation law. -/
theorem theorem_10_8_of_nonneg
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    TendstoInMeasure P θ_hat atTop (fun _ => θ₀) :=
  result_10_18_consistency_pseudo_true_parameter_of_nonneg hindep hident hQ M hΘ_comp hθ₀ hpos_Q hcont
    hG_int hG_bd huniq hθ_mem hmax

/-- PSE Theorem 10.8.
Correctly specified form: with `Q = P_{θ₀}` and point identification
(`θ ∈ Θ`, `θ ≠ θ₀` ⇒ `P_θ ≠ P_{θ₀}`), assumption 5 (`ℓ(θ) < ℓ(θ₀)` for `θ ≠ θ₀`) follows from
`Theorem 10.2`, so it is not assumed. -/
theorem theorem_10_8_of_identification
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure 𝒳} [SigmaFinite μ]
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hQ : P.map (X 0) = parametricMeasure M μ θ₀)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ)
    (hsupp : ∀ θ ∈ Θ, ∀ᵐ x ∂μ, 0 < M.density θ₀ x → 0 < M.density θ x)
    (hpos_Q : ∀ᵐ x ∂(parametricMeasure M μ θ₀), ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂(parametricMeasure M μ θ₀),
      ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G : 𝒳 → ℝ} (hG_int : Integrable G (parametricMeasure M μ θ₀))
    (hG_bd : ∀ᵐ x ∂(parametricMeasure M μ θ₀), ∀ θ ∈ Θ,
      |Real.log (M.density θ x)| ≤ G x)
    (hid : ∀ θ ∈ Θ, θ ≠ θ₀ → parametricMeasure M μ θ ≠ parametricMeasure M μ θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    TendstoInMeasure P θ_hat atTop (fun _ => θ₀) := by
  have hint : ∀ θ ∈ Θ,
      Integrable (fun x => Real.log (M.density θ x)) (parametricMeasure M μ θ₀) :=
    fun θ hθ => hG_int.mono' (Real.measurable_log.comp (M.density_meas θ)).aestronglyMeasurable
      (hG_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ hθ)
  have h2 := theorem_10_2 M hPDF hθ₀ hint hsupp
  exact result_10_18_consistency_pseudo_true_parameter_of_nonneg hindep hident hQ M hΘ_comp hθ₀
    hpos_Q hcont hG_int hG_bd (fun θ hθ hne => (h2.2 θ hθ).mpr (hid θ hθ hne)) hθ_mem hmax

/-! ### Deterministic Mean-Value Linearization Helpers for `Result 10.13` -/

/-- PSE Result (10.13 first-order likelihood expansion).
Bilinear action `fderiv ℝ (fderiv ℝ g) θ u v = uᵀ (hessianMatrix g θ) v`. -/
lemma fderiv_two_eq_dotProduct_hessianMatrix {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (θ u v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ g) θ u v = u.ofLp ⬝ᵥ hessianMatrix g θ *ᵥ v.ofLp := by
  let L := fderiv ℝ (fderiv ℝ g) θ
  have hu : u = ∑ i : Fin m, u.ofLp i • EuclideanSpace.single i 1 := by
    ext j; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin m, v.ofLp j • EuclideanSpace.single j 1 := by
    ext i; simp [Pi.single_apply]
  change L u v = _
  conv_lhs => rw [hu]
  rw [map_sum, _root_.sum_apply]
  simp only [dotProduct, mulVec, hessianMatrix, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, _root_.smul_apply, smul_eq_mul]
  congr 1
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm (v.ofLp j)]

/-- PSE Result (10.13 first-order likelihood expansion).
Additivity of `hessianMatrix` over a finite sum of functions `C²` on an open set `U`. -/
lemma hessianMatrix_finset_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ U)
    (hg : ∀ i ∈ s, ContDiffOn ℝ 2 (g i) U) :
    hessianMatrix (fun u => ∑ i ∈ s, g i u) θ = ∑ i ∈ s, hessianMatrix (g i) θ := by
  have hev_fd1 : fderiv ℝ (fun u => ∑ i ∈ s, g i u) =ᶠ[𝓝 θ]
      fun u => ∑ i ∈ s, fderiv ℝ (g i) u := by
    filter_upwards [hU.mem_nhds hθ] with u hu
    exact (HasFDerivAt.fun_sum fun i hi =>
      ((hg i hi).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num) |>.hasFDerivAt).fderiv
  have hfd2 : HasFDerivAt (fun u => ∑ i ∈ s, fderiv ℝ (g i) u)
      (∑ i ∈ s, fderiv ℝ (fderiv ℝ (g i)) θ) θ :=
    HasFDerivAt.fun_sum fun i hi =>
      (((hg i hi).contDiffAt (hU.mem_nhds hθ)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hfd2_eq := (hfd2.congr_of_eventuallyEq hev_fd1).fderiv
  ext a b
  rw [Matrix.sum_apply]
  dsimp [hessianMatrix]
  rw [hfd2_eq, _root_.sum_apply, _root_.sum_apply]

/-- PSE Result (10.13 first-order likelihood expansion).
Score mean-value linearization bound at a critical point `fderiv ℝ g (θ₀ + d) = 0`:
if `‖hessianMatrix g (θ₀ + t • d) + H‖ ≤ η` along `[0, 1]` for symmetric `H`, then
`‖H d - gradient g θ₀‖ ≤ η * ‖d‖`. -/
lemma score_mvt_bound_at_critical {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_open : IsOpen U)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiffOn ℝ 2 g U)
    {θ₀ d : EuclideanSpace ℝ (Fin m)} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ U)
    (hcrit : fderiv ℝ g (θ₀ + d) = 0)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH_sym : Hᵀ = H)
    {η : ℝ} (hη_nn : 0 ≤ η)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖hessianMatrix g (θ₀ + t • d) + H‖ ≤ η) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H d - gradient g θ₀‖ ≤ η * ‖d‖ := by
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
  let Φ : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun t => fderiv ℝ g (θ₀ + t • d) + t • D (Matrix.toEuclideanCLM (𝕜 := ℝ) H d)
  let Φ' : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun t => fderiv ℝ (fderiv ℝ g) (θ₀ + t • d) d + D (Matrix.toEuclideanCLM (𝕜 := ℝ) H d)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => θ₀ + s • d) d t :=
    fun t => by simpa using ((hasDerivAt_id t).smul_const d).const_add θ₀
  have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hcd : ContDiffAt ℝ 2 g (θ₀ + t • d) := hg.contDiffAt (hU_open.mem_nhds (hseg t ht))
    have hf2 : DifferentiableAt ℝ (fderiv ℝ g) (θ₀ + t • d) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (θ₀ + s • d))
        (fderiv ℝ (fderiv ℝ g) (θ₀ + t • d) d) t :=
      hf2.hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s : ℝ => s • D (Matrix.toEuclideanCLM (𝕜 := ℝ) H d))
        (D (Matrix.toEuclideanCLM (𝕜 := ℝ) H d)) t := by
      simpa using (hasDerivAt_id t).smul_const (D (Matrix.toEuclideanCLM (𝕜 := ℝ) H d))
    exact h1.add h2
  have hΦ'_bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖Φ' t‖ ≤ η * ‖d‖ := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη_nn (norm_nonneg d)) fun u => ?_
    dsimp [Φ', D]
    rw [_root_.add_apply, fderiv_two_eq_dotProduct_hessianMatrix,
      InnerProductSpace.toDual_apply_apply]
    have hHd : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H d, u⟫ = d.ofLp ⬝ᵥ H *ᵥ u.ofLp := by
      have hv : u.ofLp ᵥ* H = H *ᵥ u.ofLp := by
        conv_lhs => rw [← hH_sym]
        exact Matrix.vecMul_transpose H u.ofLp
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM, dotProduct_mulVec, hv, dotProduct_comm]
    rw [hHd]
    have hcomb : d.ofLp ⬝ᵥ hessianMatrix g (θ₀ + t • d) *ᵥ u.ofLp + d.ofLp ⬝ᵥ H *ᵥ u.ofLp =
        ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + H) u⟫ := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, Matrix.inner_toEuclideanCLM]
    simpa only [Real.norm_eq_abs, hcomb] using
      calc |⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + H) u⟫|
          ≤ ‖d‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + H) u‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖d‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g (θ₀ + t • d) + H)‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) _).le_opNorm u) (norm_nonneg d)
        _ = ‖hessianMatrix g (θ₀ + t • d) + H‖ * ‖d‖ * ‖u‖ := by
            rw [Matrix.cstar_norm_def]; ring
        _ ≤ η * ‖d‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hbd t ht_Icc) (norm_nonneg d)) (norm_nonneg u)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hΦ_deriv t ht).hasDerivWithinAt) hΦ'_bd
  have hΦ0 : Φ 0 = D (gradient g θ₀) := by
    dsimp [Φ, D, gradient]
    rw [zero_smul, add_zero, zero_smul, add_zero, (InnerProductSpace.toDual ℝ _).apply_symm_apply]
  have hΦ1 : Φ 1 = D (Matrix.toEuclideanCLM (𝕜 := ℝ) H d) := by
    dsimp [Φ]
    rw [one_smul, hcrit, zero_add, one_smul]
  rw [hΦ1, hΦ0, ← map_sub, D.norm_map] at hmvt
  exact hmvt

/-- PSE Result (10.13 first-order likelihood expansion).
Uniform positive Rayleigh coercivity `c * ‖w‖ ≤ ‖H w‖` (`c > 0`) for positive definite `H`. -/
lemma posDef_coercive {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : EuclideanSpace ℝ (Fin m),
      c * ‖w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H w‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_lt_one, fun w => ?_⟩
    have hw0 : w = 0 := Subsingleton.elim _ _
    subst hw0; simp
  · let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp [S]⟩
    let q : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun u => ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) H u⟫
    have hq_eq : ∀ u : EuclideanSpace ℝ (Fin m), q u = u.ofLp ⬝ᵥ H *ᵥ u.ofLp :=
      fun u => Matrix.inner_toEuclideanCLM H u u
    have hq_cont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) H).continuous
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have : u₀ = 0 := by ext i; exact congrFun h0 i
      rw [this, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    have hc_pos : 0 < q u₀ := by rw [hq_eq]; exact hH.dotProduct_mulVec_pos hu₀_ne
    refine ⟨q u₀, hc_pos, fun w => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
      have hu_mem : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hmin : q u₀ ≤ q u := hu₀_min hu_mem
      have hqu : q u = (‖w‖ ^ 2)⁻¹ * q w := by
        dsimp [q, u]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hw_pos.ne']
      rw [hqu] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖w‖)
      have hrhs : (‖w‖ ^ 2)⁻¹ * q w * ‖w‖ ^ 2 = q w := by field_simp [hw_pos.ne']
      rw [hrhs] at hmul
      have hcs : q w ≤ ‖w‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H w‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hprod : (q u₀ * ‖w‖) * ‖w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H w‖ * ‖w‖ := by
        nlinarith [hmul, hcs]
      exact le_of_mul_le_mul_right hprod hw_pos

/-! ### Classical First-Order Likelihood Expansion and Normal Approximation (`Result 10.13`) -/

/-- PSE Result (10.13 first-order likelihood expansion).
First-order score expansion of a consistent maximizer `θ_hat →_p θ₀` under `C²` log-likelihood
on `ball θ₀ r` (`r > 0`, NO `C³` third-derivative assumption needed): if `θ₀ ∈ interior Θ`,
`log ∘ f θ₀ ∈ L¹(Q)`, `obsScore f θ₀ ∈ L²(Q)` has mean `0`, `H = expectedHessian f Q θ₀` is
positive definite, and `‖∇² log f(θ, x)‖ ≤ G(x)` on `ball θ₀ r` with `G ∈ L¹(Q)`, then
`√n • (θ_hat_n - θ₀) - H⁻¹ (n^{-1/2} • ∑_{i<n} s(θ₀, X_i)) →_p 0`. -/
theorem result_10_13_first_order_likelihood_expansion
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (hθ₀_int : θ₀ ∈ interior Θ) {r : ℝ} (hr : 0 < r)
    (_hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r, 0 < M.density θ x)
    (hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q)
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hs_zero : (∫ x, obsScore M.density θ₀ x ∂Q) = 0)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ₀))
    (hmax : ∀ n ω, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    let H := expectedHessian M.density Q θ₀
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹
            ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, obsScore M.density θ₀ (X i ω)))
      atTop (fun _ => (0 : EuclideanSpace ℝ (Fin m))) := by
  intro H
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  -- Shrunk open ball `ball θ₀ r₁ ⊆ interior Θ ∩ ball θ₀ r` and compact closed ball `B₀`:
  obtain ⟨r_int, hr_int_pos, hr_int_sub⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hθ₀_int)
  set r₁ : ℝ := min r r_int
  have hr₁_pos : 0 < r₁ := lt_min hr hr_int_pos
  set r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  set B₀ : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall θ₀ r₀
  have hB₀_sub_r : B₀ ⊆ Metric.ball θ₀ r := fun θ hθ =>
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hθ).trans_lt
      ((half_lt_self hr₁_pos).trans_le (min_le_left _ _)))
  have hB₀_sub_int : Metric.ball θ₀ r₁ ⊆ interior Θ := fun θ hθ =>
    hr_int_sub (Metric.ball_subset_ball (min_le_right _ _) hθ)
  -- Population expected Hessian at `θ₀`:
  have hs_norm_int : Integrable (fun x => ‖obsScore M.density θ₀ x‖) Q :=
    (hs_L2.integrable one_le_two).norm
  have hH_eq_int : H = -Matrix.of (fun a b =>
      ∫ x, hessianMatrix (fun u => Real.log (M.density u x)) θ₀ a b ∂Q) :=
    result_10_7_expected_single_observation M hr hlog_int hs_norm_int hC2 hG_int hG_bd
  have hH_sym : Hᵀ = H := by
    have hh := hH_pos.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hHdet_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne'
  have hH_inv_mul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet_unit
  -- Entrywise Hessian ULLN on `B₀`:
  let g_H : Fin m → Fin m → EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ :=
    fun a b θ x => -logHessianMod M.density θ x a b
  have hgH_meas : ∀ a b : Fin m, ∀ θ ∈ B₀, Measurable (g_H a b θ) :=
    fun a b θ _ => (measurable_logHessianMod_entry M.density_meas θ a b).neg
  have hgH_cont : ∀ a b : Fin m, ∀ᵐ x ∂Q, ContinuousOn (fun θ => g_H a b θ x) B₀ := by
    intro a b
    filter_upwards [hC2] with x hx
    have hcont_r : ContinuousOn
        (fun θ => -hessianMatrix (fun u => Real.log (M.density u x)) θ a b) (Metric.ball θ₀ r) := by
      have hf2_cont : ContinuousOn
          (fderiv ℝ (fderiv ℝ (fun u => Real.log (M.density u x)))) (Metric.ball θ₀ r) :=
        fun w hw =>
          ((((hx.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).fderiv_right (m := 1)
            (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
      let ev_ab : (EuclideanSpace ℝ (Fin m) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
          (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single a 1))
      exact (ev_ab.continuous.comp_continuousOn hf2_cont).neg
    refine (hcont_r.mono hB₀_sub_r).congr fun θ hθ => ?_
    dsimp [g_H]
    rw [logHessianMod_eq_hessianMatrix Metric.isOpen_ball (hB₀_sub_r hθ) hx]
  have hgH_bd : ∀ a b : Fin m, ∀ᵐ x ∂Q, ∀ θ ∈ B₀, |g_H a b θ x| ≤ max (G x) 0 := by
    intro a b
    filter_upwards [hC2, hG_bd] with x hxC2 hxG θ hθ
    dsimp [g_H]
    rw [abs_neg, logHessianMod_eq_hessianMatrix Metric.isOpen_ball (hB₀_sub_r hθ) hxC2]
    exact (entry_abs_le_opNorm _ a b).trans ((hxG θ (hB₀_sub_r hθ)).trans (le_max_left _ _))
  have hGmax_int : Integrable (fun x => max (G x) 0) Q := hG_int.sup (integrable_const 0)
  have hULLN_ab : ∀ a b : Fin m,
      ContinuousOn (fun θ => ∫ x, g_H a b θ x ∂Q) B₀ ∧
      TendstoInMeasure P
        (fun (n : ℕ) ω => ⨆ θ : B₀,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b θ.1 (X i ω) - ∫ x, g_H a b θ.1 x ∂Q|)
        atTop (fun _ => (0 : ℝ)) := by
    intro a b
    obtain ⟨hc, hu, _⟩ := tendstoInMeasure_plugin_closedBall hindep hident hQ hr₀_pos
      (hgH_meas a b) (hgH_cont a b) hGmax_int (hgH_bd a b) hθ_consist
    exact ⟨hc, hu⟩
  let H_entry : Fin m → Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun a b θ => ∫ x, g_H a b θ x ∂Q
  have hH_entry_θ₀ : ∀ a b : Fin m, H_entry a b θ₀ = H a b := by
    intro a b
    have hae_θ₀ : g_H a b θ₀ =ᵐ[Q]
        fun x => -hessianMatrix (fun u => Real.log (M.density u x)) θ₀ a b := by
      filter_upwards [hC2] with x hx
      dsimp [g_H]
      rw [logHessianMod_eq_hessianMatrix Metric.isOpen_ball (Metric.mem_ball_self hr) hx]
    dsimp [H_entry]
    rw [integral_congr_ae hae_θ₀, integral_neg, hH_eq_int]
    simp [hessianMatrix]
  let U_ab : Fin m → Fin m → ℕ → Ω → ℝ := fun a b n ω =>
    ⨆ θ : B₀, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b θ.1 (X i ω) - H_entry a b θ.1|
  let U_tot : ℕ → Ω → ℝ := fun n ω => ∑ p : Fin m × Fin m, |U_ab p.1 p.2 n ω|
  have hU_tot_tail : ∀ δ > 0, Tendsto (fun n => P {ω | δ ≤ U_tot n ω}) atTop (𝓝 0) := by
    intro δ hδ
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hempty : ∀ n, {ω : Ω | δ ≤ U_tot n ω} = ∅ := by
        intro n; ext ω; simp [U_tot]; linarith
      simp only [hempty, measure_empty]
      exact tendsto_const_nhds
    · have hm2 : (0 : ℝ) < (m : ℝ) * (m : ℝ) := by positivity
      let γ : ℝ := δ / ((m : ℝ) * (m : ℝ))
      have hγ : 0 < γ := div_pos hδ hm2
      have hsum : Tendsto (fun n => ∑ p : Fin m × Fin m,
          P {ω | γ ≤ |U_ab p.1 p.2 n ω|}) atTop (𝓝 0) := by
        have h0 : (0 : ℝ≥0∞) = ∑ _p : Fin m × Fin m, (0 : ℝ≥0∞) := by simp
        rw [h0]
        refine tendsto_finsetSum Finset.univ fun p _ => ?_
        simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp (hULLN_ab p.1 p.2).2) γ hγ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) fun n => ?_
      refine (measure_mono fun ω hω => ?_).trans
        (measure_iUnion_fintype_le P (fun p : Fin m × Fin m => {ω | γ ≤ |U_ab p.1 p.2 n ω|}))
      rw [Set.mem_iUnion]
      by_contra hnot
      have hall : ∀ p : Fin m × Fin m, |U_ab p.1 p.2 n ω| < γ :=
        fun p => not_le.mp fun hp => hnot ⟨p, hp⟩
      have : Nonempty (Fin m × Fin m) :=
        ⟨(⟨0, hm_pos⟩, ⟨0, hm_pos⟩)⟩
      have hlt : U_tot n ω < ∑ _p : Fin m × Fin m, γ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hall p
      have hrhs : (∑ _p : Fin m × Fin m, γ) = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Nat.cast_mul, nsmul_eq_mul, γ]
        field_simp [hm2.ne']
      have hge : δ ≤ U_tot n ω := hω
      linarith
  -- Continuity of `θ ↦ ∑ a, ∑ b, |H_entry a b θ - H a b|` at `θ₀`:
  let H_dev : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun θ => ∑ a : Fin m, ∑ b : Fin m, |H_entry a b θ - H a b|
  have hH_dev_cont : ContinuousAt H_dev θ₀ := by
    have hc_on : ContinuousOn H_dev B₀ :=
      continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ =>
          ((hULLN_ab a b).1.sub continuousOn_const).abs
    exact hc_on.continuousAt (Metric.closedBall_mem_nhds θ₀ hr₀_pos)
  have hH_dev_θ₀ : H_dev θ₀ = 0 := by simp [H_dev, hH_entry_θ₀]
  -- Score CLT tightness `S'_n = O_p(1)` via `scoreMod`:
  let Y_obs : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => scoreMod M.density θ₀ (X i ω)
  have hY_meas : Measurable (scoreMod M.density θ₀) := measurable_scoreMod M.density_meas θ₀
  have hY_indep : iIndepFun Y_obs P := hindep.comp (fun _ => scoreMod M.density θ₀) (fun _ => hY_meas)
  have hY_ident : ∀ i, IdentDistrib (Y_obs i) (Y_obs 0) P P :=
    fun i => (hident i).comp hY_meas
  have hs_mod_ae_Q : scoreMod M.density θ₀ =ᵐ[Q] obsScore M.density θ₀ := by
    filter_upwards [hC2] with x hx
    exact scoreMod_eq_obsScore
      ((hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
        (by norm_num))
  have hs_mod_ae_map : scoreMod M.density θ₀ =ᵐ[P.map (X 0)] obsScore M.density θ₀ := by
    rwa [hQ]
  have hs_mod_all : ∀ᵐ ω ∂P, ∀ i : ℕ,
      scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω) :=
    ae_forall_iid_of_ae_map hident hs_mod_ae_map
  have hY_L2 : MemLp (Y_obs 0) 2 P := by
    have hQ_L2 : MemLp (scoreMod M.density θ₀) 2 (P.map (X 0)) := by
      rw [hQ]; exact hs_L2.ae_eq hs_mod_ae_Q.symm
    exact (memLp_map_measure_iff hY_meas.aestronglyMeasurable hX0_aem).mp hQ_L2
  have hY_mean : (∫ ω, Y_obs 0 ω ∂P) = 0 := by
    have hmap_int := integral_map hX0_aem hY_meas.aestronglyMeasurable
    rw [← hmap_int, hQ, integral_congr_ae hs_mod_ae_Q, hs_zero]
  let P_score : Measure (EuclideanSpace ℝ (Fin m)) :=
    multivariateGaussian 0 (covMatrix (Y_obs 0) P)
  have hS_law : HasLaw (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (multivariateGaussian 0 (covMatrix (Y_obs 0) P)) P_score :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let S'_n : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y_obs i ω
  have hS'_clt : TendstoInDistribution S'_n atTop id (fun _ => P) P_score := by
    have hraw := theorem_8_5 hY_indep hY_ident hY_L2 hS_law
    refine hraw.congr (fun n => ae_of_all P fun ω => ?_) (EventuallyEq.refl _ _)
    change (Real.sqrt (n : ℝ))⁻¹ • (∑ j ∈ Finset.range n, Y_obs j ω - n • ∫ x, Y_obs 0 x ∂P) = _
    rw [hY_mean, smul_zero, sub_zero]
  have hS'_Op1 : BoundedInProbability (fun _ => P) S'_n atTop 1 :=
    result_8_14_distributional_convergence_implies hS'_clt
  -- Almost-sure good sample event for `C²`, `G`-bound, and `scoreMod = obsScore`:
  have hC2_map : ∀ᵐ x ∂(P.map (X 0)),
      ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r) := by rwa [hQ]
  have hG_map : ∀ᵐ x ∂(P.map (X 0)),
      ∀ θ ∈ Metric.ball θ₀ r, ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x := by
    rwa [hQ]
  have hgood_ae : ∀ᵐ ω ∂P,
      (∀ i : ℕ, ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ₀ r)) ∧
      (∀ i : ℕ, ∀ θ ∈ Metric.ball θ₀ r,
        ‖hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ‖ ≤ G (X i ω)) ∧
      (∀ i : ℕ, scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω)) :=
    (ae_forall_iid_of_ae_map hident hC2_map).and
      ((ae_forall_iid_of_ae_map hident hG_map).and hs_mod_all)
  have hH_entry_bdd : ∀ a b : Fin m, ∀ θ ∈ B₀, |H_entry a b θ| ≤ ∫ x, max (G x) 0 ∂Q := by
    intro a b θ hθ
    have hint_ab : Integrable (g_H a b θ) Q :=
      hGmax_int.mono' (hgH_meas a b θ hθ).aestronglyMeasurable
        ((hgH_bd a b).mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ hθ)
    dsimp [H_entry]
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_ab.norm hGmax_int
        ((hgH_bd a b).mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ hθ))
  -- Deterministic score linearization bound on good events:
  set W_n : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀)
  let L_Hinv : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹
  have h_lin : ∀ {η : ℝ}, 0 < η →
      ∃ r_η > 0, r_η ≤ r₀ ∧
        ∀ (n : ℕ) (ω : Ω),
          1 ≤ n →
          (∀ i : ℕ, ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ₀ r)) →
          (∀ i : ℕ, ∀ θ ∈ Metric.ball θ₀ r,
            ‖hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ‖ ≤ G (X i ω)) →
          (∀ i : ℕ, scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω)) →
          dist (θ_hat n ω) θ₀ < r_η →
          U_tot n ω < η / 2 →
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω) - S'_n n ω‖ ≤ η * ‖W_n n ω‖ := by
    intro η hη
    obtain ⟨δ_H, hδ_H_pos, hδ_H⟩ := Metric.continuousAt_iff.mp hH_dev_cont (η / 2) (half_pos hη)
    set r_η : ℝ := min r₀ δ_H
    have hr_η_pos : 0 < r_η := lt_min hr₀_pos hδ_H_pos
    refine ⟨r_η, hr_η_pos, min_le_left _ _, ?_⟩
    intro n ω hn1 hC2_ω hG_ω hsm_ω hdist_ω hUtot_ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    -- Critical point `fderiv ℝ (sampleLogLik M.density X n ω) (θ_hat n ω) = 0`:
    have hθ_r₁ : θ_hat n ω ∈ Metric.ball θ₀ r₁ :=
      Metric.mem_ball.mpr (hdist_ω.trans_le ((min_le_left _ _).trans (half_lt_self hr₁_pos).le))
    have hθ_int : θ_hat n ω ∈ interior Θ := hB₀_sub_int hθ_r₁
    have hmax_log : IsMaxOn (sampleLogLik M.density X n ω) Θ (θ_hat n ω) := by
      intro θ hθ
      have hm := hmax n ω hθ
      dsimp [sampleAvgLogLik] at hm
      exact le_of_mul_le_mul_left hm (inv_pos.mpr hn_pos)
    have hℓn_C2 : ContDiffOn ℝ 2 (sampleLogLik M.density X n ω) (Metric.ball θ₀ r) :=
      ContDiffOn.sum fun i _ => hC2_ω i
    have hθ_r : θ_hat n ω ∈ Metric.ball θ₀ r :=
      Metric.ball_subset_ball (min_le_left _ _) hθ_r₁
    have hℓn_diff : DifferentiableAt ℝ (sampleLogLik M.density X n ω) (θ_hat n ω) :=
      (hℓn_C2.contDiffAt (Metric.isOpen_ball.mem_nhds hθ_r)).differentiableAt (by norm_num)
    have hcrit : fderiv ℝ (sampleLogLik M.density X n ω) (θ_hat n ω) = 0 :=
      result_10_7_score_at_interior_maximum hθ_int hmax_log hℓn_diff.hasFDerivAt
    set d : EuclideanSpace ℝ (Fin m) := θ_hat n ω - θ₀
    have hseg_rη : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ r_η := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : θ₀ + t • d - θ₀ = t • d := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      have hd_lt : ‖d‖ < r_η := by simpa [d, dist_eq_norm] using hdist_ω
      calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
        _ = ‖d‖ := one_mul _
        _ < r_η := hd_lt
    have hseg_B₀ : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ B₀ := fun t ht =>
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hseg_rη t ht)).le.trans (min_le_left _ _))
    have hseg_r : ∀ t ∈ Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ r :=
      fun t ht => hB₀_sub_r (hseg_B₀ t ht)
    have hcrit' : fderiv ℝ (sampleLogLik M.density X n ω) (θ₀ + d) = 0 := by
      have hadd : θ₀ + d = θ_hat n ω := by simp [d]
      rwa [hadd]
    have hnH_sym : ((n : ℝ) • H)ᵀ = (n : ℝ) • H := by rw [transpose_smul, hH_sym]
    have hmvt := score_mvt_bound_at_critical Metric.isOpen_ball hℓn_C2 hseg_r hcrit'
      hnH_sym (η := (n : ℝ) * η) (by positivity) (fun t ht => ?_)
    · have hgrad_sum : gradient (sampleLogLik M.density X n ω) θ₀ =
          ∑ i ∈ Finset.range n, Y_obs i ω := by
        have hfd_sum : HasFDerivAt (sampleLogLik M.density X n ω)
            (∑ i ∈ Finset.range n, fderiv ℝ (fun u => Real.log (M.density u (X i ω))) θ₀) θ₀ :=
          HasFDerivAt.fun_sum fun i _ =>
            ((hC2_ω i).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
              (by norm_num) |>.hasFDerivAt
        rw [gradient, hfd_sum.fderiv, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [Y_obs]
        rw [hsm_ω i]
        rfl
      rw [hgrad_sum] at hmvt
      have hscale_lhs :
          (Real.sqrt (n : ℝ))⁻¹ •
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((n : ℝ) • H) d -
              ∑ i ∈ Finset.range n, Y_obs i ω) =
            Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω) - S'_n n ω := by
        rw [smul_sub]
        congr 1
        ext j
        change (Real.sqrt (n : ℝ))⁻¹ * ((((n : ℝ) • H) *ᵥ d.ofLp) j) =
          ((H *ᵥ (Real.sqrt (n : ℝ) • d).ofLp) j)
        rw [Matrix.smul_mulVec, show (Real.sqrt (n : ℝ) • d).ofLp = Real.sqrt (n : ℝ) • d.ofLp from rfl,
          Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        congr 1
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)
            = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
          _ = ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by ring
          _ = Real.sqrt (n : ℝ) := by rw [inv_mul_cancel₀ hsq_pos.ne', one_mul]
      have hmul_inv := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hsq_pos.le)
      rw [← Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), ← norm_smul, hscale_lhs] at hmul_inv
      refine hmul_inv.trans_eq ?_
      dsimp [W_n, d]
      rw [abs_of_pos (inv_pos.mpr hsq_pos), norm_smul, Real.norm_of_nonneg hsq_pos.le]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * η * ‖θ_hat n ω - θ₀‖)
          = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) *
              (η * ‖θ_hat n ω - θ₀‖) := by rw [hsq]; ring
        _ = η * (Real.sqrt (n : ℝ) * ‖θ_hat n ω - θ₀‖) := by
              rw [inv_mul_cancel_left₀ hsq_pos.ne']; ring
    · set θ_t := θ₀ + t • d
      have hθ_B₀ : θ_t ∈ B₀ := hseg_B₀ t ht
      have hθ_r' : θ_t ∈ Metric.ball θ₀ r := hseg_r t ht
      have hmat : hessianMatrix (sampleLogLik M.density X n ω) θ_t + (n : ℝ) • H =
          (n : ℝ) • ((n : ℝ)⁻¹ • hessianMatrix (sampleLogLik M.density X n ω) θ_t + H) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      rw [hmat, norm_smul, Real.norm_of_nonneg hn_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      refine (opNorm_le_sum_abs _).trans ?_
      have hhess_sum : hessianMatrix (sampleLogLik M.density X n ω) θ_t =
          ∑ i ∈ Finset.range n, hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ_t :=
        hessianMatrix_finset_sum (Finset.range n) _ Metric.isOpen_ball hθ_r'
          (fun i _ => hC2_ω i)
      have hpt_ab : ∀ a b : Fin m,
          |((n : ℝ)⁻¹ • hessianMatrix (sampleLogLik M.density X n ω) θ_t + H) a b| ≤
            |U_ab a b n ω| + |H_entry a b θ_t - H a b| := by
        intro a b
        rw [hhess_sum]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        have hmod_eq : ∀ i ∈ Finset.range n,
            hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ_t a b =
              -g_H a b θ_t (X i ω) := by
          intro i _
          dsimp [g_H]
          rw [neg_neg, logHessianMod_eq_hessianMatrix Metric.isOpen_ball hθ_r' (hC2_ω i)]
        rw [Finset.sum_congr rfl hmod_eq, Finset.sum_neg_distrib]
        have hsplit : (n : ℝ)⁻¹ * -∑ i ∈ Finset.range n, g_H a b θ_t (X i ω) + H a b =
            -(((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b θ_t (X i ω)) - H_entry a b θ_t) -
              (H_entry a b θ_t - H a b) := by ring
        rw [hsplit]
        have h1 : |-(((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b θ_t (X i ω)) - H_entry a b θ_t) -
            (H_entry a b θ_t - H a b)| ≤
            |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b θ_t (X i ω)) - H_entry a b θ_t| +
            |H_entry a b θ_t - H a b| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
        have hbdd_ab : BddAbove (Set.range fun u : B₀ =>
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b u.1 (X i ω) - H_entry a b u.1|) := by
          refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (G (X i ω)) 0) +
              |∫ x, max (G x) 0 ∂Q|, ?_⟩
          rintro _ ⟨u, rfl⟩
          have hs1 := abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b u.1 (X i ω))
            (H_entry a b u.1)
          rw [abs_mul] at hs1
          have hs2 : |∑ i ∈ Finset.range n, g_H a b u.1 (X i ω)| ≤
              ∑ i ∈ Finset.range n, max (G (X i ω)) 0 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
              dsimp [g_H]
              rw [abs_neg, logHessianMod_eq_hessianMatrix Metric.isOpen_ball (hB₀_sub_r u.2) (hC2_ω i)]
              exact (entry_abs_le_opNorm _ a b).trans
                ((hG_ω i u.1 (hB₀_sub_r u.2)).trans (le_max_left _ _)))
          have hs3 : |(n : ℝ)⁻¹| * |∑ i ∈ Finset.range n, g_H a b u.1 (X i ω)| ≤
              |(n : ℝ)⁻¹| * ∑ i ∈ Finset.range n, max (G (X i ω)) 0 :=
            mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)
          have hs4 : |H_entry a b u.1| ≤ |∫ x, max (G x) 0 ∂Q| :=
            (hH_entry_bdd a b u.1 u.2).trans (le_abs_self _)
          dsimp only
          linarith
        have hsup_le :
            |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_H a b θ_t (X i ω)) - H_entry a b θ_t| ≤
              |U_ab a b n ω| :=
          (le_ciSup hbdd_ab ⟨θ_t, hθ_B₀⟩).trans (le_abs_self _)
        exact h1.trans (add_le_add hsup_le le_rfl)
      have hsum_le : (∑ a : Fin m, ∑ b : Fin m,
          |((n : ℝ)⁻¹ • hessianMatrix (sampleLogLik M.density X n ω) θ_t + H) a b|) ≤
          U_tot n ω + H_dev θ_t := by
        have h1 : (∑ a : Fin m, ∑ b : Fin m,
            |((n : ℝ)⁻¹ • hessianMatrix (sampleLogLik M.density X n ω) θ_t + H) a b|) ≤
            ∑ a : Fin m, ∑ b : Fin m, (|U_ab a b n ω| + |H_entry a b θ_t - H a b|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt_ab a b
        have h2 : (∑ a : Fin m, ∑ b : Fin m, (|U_ab a b n ω| + |H_entry a b θ_t - H a b|)) =
            (∑ a : Fin m, ∑ b : Fin m, |U_ab a b n ω|) + H_dev θ_t := by
          simp only [H_dev, Finset.sum_add_distrib]
        have h3 : (∑ a : Fin m, ∑ b : Fin m, |U_ab a b n ω|) = U_tot n ω :=
          (Fintype.sum_prod_type (fun p : Fin m × Fin m => |U_ab p.1 p.2 n ω|)).symm
        linarith
      have hHdev_lt : H_dev θ_t < η / 2 := by
        have hd_δ : dist θ_t θ₀ < δ_H :=
          (Metric.mem_ball.mp (hseg_rη t ht)).trans_le (min_le_right _ _)
        have hd := hδ_H hd_δ
        rw [hH_dev_θ₀, Real.dist_eq, sub_zero,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hd
        exact hd
      linarith
  -- Coercivity of `H` + tightness of `S'_n` => `W_n - L_Hinv S_n →_p 0`:
  obtain ⟨c_H, hc_H_pos, hc_H_coercive⟩ := posDef_coercive hH_pos
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ_prob hδ_prob
  set δ_q : ℝ≥0∞ := min 1 (δ_prob / 4)
  have hδ_q_pos : 0 < δ_q := lt_min zero_lt_one (ENNReal.div_pos hδ_prob.ne' (by norm_num))
  have hδ_q_top : δ_q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hδ_real_pos : 0 < δ_q.toReal := ENNReal.toReal_pos hδ_q_pos.ne' hδ_q_top
  obtain ⟨M₀, _hM₀_nn, hM₀_ls⟩ := hS'_Op1 δ_q.toReal hδ_real_pos
  have hM₀_ev : ∀ᶠ (n : ℕ) in atTop,
      P {ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S'_n n ω‖} ≤ δ_prob / 2 := by
    have hlt_half : ENNReal.ofReal δ_q.toReal < δ_prob / 2 := by
      rw [ENNReal.ofReal_toReal hδ_q_top]
      by_cases htop : δ_prob = ∞
      · refine (min_le_left 1 (δ_prob / 4)).trans_lt ?_
        rw [htop, ENNReal.top_div_of_ne_top (by norm_num)]
        exact ENNReal.one_lt_top
      · refine (min_le_right 1 (δ_prob / 4)).trans_lt ?_
        have hhalf_pos : 0 < δ_prob / 2 := ENNReal.half_pos hδ_prob.ne'
        have hhalf_top : δ_prob / 2 ≠ ∞ := ENNReal.div_ne_top htop (by norm_num)
        have h4_eq : δ_prob / 4 = (δ_prob / 2) / 2 := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
          congr 1
          rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        rw [h4_eq]
        exact ENNReal.half_lt_self hhalf_pos.ne' hhalf_top
    exact (eventually_lt_of_limsup_lt (hM₀_ls.trans_lt hlt_half)).mono fun _ h => h.le
  set M_bd : ℝ := max M₀ 1
  have hM_bd_pos : 0 < M_bd := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set η₁ : ℝ := min 1 (c_H / 2)
  have hη₁_pos : 0 < η₁ := lt_min zero_lt_one (half_pos hc_H_pos)
  obtain ⟨r_a, hr_a_pos, _, hlin₁⟩ := h_lin hη₁_pos
  set K_inv : ℝ := max ‖L_Hinv‖ 1
  have hK_inv_pos : 0 < K_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set η₂ : ℝ := min 1 ((ε / 2) / (K_inv * ((2 / c_H) * M_bd)))
  have hη₂_pos : 0 < η₂ := lt_min zero_lt_one (by positivity)
  obtain ⟨r_b, hr_b_pos, _, hlin₂⟩ := h_lin hη₂_pos
  set r_min : ℝ := min r_a r_b
  have hr_min_pos : 0 < r_min := lt_min hr_a_pos hr_b_pos
  set η_min : ℝ := min η₁ η₂
  have hη_min_pos : 0 < η_min := lt_min hη₁_pos hη₂_pos
  have ht_θ := (tendstoInMeasure_iff_dist.mp hθ_consist) r_min hr_min_pos
  have ht_U := hU_tot_tail (η_min / 2) (half_pos hη_min_pos)
  have ht_sum : Tendsto (fun n =>
      P {ω | r_min ≤ dist (θ_hat n ω) θ₀} + P {ω | η_min / 2 ≤ U_tot n ω}) atTop (𝓝 0) := by
    simpa using ht_θ.add ht_U
  have hev_small : ∀ᶠ n in atTop,
      P {ω | r_min ≤ dist (θ_hat n ω) θ₀} + P {ω | η_min / 2 ≤ U_tot n ω} ≤ δ_prob / 2 :=
    ht_sum.eventually (Iic_mem_nhds (ENNReal.half_pos hδ_prob.ne'))
  have hnull_bad : P {ω | ¬ (
      (∀ i : ℕ, ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ₀ r)) ∧
      (∀ i : ℕ, ∀ θ ∈ Metric.ball θ₀ r,
        ‖hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ‖ ≤ G (X i ω)) ∧
      (∀ i : ℕ, scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω)))} = 0 :=
    mem_ae_iff.mp hgood_ae
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hev_small.and (hM₀_ev.and (eventually_ge_atTop (1 : ℕ))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsm_n, hM₀_n, hn1⟩ := hN n hn
  have hsub_set :
      {ω : Ω | ε ≤ ‖(W_n n ω -
        L_Hinv ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, obsScore M.density θ₀ (X i ω))) - 0‖} ⊆
      {ω | ¬ (
        (∀ i : ℕ, ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ₀ r)) ∧
        (∀ i : ℕ, ∀ θ ∈ Metric.ball θ₀ r,
          ‖hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ‖ ≤ G (X i ω)) ∧
        (∀ i : ℕ, scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω)))} ∪
      ({ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S'_n n ω‖} ∪
        ({ω | r_min ≤ dist (θ_hat n ω) θ₀} ∪ {ω | η_min / 2 ≤ U_tot n ω})) := by
    intro ω hω
    by_contra hnot
    rcases not_or.mp hnot with ⟨hgood_ω, hrest1⟩
    rcases not_or.mp hrest1 with ⟨hS_le, hrest2⟩
    rcases not_or.mp hrest2 with ⟨hdist_lt, hU_lt⟩
    simp only [Set.mem_ofPred_eq, not_not] at hgood_ω
    obtain ⟨hC2_ω, hG_ω, hsm_ω⟩ := hgood_ω
    have hd_rmin : dist (θ_hat n ω) θ₀ < r_min := not_le.mp hdist_lt
    have hU_ηmin : U_tot n ω < η_min / 2 := not_le.mp hU_lt
    have hS_norm_le : ‖S'_n n ω‖ ≤ M_bd := by
      have h1 : ‖S'_n n ω‖ ≤ M₀ := by
        have h : ‖S'_n n ω‖ ≤ M₀ * |(1 : ℕ → ℝ) n| := not_lt.mp hS_le
        simpa using h
      exact h1.trans (le_max_left _ _)
    have hS'_eq_S : S'_n n ω =
        (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, obsScore M.density θ₀ (X i ω) := by
      dsimp [S'_n, Y_obs]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hsm_ω i
    have hb1 := hlin₁ n ω hn1 hC2_ω hG_ω hsm_ω
      (hd_rmin.trans_le (min_le_left _ _))
      (hU_ηmin.trans_le (by linarith [min_le_left η₁ η₂]))
    have hW_le : ‖W_n n ω‖ ≤ (2 / c_H) * M_bd := by
      have hco := hc_H_coercive (W_n n ω)
      have htri : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω)‖ ≤
          ‖S'_n n ω‖ + η₁ * ‖W_n n ω‖ := by
        have h' := norm_le_insert' (Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω)) (S'_n n ω)
        linarith [hb1]
      have hη₁_c : η₁ ≤ c_H / 2 := min_le_right _ _
      have hmul_η : η₁ * ‖W_n n ω‖ ≤ (c_H / 2) * ‖W_n n ω‖ :=
        mul_le_mul_of_nonneg_right hη₁_c (norm_nonneg _)
      have h2M : ‖W_n n ω‖ * c_H ≤ 2 * M_bd := by linarith
      calc ‖W_n n ω‖ = (‖W_n n ω‖ * c_H) / c_H := by field_simp [hc_H_pos.ne']
        _ ≤ (2 * M_bd) / c_H := div_le_div_of_nonneg_right h2M hc_H_pos.le
        _ = (2 / c_H) * M_bd := by ring
    have hb2 := hlin₂ n ω hn1 hC2_ω hG_ω hsm_ω
      (hd_rmin.trans_le (min_le_right _ _))
      (hU_ηmin.trans_le (by linarith [min_le_right η₁ η₂]))
    have hident_inv : W_n n ω - L_Hinv (S'_n n ω) =
        L_Hinv (Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω) - S'_n n ω) := by
      rw [map_sub]
      congr 1
      ext j
      change (W_n n ω).ofLp j = (H⁻¹ *ᵥ (H *ᵥ (W_n n ω).ofLp)) j
      rw [Matrix.mulVec_mulVec, hH_inv_mul, Matrix.one_mulVec]
    have hdiff_lt_ε : ‖(W_n n ω -
        L_Hinv ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, obsScore M.density θ₀ (X i ω))) - 0‖ <
        ε := by
      rw [sub_zero, ← hS'_eq_S, hident_inv]
      have hη₂_le : η₂ ≤ (ε / 2) / (K_inv * ((2 / c_H) * M_bd)) := min_le_right _ _
      calc ‖L_Hinv (Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω) - S'_n n ω)‖
          ≤ ‖L_Hinv‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H (W_n n ω) - S'_n n ω‖ :=
            L_Hinv.le_opNorm _
        _ ≤ K_inv * (η₂ * ‖W_n n ω‖) :=
            mul_le_mul (le_max_left _ _) hb2 (norm_nonneg _) hK_inv_pos.le
        _ ≤ K_inv * (η₂ * ((2 / c_H) * M_bd)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hW_le hη₂_pos.le) hK_inv_pos.le
        _ = η₂ * (K_inv * ((2 / c_H) * M_bd)) := by ring
        _ ≤ ((ε / 2) / (K_inv * ((2 / c_H) * M_bd))) * (K_inv * ((2 / c_H) * M_bd)) :=
            mul_le_mul_of_nonneg_right hη₂_le (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
        _ < ε := half_lt_self hε
    exact not_lt_of_ge hω hdiff_lt_ε
  calc P {ω : Ω | ε ≤ ‖(W_n n ω -
        L_Hinv ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, obsScore M.density θ₀ (X i ω))) - 0‖}
      ≤ P {ω | ¬ (
          (∀ i : ℕ, ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ₀ r)) ∧
          (∀ i : ℕ, ∀ θ ∈ Metric.ball θ₀ r,
            ‖hessianMatrix (fun u => Real.log (M.density u (X i ω))) θ‖ ≤ G (X i ω)) ∧
          (∀ i : ℕ, scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω)))} +
          (P {ω | M₀ * |(1 : ℕ → ℝ) n| < ‖S'_n n ω‖} +
            (P {ω | r_min ≤ dist (θ_hat n ω) θ₀} + P {ω | η_min / 2 ≤ U_tot n ω})) := by
        refine (measure_mono hsub_set).trans ?_
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ 0 + (δ_prob / 2 + δ_prob / 2) := by
        rw [hnull_bad]
        exact add_le_add le_rfl (add_le_add hM₀_n hsm_n)
    _ = δ_prob := by rw [zero_add, ENNReal.add_halves]

/-- PSE Result (10.13 classical MLE normal approximation).
Classical normal approximation `√n • (θ_hat_n - θ₀) ⇝ N(0, I⁻¹)` under the hypotheses of
`result_10_13_first_order_likelihood_expansion` plus the Information Matrix Equality `I = H`. -/
theorem result_10_13_classical_mle_normal_approximation
    {𝒳 Ω Ω' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (hθ₀_int : θ₀ ∈ interior Θ) {r : ℝ} (hr : 0 < r)
    (_hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r, 0 < M.density θ x)
    (hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q)
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hs_zero : (∫ x, obsScore M.density θ₀ x ∂Q) = 0)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_aem : ∀ n, AEMeasurable (θ_hat n) P)
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ₀))
    (hmax : ∀ n ω, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo M.density θ₀ Q)⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀)) atTop Z (fun _ => P) P' := by
  set I := fisherInfo M.density θ₀ Q
  have hI_pos : I.PosDef := by rwa [hIH]
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hexp := result_10_13_first_order_likelihood_expansion hindep hident hQ M hθ₀_int hr _hpos_Q
    hlog_int hs_L2 hs_zero hC2 hG_int hG_bd hH_pos hθ_consist hmax
  -- Measurable score sequence `Y_obs`:
  let Y_obs : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => scoreMod M.density θ₀ (X i ω)
  have hY_meas : Measurable (scoreMod M.density θ₀) := measurable_scoreMod M.density_meas θ₀
  have hY_indep : iIndepFun Y_obs P := hindep.comp (fun _ => scoreMod M.density θ₀) (fun _ => hY_meas)
  have hY_ident : ∀ i, IdentDistrib (Y_obs i) (Y_obs 0) P P :=
    fun i => (hident i).comp hY_meas
  have hs_mod_ae_Q : scoreMod M.density θ₀ =ᵐ[Q] obsScore M.density θ₀ := by
    filter_upwards [hC2] with x hx
    exact scoreMod_eq_obsScore
      ((hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
        (by norm_num))
  have hs_mod_ae_map : scoreMod M.density θ₀ =ᵐ[P.map (X 0)] obsScore M.density θ₀ := by
    rwa [hQ]
  have hs_mod_all : ∀ᵐ ω ∂P, ∀ i : ℕ,
      scoreMod M.density θ₀ (X i ω) = obsScore M.density θ₀ (X i ω) :=
    ae_forall_iid_of_ae_map hident hs_mod_ae_map
  have hY_L2 : MemLp (Y_obs 0) 2 P := by
    have hQ_L2 : MemLp (scoreMod M.density θ₀) 2 (P.map (X 0)) := by
      rw [hQ]; exact hs_L2.ae_eq hs_mod_ae_Q.symm
    exact (memLp_map_measure_iff hY_meas.aestronglyMeasurable hX0_aem).mp hQ_L2
  have hY_mean : (∫ ω, Y_obs 0 ω ∂P) = 0 := by
    have hmap_int := integral_map hX0_aem hY_meas.aestronglyMeasurable
    rw [← hmap_int, hQ, integral_congr_ae hs_mod_ae_Q, hs_zero]
  have hY_cov : covMatrix (Y_obs 0) P = I := by
    ext a b
    dsimp [covMatrix, I, fisherInfo]
    have hc := covariance_eq_sub (hY_L2.eval_piLp a) (hY_L2.eval_piLp b)
    have hza : (∫ ω, (Y_obs 0 ω).ofLp a ∂P) = 0 := by
      have hp := (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
        (hY_L2.integrable one_le_two)
      simpa [hY_mean] using hp
    change cov[fun ω => (Y_obs 0 ω).ofLp a, fun ω => (Y_obs 0 ω).ofLp b; P] =
      (∫ ω, (Y_obs 0 ω).ofLp a * (Y_obs 0 ω).ofLp b ∂P) -
        (∫ ω, (Y_obs 0 ω).ofLp a ∂P) * (∫ ω, (Y_obs 0 ω).ofLp b ∂P) at hc
    rw [hc, hza, zero_mul, sub_zero]
    have hprod_meas : Measurable (fun x =>
        (scoreMod M.density θ₀ x).ofLp a * (scoreMod M.density θ₀ x).ofLp b) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).measurable.comp hY_meas).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) b).measurable.comp hY_meas)
    rw [← integral_map hX0_aem hprod_meas.aestronglyMeasurable, hQ]
    refine integral_congr_ae (hs_mod_ae_Q.mono fun x hx => ?_)
    dsimp only
    rw [hx]
  let P_score : Measure (EuclideanSpace ℝ (Fin m)) := multivariateGaussian 0 I
  have hS_law : HasLaw (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (multivariateGaussian 0 (covMatrix (Y_obs 0) P)) P_score := by
    rw [hY_cov]; exact ⟨aemeasurable_id, Measure.map_id⟩
  let S'_n : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y_obs i ω
  have hS'_clt : TendstoInDistribution S'_n atTop id (fun _ => P) P_score := by
    have hraw := theorem_8_5 hY_indep hY_ident hY_L2 hS_law
    refine hraw.congr (fun n => ae_of_all P fun ω => ?_) (EventuallyEq.refl _ _)
    change (Real.sqrt (n : ℝ))⁻¹ • (∑ j ∈ Finset.range n, Y_obs j ω - n • ∫ x, Y_obs 0 x ∂P) = _
    rw [hY_mean, smul_zero, sub_zero]
  let L_Iinv : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) I⁻¹
  have hclm_mat : clmToMatrix L_Iinv = I⁻¹ := by
    ext a b
    rw [clmToMatrix_apply]
    have hin := Matrix.inner_toEuclideanCLM I⁻¹ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    have hlhs : ⟪EuclideanSpace.single a (1 : ℝ), L_Iinv (EuclideanSpace.single b 1)⟫ =
        (L_Iinv (EuclideanSpace.single b 1)).ofLp a := by
      rw [PiLp.inner_apply]; simp [L_Iinv]
    have hrhs : (EuclideanSpace.single a (1 : ℝ)).ofLp ⬝ᵥ I⁻¹ *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp =
        I⁻¹ a b := by simp [mulVec, dotProduct]
    linarith
  have hIinv_sym : (I⁻¹)ᵀ = I⁻¹ := by
    have hh := hI_pos.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hIdet_unit : IsUnit I.det := isUnit_iff_ne_zero.mpr hI_pos.det_pos.ne'
  have hI_inv_mul : I⁻¹ * I = 1 := Matrix.nonsing_inv_mul I hIdet_unit
  have hmap_Iinv : P_score.map L_Iinv = multivariateGaussian 0 I⁻¹ := by
    dsimp [P_score]
    rw [multivariateGaussian_map_clm L_Iinv 0 hI_pos.posSemidef, map_zero,
      hclm_mat, hI_inv_mul, one_mul, hIinv_sym]
  have hIinvS_aux : TendstoInDistribution (fun n ω => L_Iinv (S'_n n ω)) atTop
      (fun u => L_Iinv u) (fun _ => P) P_score :=
    theorem_8_6 hS'_clt L_Iinv.measurable (ae_of_all _ fun _ => L_Iinv.continuous.continuousAt)
  have hS'_aem : ∀ n, AEMeasurable (S'_n n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hY_meas.comp_aemeasurable (hident i).aemeasurable_fst).const_smul (Real.sqrt (n : ℝ))⁻¹
  have hIinvS_aem : ∀ n, AEMeasurable (fun ω => L_Iinv (S'_n n ω)) P :=
    fun n => L_Iinv.measurable.comp_aemeasurable (hS'_aem n)
  have hIinvS_clt : TendstoInDistribution (fun n ω => L_Iinv (S'_n n ω)) atTop Z (fun _ => P) P' := by
    rw [tendstoInDistribution_iff_weakConverges hIinvS_aem hZ.aemeasurable]
    have hwc := (tendstoInDistribution_iff_weakConverges hIinvS_aem
      L_Iinv.measurable.aemeasurable).mp hIinvS_aux
    rwa [hmap_Iinv, ← hZ.map_eq] at hwc
  set W_n : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀)
  have hW_aem : ∀ n, AEMeasurable (W_n n) P :=
    fun n => ((hθ_aem n).sub_const θ₀).const_smul (Real.sqrt (n : ℝ))
  have hsub_inm : TendstoInMeasure P
      (W_n - fun n ω => L_Iinv (S'_n n ω)) atTop 0 := by
    refine hexp.congr ?_ (EventuallyEq.refl _ _)
    intro n
    filter_upwards [hs_mod_all] with ω hω
    simp only [Pi.sub_apply, W_n, L_Iinv, S'_n, Y_obs, ← hIH]
    congr 3
    exact Finset.sum_congr rfl fun i _ => (hω i).symm
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub _ Z hIinvS_clt hsub_inm hW_aem

end Hansen_PSE.Ch10
