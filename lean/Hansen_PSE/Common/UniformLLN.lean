import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Common

/-- On a topological space `T` with a countable dense subset `D : Set T`, the supremum of any
bounded-above continuous real-valued function `f : T → ℝ` over `T` equals its supremum over `D`. -/
lemma ciSup_eq_ciSup_dense {T : Type*} [TopologicalSpace T] [Nonempty T]
    {D : Set T} (hD_dense : Dense D) {f : T → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (Set.range f)) :
    (⨆ t : T, f t) = ⨆ d : D, f d := by
  have : Nonempty D := hD_dense.nonempty.to_subtype
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_D : BddAbove (Set.range fun d : D => f d) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hC ⟨d.1, rfl⟩
  have hbdd_T : BddAbove (Set.range f) := ⟨C, hC⟩
  refine le_antisymm ?_ (ciSup_le fun d => le_ciSup hbdd_T d.1)
  refine ciSup_le fun t => ?_
  have hnb : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD_dense t)
  have htend : Tendsto f (𝓝[D] t) (𝓝 (f t)) :=
    (hf.tendsto t).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact le_ciSup hbdd_D ⟨y, hy⟩

/-- Pointwise upper bound by the supremum over a dense subset `D : Set T`: for every continuous
bounded-above `f : T → ℝ` and `t : T`, `f t ≤ ⨆ d : D, f d`. -/
lemma le_ciSup_dense {T : Type*} [TopologicalSpace T] [Nonempty T]
    {D : Set T} (hD_dense : Dense D) {f : T → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ t : T, f t ≤ C) (t : T) :
    f t ≤ ⨆ d : D, f d := by
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hC u
  rw [← ciSup_eq_ciSup_dense hD_dense hf hbdd]
  exact le_ciSup hbdd t

/-- Continuity of the population moment function `β ↦ ∫ ω, m (X 0 ω) β ∂P` on `B` under an
integrable envelope and almost-sure sample-path continuity. -/
theorem continuousOn_expected_moment
    {Ω α E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [TopologicalSpace E] [FirstCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {X₀ : Ω → α} (hX₀ : AEMeasurable X₀ P)
    {B : Set E} {m : α → E → F}
    (hm_meas : ∀ β ∈ B, Measurable (fun x => m x β))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X₀ ω)) P)
    (hm_bound : ∀ᵐ ω ∂P, ∀ β ∈ B, ‖m (X₀ ω) β‖ ≤ M (X₀ ω))
    (hm_cont : ∀ᵐ ω ∂P, ContinuousOn (fun β => m (X₀ ω) β) B) :
    ContinuousOn (fun β => ∫ ω, m (X₀ ω) β ∂P) B := by
  refine MeasureTheory.continuousOn_of_dominated ?_ ?_ hM_int hm_cont
  · intro β hβ
    exact ((hm_meas β hβ).comp_aemeasurable hX₀).aestronglyMeasurable
  · intro β hβ
    exact hm_bound.mono fun ω hω => hω β hβ

/-- Transfer an a.e. sample-path property from the marginal law `P.map (X 0)` to all observations
`X i` simultaneously (`∀ᵐ ω ∂P, ∀ i : ℕ, ...`) via a measurable null superset. -/
lemma ae_forall_iid_of_ae_map
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace α]
    {X : ℕ → Ω → α} (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    { Q : α → Prop } (hQ : ∀ᵐ x ∂(P.map (X 0)), Q x) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, Q (X i ω) := by
  have hnull : (P.map (X 0)) {x : α | ¬ Q x} = 0 := mem_ae_iff.mp hQ
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hi_null : ∀ i : ℕ, P {ω | X i ω ∈ N} = 0 := by
    intro i
    have hmap_eq : P.map (X i) = P.map (X 0) := (hident i).map_eq
    have hi_aem : AEMeasurable (X i) P := (hident i).aemeasurable_fst
    calc P (X i ⁻¹' N) = (P.map (X i)) N :=
          (Measure.map_apply_of_aemeasurable hi_aem hN_meas).symm
      _ = (P.map (X 0)) N := by rw [hmap_eq]
      _ = 0 := hN_zero
  rw [ae_all_iff]
  intro i
  exact mem_ae_iff.mpr (measure_mono_null (fun ω (hω : ¬ Q (X i ω)) => hsub hω) (hi_null i))

/-- Compact Uniform Strong Law of Large Numbers (core version):
Let `B` be a compact subset of a pseudo-metric space `E`, `F` a separable Banach space, and `X` an
i.i.d. sequence in `α`. If `x ↦ m x β` is measurable for each `β ∈ B`, dominated `P`-a.e. by an
integrable envelope `M (X i ω)`, and `β ↦ m (X i ω) β` is continuous on `B` `P`-a.e., then
`⨆ β : B, ‖n⁻¹ • ∑_{i<n} m(X_i ω, β) - ∫ m(X_0, β) dP‖ → 0` almost surely, and each `n`-th
supremum is `AEStronglyMeasurable`. -/
theorem uniform_slln_compact_core
    {Ω α E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F]
    {X : ℕ → Ω → α} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set E} (hB : IsCompact B)
    {m : α → E → F} (hm_meas : ∀ β ∈ B, Measurable (fun x => m x β))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X 0 ω)) P)
    (hm_bound : ∀ i, ∀ᵐ ω ∂P, ∀ β ∈ B, ‖m (X i ω) β‖ ≤ M (X i ω))
    (hm_cont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (fun β => m (X i ω) β) B) :
    (∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - ∫ ω', m (X 0 ω') β.1 ∂P‖) P) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - ∫ ω', m (X 0 ω') β.1 ∂P‖)
      atTop (𝓝 0)) := by
  classical
  rcases Set.eq_empty_or_nonempty B with rfl | hB_ne
  · have : IsEmpty (∅ : Set E) := Set.isEmpty_coe_sort.mpr rfl
    have hzero : ∀ (n : ℕ) (ω : Ω), (⨆ β : (∅ : Set E),
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - ∫ ω', m (X 0 ω') β.1 ∂P‖) = 0 := by
      intro n ω
      simp
    simp_rw [hzero]
    exact ⟨fun _ => aestronglyMeasurable_const, ae_of_all P fun _ => tendsto_const_nhds⟩
  have : Nonempty B := hB_ne.to_subtype
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i => (hident i).aemeasurable_fst
  set m₀ : E → F := fun β => ∫ ω', m (X 0 ω') β ∂P
  have hm_int : ∀ β ∈ B, Integrable (fun ω => m (X 0 ω) β) P := by
    intro β hβ
    refine hM_int.mono' (((hm_meas β hβ).comp_aemeasurable (hX_aem 0)).aestronglyMeasurable) ?_
    exact (hm_bound 0).mono fun ω hω => hω β hβ
  have hm₀_cont : ContinuousOn m₀ B :=
    continuousOn_expected_moment (hX_aem 0) hm_meas hM_int (hm_bound 0) (hm_cont 0)
  have hm₀_bdd : ∃ C₀ : ℝ, ∀ β ∈ B, ‖m₀ β‖ ≤ C₀ := by
    refine ⟨∫ ω, M (X 0 ω) ∂P, fun β hβ => ?_⟩
    calc ‖∫ ω, m (X 0 ω) β ∂P‖
        ≤ ∫ ω, ‖m (X 0 ω) β‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, M (X 0 ω) ∂P :=
        integral_mono_ae (hm_int β hβ).norm hM_int ((hm_bound 0).mono fun ω hω => hω β hβ)
  obtain ⟨C₀, hC₀⟩ := hm₀_bdd
  -- Countable dense subset `D_B` of `B` for `AEStronglyMeasurable` of the `B`-supremum:
  have : TopologicalSpace.SeparableSpace B := hB.isSeparable.separableSpace
  obtain ⟨D_B, hDB_count, hDB_dense⟩ := TopologicalSpace.exists_countable_dense B
  have : Countable D_B := hDB_count.to_subtype
  have hae_good : ∀ᵐ ω ∂P, (∀ i : ℕ, ContinuousOn (fun β => m (X i ω) β) B) ∧
      (∀ i : ℕ, ∀ β ∈ B, ‖m (X i ω) β‖ ≤ M (X i ω)) :=
    (ae_all_iff.mpr hm_cont).and (ae_all_iff.mpr hm_bound)
  -- Part 1: `AEStronglyMeasurable` for each `n`:
  have hsup_aesm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) P := by
    intro n
    have hd_aem : ∀ d : D_B, AEMeasurable
        (fun ω => ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) d.1.1 - m₀ d.1.1‖) P := by
      intro d
      have hsum : AEMeasurable (fun ω => ∑ i ∈ Finset.range n, m (X i ω) d.1.1) P :=
        Finset.aemeasurable_fun_sum _ fun i _ =>
          (hm_meas d.1.1 d.1.2).comp_aemeasurable (hX_aem i)
      exact ((hsum.const_smul (n : ℝ)⁻¹).sub_const (m₀ d.1.1)).norm
    have hD_aem : AEMeasurable
        (fun ω => ⨆ d : D_B,
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) d.1.1 - m₀ d.1.1‖) P :=
      AEMeasurable.iSup hd_aem
    refine hD_aem.aestronglyMeasurable.congr ?_
    filter_upwards [hae_good] with ω ⟨hcont_ω, hbd_ω⟩
    have hf_cont : Continuous (fun β : B =>
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) := by
      have hsum_c : Continuous (fun β : B => ∑ i ∈ Finset.range n, m (X i ω) β.1) :=
        continuous_finsetSum _ fun i _ => (hcont_ω i).domRestrict
      exact ((continuous_const.smul hsum_c).sub hm₀_cont.domRestrict).norm
    have hf_bdd : BddAbove (Set.range fun β : B =>
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) := by
      refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M (X i ω)) 0) + |C₀|, ?_⟩
      rintro _ ⟨β, rfl⟩
      calc ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖
          ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1‖ + ‖m₀ β.1‖ := norm_sub_le _ _
        _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, ‖m (X i ω) β.1‖) + |C₀| := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          · exact norm_sum_le _ _
          · exact (hC₀ β.1 β.2).trans (le_abs_self C₀)
        _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M (X i ω)) 0) + |C₀| := by
          gcongr with i
          exact (hbd_ω i β.1 β.2).trans (le_max_left _ _)
    exact (ciSup_eq_ciSup_dense hDB_dense hf_cont hf_bdd).symm
  -- Part 2: Almost-sure convergence via countable `ε_q = (q + 1)⁻¹`:
  suffices h_eps : ∀ q : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (⨆ β : B, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) <
        ((q : ℝ) + 1)⁻¹ by
    refine ⟨hsup_aesm, ?_⟩
    filter_upwards [ae_all_iff.mpr h_eps, hae_good] with ω hω_eps ⟨hcont_ω, hbd_ω⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hq⟩ : ∃ q : ℕ, ((q : ℝ) + 1)⁻¹ < ε := by
      obtain ⟨q, hq⟩ := exists_nat_gt ε⁻¹
      refine ⟨q, ?_⟩
      rw [inv_lt_comm₀ (by positivity) hε]
      exact hq.trans (lt_add_one (q : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_eps q)
    refine ⟨N, fun n hn => ?_⟩
    have hnonneg : 0 ≤ ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖ := by
      have β₀ : B := Classical.arbitrary B
      have hf_cont : Continuous (fun β : B =>
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) :=
        ((continuous_const.smul (continuous_finsetSum _ fun i _ => (hcont_ω i).domRestrict)).sub
          hm₀_cont.domRestrict).norm
      have hf_bdd : BddAbove (Set.range fun β : B =>
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) := by
        refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M (X i ω)) 0) + |C₀|, ?_⟩
        rintro _ ⟨β, rfl⟩
        calc ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖
            ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, ‖m (X i ω) β.1‖) + ‖m₀ β.1‖ := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs]
              gcongr; exact norm_sum_le _ _
          _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M (X i ω)) 0) + |C₀| := by
              gcongr with i
              · exact (hbd_ω i β.1 β.2).trans (le_max_left _ _)
              · exact (hC₀ β.1 β.2).trans (le_abs_self C₀)
      exact (norm_nonneg _).trans (le_ciSup hf_bdd β₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact (hN n hn).trans hq
  -- Prove `h_eps q` for fixed `q : ℕ`:
  intro q
  set ε : ℝ := ((q : ℝ) + 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  -- For each `β₁ : B` and `k : ℕ`, build the countable-dense-supremum oscillation on
  -- `U(β₁, k) := B ∩ Metric.ball β₁.1 ((k + 1)⁻¹)`:
  have h_local : ∀ β₁ : B, ∃ (δ : ℝ) (osc : α → ℝ),
      0 < δ ∧ Measurable osc ∧
      (∀ β ∈ B, dist β β₁.1 < δ → ‖m₀ β - m₀ β₁.1‖ < ε / 4) ∧
      (∀ x : α, ContinuousOn (m x) B → (∀ β ∈ B, ‖m x β‖ ≤ M x) →
        0 ≤ osc x ∧ osc x ≤ 2 * M x ∧
        ∀ β ∈ B, dist β β₁.1 < δ → ‖m x β - m x β₁.1‖ ≤ osc x) ∧
      (∫ ω, osc (X 0 ω) ∂P) < ε / 4 := by
    intro β₁
    let r_k : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
    have hr_pos : ∀ k, 0 < r_k k := fun k => by dsimp [r_k]; positivity
    let U_k : ℕ → Set E := fun k => B ∩ Metric.ball β₁.1 (r_k k)
    have hU_sep : ∀ k, TopologicalSpace.SeparableSpace (U_k k) := fun k =>
      (hB.totallyBounded.subset Set.inter_subset_left).isSeparable.separableSpace
    let D_k : ∀ k, Set (U_k k) := fun k =>
      let _ := hU_sep k
      Classical.choose (TopologicalSpace.exists_countable_dense (U_k k))
    have hDk_spec : ∀ k, (D_k k).Countable ∧ Dense (D_k k) := fun k => by
      let _ := hU_sep k
      exact Classical.choose_spec (TopologicalSpace.exists_countable_dense (U_k k))
    let osc_k : ℕ → α → ℝ := fun k x => ⨆ d : D_k k, ‖m x d.1.1 - m x β₁.1‖
    have hosc_meas : ∀ k, Measurable (osc_k k) := by
      intro k
      have : Countable (D_k k) := (hDk_spec k).1.to_subtype
      refine Measurable.iSup fun d => ?_
      exact ((hm_meas d.1.1 d.1.2.1).sub (hm_meas β₁.1 β₁.2)).norm
    have hosc_good : ∀ (k : ℕ) (x : α), ContinuousOn (m x) B → (∀ β ∈ B, ‖m x β‖ ≤ M x) →
        0 ≤ osc_k k x ∧ osc_k k x ≤ 2 * M x ∧
        ∀ β ∈ B, dist β β₁.1 < r_k k → ‖m x β - m x β₁.1‖ ≤ osc_k k x := by
      intro k x hcx hbx
      have hUk_ne : Nonempty (U_k k) :=
        ⟨⟨β₁.1, β₁.2, Metric.mem_ball_self (hr_pos k)⟩⟩
      have : Nonempty (D_k k) := (hDk_spec k).2.nonempty.to_subtype
      have hM_nn : 0 ≤ M x := (norm_nonneg _).trans (hbx β₁.1 β₁.2)
      have hbd_D : ∀ d : D_k k, ‖m x d.1.1 - m x β₁.1‖ ≤ 2 * M x := fun d => by
        calc ‖m x d.1.1 - m x β₁.1‖ ≤ ‖m x d.1.1‖ + ‖m x β₁.1‖ := norm_sub_le _ _
          _ ≤ M x + M x := add_le_add (hbx d.1.1 d.1.2.1) (hbx β₁.1 β₁.2)
          _ = 2 * M x := by ring
      have hbdd_range : BddAbove (Set.range fun d : D_k k => ‖m x d.1.1 - m x β₁.1‖) := by
        refine ⟨2 * M x, ?_⟩
        rintro _ ⟨d, rfl⟩
        exact hbd_D d
      have d₀ : D_k k := Classical.arbitrary (D_k k)
      have h0 : 0 ≤ osc_k k x := (norm_nonneg _).trans (le_ciSup hbdd_range d₀)
      have hle2M : osc_k k x ≤ 2 * M x := ciSup_le hbd_D
      refine ⟨h0, hle2M, fun β hβ hdist => ?_⟩
      let u : U_k k := ⟨β, hβ, Metric.mem_ball.mpr hdist⟩
      have hfU_cont : Continuous (fun v : U_k k => ‖m x v.1 - m x β₁.1‖) :=
        ((hcx.mono Set.inter_subset_left).domRestrict.sub continuous_const).norm
      have hfU_bd : ∀ v : U_k k, ‖m x v.1 - m x β₁.1‖ ≤ 2 * M x := fun v => by
        calc ‖m x v.1 - m x β₁.1‖ ≤ ‖m x v.1‖ + ‖m x β₁.1‖ := norm_sub_le _ _
          _ ≤ M x + M x := add_le_add (hbx v.1 v.2.1) (hbx β₁.1 β₁.2)
          _ = 2 * M x := by ring
      exact le_ciSup_dense (hDk_spec k).2 hfU_cont hfU_bd u
    -- Dominated convergence as `k → ∞`: `∫ ω, osc_k k (X 0 ω) ∂P → 0`:
    have hosc_tendsto_ae : ∀ᵐ ω ∂P, Tendsto (fun k => osc_k k (X 0 ω)) atTop (𝓝 0) := by
      filter_upwards [hm_cont 0, hm_bound 0] with ω hcont_0 hbd_0
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨γ, hγ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_0 β₁.1 β₁.2) (η / 2)
        (half_pos hη)
      obtain ⟨K, hK⟩ := exists_nat_gt γ⁻¹
      refine ⟨K, fun k hk => ?_⟩
      have hrk_lt : r_k k < γ := by
        dsimp [r_k]
        rw [inv_lt_comm₀ (by positivity) hγ]
        exact hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
      have h0 := (hosc_good k (X 0 ω) hcont_0 hbd_0).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
      have : Nonempty (U_k k) := ⟨⟨β₁.1, β₁.2, Metric.mem_ball_self (hr_pos k)⟩⟩
      have : Nonempty (D_k k) := (hDk_spec k).2.nonempty.to_subtype
      have hle_half : osc_k k (X 0 ω) ≤ η / 2 := by
        refine ciSup_le fun d => ?_
        have hd_lt : dist d.1.1 β₁.1 < γ := (Metric.mem_ball.mp d.1.2.2).trans hrk_lt
        rw [← dist_eq_norm]
        exact (hball d.1.2.1 hd_lt).le
      linarith
    have hint_lim : Tendsto (fun k => ∫ ω, osc_k k (X 0 ω) ∂P) atTop (𝓝 0) := by
      have hzero_int : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := (integral_zero _ _).symm
      rw [hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun ω => 2 * M (X 0 ω))
        (fun k => ((hosc_meas k).comp_aemeasurable (hX_aem 0)).aestronglyMeasurable)
        (hM_int.const_mul 2) ?_ hosc_tendsto_ae
      intro k
      filter_upwards [hm_cont 0, hm_bound 0] with ω hcont_0 hbd_0
      obtain ⟨h0, hle2M, _⟩ := hosc_good k (X 0 ω) hcont_0 hbd_0
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle2M
    -- Continuity of `m₀` at `β₁` within `B`:
    obtain ⟨δ₀, hδ₀, hm₀_ball⟩ := Metric.continuousWithinAt_iff.mp (hm₀_cont β₁.1 β₁.2) (ε / 4)
      (by positivity)
    have hev_k : ∀ᶠ k : ℕ in atTop,
        r_k k ≤ δ₀ ∧ (∫ ω, osc_k k (X 0 ω) ∂P) < ε / 4 := by
      have h1 : ∀ᶠ k : ℕ in atTop, r_k k ≤ δ₀ := by
        obtain ⟨K₁, hK₁⟩ := exists_nat_gt δ₀⁻¹
        filter_upwards [eventually_ge_atTop K₁] with k hk
        dsimp [r_k]
        exact (inv_le_comm₀ (by positivity) hδ₀).mpr
          (hK₁.le.trans (by exact_mod_cast Nat.le_succ_of_le hk))
      have h2 : ∀ᶠ k : ℕ in atTop, (∫ ω, osc_k k (X 0 ω) ∂P) < ε / 4 :=
        hint_lim.eventually (Iio_mem_nhds (by positivity))
      exact h1.and h2
    obtain ⟨k₀, hr_le_δ₀, hint_lt⟩ := hev_k.exists
    refine ⟨r_k k₀, osc_k k₀, hr_pos k₀, hosc_meas k₀, ?_, hosc_good k₀, hint_lt⟩
    intro β hβ hdist
    rw [← dist_eq_norm]
    exact hm₀_ball hβ (hdist.trans_le hr_le_δ₀)
  choose δ osc hδ_pos hosc_meas hm₀_small hosc_prop hosc_int_lt using h_local
  -- Finite open subcover of compact `B` by `{Metric.ball β₁.1 (δ β₁) | β₁ : B}`:
  have hcover : B ⊆ ⋃ β₁ : B, Metric.ball β₁.1 (δ β₁) := by
    intro β hβ
    exact Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, Metric.mem_ball_self (hδ_pos ⟨β, hβ⟩)⟩
  obtain ⟨s, hs_cover⟩ := hB.elim_finite_subcover (fun β₁ : B => Metric.ball β₁.1 (δ β₁))
    (fun _ => Metric.isOpen_ball) hcover
  -- Apply SLLN to `m(X_i, β₁)` (`F`-valued) and `osc β₁ (X_i)` (`ℝ`-valued) for `β₁ ∈ s`:
  have hslln_m : ∀ β₁ ∈ s, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1)
        atTop (𝓝 (m₀ β₁.1)) := by
    intro β₁ _
    have hm_ind : Pairwise fun i j => IndepFun (fun ω => m (X i ω) β₁.1) (fun ω => m (X j ω) β₁.1) P :=
      fun i j hij => (hindep.indepFun hij).comp (hm_meas β₁.1 β₁.2) (hm_meas β₁.1 β₁.2)
    have hm_id : ∀ i, IdentDistrib (fun ω => m (X i ω) β₁.1) (fun ω => m (X 0 ω) β₁.1) P P :=
      fun i => (hident i).comp (hm_meas β₁.1 β₁.2)
    exact ProbabilityTheory.strong_law_ae _ (hm_int β₁.1 β₁.2) hm_ind hm_id
  have hslln_osc : ∀ β₁ ∈ s, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, osc β₁ (X i ω))
        atTop (𝓝 (∫ ω', osc β₁ (X 0 ω') ∂P)) := by
    intro β₁ _
    have ho_int : Integrable (fun ω => osc β₁ (X 0 ω)) P := by
      refine (hM_int.const_mul 2).mono'
        (((hosc_meas β₁).comp_aemeasurable (hX_aem 0)).aestronglyMeasurable) ?_
      filter_upwards [hm_cont 0, hm_bound 0] with ω hc0 hb0
      obtain ⟨h0, hle2M, _⟩ := hosc_prop β₁ (X 0 ω) hc0 hb0
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle2M
    have ho_ind : Pairwise fun i j =>
        IndepFun (fun ω => osc β₁ (X i ω)) (fun ω => osc β₁ (X j ω)) P :=
      fun i j hij => (hindep.indepFun hij).comp (hosc_meas β₁) (hosc_meas β₁)
    have ho_id : ∀ i, IdentDistrib (fun ω => osc β₁ (X i ω)) (fun ω => osc β₁ (X 0 ω)) P P :=
      fun i => (hident i).comp (hosc_meas β₁)
    have h := ProbabilityTheory.strong_law_ae_real _ ho_int ho_ind ho_id
    exact h.mono fun ω hω => by simpa only [div_eq_inv_mul] using hω
  have hae_s : ∀ᵐ ω ∂P,
      (∀ β₁ ∈ s, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1)
        atTop (𝓝 (m₀ β₁.1))) ∧
      (∀ β₁ ∈ s, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, osc β₁ (X i ω))
        atTop (𝓝 (∫ ω', osc β₁ (X 0 ω') ∂P))) :=
    ((Filter.eventually_all_finset s).2 hslln_m).and ((Filter.eventually_all_finset s).2 hslln_osc)
  filter_upwards [hae_s, hae_good] with ω ⟨hω_m, hω_osc⟩ ⟨hcont_ω, hbd_ω⟩
  have hev_m : ∀ᶠ n : ℕ in atTop, ∀ β₁ ∈ s,
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1 - m₀ β₁.1‖ < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro β₁ hβ₁
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hω_m β₁ hβ₁)).eventually
      (Iio_mem_nhds (by positivity))
  have hev_osc : ∀ᶠ n : ℕ in atTop, ∀ β₁ ∈ s,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, osc β₁ (X i ω) < 3 * ε / 8 := by
    rw [Filter.eventually_all_finset]
    intro β₁ hβ₁
    have hlim_lt : ∫ ω', osc β₁ (X 0 ω') ∂P < 3 * ε / 8 :=
      (hosc_int_lt β₁).trans (by linarith)
    exact (hω_osc β₁ hβ₁).eventually (Iio_mem_nhds hlim_lt)
  filter_upwards [hev_m, hev_osc, eventually_ge_atTop 1] with n hn_m hn_osc hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpt_le : ∀ β : B,
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖ ≤ 7 * ε / 8 := by
    intro β
    have hmem_cov := hs_cover β.2
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem_cov
    obtain ⟨β₁, hβ₁_s, hdist⟩ := hmem_cov
    have h1 : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 -
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1‖ ≤
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, osc β₁ (X i ω) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn_pos)]
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (hosc_prop β₁ (X i ω) (hcont_ω i) (hbd_ω i)).2.2 β.1 β.2 hdist
    have h2 : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1 - m₀ β₁.1‖ < ε / 4 :=
      hn_m β₁ hβ₁_s
    have h3 : ‖m₀ β₁.1 - m₀ β.1‖ < ε / 4 := by
      rw [norm_sub_rev]
      exact hm₀_small β₁ β.1 β.2 hdist
    have htri : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖ ≤
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 -
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1‖ +
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1 - m₀ β₁.1‖ +
        ‖m₀ β₁.1 - m₀ β.1‖ := by
      have heq : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1 =
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 -
            (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1) +
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₁.1 - m₀ β₁.1) +
          (m₀ β₁.1 - m₀ β.1) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [htri, h1, hn_osc β₁ hβ₁_s, h2, h3]
  exact (ciSup_le hpt_le).trans_lt (by linarith)

/-- Compact Uniform Strong Law of Large Numbers (marginal `P.map (X 0)` form):
under `‖m x β‖ ≤ M x` for `P.map (X 0)`-a.e. `x` and `ContinuousOn (m x) B` for `P.map (X 0)`-a.e. `x`,
the uniform deviation `⨆ β : B, ‖n⁻¹ • ∑_{i<n} m(X_i ω, β) - ∫ m(X_0, β) dP‖` is a.e. strongly
measurable and converges to `0` almost surely (and in probability). -/
theorem uniform_lln_compact
    {Ω α E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F]
    {X : ℕ → Ω → α} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set E} (hB : IsCompact B)
    {m : α → E → F} (hm_meas : ∀ β ∈ B, Measurable (fun x => m x β))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X 0 ω)) P)
    (hm_bound : ∀ᵐ x ∂(P.map (X 0)), ∀ β ∈ B, ‖m x β‖ ≤ M x)
    (hm_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (m x) B) :
    (∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - ∫ ω', m (X 0 ω') β.1 ∂P‖) P) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - ∫ ω', m (X 0 ω') β.1 ∂P‖)
      atTop (𝓝 0)) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω => ⨆ β : B,
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - ∫ ω', m (X 0 ω') β.1 ∂P‖)
      atTop (fun _ => (0 : ℝ)) := by
  have hbd_all := ae_forall_iid_of_ae_map hident hm_bound
  have hct_all := ae_forall_iid_of_ae_map hident hm_cont
  obtain ⟨haesm, hae⟩ := uniform_slln_compact_core hindep hident hB hm_meas hM_int
    (ae_all_iff.mp hbd_all) (ae_all_iff.mp hct_all)
  exact ⟨haesm, hae, tendstoInMeasure_of_tendsto_ae haesm hae⟩

/-- Point identification on a compact set implies well-separation:
if `B` is compact in a metric space `E`, `m₀ : E → F` is continuous on `B`, `β₀ ∈ B` satisfies
`m₀ β₀ = 0`, and `β₀` is the unique zero of `m₀` in `B`, then for every `ε > 0` there exists
`η > 0` such that `η ≤ ‖m₀ β‖` for all `β ∈ B` with `ε ≤ dist β β₀`. -/
theorem well_separated_of_unique_zero_compact
    {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    {B : Set E} (hB : IsCompact B)
    {m₀ : E → F} (hm₀_cont : ContinuousOn m₀ B)
    {β₀ : E} (_hβ₀ : β₀ ∈ B) (_hzero : m₀ β₀ = 0)
    (huniq : ∀ β ∈ B, m₀ β = 0 → β = β₀) :
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ β ∈ B, ε ≤ dist β β₀ → η ≤ ‖m₀ β‖ := by
  intro ε hε
  let K : Set E := B ∩ {β : E | ε ≤ dist β β₀}
  have hK_closed : IsClosed {β : E | ε ≤ dist β β₀} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK_compact : IsCompact K := hB.inter_right hK_closed
  rcases Set.eq_empty_or_nonempty K with hK_empty | hK_ne
  · refine ⟨1, one_pos, fun β hβ hdist => ?_⟩
    have hmem : β ∈ K := ⟨hβ, hdist⟩
    rw [hK_empty] at hmem
    exact False.elim hmem
  · have hnorm_cont : ContinuousOn (fun β => ‖m₀ β‖) K :=
      (hm₀_cont.mono Set.inter_subset_left).norm
    obtain ⟨β_min, hβ_min_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne hnorm_cont
    have hne_β₀ : β_min ≠ β₀ := by
      intro heq
      have hd : ε ≤ dist β_min β₀ := hβ_min_K.2
      rw [heq, dist_self] at hd
      linarith
    have hm_ne : m₀ β_min ≠ 0 := fun hz => hne_β₀ (huniq β_min hβ_min_K.1 hz)
    refine ⟨‖m₀ β_min‖, norm_pos_iff.mpr hm_ne, fun β hβ hdist => hmin ⟨hβ, hdist⟩⟩

end Hansen_PSE.Common
