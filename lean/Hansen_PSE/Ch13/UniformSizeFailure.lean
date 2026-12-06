import Hansen_PSE.Ch13.SizePowerAndExactT
import StatLean.AsymptoticStatistics.ForMathlib.PiWithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.ProductMeasure

/-!
PSE Chapter 13: Hypothesis Testing, Failure of Uniform Size Control Without Moment Bounds.

Formalizes `result_13_17_failure_uniform_size_control` (Bahadur-Savage / Lehmann-Romano phenomenon
for the unrestricted finite-variance nonparametric mean null class `nonparametricMeanNullClass θ₀`):
for every sample size `n ≥ 2` and every threshold `c ∈ ℝ`, the supremum over `F ∈ 𝓕₀` of
`(F^n).real {x | c < sampleTStat n θ₀ x}`, `(F^n).real {x | sampleTStat n θ₀ x < c}`, and
`(F^n).real {x | c < |sampleTStat n θ₀ x|}` all equal `1`, via a contaminated shifted-Gaussian +
point-mass construction and product-measure domination (`pi_contaminated_measureReal_ge`).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch13

/-- PSE Result (13.17 failure of uniform size control).
Unrestricted finite-variance nonparametric null class for testing `E[X] = θ₀`: all probability
measures `F` on `ℝ` with `MemLp id 2 F` and `∫ x, x ∂F = θ₀`. -/
def nonparametricMeanNullClass (θ₀ : ℝ) : Set (Measure ℝ) :=
  {F : Measure ℝ | IsProbabilityMeasure F ∧ MemLp id 2 F ∧ (∫ x : ℝ, x ∂F) = θ₀}

/-- PSE Result (13.17 failure of uniform size control).
`gaussianReal θ₀ 1` belongs to `nonparametricMeanNullClass θ₀`. -/
theorem gaussian_mem_nonparametricMeanNullClass (θ₀ : ℝ) :
    gaussianReal θ₀ 1 ∈ nonparametricMeanNullClass θ₀ :=
  ⟨inferInstance, ProbabilityTheory.memLp_id_gaussianReal 2,
    ProbabilityTheory.integral_id_gaussianReal⟩

/-- PSE Result (13.17 failure of uniform size control).
`nonparametricMeanNullClass θ₀` is nonempty for every `θ₀ : ℝ`. -/
theorem nonparametricMeanNullClass_nonempty (θ₀ : ℝ) :
    (nonparametricMeanNullClass θ₀).Nonempty :=
  ⟨gaussianReal θ₀ 1, gaussian_mem_nonparametricMeanNullClass θ₀⟩

/-- PSE Result (13.17 failure of uniform size control).
Contamination lower bound on product measures: for any probability measure `G` on `ℝ`, point `a`,
and `ε ∈ (0, 1)`, the `n`-fold product of `(1 - ε) • G + ε • dirac a` dominates `(1 - ε)^n` times
the `n`-fold product of `G` on all measurable events `S ⊆ Fin n → ℝ`. -/
theorem pi_contaminated_measureReal_ge {n : ℕ} (G : Measure ℝ) [IsProbabilityMeasure G]
    (a : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (1 - ε) ^ n * (Measure.pi fun _ : Fin n => G).real S ≤
      (Measure.pi fun _ : Fin n =>
        ENNReal.ofReal (1 - ε) • G + ENNReal.ofReal ε • Measure.dirac a).real S := by
  set c₁ : ℝ≥0∞ := ENNReal.ofReal (1 - ε)
  set c₂ : ℝ≥0∞ := ENNReal.ofReal ε
  set μ₁ : Measure ℝ := c₁ • G
  set μ₂ : Measure ℝ := c₂ • Measure.dirac a
  set F : Measure ℝ := μ₁ + μ₂
  have hF_prob : IsProbabilityMeasure F := by
    refine ⟨?_⟩
    simp only [F, μ₁, μ₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one, c₁, c₂]
    rw [← ENNReal.ofReal_add (by linarith) hε0.le]
    ring_nf
    exact ENNReal.ofReal_one
  have hc₁_lt : c₁ < ⊤ := ENNReal.ofReal_lt_top
  have hc₂_lt : c₂ < ⊤ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simp only [μ₁, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hc₁_lt
  have : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    simp only [μ₂, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hc₂_lt
  have hμ₁_wd : μ₁ = G.withDensity (fun _ => c₁) := (withDensity_const c₁ (μ := G)).symm
  have : SigmaFinite (G.withDensity fun _ => c₁) := by rw [← hμ₁_wd]; infer_instance
  have hpi_μ₁ : Measure.pi (fun _ : Fin n => μ₁) =
      (Measure.pi fun _ : Fin n => G).withDensity (fun _ => c₁ ^ n) := by
    have h1 := MeasureTheory.pi_withDensity_prod
      (μ := fun _ : Fin n => G) (f := fun (_ : Fin n) (_ : ℝ) => c₁)
      (fun _ => measurable_const)
    simp_rw [← hμ₁_wd] at h1
    rw [← h1]
    refine withDensity_congr_ae (ae_of_all _ fun _ => ?_)
    simp
  have hac : μ₁ ≪ F := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hrn_le : ∀ᵐ x ∂F, μ₁.rnDeriv F x ≤ 1 := by
    filter_upwards [Measure.rnDeriv_add' μ₁ μ₂ F, Measure.rnDeriv_self F] with x hx1 hx2
    calc μ₁.rnDeriv F x ≤ μ₁.rnDeriv F x + μ₂.rnDeriv F x := le_self_add
      _ = (μ₁ + μ₂).rnDeriv F x := hx1.symm
      _ = 1 := hx2
  let f : ℝ → ℝ≥0∞ := fun x => min (μ₁.rnDeriv F x) 1
  have hf_meas : Measurable f := (μ₁.measurable_rnDeriv F).min measurable_const
  have hf_wd : F.withDensity f = μ₁ := by
    have hcongr : F.withDensity f = F.withDensity (μ₁.rnDeriv F) := by
      refine withDensity_congr_ae ?_
      filter_upwards [hrn_le] with x hx
      exact min_eq_left hx
    rw [hcongr, Measure.withDensity_rnDeriv_eq μ₁ F hac]
  have : SigmaFinite (F.withDensity f) := by rw [hf_wd]; infer_instance
  have hpi_le : Measure.pi (fun _ : Fin n => μ₁) S ≤ Measure.pi (fun _ : Fin n => F) S := by
    have hprod := MeasureTheory.pi_withDensity_prod
      (μ := fun _ : Fin n => F) (f := fun _ : Fin n => f) (fun _ => hf_meas)
    simp_rw [hf_wd] at hprod
    rw [← hprod, withDensity_apply _ hS]
    calc (∫⁻ x in S, (∏ i : Fin n, f (x i)) ∂Measure.pi (fun _ : Fin n => F))
        ≤ ∫⁻ _x in S, (1 : ℝ≥0∞) ∂Measure.pi (fun _ : Fin n => F) := by
          refine setLIntegral_mono measurable_const fun x _ => ?_
          exact Finset.prod_le_one fun i _ => min_le_right _ _
      _ = Measure.pi (fun _ : Fin n => F) S := by simp
  have hpi_eq : Measure.pi (fun _ : Fin n => μ₁) S =
      ENNReal.ofReal ((1 - ε) ^ n) * (Measure.pi fun _ : Fin n => G) S := by
    rw [hpi_μ₁, withDensity_apply _ hS]
    simp only [setLIntegral_const]
    rw [show c₁ ^ n = ENNReal.ofReal ((1 - ε) ^ n) from
      (ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - ε) n).symm]
  rw [hpi_eq] at hpi_le
  have hfin_rhs : Measure.pi (fun _ : Fin n => F) S ≠ ⊤ := measure_ne_top _ _
  have hreal_le := ENNReal.toReal_mono hfin_rhs hpi_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at hreal_le
  exact hreal_le

private lemma contaminated_gaussian_mem_nullClass (θ₀ : ℝ) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (_hη : 0 < η) :
    let vη : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
    let G := gaussianReal (θ₀ + 1) vη
    let a := θ₀ - (1 - ε) / ε
    ENNReal.ofReal (1 - ε) • G + ENNReal.ofReal ε • Measure.dirac a ∈
      nonparametricMeanNullClass θ₀ := by
  let vη : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  let G := gaussianReal (θ₀ + 1) vη
  let a := θ₀ - (1 - ε) / ε
  set c₁ := ENNReal.ofReal (1 - ε)
  set c₂ := ENNReal.ofReal ε
  set F := c₁ • G + c₂ • Measure.dirac a
  have hprob : IsProbabilityMeasure F := by
    refine ⟨?_⟩
    simp only [F, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, c₁, c₂]
    rw [← ENNReal.ofReal_add (by linarith) hε0.le]
    ring_nf
    exact ENNReal.ofReal_one
  have hsq_G : Integrable (fun x : ℝ => x ^ 2) G :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hsq_dirac : Integrable (fun x : ℝ => x ^ 2) (Measure.dirac a) :=
    integrable_dirac (by simp)
  have hsq_F : Integrable (fun x : ℝ => x ^ 2) F :=
    (hsq_G.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hsq_dirac.smul_measure ENNReal.ofReal_ne_top)
  have hL2 : MemLp id 2 F :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_F
  have hid_G : Integrable (fun x : ℝ => x) G :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two
  have hid_dirac : Integrable (fun x : ℝ => x) (Measure.dirac a) :=
    integrable_dirac (by simp)
  have hmean : (∫ x : ℝ, x ∂F) = θ₀ := by
    rw [integral_add_measure (hid_G.smul_measure ENNReal.ofReal_ne_top)
      (hid_dirac.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure]
    dsimp [G]
    rw [ProbabilityTheory.integral_id_gaussianReal, integral_dirac _ a]
    simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε),
      ENNReal.toReal_ofReal hε0.le, a]
    field_simp [hε0.ne']
    ring
  exact ⟨hprob, hL2, hmean⟩

/-- PSE Result (13.17 failure of uniform size control).
Over the unrestricted finite-variance null class `𝓕₀ = nonparametricMeanNullClass θ₀`, for every
sample size `n ≥ 2` and every critical threshold `c ∈ ℝ`, the finite-sample uniform size of the
upper-tailed (`T_n > c`), lower-tailed (`T_n < c`), and two-sided (`|T_n| > c`) t-tests all equal
`1`. -/
theorem result_13_17_failure_uniform_size_control {n : ℕ} (hn : 2 ≤ n) (θ₀ c : ℝ) :
    let 𝓕₀ := nonparametricMeanNullClass θ₀
    (⨆ F : 𝓕₀, (Measure.pi fun _ : Fin n => F.1).real {x | c < sampleTStat n θ₀ x}) = 1 ∧
      (⨆ F : 𝓕₀, (Measure.pi fun _ : Fin n => F.1).real {x | sampleTStat n θ₀ x < c}) = 1 ∧
      (⨆ F : 𝓕₀, (Measure.pi fun _ : Fin n => F.1).real {x | c < |sampleTStat n θ₀ x|}) = 1 := by
  dsimp only
  set 𝓕₀ := nonparametricMeanNullClass θ₀
  have : Nonempty 𝓕₀ := (nonparametricMeanNullClass_nonempty θ₀).to_subtype
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hT_meas : ∀ μ₀ : ℝ, Measurable (sampleTStat n μ₀) := fun μ₀ =>
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const μ₀).const_mul
      (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
  have hupper : ∀ (θ' c' : ℝ),
      (⨆ F : nonparametricMeanNullClass θ',
        (Measure.pi fun _ : Fin n => F.1).real {x | c' < sampleTStat n θ' x}) = 1 := by
    intro θ' c'
    have hne' : Nonempty (nonparametricMeanNullClass θ') :=
      (nonparametricMeanNullClass_nonempty θ').to_subtype
    have hbdd' : BddAbove (range fun F : nonparametricMeanNullClass θ' =>
        (Measure.pi fun _ : Fin n => F.1).real {x | c' < sampleTStat n θ' x}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨F, rfl⟩
      have : IsProbabilityMeasure F.1 := F.2.1
      exact measureReal_le_one
    refine le_antisymm (ciSup_le fun F => ?_) ?_
    · have : IsProbabilityMeasure F.1 := F.2.1
      exact measureReal_le_one
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      set δ' : ℝ := min (δ / 3) (1 / 4)
      have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
      let P_std : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      have hind_std : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) P_std :=
        ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
      have hZ_std : ∀ i : Fin n, HasLaw (fun z : Fin n → ℝ => z i) (gaussianReal 0 1) P_std :=
        fun i => ⟨(measurable_pi_apply i).aemeasurable,
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq⟩
      obtain ⟨_, hchi_std, _⟩ := Hansen_PSE.Ch06.theorem_6_12 P_std hn
        (fun i => measurable_pi_apply i) zero_lt_one hind_std hZ_std
      have hs_pos_ae : ∀ᵐ z ∂P_std,
          0 < Hansen_PSE.Ch06.sampleStdDev (fun i y => y i) z := by
        let Q_z : (Fin n → ℝ) → ℝ := fun z =>
          ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar (fun i y => y i) z / (1 : ℝ≥0)
        have hQz_meas : Measurable Q_z :=
          ((Hansen_PSE.Ch06.measurable_sampleVar fun i => measurable_pi_apply i).const_mul _).div_const _
        have h0 : P_std (Q_z ⁻¹' Iic 0) = 0 := by
          rw [← Measure.map_apply hQz_meas measurableSet_Iic, hchi_std]
          have hk_pos : 0 < (n - 1 : ℕ) := by omega
          exact Hansen_PSE.Common.chiSqReal_Iic_zero (Nat.cast_pos.mpr hk_pos)
        refine ae_iff.mpr (measure_mono_null (fun z hz => ?_) h0)
        simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, Q_z, NNReal.coe_one, div_one] at hz ⊢
        have hs_le : Hansen_PSE.Ch06.sampleStdDev (fun i y => y i) z ≤ 0 := not_lt.mp hz
        have hvar_eq : Hansen_PSE.Ch06.sampleVar (fun i y => y i) z = 0 := by
          by_contra hv_ne
          have hv_pos : 0 < Hansen_PSE.Ch06.sampleVar (fun i y => y i) z :=
            lt_of_le_of_ne (Hansen_PSE.Ch06.sampleVar_nonneg _ z) (Ne.symm hv_ne)
          exact not_lt_of_ge hs_le (Real.sqrt_pos.mpr hv_pos)
        rw [hvar_eq, mul_zero]
      let s_fn : (Fin n → ℝ) → ℝ := Hansen_PSE.Ch06.sampleStdDev (fun i y => y i)
      let T_fn : (Fin n → ℝ) → ℝ := sampleTStat n 0
      have hs_meas : Measurable s_fn :=
        Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i
      have hT0_meas : Measurable T_fn := hT_meas 0
      have hs_cdf_top := ProbabilityTheory.tendsto_cdf_atTop (P_std.map s_fn)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
        (hs_cdf_top.eventually_const_lt (show 1 - δ' < 1 by linarith))
      have hT_cdf_bot := ProbabilityTheory.tendsto_cdf_atBot (P_std.map T_fn)
      obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp
        (hT_cdf_bot.eventually_lt_const hδ'_pos)
      set M : ℝ := max 1 (max M₁ (-M₂ + 1))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM_ge1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM_ge2 : -M ≤ M₂ := by
        have : -M₂ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have hbad1 : P_std.real {z | M < s_fn z} < δ' := by
        have hc := hM₁ M hM_ge1
        rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hs_meas measurableSet_Iic] at hc
        have hcompl : {z : Fin n → ℝ | M < s_fn z} = (s_fn ⁻¹' Iic M)ᶜ := by ext z; simp
        rw [hcompl, probReal_compl_eq_one_sub (hs_meas measurableSet_Iic)]
        linarith
      have hbad2 : P_std.real {z | T_fn z < -M} < δ' := by
        have hc := hM₂ (-M) hM_ge2
        rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hT0_meas measurableSet_Iic] at hc
        have hsub : {z : Fin n → ℝ | T_fn z < -M} ⊆ T_fn ⁻¹' Iic (-M) :=
          fun z (hz : T_fn z < -M) => le_of_lt hz
        exact lt_of_le_of_lt (measureReal_mono hsub) hc
      set K_target : ℝ := max c' 0 + M + 1
      have hK_pos : 0 < K_target := by
        have : 0 ≤ max c' 0 := le_max_right _ _
        linarith
      set η : ℝ := Real.sqrt n / (M * K_target)
      have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hn_rpos) (mul_pos hM_pos hK_pos)
      let vη : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
      let G_η : Measure ℝ := gaussianReal (θ' + 1) vη
      let P_η : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => G_η)
      let aff : ℝ → ℝ := fun z => (θ' + 1) + η * z
      let F_aff : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => aff (z i)
      have hFaff_meas : Measurable F_aff :=
        measurable_pi_iff.mpr fun i =>
          ((measurable_const_mul η).const_add _).comp (measurable_pi_apply i)
      have haff_map : (gaussianReal 0 1).map aff = G_η := by
        change (gaussianReal 0 1).map ((fun y => (θ' + 1) + y) ∘ (fun z => η * z)) = _
        rw [← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
          ProbabilityTheory.gaussianReal_map_const_mul, mul_zero,
          ProbabilityTheory.gaussianReal_map_const_add, zero_add]
        congr 1; ext; simp; rfl
      have hpi_aff : P_std.map F_aff = P_η := by
        have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
          (f := fun _ : Fin n => aff) (fun _ => ((measurable_const_mul η).const_add _).aemeasurable)
        simpa [P_std, P_η, F_aff, haff_map] using h1
      let E_good : Set (Fin n → ℝ) :=
        {z | 0 < s_fn z ∧ s_fn z ≤ M ∧ -M ≤ T_fn z}
      have hPη_ge : P_std.real E_good ≤ P_η.real {x | c' < sampleTStat n θ' x} := by
        rw [← hpi_aff,
          map_measureReal_apply hFaff_meas (measurableSet_lt measurable_const (hT_meas θ'))]
        refine measureReal_mono fun z hz => ?_
        obtain ⟨hs0, hsM, hTM⟩ := hz
        simp only [mem_preimage, Set.mem_ofPred_eq, F_aff]
        have hmean_aff : Hansen_PSE.Ch06.sampleMean (fun i y => y i) (fun i => aff (z i)) =
            (θ' + 1) + η * Hansen_PSE.Ch06.sampleMean (fun i y => y i) z := by
          unfold Hansen_PSE.Ch06.sampleMean
          dsimp [aff]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hn_rpos.ne']
        have hvar_aff : Hansen_PSE.Ch06.sampleVar (fun i y => y i) (fun i => aff (z i)) =
            η ^ 2 * Hansen_PSE.Ch06.sampleVar (fun i y => y i) z := by
          unfold Hansen_PSE.Ch06.sampleVar
          dsimp only
          rw [hmean_aff]
          have hterm : ∀ i : Fin n, (aff (z i) - ((θ' + 1) +
              η * Hansen_PSE.Ch06.sampleMean (fun j y => y j) z)) ^ 2 =
              η ^ 2 * (z i - Hansen_PSE.Ch06.sampleMean (fun j y => y j) z) ^ 2 := by
            intro i; dsimp [aff]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          ring
        have hstd_aff : Hansen_PSE.Ch06.sampleStdDev (fun i y => y i) (fun i => aff (z i)) =
            η * s_fn z := by
          change Real.sqrt (Hansen_PSE.Ch06.sampleVar (fun i y => y i) (fun i => aff (z i))) =
            η * Real.sqrt (Hansen_PSE.Ch06.sampleVar (fun i y => y i) z)
          rw [hvar_aff, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη_pos.le]
        have hT_aff : sampleTStat n θ' (fun i => aff (z i)) =
            Real.sqrt n / (η * s_fn z) + T_fn z := by
          dsimp only [T_fn]
          unfold sampleTStat tStat
          rw [hmean_aff, hstd_aff]
          change Real.sqrt n * (θ' + 1 + η * Hansen_PSE.Ch06.sampleMean (fun i y => y i) z - θ') /
              (η * s_fn z) =
            Real.sqrt n / (η * s_fn z) +
              Real.sqrt n * (Hansen_PSE.Ch06.sampleMean (fun i y => y i) z - 0) / s_fn z
          field_simp [hη_pos.ne', hs0.ne']
          ring
        rw [hT_aff]
        have h1 : Real.sqrt n / (η * M) ≤ Real.sqrt n / (η * s_fn z) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg n) (mul_pos hη_pos hs0)
            (mul_le_mul_of_nonneg_left hsM hη_pos.le)
        have h2 : Real.sqrt n / (η * M) = K_target := by
          dsimp [η]
          field_simp [(Real.sqrt_pos.mpr hn_rpos).ne', hM_pos.ne', hK_pos.ne']
        have hc_le : c' ≤ max c' 0 := le_max_left _ _
        linarith
      have hgood_ge : 1 - 2 * δ' ≤ P_std.real E_good := by
        have hcompl_sub : E_goodᶜ ⊆
            {z | s_fn z ≤ 0} ∪ ({z | M < s_fn z} ∪ {z | T_fn z < -M}) := by
          intro z hz
          simp only [E_good, mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt, not_le] at hz
          rcases hz with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        have hs0_zero : P_std.real {z | s_fn z ≤ 0} = 0 := by
          have hm0 : P_std {z | s_fn z ≤ 0} = 0 := by
            have h := ae_iff.mp hs_pos_ae
            convert h using 2
            ext z; simp [s_fn]
          simp [measureReal_def, hm0]
        have hcompl_le : P_std.real E_goodᶜ ≤ 2 * δ' := by
          calc P_std.real E_goodᶜ
              ≤ P_std.real ({z | s_fn z ≤ 0} ∪ ({z | M < s_fn z} ∪ {z | T_fn z < -M})) :=
                measureReal_mono hcompl_sub
            _ ≤ P_std.real {z | s_fn z ≤ 0} +
                P_std.real ({z | M < s_fn z} ∪ {z | T_fn z < -M}) := measureReal_union_le _ _
            _ ≤ 0 + (P_std.real {z | M < s_fn z} + P_std.real {z | T_fn z < -M}) := by
                rw [hs0_zero]
                exact add_le_add_right (measureReal_union_le _ _) 0
            _ ≤ 2 * δ' := by linarith
        have hE_meas : MeasurableSet E_good :=
          (measurableSet_lt measurable_const hs_meas).inter
            ((measurableSet_le hs_meas measurable_const).inter
              (measurableSet_le measurable_const hT0_meas))
        have hprob_compl := probReal_compl_eq_one_sub (μ := P_std) hE_meas
        linarith
      set ε : ℝ := min (1 / 2) (δ' / (n : ℝ))
      have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ'_pos hn_rpos)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hbern : 1 - δ' ≤ (1 - ε) ^ n := by
        have h1 : 1 + (n : ℝ) * (-ε) ≤ (1 + (-ε)) ^ n :=
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) n
        have h1' : 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
          simpa [sub_eq_add_neg, mul_neg] using h1
        have hnε : (n : ℝ) * ε ≤ δ' := by
          have : ε ≤ δ' / (n : ℝ) := min_le_right _ _
          have hm := mul_le_mul_of_nonneg_left this hn_rpos.le
          rwa [mul_div_cancel₀ _ hn_rpos.ne'] at hm
        linarith
      let F_wit : Measure ℝ :=
        ENNReal.ofReal (1 - ε) • G_η + ENNReal.ofReal ε • Measure.dirac (θ' - (1 - ε) / ε)
      have hF_mem : F_wit ∈ nonparametricMeanNullClass θ' :=
        contaminated_gaussian_mem_nullClass θ' hε0 hε1 hη_pos
      have hcontam := pi_contaminated_measureReal_ge G_η (θ' - (1 - ε) / ε) hε0 hε1
        (S := {x | c' < sampleTStat n θ' x}) (measurableSet_lt measurable_const (hT_meas θ'))
      have hprod_ge : 1 - 3 * δ' ≤ (1 - ε) ^ n * P_η.real {x | c' < sampleTStat n θ' x} := by
        have hp2 : 0 ≤ 1 - 2 * δ' := by
          have : δ' ≤ 1 / 4 := min_le_right _ _
          linarith
        have hm : (1 - δ') * (1 - 2 * δ') ≤
            (1 - ε) ^ n * P_η.real {x | c' < sampleTStat n θ' x} :=
          mul_le_mul hbern (hgood_ge.trans hPη_ge) hp2 (pow_nonneg (by linarith) n)
        have hexpand : 1 - 3 * δ' ≤ (1 - δ') * (1 - 2 * δ') := by nlinarith
        linarith
      have hsup_ge := le_ciSup hbdd' ⟨F_wit, hF_mem⟩
      have hδ'_le : 3 * δ' ≤ δ := by
        have : δ' ≤ δ / 3 := min_le_left _ _
        linarith
      linarith
  refine ⟨hupper θ₀ c, ?_, ?_⟩
  · have hbdd_lo : BddAbove (range fun F : 𝓕₀ =>
        (Measure.pi fun _ : Fin n => F.1).real {x | sampleTStat n θ₀ x < c}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨F, rfl⟩
      have : IsProbabilityMeasure F.1 := F.2.1
      exact measureReal_le_one
    refine le_antisymm (ciSup_le fun F => ?_) ?_
    · have : IsProbabilityMeasure F.1 := F.2.1
      exact measureReal_le_one
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hsup_neg := hupper (-θ₀) (-c)
      have hlt : 1 - δ < ⨆ G : nonparametricMeanNullClass (-θ₀),
          (Measure.pi fun _ : Fin n => G.1).real {y | -c < sampleTStat n (-θ₀) y} := by
        rw [hsup_neg]; linarith
      have hne_neg : Nonempty (nonparametricMeanNullClass (-θ₀)) :=
        (nonparametricMeanNullClass_nonempty (-θ₀)).to_subtype
      obtain ⟨G, hG_gt⟩ := exists_lt_of_lt_ciSup hlt
      have : IsProbabilityMeasure G.1 := G.2.1
      let F_ref : Measure ℝ := G.1.map Neg.neg
      have hFref_prob : IsProbabilityMeasure F_ref :=
        ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have hF_ref_mem : F_ref ∈ 𝓕₀ := by
        refine ⟨hFref_prob, ?_, ?_⟩
        · have hsq : Integrable (fun x : ℝ => x ^ 2) F_ref := by
            rw [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
              measurable_neg.aemeasurable]
            exact G.2.2.1.integrable_sq.congr (ae_of_all _ fun x => by simp [Function.comp])
          exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq
        · change (∫ x : ℝ, id x ∂F_ref) = θ₀
          rw [integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
          dsimp only [id]
          rw [integral_neg, G.2.2.2, neg_neg]
      let F_neg : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => -y i
      have hFneg_meas : Measurable F_neg :=
        measurable_pi_iff.mpr fun i => measurable_neg.comp (measurable_pi_apply i)
      have hpi_neg : (Measure.pi fun _ : Fin n => G.1).map F_neg =
          Measure.pi (fun _ : Fin n => F_ref) := by
        simpa [F_ref, F_neg] using Measure.pi_map_pi (μ := fun _ : Fin n => G.1)
          (f := fun _ : Fin n => Neg.neg) (fun _ => measurable_neg.aemeasurable)
      have hT_neg : ∀ y : Fin n → ℝ,
          sampleTStat n θ₀ (F_neg y) = -sampleTStat n (-θ₀) y := by
        intro y
        have hm_neg : Hansen_PSE.Ch06.sampleMean (fun i z => z i) (F_neg y) =
            -Hansen_PSE.Ch06.sampleMean (fun i z => z i) y := by
          unfold Hansen_PSE.Ch06.sampleMean; dsimp [F_neg]; rw [Finset.sum_neg_distrib]; ring
        have hv_neg : Hansen_PSE.Ch06.sampleVar (fun i z => z i) (F_neg y) =
            Hansen_PSE.Ch06.sampleVar (fun i z => z i) y := by
          unfold Hansen_PSE.Ch06.sampleVar; dsimp [F_neg]; rw [hm_neg]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        unfold sampleTStat tStat Hansen_PSE.Ch06.sampleStdDev
        rw [hm_neg, hv_neg]
        ring
      have hprob_eq : (Measure.pi fun _ : Fin n => F_ref).real {x | sampleTStat n θ₀ x < c} =
          (Measure.pi fun _ : Fin n => G.1).real {y | -c < sampleTStat n (-θ₀) y} := by
        rw [← hpi_neg, map_measureReal_apply hFneg_meas
          (measurableSet_lt (hT_meas θ₀) measurable_const)]
        congr 1
        ext y
        simp only [mem_preimage, Set.mem_ofPred_eq, hT_neg y]
        constructor <;> intro h <;> linarith
      have hle_sup := le_ciSup hbdd_lo ⟨F_ref, hF_ref_mem⟩
      linarith
  · have hbdd_abs : BddAbove (range fun F : 𝓕₀ =>
        (Measure.pi fun _ : Fin n => F.1).real {x | c < |sampleTStat n θ₀ x|}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨F, rfl⟩
      have : IsProbabilityMeasure F.1 := F.2.1
      exact measureReal_le_one
    refine le_antisymm (ciSup_le fun F => ?_) ?_
    · have : IsProbabilityMeasure F.1 := F.2.1
      exact measureReal_le_one
    · have hle_iSup : (⨆ F : 𝓕₀,
          (Measure.pi fun _ : Fin n => F.1).real {x | max c 0 < sampleTStat n θ₀ x}) ≤
          ⨆ F : 𝓕₀, (Measure.pi fun _ : Fin n => F.1).real {x | c < |sampleTStat n θ₀ x|} := by
        refine ciSup_mono hbdd_abs fun F => ?_
        have : IsProbabilityMeasure F.1 := F.2.1
        refine measureReal_mono fun x hx => ?_
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact lt_of_le_of_lt (le_max_left c 0) (lt_of_lt_of_le hx (le_abs_self _))
      rw [hupper θ₀ (max c 0)] at hle_iSup
      exact hle_iSup

/-- PSE Result (13.17 failure of uniform size control).
Consequently, for every critical threshold `c ∈ ℝ`, the uniform asymptotic size
(`uniformAsymptoticSize`) of the upper-tailed, lower-tailed, and two-sided t-tests over
`nonparametricMeanNullClass θ₀` equals `1`. -/
theorem result_13_17_failure_uniformAsymptoticSize (θ₀ c : ℝ) :
    let 𝓕₀ := nonparametricMeanNullClass θ₀
    let P_prod : ∀ n, Measure ℝ → Measure (Fin n → ℝ) :=
      fun n F => Measure.pi (fun _ : Fin n => F)
    uniformAsymptoticSize P_prod 𝓕₀
        (fun n => Set.indicator {x | c < sampleTStat n θ₀ x} 1) = 1 ∧
      uniformAsymptoticSize P_prod 𝓕₀
        (fun n => Set.indicator {x | sampleTStat n θ₀ x < c} 1) = 1 ∧
      uniformAsymptoticSize P_prod 𝓕₀
        (fun n => Set.indicator {x | c < |sampleTStat n θ₀ x|} 1) = 1 := by
  dsimp only
  set 𝓕₀ := nonparametricMeanNullClass θ₀
  let P_prod : ∀ n, Measure ℝ → Measure (Fin n → ℝ) :=
    fun n F => Measure.pi (fun _ : Fin n => F)
  have hT_meas : ∀ n : ℕ, Measurable (sampleTStat n θ₀) := fun n =>
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const θ₀).const_mul
      (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
  have hlim_one : ∀ (R : ∀ n, Set (Fin n → ℝ)), (∀ n, MeasurableSet (R n)) →
      (∀ n, 2 ≤ n → (⨆ F : 𝓕₀, (P_prod n F.1).real (R n)) = 1) →
      uniformAsymptoticSize P_prod 𝓕₀ (fun n => Set.indicator (R n) 1) = 1 := by
    intro R hRm hR1
    unfold uniformAsymptoticSize
    have hev : (fun n => uniformSize (P_prod n) 𝓕₀ (Set.indicator (R n) 1)) =ᶠ[atTop]
        fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      unfold uniformSize StatLean.HypothesisTesting.power
      simp_rw [integral_indicator_one (hRm n)]
      exact hR1 n hn
    exact (tendsto_const_nhds.congr' hev.symm).limsup_eq
  refine ⟨hlim_one _ (fun n => measurableSet_lt measurable_const (hT_meas n))
      (fun n hn => (result_13_17_failure_uniform_size_control hn θ₀ c).1),
    hlim_one _ (fun n => measurableSet_lt (hT_meas n) measurable_const)
      (fun n hn => (result_13_17_failure_uniform_size_control hn θ₀ c).2.1),
    hlim_one _ (fun n => measurableSet_lt measurable_const (hT_meas n).abs)
      (fun n hn => (result_13_17_failure_uniform_size_control hn θ₀ c).2.2)⟩

/-- PSE Result (13.17 failure of uniform size control).
Bahadur-Savage trivial power: for every `n`, every measurable rejection region `S ⊆ ℝⁿ` whose
rejection probability is at most `α` under every `G ∈ nonparametricMeanNullClass θ₀` also has
rejection probability at most `α` under every probability law `F` with `MemLp id 2 F` (whatever
its mean). -/
theorem result_13_17_failure_uniform_size_control_trivial_power {n : ℕ} (θ₀ : ℝ)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF : MemLp id 2 F)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {α : ℝ}
    (hlevel : ∀ G ∈ nonparametricMeanNullClass θ₀,
      (Measure.pi fun _ : Fin n => G).real S ≤ α) :
    (Measure.pi fun _ : Fin n => F).real S ≤ α := by
  set m : ℝ := ∫ x : ℝ, x ∂F with hm
  have hmem : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac ((θ₀ - (1 - ε) * m) / ε) ∈
        nonparametricMeanNullClass θ₀ := by
    intro ε hε0 hε1
    set a : ℝ := (θ₀ - (1 - ε) * m) / ε with ha
    have hprob : IsProbabilityMeasure
        (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac a) := by
      refine ⟨?_⟩
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hε0.le]
      ring_nf
      exact ENNReal.ofReal_one
    have hsq_F : Integrable (fun x : ℝ => x ^ 2) F := hF.integrable_sq
    have hsq_dirac : Integrable (fun x : ℝ => x ^ 2) (Measure.dirac a) :=
      integrable_dirac (by simp)
    have hsq : Integrable (fun x : ℝ => x ^ 2)
        (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac a) :=
      (hsq_F.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hsq_dirac.smul_measure ENNReal.ofReal_ne_top)
    have hL2 : MemLp id 2 (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac a) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq
    have hid_F : Integrable (fun x : ℝ => x) F := hF.integrable one_le_two
    have hid_dirac : Integrable (fun x : ℝ => x) (Measure.dirac a) := integrable_dirac (by simp)
    have hεa : ε * a = θ₀ - (1 - ε) * m := by
      rw [ha]
      field_simp
    have hmean : (∫ x : ℝ, x ∂(ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac a))
        = θ₀ := by
      rw [integral_add_measure (hid_F.smul_measure ENNReal.ofReal_ne_top)
        (hid_dirac.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac _ a]
      simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε), ENNReal.toReal_ofReal hε0.le,
        smul_eq_mul]
      rw [← hm]
      linarith
    exact ⟨hprob, hL2, hmean⟩
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) ^ n * (Measure.pi fun _ : Fin n => F).real S ≤ α := by
    intro ε hε0 hε1
    exact (pi_contaminated_measureReal_ge F ((θ₀ - (1 - ε) * m) / ε) hε0 hε1 hS).trans
      (hlevel _ (hmem ε hε0 hε1))
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto
      (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1)) ^ n * (Measure.pi fun _ : Fin n => F).real S)
      atTop (𝓝 ((1 - 0) ^ n * (Measure.pi fun _ : Fin n => F).real S)) :=
    ((tendsto_const_nhds.sub h0).pow n).mul_const _
  have hlim := le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun k hk => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply hbound
    · positivity
    · rw [div_lt_one hpos]
      linarith⟩)
  simpa using hlim

end Hansen_PSE.Ch13
