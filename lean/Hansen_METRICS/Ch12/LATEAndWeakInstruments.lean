import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics
import StatLean.CausalInference.IV.LATE
import Hansen_PSE.Common.NoncentralChiSq
import Mathlib.Probability.Distributions.Cauchy

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe v

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

/-! ### Assumption 12.3 and Result 12.34 (Wald Identification of LATE) -/

/-- ECON Assumption 12.3.
Instrument independence `U ⟂ Z` (`IndepFun U Z P`) and almost-sure monotonicity (no Defiers)
`P[X(1) - X(0) < 0] = 0`, where `X(z) = ind (g z U)` (`z ∈ {false, true}`). -/
structure Assumption12_3 {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰]
    (P : Measure Ω) (U : Ω → 𝒰) (Z : Ω → Bool) (g : Bool → 𝒰 → Bool) : Prop where
  indep : IndepFun U Z P
  no_defiers_ae :
    P {ω | StatLean.CausalInference.ind (g true (U ω)) -
      StatLean.CausalInference.ind (g false (U ω)) < 0} = 0

/-- ECON Result (12.34 Wald identification of LATE).
Under `Assumption12_3 P U Z g`, potential outcomes `Y(x) = h(x, U)` and `X(z) = ind(g(z, U))`
with measurable `U, Z, g(z, ·), h(x, ·)`, integrable `Y(0), Y(1)`, non-degenerate binary instrument
`P(Z = 1) > 0` and `P(Z = 0) > 0`, and positive Complier share `P.real {X(1) > X(0)} > 0`:
1. First-stage relevance: `E[X | Z = 1] - E[X | Z = 0] = P.real {X(1) > X(0)} > 0`.
2. Wald identification of LATE (12.68):
   `E[Y(1) - Y(0) | X(1) > X(0)] = (E[Y | Z = 1] - E[Y | Z = 0]) / (E[X | Z = 1] - E[X | Z = 0])`. -/
theorem result_12_34_wald_identification_late
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → 𝒰} {Z : Ω → Bool}
    {g : Bool → 𝒰 → Bool} {h : Bool → 𝒰 → ℝ}
    (hassm : Assumption12_3 P U Z g)
    (hU_meas : Measurable U) (hZ_meas : Measurable Z)
    (hg1_meas : Measurable (g true)) (hg0_meas : Measurable (g false))
    (hh1_meas : Measurable (h true)) (hh0_meas : Measurable (h false))
    (hi1 : Integrable (fun ω => h true (U ω)) P)
    (hi0 : Integrable (fun ω => h false (U ω)) P)
    (hZ1 : P {ω | Z ω = true} ≠ 0) (hZ0 : P {ω | Z ω = false} ≠ 0)
    (hcomp_pos : 0 < P.real {ω |
      StatLean.CausalInference.ind (g false (U ω)) <
        StatLean.CausalInference.ind (g true (U ω))}) :
    let Y1 : Ω → ℝ := fun ω => h true (U ω)
    let Y0 : Ω → ℝ := fun ω => h false (U ω)
    let X1 : Ω → ℝ := fun ω => StatLean.CausalInference.ind (g true (U ω))
    let X0 : Ω → ℝ := fun ω => StatLean.CausalInference.ind (g false (U ω))
    let X_bool : Ω → Bool := fun ω => if Z ω then g true (U ω) else g false (U ω)
    let X : Ω → ℝ := fun ω => StatLean.CausalInference.ind (X_bool ω)
    let Y : Ω → ℝ := fun ω => h (X_bool ω) (U ω)
    let complierSet : Set Ω := {ω | X0 ω < X1 ω}
    let LATE : ℝ := ∫ ω, (Y1 ω - Y0 ω) ∂(P[|complierSet])
    ∫ ω, X ω ∂(P[|{ω | Z ω = true}]) - ∫ ω, X ω ∂(P[|{ω | Z ω = false}]) =
        P.real complierSet ∧
      LATE =
        (∫ ω, Y ω ∂(P[|{ω | Z ω = true}]) - ∫ ω, Y ω ∂(P[|{ω | Z ω = false}])) /
          (∫ ω, X ω ∂(P[|{ω | Z ω = true}]) - ∫ ω, X ω ∂(P[|{ω | Z ω = false}])) := by
  intro Y1 Y0 X1 X0 X_bool X Y complierSet LATE
  open StatLean.CausalInference in
  set N_def : Set Ω := {ω | g true (U ω) = false ∧ g false (U ω) = true}
  have hN_eq : N_def = {ω | ind (g true (U ω)) - ind (g false (U ω)) < 0} := by
    ext ω
    simp only [N_def, Set.mem_ofPred_eq]
    cases h1 : g true (U ω) <;> cases h0 : g false (U ω) <;> simp [ind]
  have hN_null : P N_def = 0 := hN_eq ▸ hassm.no_defiers_ae
  let d1' : Ω → Bool := fun ω => g true (U ω) || g false (U ω)
  let d0' : Ω → Bool := fun ω => g false (U ω)
  let y1' : Ω → ℝ := fun ω => h (d1' ω) (U ω)
  let y0' : Ω → ℝ := fun ω => h (d0' ω) (U ω)
  have hd1'_meas : Measurable d1' :=
    (measurable_of_countable (fun p : Bool × Bool => p.1 || p.2)).comp
      ((hg1_meas.comp hU_meas).prodMk (hg0_meas.comp hU_meas))
  have hd0'_meas : Measurable d0' := hg0_meas.comp hU_meas
  have hy1'_eq : y1' = fun ω => if d1' ω = true then h true (U ω) else h false (U ω) := by
    ext ω; dsimp [y1']; cases d1' ω <;> rfl
  have hy0'_eq : y0' = fun ω => if d0' ω = true then h true (U ω) else h false (U ω) := by
    ext ω; dsimp [y0']; cases d0' ω <;> rfl
  have hy1'_meas : Measurable y1' := by
    rw [hy1'_eq]
    exact Measurable.ite (hd1'_meas (measurableSet_singleton true))
      (hh1_meas.comp hU_meas) (hh0_meas.comp hU_meas)
  have hy0'_meas : Measurable y0' := by
    rw [hy0'_eq]
    exact Measurable.ite (hd0'_meas (measurableSet_singleton true))
      (hh1_meas.comp hU_meas) (hh0_meas.comp hU_meas)
  have hi1' : Integrable y1' P :=
    Integrable.mono' (hi1.norm.add hi0.norm) hy1'_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        change ‖h (d1' ω) (U ω)‖ ≤ ‖h true (U ω)‖ + ‖h false (U ω)‖
        cases d1' ω <;>
          linarith [norm_nonneg (h true (U ω)), norm_nonneg (h false (U ω))])
  have hi0' : Integrable y0' P :=
    Integrable.mono' (hi1.norm.add hi0.norm) hy0'_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        change ‖h (d0' ω) (U ω)‖ ≤ ‖h true (U ω)‖ + ‖h false (U ω)‖
        cases d0' ω <;>
          linarith [norm_nonneg (h true (U ω)), norm_nonneg (h false (U ω))])
  have hrand' : IVRandomized P Z d1' d0' y1' y0' := by
    let φ : 𝒰 → (Bool × Bool) × (ℝ × ℝ) := fun u =>
      let b1 := g true u || g false u
      let b0 := g false u
      ((b1, b0), (if b1 = true then h true u else h false u,
        if b0 = true then h true u else h false u))
    have hφ_meas : Measurable φ := by
      have hb1 : Measurable (fun u => g true u || g false u) :=
        (measurable_of_countable (fun p : Bool × Bool => p.1 || p.2)).comp (hg1_meas.prodMk hg0_meas)
      refine (hb1.prodMk hg0_meas).prodMk ?_
      exact (Measurable.ite (hb1 (measurableSet_singleton true)) hh1_meas hh0_meas).prodMk
        (Measurable.ite (hg0_meas (measurableSet_singleton true)) hh1_meas hh0_meas)
    have hc := hassm.indep.comp hφ_meas measurable_id
    refine hc.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    dsimp only [Function.comp_apply, φ, d1', d0', y1', y0']
    cases g true (U ω) <;> cases g false (U ω) <;> rfl
  have hmono' : NoDefiers d1' d0' := fun ω h0 => by
    dsimp [d1', d0'] at h0 ⊢; rw [h0, Bool.or_true]
  have hexcl' : ExclusionRestriction d1' d0' y1' y0' := fun ω heq => by
    dsimp [y1', y0']; rw [heq]
  have hcomp_set_eq : typeSet d1' d0' ComplianceType.complier = complierSet := by
    ext ω
    simp only [typeSet, ComplianceType.of, complierSet, X0, X1, d1', d0', Set.mem_ofPred_eq]
    cases h1 : g true (U ω) <;> cases h0 : g false (U ω) <;> simp [ind]
  have hcace_eq : cace P d1' d0' y1' y0' = LATE := by
    dsimp [cace, LATE]
    rw [hcomp_set_eq]
    have hcomp_meas : MeasurableSet complierSet := by
      rw [← hcomp_set_eq]
      have h1 : typeSet d1' d0' ComplianceType.complier =
          {ω | d1' ω = true} ∩ {ω | d0' ω = false} := by
        ext ω
        simp only [typeSet, ComplianceType.of, Set.mem_ofPred_eq, Set.mem_inter_iff]
        cases h1 : d1' ω <;> cases h0 : d0' ω <;> simp
      rw [h1]
      exact (hd1'_meas (measurableSet_singleton true)).inter
        (hd0'_meas (measurableSet_singleton false))
    rw [integral_cond_eq_setIntegral, integral_cond_eq_setIntegral]
    congr 1
    refine setIntegral_congr_fun hcomp_meas fun ω hω => ?_
    rw [← hcomp_set_eq] at hω
    simp only [typeSet, ComplianceType.of, Set.mem_ofPred_eq] at hω
    have hd : d1' ω = true ∧ d0' ω = false := by
      cases h1 : d1' ω <;> cases h0 : d0' ω <;> simp_all
    dsimp [y1', y0', Y1, Y0]
    rw [hd.1, hd.2]
  have hae_d1 : ∀ᵐ ω ∂P, d1' ω = g true (U ω) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hne => ?_) hN_null
    dsimp [d1', N_def] at hne ⊢
    cases h1 : g true (U ω) <;> cases h0 : g false (U ω) <;> simp_all
  have hcond_ae : ∀ {S : Set Ω} {f₁ f₂ : Ω → ℝ}, (∀ᵐ ω ∂P, f₁ ω = f₂ ω) →
      ∫ ω, f₁ ω ∂(P[|S]) = ∫ ω, f₂ ω ∂(P[|S]) := by
    intro S f₁ f₂ hae
    exact integral_congr_ae (ProbabilityTheory.cond_absolutelyContinuous.ae_le hae)
  have hX_ae : (fun ω => ind (obsTreat Z d1' d0' ω)) =ᵐ[P] X := by
    filter_upwards [hae_d1] with ω hω
    dsimp [obsTreat, X, X_bool, d0']
    cases Z ω <;> simp [hω]
  have hY_ae : obs Z y1' y0' =ᵐ[P] Y := by
    filter_upwards [hae_d1] with ω hω
    dsimp [obs, y1', y0', Y, X_bool, d0']
    cases Z ω <;> simp [hω]
  have hfs' := firstStage_eq_prob_complier hrand' hmono' hZ_meas hd1'_meas hd0'_meas
    hy1'_meas hy0'_meas hZ1 hZ0
  have hfs_X : ∫ ω, X ω ∂(P[|{ω | Z ω = true}]) - ∫ ω, X ω ∂(P[|{ω | Z ω = false}]) =
      ittContrast P Z (fun ω => ind (obsTreat Z d1' d0' ω)) := by
    dsimp [ittContrast, primaFacie, treatedEvent]
    rw [hcond_ae hX_ae, hcond_ae hX_ae]
  rw [hcomp_set_eq, ← measureReal_def] at hfs'
  have hrel' : ittContrast P Z (fun ω => ind (obsTreat Z d1' d0' ω)) ≠ 0 := by
    rw [hfs']; exact hcomp_pos.ne'
  have hwald := cace_eq_wald_ratio hrand' hmono' hexcl' hZ_meas hd1'_meas hd0'_meas
    hy1'_meas hy0'_meas hi1' hi0' hZ1 hZ0 hrel'
  rw [hcace_eq, hcond_ae hY_ae, hcond_ae hY_ae, hcond_ae hX_ae, hcond_ae hX_ae] at hwald
  exact ⟨hfs_X.trans hfs', hwald⟩

/-! ### Result 12.38 (Worst-Case Local-to-Zero t-Statistic & Noncentral χ² Tail) -/

/-- ECON Result (12.38 worst-case local-to-zero t-statistic distribution and noncentral chi-square tail probability).
For `ξ ~ N(0, 1)` (`HasLaw ξ (gaussianReal 0 1) P`), `μ ≠ 0`, and `x > 0`, let
`S₁ ω = ξ ω * |1 + ξ ω / μ|` (12.83) and
`G = ProbabilityTheory.cdf (StatLean.HypothesisTesting.noncentralChiSquared 1 ⟨μ ^ 2 / 4, _⟩)`:
1. `(ξ + |μ| / 2) ^ 2` has law `noncentralChiSquared 1 (μ ^ 2 / 4)`.
2. `P.real {ω | x ≤ |S₁ ω|} = P.real {ω | x ≤ |ξ ω * (1 + ξ ω / μ)|}`.
3. Exact noncentral chi-square tail formula (12.84):
   `P.real {ω | x ≤ |S₁ ω|} = 1 - G (μ ^ 2 / 4 + x * |μ|) + G (μ ^ 2 / 4 - x * |μ|)`. -/
theorem result_12_38_worst_case_local_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} (hξ : HasLaw ξ (gaussianReal 0 1) P)
    {μ : ℝ} (hμ : μ ≠ 0) {x : ℝ} (hx : 0 < x) :
    let lam : ℝ≥0 := ⟨μ ^ 2 / 4, by positivity⟩
    let ν_nc : Measure ℝ := StatLean.HypothesisTesting.noncentralChiSquared 1 lam
    let G : ℝ → ℝ := ⇑(ProbabilityTheory.cdf ν_nc)
    let S₁ : Ω → ℝ := fun ω => ξ ω * |1 + ξ ω / μ|
    HasLaw (fun ω => (ξ ω + |μ| / 2) ^ 2) ν_nc P ∧
      P.real {ω | x ≤ |S₁ ω|} = P.real {ω | x ≤ |ξ ω * (1 + ξ ω / μ)|} ∧
      P.real {ω | x ≤ |S₁ ω|} =
        1 - G (μ ^ 2 / 4 + x * |μ|) + G (μ ^ 2 / 4 - x * |μ|) := by
  intro lam ν_nc G S₁
  have : IsProbabilityMeasure (P.map ξ) := by rw [hξ.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hξ.aemeasurable
  set m : ℝ := |μ|
  have hm_pos : 0 < m := abs_pos.mpr hμ
  have hnc_of_std : ∀ {Z : Ω → ℝ}, HasLaw Z (gaussianReal 0 1) P →
      HasLaw (fun ω => (Z ω + m / 2) ^ 2) ν_nc P := by
    intro Z hZ_law
    let μ_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => m / 2)
    let lift0 : ℝ → EuclideanSpace ℝ (Fin 1) := fun z => WithLp.toLp 2 (fun _ => z)
    let lift1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun z => μ_vec + lift0 z
    have hlift0_meas : Measurable lift0 :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ => measurable_id)
    have hlift1_meas : Measurable lift1 := (measurable_const_add μ_vec).comp hlift0_meas
    have hmp0 := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := 0)
    have heval0 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map
        (EuclideanSpace.proj (𝕜 := ℝ) 0) = gaussianReal 0 1 := by
      simpa [Matrix.one_apply, Real.toNNReal_one] using hmp0.map_eq
    have hmap0 : (gaussianReal 0 1).map lift0 =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [← heval0,
        Measure.map_map hlift0_meas (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable]
      have hid : lift0 ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) = id := by
        ext v i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl
      rw [hid, Measure.map_id]
    have hZ0_law : HasLaw (lift0 ∘ Z) (multivariateGaussian 0 1) P :=
      HasLaw.comp ⟨hlift0_meas.aemeasurable, hmap0⟩ hZ_law
    have hZ1_raw := Hansen_PSE.Ch05.theorem_5_15_hasLaw μ_vec (1 : Matrix (Fin 1) (Fin 1) ℝ)
      Matrix.PosSemidef.one hZ0_law
    rw [map_zero, add_zero, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul] at hZ1_raw
    have hnorm_mu : ‖μ_vec‖₊ ^ 2 = lam := by
      apply NNReal.eq
      rw [NNReal.coe_pow, coe_nnnorm, EuclideanSpace.norm_eq]
      simp only [μ_vec, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (sq_nonneg _)]
      change (m / 2) ^ 2 = μ ^ 2 / 4
      dsimp [m]
      rw [div_pow, sq_abs]; norm_num
    have h522 := Hansen_PSE.Ch05.theorem_5_22_part_a 1 μ_vec
    rw [hnorm_mu] at h522
    have hcomp_law := HasLaw.comp (Y := fun z : EuclideanSpace ℝ (Fin 1) => ‖z‖ ^ 2)
      ⟨(continuous_norm.pow 2).measurable.aemeasurable, h522⟩ hZ1_raw
    refine hcomp_law.congr (ae_of_all _ fun ω => ?_)
    dsimp only [Function.comp_apply, lift0, μ_vec]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.add_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
      Matrix.one_mulVec]
    ring
  have hlaw_shift : HasLaw (fun ω => (ξ ω + m / 2) ^ 2) ν_nc P := hnc_of_std hξ
  have habs_S₁ : ∀ ω, |S₁ ω| = |ξ ω * (1 + ξ ω / μ)| := fun ω => by
    dsimp [S₁]; rw [abs_mul, abs_abs, ← abs_mul]
  have heq_set : {ω | x ≤ |S₁ ω|} = {ω | x ≤ |ξ ω * (1 + ξ ω / μ)|} := by
    ext ω; simp [habs_S₁ ω]
  let ξ' : Ω → ℝ := fun ω => if 0 < μ then ξ ω else -ξ ω
  have hξ'_law : HasLaw ξ' (gaussianReal 0 1) P := by
    by_cases hμ_pos : 0 < μ
    · exact hξ.congr (ae_of_all _ fun ω => by simp [ξ', hμ_pos])
    · have hneg_map : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_const_mul (-1 : ℝ) (μ := 0) (v := 1)
      have hneg_law := HasLaw.comp ⟨measurable_neg.aemeasurable, hneg_map⟩ hξ
      exact hneg_law.congr (ae_of_all _ fun ω => by simp [ξ', hμ_pos])
  have habs_eq_ξ' : ∀ ω, |ξ ω * (1 + ξ ω / μ)| = |ξ' ω * (1 + ξ' ω / m)| := by
    intro ω
    by_cases hμ_pos : 0 < μ
    · simp [ξ', hμ_pos, m, abs_of_pos hμ_pos]
    · have hμ_neg : μ < 0 := lt_of_le_of_ne (not_lt.mp hμ_pos) hμ
      have hm_eq : m = -μ := abs_of_neg hμ_neg
      simp only [ξ', hμ_pos, ↓reduceIte, hm_eq]
      have halg : ξ ω * (1 + ξ ω / μ) = -((-ξ ω) * (1 + (-ξ ω) / (-μ))) := by
        field_simp [hμ, neg_ne_zero.mpr hμ]
      rw [halg, abs_neg]
  set W : Ω → ℝ := fun ω => (ξ' ω + m / 2) ^ 2
  have hW_law : HasLaw W ν_nc P := hnc_of_std hξ'_law
  set a : ℝ := μ ^ 2 / 4 - x * m
  set b : ℝ := μ ^ 2 / 4 + x * m
  have hab_lt : a < b := by dsimp [a, b]; linarith [mul_pos hx hm_pos]
  have hevent_eq : {ω | x ≤ |S₁ ω|} = W ⁻¹' (Ioo a b)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioo,
      habs_S₁ ω, habs_eq_ξ' ω]
    have hm_sq : m ^ 2 = μ ^ 2 := sq_abs μ
    have hmul_iff : x ≤ |ξ' ω * (1 + ξ' ω / m)| ↔ x * m ≤ |(ξ' ω) ^ 2 + m * ξ' ω| := by
      have h1 : ξ' ω * (1 + ξ' ω / m) * m = (ξ' ω) ^ 2 + m * ξ' ω := by
        field_simp [hm_pos.ne']; ring
      rw [← mul_le_mul_iff_left₀ hm_pos, ← abs_of_pos hm_pos, ← abs_mul, abs_of_pos hm_pos, h1]
    rw [hmul_iff, ← not_lt, abs_lt]
    apply not_congr
    dsimp [W, a, b]
    rw [← hm_sq]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  have hν_wd : ν_nc = volume.withDensity (fun u => ENNReal.ofReal (ncChiSqPDFReal 1 lam u)) := by
    dsimp only [ν_nc]
    rw [(Hansen_PSE.Ch05.theorem_5_22_part_b (by omega : 0 < 1) lam).1,
      ← ncChiSqReal_eq_withDensity (r := (1 : ℝ)) (by norm_num)]
    unfold ncChiSqReal Hansen_PSE.Common.chiSquared
    congr 1; funext i; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hν_prob : IsProbabilityMeasure ν_nc := by
    have : IsProbabilityMeasure (P.map W) :=
      isProbabilityMeasure_map_of_aemeasurable hW_law.aemeasurable
    rwa [hW_law.map_eq] at this
  have hν_single : ∀ u : ℝ, ν_nc {u} = 0 := fun u => by
    rw [hν_wd]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton u)
  have hν_Ioo : ν_nc.real (Ioo a b) = G b - G a := by
    rw [measureReal_def]
    have hIoc : ν_nc (Ioo a b) = ν_nc (Ioc a b) := by
      have hu : Ioc a b = Ioo a b ∪ {b} := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => (lt_or_eq_of_le h2).imp (fun h => ⟨h1, h⟩) id,
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩) fun he => ⟨he ▸ hab_lt, he.le⟩⟩
      rw [hu, measure_union (Set.disjoint_singleton_right.mpr fun hb => lt_irrefl b hb.2)
        (measurableSet_singleton b), hν_single b, add_zero]
    have hdisj : ν_nc (Iic b) = ν_nc (Iic a) + ν_nc (Ioc a b) := by
      rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hab_lt.le]
    rw [hIoc, ← measureReal_def]
    have hsplit : ν_nc.real (Iic b) = ν_nc.real (Iic a) + ν_nc.real (Ioc a b) := by
      rw [measureReal_def, hdisj, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    have hGa : ν_nc.real (Iic a) = G a := (ProbabilityTheory.cdf_eq_real ν_nc a).symm
    have hGb : ν_nc.real (Iic b) = G b := (ProbabilityTheory.cdf_eq_real ν_nc b).symm
    linarith
  have hcompl_prob : P.real (W ⁻¹' (Ioo a b)ᶜ) = 1 - ν_nc.real (Ioo a b) := by
    rw [measureReal_def,
      ← Measure.map_apply_of_aemeasurable hW_law.aemeasurable measurableSet_Ioo.compl,
      hW_law.map_eq, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Ioo]
  refine ⟨hlaw_shift, congrArg P.real heq_set, ?_⟩
  rw [hevent_eq, hcompl_prob, hν_Ioo]
  ring

/-! ### Result 12.35 (IV and t-Statistic Under Complete Identification Failure) -/

private lemma euclideanSpace_sum_apply_c {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  simp


private lemma tendsto_probReal_Iic_of_tendstoInDistribution_c
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → ℝ} {W₀ : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop W₀ (fun _ => P) P')
    {c : ℝ} (hnull : (P'.map W₀) {c} = 0) :
    Tendsto (fun n => P.real {ω | W n ω ≤ c}) atTop (𝓝 ((P'.map W₀).real (Iic c))) := by
  have h1 : ∀ n, IsProbabilityMeasure (P.map (W n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW.forall_aemeasurable n)
  have h0 : IsProbabilityMeasure (P'.map W₀) :=
    isProbabilityMeasure_map_of_aemeasurable hW.aemeasurable_limit
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (W n), h1 n⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨P'.map W₀, h0⟩
  have hfrontier : (μ₀ : Measure ℝ) (frontier (Iic c)) = 0 := by
    rw [frontier_Iic]; exact hnull
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hfrontier
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (μ₀ : Measure ℝ) (Iic c))).comp ht
  refine hreal.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply, Measure.real]
  congr 1
  exact Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Iic


private lemma memLp_two_mul_of_condExp_sq_eq_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ U₀ : Ω → ℝ} (hZ_meas : Measurable Z₀) (hZ2 : MemLp Z₀ 2 P) (hU2 : MemLp U₀ 2 P)
    (hcond : P[fun ω => (U₀ ω) ^ 2 | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P] (fun _ => (1 : ℝ))) :
    MemLp (fun ω => Z₀ ω * U₀ ω) 2 P := by
  have hmZ_le : MeasurableSpace.comap Z₀ inferInstance ≤ mΩ := hZ_meas.comap_le
  have hU_sq_int : Integrable (fun ω => (U₀ ω) ^ 2) P := hU2.integrable_sq
  have hZ_sq_int : Integrable (fun ω => (Z₀ ω) ^ 2) P := hZ2.integrable_sq
  let b : ℕ → Ω → ℝ := fun M ω => min ((Z₀ ω) ^ 2) (M : ℝ)
  have hb_mZ : ∀ M : ℕ, StronglyMeasurable[MeasurableSpace.comap Z₀ inferInstance] (b M) := fun M => by
    have hm : Measurable (fun z : ℝ => min (z ^ 2) (M : ℝ)) :=
      (continuous_id.pow 2).min continuous_const |>.measurable
    exact (hm.comp (@Measurable.of_comap_le Ω ℝ (MeasurableSpace.comap Z₀ inferInstance) _ Z₀ le_rfl)).stronglyMeasurable
  have hbU_int : ∀ M : ℕ, Integrable (fun ω => b M ω * (U₀ ω) ^ 2) P := fun M => by
    refine (hU_sq_int.const_mul (M : ℝ)).mono'
      (((hb_mZ M).mono hmZ_le).aestronglyMeasurable.mul hU_sq_int.aestronglyMeasurable)
      (ae_of_all P fun ω => ?_)
    have hb_nn : 0 ≤ b M ω := le_min (sq_nonneg _) (Nat.cast_nonneg M)
    have hb_le : b M ω ≤ (M : ℝ) := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hb_le (sq_nonneg _)
  have hb_int_le : ∀ M : ℕ, ∫ ω, b M ω * (U₀ ω) ^ 2 ∂P ≤ ∫ ω, (Z₀ ω) ^ 2 ∂P := fun M => by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap Z₀ inferInstance) (hb_mZ M) (hbU_int M) hU_sq_int
    have hae : P[(b M) * (fun ω => (U₀ ω) ^ 2) | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P] b M := by
      refine hpull.trans ?_
      filter_upwards [hcond] with ω hω
      change b M ω * P[fun ω' => (U₀ ω') ^ 2 | MeasurableSpace.comap Z₀ inferInstance] ω = b M ω
      rw [hω, mul_one]
    have hb_int : Integrable (b M) P := by
      refine hZ_sq_int.mono' ((hb_mZ M).mono hmZ_le).aestronglyMeasurable (ae_of_all P fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg M))]
      exact min_le_left _ _
    have heq : ∫ ω, b M ω * (U₀ ω) ^ 2 ∂P = ∫ ω, b M ω ∂P := by
      change ∫ ω, ((b M) * (fun ω' => (U₀ ω') ^ 2)) ω ∂P = _
      rw [← integral_condExp hmZ_le, integral_congr_ae hae]
    rw [heq]
    exact integral_mono hb_int hZ_sq_int fun ω => min_le_left _ _
  -- Monotone convergence on lintegral to deduce Integrable ((Z₀ * U₀)^2)
  have hmono : Monotone (fun M : ℕ => fun ω : Ω => ENNReal.ofReal (b M ω * (U₀ ω) ^ 2)) := by
    intro M₁ M₂ hle ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact min_le_min_left _ (Nat.cast_le.mpr hle)
  have hmeas_M : ∀ M : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (b M ω * (U₀ ω) ^ 2)) P :=
    fun M => (hbU_int M).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsup_pt : ∀ ω : Ω,
      (⨆ M : ℕ, ENNReal.ofReal (b M ω * (U₀ ω) ^ 2)) =
        ENNReal.ofReal ((Z₀ ω * U₀ ω) ^ 2) := by
    intro ω
    apply le_antisymm
    · refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    · obtain ⟨M₀, hM₀⟩ := exists_nat_ge ((Z₀ ω) ^ 2)
      have hval : b M₀ ω * (U₀ ω) ^ 2 = (Z₀ ω * U₀ ω) ^ 2 := by
        dsimp [b]; rw [min_eq_left hM₀, mul_pow]
      rw [← hval]
      exact le_iSup (fun M : ℕ => ENNReal.ofReal (b M ω * (U₀ ω) ^ 2)) M₀
  have hlint_lt : (∫⁻ ω, ‖(Z₀ ω * U₀ ω) ^ 2‖ₑ ∂P) < ⊤ := by
    have hpt_norm : ∀ ω, ‖(Z₀ ω * U₀ ω) ^ 2‖ₑ = ENNReal.ofReal ((Z₀ ω * U₀ ω) ^ 2) := fun ω => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [hpt_norm, ← hsup_pt]
    rw [lintegral_iSup' hmeas_M (ae_of_all P fun ω M₁ M₂ hle => hmono hle ω)]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ ω, (Z₀ ω) ^ 2 ∂P))
      (iSup_le fun M => ?_) ENNReal.ofReal_lt_top
    have hnn : ∀ ω, 0 ≤ b M ω * (U₀ ω) ^ 2 :=
      fun ω => mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg M)) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hbU_int M) (ae_of_all P hnn)]
    exact ENNReal.ofReal_le_ofReal (hb_int_le M)
  have haesm : AEStronglyMeasurable (fun ω => Z₀ ω * U₀ ω) P :=
    hZ2.aestronglyMeasurable.mul hU2.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ⟨(haesm.norm.pow 2), ?_⟩
  show HasFiniteIntegral (fun ω => ‖Z₀ ω * U₀ ω‖ ^ 2) P
  have heq : (fun ω => ‖Z₀ ω * U₀ ω‖ ^ 2) = fun ω => (Z₀ ω * U₀ ω) ^ 2 := by
    funext ω; rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact hlint_lt

/-- ECON Result (12.35 asymptotic distribution of IV and t-statistic under identification failure).
In the scalar i.i.d. model `Y_i = X_i β + e_i`, `X_i = Z_i · 0 + u_i = u_i` under complete
identification failure (`γ = 0`) with `E[e | Z] = E[X | Z] = 0`, conditional homoskedasticity
`Var([e, X]' | Z) = [[1, ρ], [ρ, 1]]` (`|ρ| < 1`), and `E[Z²] = 1`:
1. `Sigma_ρ = !![1, ρ; ρ, 1]` is strictly positive definite, and OLS satisfies
   `β̂_{ols} - β →p ρ` (inconsistent for `β` whenever `ρ ≠ 0`).
2. Joint score CLT: `(n^{-1/2} ∑ Z_i e_i, n^{-1/2} ∑ Z_i X_i) →d ξ = (ξ₁, ξ₂) ~ N(0, Sigma_ρ)`.
3. Writing `ξ₀ = ξ₁ - ρ ξ₂`, `ξ₀` and `ξ₂` are independent with `ξ₀ / √(1 - ρ²) ~ N(0, 1)`,
   `ξ₂ ~ N(0, 1)`, and `(ξ₀ / √(1 - ρ²)) / ξ₂ ~ Cauchy(0, 1)`.
4. `β̂_{iv} - β →d ξ₁ / ξ₂` (`= ρ + ξ₀ / ξ₂` `P'`-a.e.), `β̂_{iv}` is inconsistent for `β`, and
   `σ̂² →d 1 - 2 ρ (ξ₁ / ξ₂) + (ξ₁ / ξ₂)²`.
5. Homoskedastic IV `t`-statistic `T`:
   `T →d (ξ₁ * ξ₂) / √(ξ₂² - 2 ρ ξ₁ ξ₂ + ξ₁²)` and
   `|T| →d (|ξ₁| * |ξ₂|) / √(ξ₂² - 2 ρ ξ₁ ξ₂ + ξ₁²)`. -/
theorem result_12_35_asymptotic_distribution_iv_t
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y X Z : ℕ → Ω → ℝ} {β ρ : ℝ}
    (hindep : iIndepFun (fun i ω => (Y i ω, X i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω, Z i ω))
      (fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) P P)
    (hY2 : MemLp (Y 0) 2 P) (hX2 : MemLp (X 0) 2 P) (hZ2 : MemLp (Z 0) 2 P)
    (hZ0_meas : Measurable (Z 0))
    (hZ_var1 : ∫ ω, (Z 0 ω) ^ 2 ∂P = 1)
    (he_cond0 : P[fun ω => Y 0 ω - X 0 ω * β | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] 0)
    (hX_cond0 : P[X 0 | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] 0)
    (he2_cond : P[fun ω => (Y 0 ω - X 0 ω * β) ^ 2 |
      MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => (1 : ℝ)))
    (hX2_cond : P[fun ω => (X 0 ω) ^ 2 |
      MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => (1 : ℝ)))
    (heX_cond : P[fun ω => (Y 0 ω - X 0 ω * β) * X 0 ω |
      MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => ρ))
    (hρ : |ρ| < 1) :
    let Sigma_ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1, ρ; ρ, 1]
    let olsScalar : ℕ → Ω → ℝ := fun n ω =>
      (∑ i ∈ Finset.range n, X i ω * Y i ω) / (∑ i ∈ Finset.range n, (X i ω) ^ 2)
    let ivScalar : ℕ → Ω → ℝ := fun n ω =>
      (∑ i ∈ Finset.range n, Z i ω * Y i ω) / (∑ i ∈ Finset.range n, Z i ω * X i ω)
    let sigHatSq : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - X i ω * ivScalar n ω) ^ 2
    let tStatIV : ℕ → Ω → ℝ := fun n ω =>
      (ivScalar n ω - β) /
        (Real.sqrt (sigHatSq n ω * ∑ i ∈ Finset.range n, (Z i ω) ^ 2) /
          |∑ i ∈ Finset.range n, Z i ω * X i ω|)
    let S_pair : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω =>
      WithLp.toLp 2 ![(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i ω * (Y i ω - X i ω * β),
        (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i ω * X i ω]
    Sigma_ρ.PosDef ∧
      TendstoInMeasure P (fun n ω => olsScalar n ω - β) atTop (fun _ => ρ) ∧
      (ρ ≠ 0 → ¬ TendstoInMeasure P olsScalar atTop (fun _ => β)) ∧
      ¬ TendstoInMeasure P ivScalar atTop (fun _ => β) ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {ξ : Ω' → EuclideanSpace ℝ (Fin 2)},
        HasLaw ξ (multivariateGaussian 0 Sigma_ρ) P' →
        let ξ₁ : Ω' → ℝ := fun ω' => ξ ω' 0
        let ξ₂ : Ω' → ℝ := fun ω' => ξ ω' 1
        let ξ₀ : Ω' → ℝ := fun ω' => ξ₁ ω' - ρ * ξ₂ ω'
        TendstoInDistribution S_pair atTop ξ (fun _ => P) P' ∧
          IndepFun ξ₀ ξ₂ P' ∧
          HasLaw (fun ω' => ξ₀ ω' / Real.sqrt (1 - ρ ^ 2)) (gaussianReal 0 1) P' ∧
          HasLaw ξ₂ (gaussianReal 0 1) P' ∧
          HasLaw (fun ω' => (ξ₀ ω' / Real.sqrt (1 - ρ ^ 2)) / ξ₂ ω') (cauchyMeasure 0 1) P' ∧
          (∀ᵐ ω' ∂P', ξ₁ ω' / ξ₂ ω' = ρ + ξ₀ ω' / ξ₂ ω') ∧
          TendstoInDistribution (fun n ω => ivScalar n ω - β) atTop
            (fun ω' => ξ₁ ω' / ξ₂ ω') (fun _ => P) P' ∧
          TendstoInDistribution sigHatSq atTop
            (fun ω' => 1 - 2 * ρ * (ξ₁ ω' / ξ₂ ω') + (ξ₁ ω' / ξ₂ ω') ^ 2) (fun _ => P) P' ∧
          TendstoInDistribution tStatIV atTop
            (fun ω' => (ξ₁ ω' * ξ₂ ω') /
              Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2))
            (fun _ => P) P' ∧
          TendstoInDistribution (fun n ω => |tStatIV n ω|) atTop
            (fun ω' => (|ξ₁ ω'| * |ξ₂ ω'|) /
              Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2))
            (fun _ => P) P' := by
  intro Sigma_ρ olsScalar ivScalar sigHatSq tStatIV S_pair
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by
    have hlt : ρ ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
    linarith
  -- 1. Sigma_ρ.PosDef
  have hSigma_pd : Sigma_ρ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma_ρ]
    · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hv (by ext i; fin_cases i <;> simp [h0])
      have hpos : 0 < (v 0 + ρ * v 1) ^ 2 + (1 - ρ ^ 2) * (v 1) ^ 2 := by
        rcases hne with h0 | h1
        · by_cases h10 : v 1 = 0
          · rw [h10, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
            exact sq_pos_of_ne_zero h0
          · have hp : 0 < (1 - ρ ^ 2) * (v 1) ^ 2 := mul_pos h1mρ2 (sq_pos_of_ne_zero h10)
            linarith [sq_nonneg (v 0 + ρ * v 1)]
        · have hp : 0 < (1 - ρ ^ 2) * (v 1) ^ 2 := mul_pos h1mρ2 (sq_pos_of_ne_zero h1)
          linarith [sq_nonneg (v 0 + ρ * v 1)]
      convert hpos using 1
      simp [Sigma_ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
  -- 2. Unconditional moments from conditional moments (NEVER bind a local MeasurableSpace Ω!)
  have hmZ_le : MeasurableSpace.comap (Z 0) inferInstance ≤ mΩ := hZ0_meas.comap_le
  let e : ℕ → Ω → ℝ := fun i ω => Y i ω - X i ω * β
  have he2 : MemLp (e 0) 2 P := hY2.sub (hX2.mul_const β)
  have he_sq_1 : ∫ ω, (e 0 ω) ^ 2 ∂P = 1 := by
    rw [← integral_condExp hmZ_le, integral_congr_ae he2_cond, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hX_sq_1 : ∫ ω, (X 0 ω) ^ 2 ∂P = 1 := by
    rw [← integral_condExp hmZ_le, integral_congr_ae hX2_cond, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have heX_ρ : ∫ ω, e 0 ω * X 0 ω ∂P = ρ := by
    rw [← integral_condExp hmZ_le, integral_congr_ae heX_cond, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hZe_L2 : MemLp (fun ω => Z 0 ω * e 0 ω) 2 P :=
    memLp_two_mul_of_condExp_sq_eq_one hZ0_meas hZ2 he2 he2_cond
  have hZX_L2 : MemLp (fun ω => Z 0 ω * X 0 ω) 2 P :=
    memLp_two_mul_of_condExp_sq_eq_one hZ0_meas hZ2 hX2 hX2_cond
  have hZ0_sm : StronglyMeasurable[MeasurableSpace.comap (Z 0) inferInstance] (Z 0) :=
    (@Measurable.of_comap_le Ω ℝ (MeasurableSpace.comap (Z 0) inferInstance) _ (Z 0) le_rfl).stronglyMeasurable
  have hZ0_sq_sm : StronglyMeasurable[MeasurableSpace.comap (Z 0) inferInstance] (fun ω => (Z 0 ω) ^ 2) := by
    have hm : Measurable (fun z : ℝ => z ^ 2) := (continuous_id.pow 2).measurable
    exact (hm.comp (@Measurable.of_comap_le Ω ℝ
      (MeasurableSpace.comap (Z 0) inferInstance) _ (Z 0) le_rfl)).stronglyMeasurable
  have hZe_mean0 : ∫ ω, Z 0 ω * e 0 ω ∂P = 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap (Z 0) inferInstance) hZ0_sm
      (hZ2.integrable_mul he2) (he2.integrable one_le_two)
    have hae : P[(Z 0) * (e 0) | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] 0 := by
      refine hpull.trans ?_
      filter_upwards [he_cond0] with ω hω
      change Z 0 ω * P[fun ω' => Y 0 ω' - X 0 ω' * β | MeasurableSpace.comap (Z 0) inferInstance] ω = 0
      have hω0 : P[fun ω' => Y 0 ω' - X 0 ω' * β | MeasurableSpace.comap (Z 0) inferInstance] ω = 0 := hω
      rw [hω0, mul_zero]
    change ∫ ω, ((Z 0) * (e 0)) ω ∂P = 0
    rw [← integral_condExp hmZ_le, integral_congr_ae hae]
    simp
  have hZX_mean0 : ∫ ω, Z 0 ω * X 0 ω ∂P = 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap (Z 0) inferInstance) hZ0_sm
      (hZ2.integrable_mul hX2) (hX2.integrable one_le_two)
    have hae : P[(Z 0) * (X 0) | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] 0 := by
      refine hpull.trans ?_
      filter_upwards [hX_cond0] with ω hω
      change Z 0 ω * P[X 0 | MeasurableSpace.comap (Z 0) inferInstance] ω = 0
      have hω0 : P[X 0 | MeasurableSpace.comap (Z 0) inferInstance] ω = 0 := hω
      rw [hω0, mul_zero]
    change ∫ ω, ((Z 0) * (X 0)) ω ∂P = 0
    rw [← integral_condExp hmZ_le, integral_congr_ae hae]
    simp
  have hZe_var1 : ∫ ω, (Z 0 ω * e 0 ω) ^ 2 ∂P = 1 := by
    have h1_int : Integrable (fun ω => (Z 0 ω) ^ 2 * (e 0 ω) ^ 2) P :=
      hZe_L2.integrable_sq.congr (ae_of_all P fun ω => by dsimp; ring)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap (Z 0) inferInstance) hZ0_sq_sm h1_int he2.integrable_sq
    have hae : P[(fun ω => (Z 0 ω) ^ 2) * (fun ω => (e 0 ω) ^ 2) |
        MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] fun ω => (Z 0 ω) ^ 2 := by
      refine hpull.trans ?_
      filter_upwards [he2_cond] with ω hω
      change (Z 0 ω) ^ 2 * P[fun ω' => (e 0 ω') ^ 2 | MeasurableSpace.comap (Z 0) inferInstance] ω =
        (Z 0 ω) ^ 2
      rw [hω, mul_one]
    calc ∫ ω, (Z 0 ω * e 0 ω) ^ 2 ∂P
        = ∫ ω, ((fun ω' => (Z 0 ω') ^ 2) * (fun ω' => (e 0 ω') ^ 2)) ω ∂P :=
            integral_congr_ae (ae_of_all P fun ω => by dsimp; ring)
      _ = ∫ ω, (Z 0 ω) ^ 2 ∂P := by rw [← integral_condExp hmZ_le, integral_congr_ae hae]
      _ = 1 := hZ_var1
  have hZX_var1 : ∫ ω, (Z 0 ω * X 0 ω) ^ 2 ∂P = 1 := by
    have h1_int : Integrable (fun ω => (Z 0 ω) ^ 2 * (X 0 ω) ^ 2) P :=
      hZX_L2.integrable_sq.congr (ae_of_all P fun ω => by dsimp; ring)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap (Z 0) inferInstance) hZ0_sq_sm h1_int hX2.integrable_sq
    have hae : P[(fun ω => (Z 0 ω) ^ 2) * (fun ω => (X 0 ω) ^ 2) |
        MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] fun ω => (Z 0 ω) ^ 2 := by
      refine hpull.trans ?_
      filter_upwards [hX2_cond] with ω hω
      change (Z 0 ω) ^ 2 * P[fun ω' => (X 0 ω') ^ 2 | MeasurableSpace.comap (Z 0) inferInstance] ω =
        (Z 0 ω) ^ 2
      rw [hω, mul_one]
    calc ∫ ω, (Z 0 ω * X 0 ω) ^ 2 ∂P
        = ∫ ω, ((fun ω' => (Z 0 ω') ^ 2) * (fun ω' => (X 0 ω') ^ 2)) ω ∂P :=
            integral_congr_ae (ae_of_all P fun ω => by dsimp; ring)
      _ = ∫ ω, (Z 0 ω) ^ 2 ∂P := by rw [← integral_condExp hmZ_le, integral_congr_ae hae]
      _ = 1 := hZ_var1
  have hZeX_cov : ∫ ω, (Z 0 ω * e 0 ω) * (Z 0 ω * X 0 ω) ∂P = ρ := by
    have h1_int : Integrable (fun ω => (Z 0 ω) ^ 2 * (e 0 ω * X 0 ω)) P :=
      (hZe_L2.integrable_mul hZX_L2).congr (ae_of_all P fun ω => by dsimp; ring)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap (Z 0) inferInstance) hZ0_sq_sm h1_int (he2.integrable_mul hX2)
    have hae : P[(fun ω => (Z 0 ω) ^ 2) * (fun ω => e 0 ω * X 0 ω) |
        MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] fun ω => ρ * (Z 0 ω) ^ 2 := by
      refine hpull.trans ?_
      filter_upwards [heX_cond] with ω hω
      change (Z 0 ω) ^ 2 * P[fun ω' => e 0 ω' * X 0 ω' | MeasurableSpace.comap (Z 0) inferInstance] ω =
        ρ * (Z 0 ω) ^ 2
      rw [hω]; ring
    calc ∫ ω, (Z 0 ω * e 0 ω) * (Z 0 ω * X 0 ω) ∂P
        = ∫ ω, ((fun ω' => (Z 0 ω') ^ 2) * (fun ω' => e 0 ω' * X 0 ω')) ω ∂P :=
            integral_congr_ae (ae_of_all P fun ω => by dsimp; ring)
      _ = ∫ ω, ρ * (Z 0 ω) ^ 2 ∂P := by rw [← integral_condExp hmZ_le, integral_congr_ae hae]
      _ = ρ := by rw [integral_const_mul, hZ_var1, mul_one]
  -- 3. WLLNs for Q_ee, Q_eX, Q_XX, Q_ZZ and OLS limit β̂_ols - β →p ρ!
  have hwlln3 : ∀ {g : ℝ × ℝ × ℝ → ℝ}, Measurable g →
      Integrable (fun ω => g (Y 0 ω, X 0 ω, Z 0 ω)) P →
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y i ω, X i ω, Z i ω))
        atTop (fun _ => ∫ ω, g (Y 0 ω, X 0 ω, Z 0 ω) ∂P) := fun {g} hg hint =>
    Hansen_PSE.Ch07.theorem_7_4 (hindep.comp (fun _ => g) (fun _ => hg))
      (fun i => (hident i).comp hg) hint
  let Q_ee : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (e i ω) ^ 2
  let Q_eX : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i ω * X i ω
  let Q_XX : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ 2
  let Q_ZZ : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Z i ω) ^ 2
  have hQee_inm : TendstoInMeasure P Q_ee atTop (fun _ => 1) := by
    have hm : Measurable (fun t : ℝ × ℝ × ℝ => (t.1 - t.2.1 * β) ^ 2) :=
      ((continuous_fst.sub ((continuous_fst.comp continuous_snd).mul continuous_const)).pow 2).measurable
    have hw := hwlln3 hm he2.integrable_sq
    rwa [he_sq_1] at hw
  have hQeX_inm : TendstoInMeasure P Q_eX atTop (fun _ => ρ) := by
    have hm : Measurable (fun t : ℝ × ℝ × ℝ => (t.1 - t.2.1 * β) * t.2.1) :=
      ((continuous_fst.sub ((continuous_fst.comp continuous_snd).mul continuous_const)).mul
        (continuous_fst.comp continuous_snd)).measurable
    have hw := hwlln3 hm (he2.integrable_mul hX2)
    rwa [heX_ρ] at hw
  have hQXX_inm : TendstoInMeasure P Q_XX atTop (fun _ => 1) := by
    have hm : Measurable (fun t : ℝ × ℝ × ℝ => t.2.1 ^ 2) :=
      ((continuous_fst.comp continuous_snd).pow 2).measurable
    have hw := hwlln3 hm hX2.integrable_sq
    rwa [hX_sq_1] at hw
  have hQZZ_inm : TendstoInMeasure P Q_ZZ atTop (fun _ => 1) := by
    have hm : Measurable (fun t : ℝ × ℝ × ℝ => t.2.2 ^ 2) :=
      ((continuous_snd.comp continuous_snd).pow 2).measurable
    have hw := hwlln3 hm hZ2.integrable_sq
    rwa [hZ_var1] at hw
  have hols_inm : TendstoInMeasure P (fun n ω => olsScalar n ω - β) atTop (fun _ => ρ) := by
    have hrat : TendstoInMeasure P (fun n ω => Q_eX n ω / Q_XX n ω) atTop (fun _ => ρ) := by
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 / p.2)
        (continuousAt_fst.div continuousAt_snd one_ne_zero)
        (tendstoInMeasure_prodMk_const hQeX_inm hQXX_inm)
      rw [div_one] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb1 := (tendstoInMeasure_iff_norm.mp hQXX_inm) (1 / 2 : ℝ) (by norm_num)
    have hb2 := (tendstoInMeasure_iff_norm.mp hrat) ε hε
    have hsum_t : Tendsto (fun n =>
        P {ω | (1 / 2 : ℝ) ≤ ‖Q_XX n ω - 1‖} +
        P {ω | ε ≤ ‖Q_eX n ω / Q_XX n ω - ρ‖}) atTop (𝓝 0) := by
      simpa using hb1.add hb2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_t
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hqxx_pos : 0 < Q_XX n ω := by
      have h1_not : ¬ ((1 / 2 : ℝ) ≤ ‖Q_XX n ω - 1‖) := hnot.1
      have hc : |Q_XX n ω - 1| < 1 / 2 := by simpa [Real.norm_eq_abs] using not_le.mp h1_not
      linarith [(abs_lt.mp hc).1]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hsum_XX_pos : 0 < ∑ i ∈ Finset.range n, (X i ω) ^ 2 := by
      have hpos_n : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hm : (n : ℝ) * Q_XX n ω = ∑ i ∈ Finset.range n, (X i ω) ^ 2 := by
        dsimp [Q_XX]; rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      rw [← hm]; exact mul_pos hpos_n hqxx_pos
    have heq_ols : olsScalar n ω - β = Q_eX n ω / Q_XX n ω := by
      dsimp [olsScalar, Q_eX, Q_XX, e]
      have hnum : (∑ i ∈ Finset.range n, X i ω * Y i ω) =
          (∑ i ∈ Finset.range n, (X i ω) ^ 2) * β + ∑ i ∈ Finset.range n, (Y i ω - X i ω * β) * X i ω := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hnum, add_div, mul_div_cancel_left₀ _ hsum_XX_pos.ne', add_sub_cancel_left,
        mul_div_mul_left _ _ (inv_ne_zero hn0)]
    simp only [Set.mem_ofPred_eq] at hω
    rw [heq_ols] at hω
    exact hnot.2 hω
  have hols_incons : ρ ≠ 0 → ¬ TendstoInMeasure P olsScalar atTop (fun _ => β) := by
    intro hρ0 hβ_inm
    have h0_inm : TendstoInMeasure P (fun n ω => olsScalar n ω - β) atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun x : ℝ => x - β)
        (continuous_id.sub continuous_const).continuousAt hβ_inm
      rw [sub_self] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    -- Uniqueness of probability limit!
    have hpos : 0 < |ρ| / 2 := half_pos (abs_pos.mpr hρ0)
    have h1t := (tendstoInMeasure_iff_norm.mp hols_inm) (|ρ| / 2) hpos
    have h2t := (tendstoInMeasure_iff_norm.mp h0_inm) (|ρ| / 2) hpos
    have hsum := h1t.add h2t
    rw [add_zero] at hsum
    have hone : ∀ n, (1 : ℝ≥0∞) ≤
        P {ω | |ρ| / 2 ≤ ‖olsScalar n ω - β - ρ‖} +
        P {ω | |ρ| / 2 ≤ ‖olsScalar n ω - β - 0‖} := fun n => by
      have huniv : (Set.univ : Set Ω) ⊆
          {ω | |ρ| / 2 ≤ ‖olsScalar n ω - β - ρ‖} ∪
          {ω | |ρ| / 2 ≤ ‖olsScalar n ω - β - 0‖} := by
        intro ω _
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hlt1 : |olsScalar n ω - β - ρ| < |ρ| / 2 := by
          have h1_not : ¬ (|ρ| / 2 ≤ ‖olsScalar n ω - β - ρ‖) := hnot.1
          simpa [Real.norm_eq_abs] using not_le.mp h1_not
        have hlt2 : |olsScalar n ω - β| < |ρ| / 2 := by
          have h2_not : ¬ (|ρ| / 2 ≤ ‖olsScalar n ω - β - 0‖) := hnot.2
          simpa [Real.norm_eq_abs] using not_le.mp h2_not
        have htri : |ρ| ≤ |olsScalar n ω - β - ρ| + |olsScalar n ω - β| := by
          have heq : ρ = (olsScalar n ω - β) - (olsScalar n ω - β - ρ) := by ring
          calc |ρ| = |(olsScalar n ω - β) - (olsScalar n ω - β - ρ)| := congrArg abs heq
            _ ≤ |olsScalar n ω - β| + |olsScalar n ω - β - ρ| := abs_sub _ _
            _ = _ := add_comm _ _
        linarith
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ ≤ _ := (measure_mono huniv).trans (measure_union_le _ _)
    exact one_ne_zero (le_antisymm (ge_of_tendsto' hsum hone) zero_le)
  -- 4. Bivariate score CLT S_pair →d N(0, Sigma_ρ)!
  let scPairMap : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => WithLp.toLp 2 ![t.2.2 * (t.1 - t.2.1 * β), t.2.2 * t.2.1]
  have hscPair_meas : Measurable scPairMap := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact ((continuous_snd.comp continuous_snd).mul
        (continuous_fst.sub ((continuous_fst.comp continuous_snd).mul continuous_const))).measurable
    · exact ((continuous_snd.comp continuous_snd).mul
        (continuous_fst.comp continuous_snd)).measurable
  let U_pair : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω => scPairMap (Y i ω, X i ω, Z i ω)
  have hUpair_L2 : MemLp (U_pair 0) 2 P := by
    rw [memLp_piLp_iff]
    intro i; fin_cases i
    · exact hZe_L2
    · exact hZX_L2
  have hUpair_mean0 : P[U_pair 0] = 0 := by
    ext i
    rw [PiLp.zero_apply, eval_integral_piLp (fun j => (hUpair_L2.eval_piLp j).integrable one_le_two)]
    fin_cases i
    · exact hZe_mean0
    · exact hZX_mean0
  have hZe_mean0' : ∫ ω, Z 0 ω * (Y 0 ω - X 0 ω * β) ∂P = 0 := hZe_mean0
  have hZe_var1' : ∫ ω, (Z 0 ω * (Y 0 ω - X 0 ω * β)) ^ 2 ∂P = 1 := hZe_var1
  have hZeX_cov' : ∫ ω, (Z 0 ω * (Y 0 ω - X 0 ω * β)) * (Z 0 ω * X 0 ω) ∂P = ρ := hZeX_cov
  have hZeX_cov'' : ∫ ω, (Z 0 ω * X 0 ω) * (Z 0 ω * (Y 0 ω - X 0 ω * β)) ∂P = ρ := by
    rw [← hZeX_cov']; exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
  have hUpair_cov : covMatrix (U_pair 0) P = Sigma_ρ := by
    rw [covMatrix_eq_integral_outer]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [U_pair, scPairMap, Sigma_ρ, hZe_mean0', ← sq, hZe_var1']
    · simp [U_pair, scPairMap, Sigma_ρ, hZe_mean0', hZX_mean0, hZeX_cov']
    · simp [U_pair, scPairMap, Sigma_ρ, hZe_mean0', hZX_mean0, hZeX_cov'']
    · simp [U_pair, scPairMap, Sigma_ρ, hZX_mean0, ← sq, hZX_var1]
  -- Core distributional block parameterized by any HasLaw ξ (multivariateGaussian 0 Sigma_ρ) P'!
  have hcore : ∀ {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {ξ : Ω' → EuclideanSpace ℝ (Fin 2)},
      HasLaw ξ (multivariateGaussian 0 Sigma_ρ) P' →
      let ξ₁ : Ω' → ℝ := fun ω' => ξ ω' 0
      let ξ₂ : Ω' → ℝ := fun ω' => ξ ω' 1
      let ξ₀ : Ω' → ℝ := fun ω' => ξ₁ ω' - ρ * ξ₂ ω'
      TendstoInDistribution S_pair atTop ξ (fun _ => P) P' ∧
        IndepFun ξ₀ ξ₂ P' ∧
        HasLaw (fun ω' => ξ₀ ω' / Real.sqrt (1 - ρ ^ 2)) (gaussianReal 0 1) P' ∧
        HasLaw ξ₂ (gaussianReal 0 1) P' ∧
        HasLaw (fun ω' => (ξ₀ ω' / Real.sqrt (1 - ρ ^ 2)) / ξ₂ ω') (cauchyMeasure 0 1) P' ∧
        (∀ᵐ ω' ∂P', ξ₁ ω' / ξ₂ ω' = ρ + ξ₀ ω' / ξ₂ ω') ∧
        TendstoInDistribution (fun n ω => ivScalar n ω - β) atTop
          (fun ω' => ξ₁ ω' / ξ₂ ω') (fun _ => P) P' ∧
        TendstoInDistribution sigHatSq atTop
          (fun ω' => 1 - 2 * ρ * (ξ₁ ω' / ξ₂ ω') + (ξ₁ ω' / ξ₂ ω') ^ 2) (fun _ => P) P' ∧
        TendstoInDistribution tStatIV atTop
          (fun ω' => (ξ₁ ω' * ξ₂ ω') /
            Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2))
          (fun _ => P) P' ∧
        TendstoInDistribution (fun n ω => |tStatIV n ω|) atTop
          (fun ω' => (|ξ₁ ω'| * |ξ₂ ω'|) /
            Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2))
          (fun _ => P) P' := by
    intro Ω' _ P' _ ξ hξ ξ₁ ξ₂ ξ₀
    -- (a) Score CLT S_pair →d ξ
    have hξ' : HasLaw ξ (multivariateGaussian 0 (covMatrix (U_pair 0) P)) P' := by
      rwa [hUpair_cov]
    have hSpair_clt : TendstoInDistribution S_pair atTop ξ (fun _ => P) P' := by
      have hclt := Hansen_PSE.Ch08.theorem_8_5
        (hindep.comp (fun _ => scPairMap) (fun _ => hscPair_meas))
        (fun i => (hident i).comp hscPair_meas) hUpair_L2 hξ'
      refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
      ext j
      change ((Real.sqrt (n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, U_pair i ω - n • P[U_pair 0])) j =
        S_pair n ω j
      rw [hUpair_mean0, smul_zero, sub_zero, PiLp.smul_apply, smul_eq_mul]
      have hsc : (∑ i ∈ Finset.range n, U_pair i ω).ofLp j = ∑ i ∈ Finset.range n, U_pair i ω j :=
        euclideanSpace_sum_apply_c (Finset.range n) (fun i => U_pair i ω) j
      rw [hsc]
      fin_cases j <;> simp [S_pair, U_pair, scPairMap]
    -- (b) Orthogonalize ξ via `B_orth := !![s_ρ⁻¹, -ρ * s_ρ⁻¹; 0, 1]` into `N(0, I_2)`.
    set s_ρ := Real.sqrt (1 - ρ ^ 2)
    have hsρ_pos : 0 < s_ρ := Real.sqrt_pos.mpr h1mρ2
    let B_orth : Matrix (Fin 2) (Fin 2) ℝ := !![s_ρ⁻¹, -ρ * s_ρ⁻¹; 0, 1]
    have hB_cov : B_orth * Sigma_ρ * B_orthᵀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B_orth, Sigma_ρ, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hsρ_pos.ne']
        have hsq_s : s_ρ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1mρ2.le
        rw [hsq_s]; ring
      · ring
    let Z_orth : Ω' → EuclideanSpace ℝ (Fin 2) :=
      fun ω' => ProbabilityTheory.matrixToEuclideanCLMRect B_orth (ξ ω')
    have hZorth_law : HasLaw Z_orth (multivariateGaussian 0 1) P' := by
      have hm := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 B_orth hSigma_pd.posSemidef hξ
      rw [map_zero, zero_add, hB_cov] at hm
      exact hm.congr (ae_of_all _ fun ω' => (zero_add _).symm)
    have hZorth0_eq : (fun ω' => Z_orth ω' 0) = fun ω' => ξ₀ ω' / s_ρ := by
      ext ω'
      change (ProbabilityTheory.matrixToEuclideanCLMRect B_orth (ξ ω')).ofLp 0 = _
      rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      simp [B_orth, ξ₀, ξ₁, ξ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
      ring
    have hZorth1_eq : (fun ω' => Z_orth ω' 1) = ξ₂ := by
      ext ω'
      change (ProbabilityTheory.matrixToEuclideanCLMRect B_orth (ξ ω')).ofLp 1 = _
      rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      simp [B_orth, ξ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hZ0_std : HasLaw (fun ω' => ξ₀ ω' / s_ρ) (gaussianReal 0 1) P' := by
      rw [← hZorth0_eq]
      have hmp := (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := 0)).map_eq
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.one_apply, ite_true,
        Real.toNNReal_one] at hmp
      have hc0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable
      refine ⟨hc0.comp_aemeasurable hZorth_law.aemeasurable, ?_⟩
      change P'.map ((fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) ∘ Z_orth) = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable hc0.aemeasurable
        hZorth_law.aemeasurable, hZorth_law.map_eq, hmp]
    have hZ1_std : HasLaw ξ₂ (gaussianReal 0 1) P' := by
      rw [← hZorth1_eq]
      have hmp := (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := 1)).map_eq
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.one_apply, ite_true,
        Real.toNNReal_one] at hmp
      have hc1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable
      refine ⟨hc1.comp_aemeasurable hZorth_law.aemeasurable, ?_⟩
      change P'.map ((fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) ∘ Z_orth) = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable hc1.aemeasurable
        hZorth_law.aemeasurable, hZorth_law.map_eq, hmp]
    -- Independence of Z_orth 0 and Z_orth 1 (hence of ξ₀ and ξ₂!) via Theorem 5.13
    have hind_std : IndepFun (fun ω' => ξ₀ ω' / s_ρ) ξ₂ P' := by
      rw [← hZorth0_eq, ← hZorth1_eq]
      have hgauss : HasGaussianLaw Z_orth P' :=
        ⟨hZorth_law.aemeasurable, by rw [hZorth_law.map_eq]; infer_instance⟩
      let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        ProbabilityTheory.matrixToEuclideanCLMRect !![1, 0]
      let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        ProbabilityTheory.matrixToEuclideanCLMRect !![0, 1]
      have hpair_gauss : HasGaussianLaw (fun ω' => (L0 (Z_orth ω'), L1 (Z_orth ω'))) P' :=
        hgauss.map (L0.prod L1)
      have hL0_eq : ∀ ω', L0 (Z_orth ω') 0 = Z_orth ω' 0 := fun ω' => by
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hL1_eq : ∀ ω', L1 (Z_orth ω') 0 = Z_orth ω' 1 := fun ω' => by
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hcov0 : ∀ (i j : Fin 1),
          cov[fun ω' => L0 (Z_orth ω') i, fun ω' => L1 (Z_orth ω') j; P'] = 0 := by
        intro i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [show (fun ω' => L0 (Z_orth ω') 0) = (fun ω' => Z_orth ω' 0) from funext hL0_eq,
          show (fun ω' => L1 (Z_orth ω') 0) = (fun ω' => Z_orth ω' 1) from funext hL1_eq]
        have hc := covariance_map
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.aestronglyMeasurable
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.aestronglyMeasurable
          hZorth_law.aemeasurable
        rw [hZorth_law.map_eq] at hc
        have hmv := covariance_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one 0 1
        exact hc.symm.trans (hmv.trans (by simp))
      have hind_e := Hansen_PSE.Ch05.theorem_5_13_euclidean hpair_gauss hcov0
      have hi := hind_e.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
        (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
      have hf0 : ((fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) ∘ fun ω' => L0 (Z_orth ω')) =
          fun ω' => Z_orth ω' 0 := funext hL0_eq
      have hf1 : ((fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) ∘ fun ω' => L1 (Z_orth ω')) =
          fun ω' => Z_orth ω' 1 := funext hL1_eq
      rwa [hf0, hf1] at hi
    have hind_ξ₀_ξ₂ : IndepFun ξ₀ ξ₂ P' := by
      have hmul : ξ₀ = (fun x : ℝ => s_ρ * x) ∘ (fun ω' => ξ₀ ω' / s_ρ) := by
        ext ω'; dsimp; exact (mul_div_cancel₀ _ hsρ_pos.ne').symm
      rw [hmul]
      exact hind_std.comp (measurable_const_mul s_ρ) measurable_id
    have hcauchy : HasLaw (fun ω' => (ξ₀ ω' / s_ρ) / ξ₂ ω') (cauchyMeasure 0 1) P' :=
      Hansen_PSE.Ch05.theorem_5_24 hind_std hZ0_std hZ1_std
    -- P'(ξ₂ = 0) = 0 since ξ₂ ~ gaussianReal 0 1!
    have hξ₂_null0 : (P'.map ξ₂) {0} = 0 := by
      rw [hZ1_std.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr (measure_singleton 0)]
      simp
    have hξ₂_ne0_ae : ∀ᵐ ω' ∂P', ξ₂ ω' ≠ 0 := by
      rw [ae_iff]
      have hpre : {ω' | ¬ ξ₂ ω' ≠ 0} = ξ₂ ⁻¹' ({0} : Set ℝ) := by ext ω'; simp
      rw [hpre, ← Measure.map_apply_of_aemeasurable hZ1_std.aemeasurable (measurableSet_singleton 0)]
      exact hξ₂_null0
    have hshift_ae : ∀ᵐ ω' ∂P', ξ₁ ω' / ξ₂ ω' = ρ + ξ₀ ω' / ξ₂ ω' := by
      filter_upwards [hξ₂_ne0_ae] with ω' hne
      dsimp [ξ₀]
      field_simp [hne]; ring
    -- (c) Show P {ω | S_pair n ω 1 = 0} → 0 via sandwich between Iic δ and Iic (-δ)!
    have hS2_clt : TendstoInDistribution (fun n ω => S_pair n ω 1) atTop ξ₂ (fun _ => P) P' :=
      hSpair_clt.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
    have hP_S2_zero : Tendsto (fun n => P {ω | S_pair n ω 1 = 0}) atTop (𝓝 0) := by
      suffices hreal : Tendsto (fun n => P.real {ω | S_pair n ω 1 = 0}) atTop (𝓝 0) by
        have hconv := ENNReal.tendsto_ofReal hreal
        rw [ENNReal.ofReal_zero] at hconv
        refine hconv.congr fun n => ?_
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [Metric.tendsto_atTop]
      intro ε hε
      set δ : ℝ := ε / 4
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hnull_pos : (P'.map ξ₂) {δ} = 0 := by
        rw [hZ1_std.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ (measurableSet_singleton δ),
          Measure.restrict_eq_zero.mpr (measure_singleton δ)]; simp
      have hnull_neg : (P'.map ξ₂) {-δ} = 0 := by
        rw [hZ1_std.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ (measurableSet_singleton (-δ)),
          Measure.restrict_eq_zero.mpr (measure_singleton (-δ))]; simp
      have ht_pos := tendsto_probReal_Iic_of_tendstoInDistribution_c hS2_clt hnull_pos
      have ht_neg := tendsto_probReal_Iic_of_tendstoInDistribution_c hS2_clt hnull_neg
      have ht_diff := ht_pos.sub ht_neg
      -- Bound ((P'.map ξ₂).real (Iic δ) - (P'.map ξ₂).real (Iic (-δ))) ≤ 2 * δ = ε / 2!
      have hgauss_diff_le : (P'.map ξ₂).real (Iic δ) - (P'.map ξ₂).real (Iic (-δ)) ≤ 2 * δ := by
        rw [hZ1_std.map_eq]
        have hsub_set : Iic (-δ) ⊆ Iic δ := Iic_subset_Iic.mpr (by linarith)
        have hdiff_eq : (gaussianReal 0 1).real (Iic δ) - (gaussianReal 0 1).real (Iic (-δ)) =
            (gaussianReal 0 1).real (Ioc (-δ) δ) := by
          rw [← Set.Iic_sdiff_Iic, measureReal_sdiff hsub_set measurableSet_Iic]
        rw [hdiff_eq]
        have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ 1 := fun x => by
          rw [gaussianPDF]
          refine ENNReal.ofReal_le_one.mpr ?_
          rw [gaussianPDFReal_def]
          have h1_sqrt : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
            rw [NNReal.coe_one, mul_one, Real.le_sqrt zero_le_one (by positivity)]
            linarith [Real.two_le_pi]
          have hinv_le : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ h1_sqrt
          have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
          calc (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
                Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
              ≤ 1 * 1 := mul_le_mul hinv_le hexp_le (Real.exp_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hmeas_le : (gaussianReal 0 1) (Ioc (-δ) δ) ≤ ENNReal.ofReal (2 * δ) := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
          calc ∫⁻ x in Ioc (-δ) δ, gaussianPDF 0 1 x ∂volume
              ≤ ∫⁻ _x in Ioc (-δ) δ, (1 : ℝ≥0∞) ∂volume :=
                lintegral_mono fun x => hpdf_le x
            _ = volume (Ioc (-δ) δ) := by simp
            _ = ENNReal.ofReal (2 * δ) := by rw [Real.volume_Ioc]; congr 1; ring
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
        rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)] at htr
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht_diff) (ε / 4) (by linarith)
      refine ⟨N₀, fun n hn => ?_⟩
      have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using hN₀ n hn)).2
      -- Pointwise P.real {S₂ = 0} ≤ P.real {S₂ ≤ δ} - P.real {S₂ ≤ -δ}!
      have hle_n : P.real {ω | S_pair n ω 1 = 0} ≤
          P.real {ω | S_pair n ω 1 ≤ δ} - P.real {ω | S_pair n ω 1 ≤ -δ} := by
        have hnm_neg : NullMeasurableSet {ω | S_pair n ω 1 ≤ -δ} P :=
          (hS2_clt.forall_aemeasurable n).nullMeasurable measurableSet_Iic
        have hsub1 : {ω | S_pair n ω 1 ≤ -δ} ⊆ {ω | S_pair n ω 1 ≤ δ} :=
          fun ω hω => by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
        have hsub0 : {ω | S_pair n ω 1 = 0} ⊆
            {ω | S_pair n ω 1 ≤ δ} \ {ω | S_pair n ω 1 ≤ -δ} := by
          intro ω hω
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hω ⊢
          rw [hω]; exact ⟨hδ.le, by linarith⟩
        have hdiff_n : P.real ({ω | S_pair n ω 1 ≤ δ} \ {ω | S_pair n ω 1 ≤ -δ}) =
            P.real {ω | S_pair n ω 1 ≤ δ} - P.real {ω | S_pair n ω 1 ≤ -δ} := by
          dsimp [Measure.real]
          rw [measure_sdiff hsub1 hnm_neg (measure_ne_top P _),
            ENNReal.toReal_sub_of_le (measure_mono hsub1) (measure_ne_top P _)]
        rw [← hdiff_n]
        exact measureReal_mono hsub0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have h2δ : 2 * δ = ε / 2 := by dsimp [δ]; ring
      linarith
    -- (d) Joint convergence of (S_pair n ω, Q_ee n ω, Q_eX n ω, Q_XX n ω, Q_ZZ n ω) →d (ξ ω', 1, ρ, 1, 1)!
    let W4 : ℕ → Ω → EuclideanSpace ℝ (Fin 4) :=
      fun n ω => WithLp.toLp 2 ![Q_ee n ω, Q_eX n ω, Q_XX n ω, Q_ZZ n ω]
    let w4₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, ρ, 1, 1]
    have hW4_inm : TendstoInMeasure P W4 atTop (fun _ => w4₀) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      intro j; fin_cases j
      · exact hQee_inm
      · exact hQeX_inm
      · exact hQXX_inm
      · exact hQZZ_inm
    have hY_aem : ∀ i, AEMeasurable (Y i) P :=
      fun i => ((hident i).comp measurable_fst).aemeasurable_fst
    have hX_aem : ∀ i, AEMeasurable (X i) P :=
      fun i => ((hident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
    have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
      fun i => ((hident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
    have he_aem : ∀ i, AEMeasurable (e i) P :=
      fun i => (hY_aem i).sub ((hX_aem i).mul_const β)
    have hW4_aem : ∀ n, AEMeasurable (W4 n) P := fun n =>
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun j => by
        fin_cases j
        · exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
            (he_aem i).pow_const 2).const_mul _
        · exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
            (he_aem i).mul (hX_aem i)).const_mul _
        · exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
            (hX_aem i).pow_const 2).const_mul _
        · exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
            (hZ_aem i).pow_const 2).const_mul _)
    let J6 : ℕ → Ω → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) :=
      fun n ω => (S_pair n ω, W4 n ω)
    let J6_lim : Ω' → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) :=
      fun ω' => (ξ ω', w4₀)
    have hJ6_clt : TendstoInDistribution J6 atTop J6_lim (fun _ => P) P' :=
      hSpair_clt.continuous_comp_prodMk_of_tendstoInMeasure_const continuous_id hW4_inm hW4_aem
    -- Define continuous-a.e. functionals g_iv, g_sig, g_T on EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)!
    let g_iv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun p => p.1 0 / p.1 1
    let g_sig : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun p => p.2 0 - 2 * p.2 1 * (p.1 0 / p.1 1) + p.2 2 * (p.1 0 / p.1 1) ^ 2
    let g_T : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun p => ((p.1 0 / p.1 1) * |p.1 1|) / Real.sqrt (g_sig p * p.2 3)
    have hgiv_meas : Measurable g_iv :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst).measurable.div
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst).measurable)
    have hgsig_meas : Measurable g_sig := by
      have hp0 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_snd (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 4)))).measurable
      have hp1 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).comp (continuous_snd (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 4)))).measurable
      have hp2 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).comp (continuous_snd (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 4)))).measurable
      exact (hp0.sub ((measurable_const.mul hp1).mul hgiv_meas)).add
        (hp2.mul (hgiv_meas.pow_const 2))
    have hgT_meas : Measurable g_T := by
      have hp1 := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_fst (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 4)))).measurable
      have hp3 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).comp (continuous_snd (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 4)))).measurable
      exact (hgiv_meas.mul hp1.abs).div ((hgsig_meas.mul hp3).sqrt)
    -- Almost-everywhere continuity at J6_lim ω' = (ξ ω', (1, ρ, 1, 1)) (where ξ₂ ω' ≠ 0)!
    have hgiv_cont_ae : ∀ᵐ ω' ∂P', ContinuousAt g_iv (J6_lim ω') := by
      filter_upwards [hξ₂_ne0_ae] with ω' hne
      have hc0 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) => p.1 0)
          (J6_lim ω') :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst).continuousAt
      have hc1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) => p.1 1)
          (J6_lim ω') :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst).continuousAt
      exact hc0.div hc1 hne
    have hgsig_cont_ae : ∀ᵐ ω' ∂P', ContinuousAt g_sig (J6_lim ω') := by
      filter_upwards [hgiv_cont_ae] with ω' hciv
      have hq0 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp continuous_snd).continuousAt
        (x := J6_lim ω')
      have hq1 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).comp continuous_snd).continuousAt
        (x := J6_lim ω')
      have hq2 := ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).comp continuous_snd).continuousAt
        (x := J6_lim ω')
      exact (hq0.sub ((continuousAt_const.mul hq1).mul hciv)).add (hq2.mul (hciv.pow 2))
    have hgT_cont_ae : ∀ᵐ ω' ∂P', ContinuousAt g_T (J6_lim ω') := by
      filter_upwards [hξ₂_ne0_ae, hgiv_cont_ae, hgsig_cont_ae] with ω' hne hciv hcsig
      have hc1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) => |p.1 1|)
          (J6_lim ω') :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst).abs).continuousAt
      have hq3 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) => p.2 3)
          (J6_lim ω') :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).comp continuous_snd).continuousAt
      have hrad_pos : 0 < g_sig (J6_lim ω') * (J6_lim ω').2 3 := by
        have hval : g_sig (J6_lim ω') * (J6_lim ω').2 3 =
            ((1 - ρ ^ 2) * (ξ₂ ω') ^ 2 + (ξ₁ ω' - ρ * ξ₂ ω') ^ 2) / (ξ₂ ω') ^ 2 := by
          simp only [g_sig, J6_lim, w4₀, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, mul_one, one_mul]
          change 1 - 2 * ρ * (ξ₁ ω' / ξ₂ ω') + (ξ₁ ω' / ξ₂ ω') ^ 2 = _
          field_simp [hne]; ring
        rw [hval]
        have hnum_pos : 0 < (1 - ρ ^ 2) * (ξ₂ ω') ^ 2 + (ξ₁ ω' - ρ * ξ₂ ω') ^ 2 :=
          add_pos_of_pos_of_nonneg (mul_pos h1mρ2 (sq_pos_of_ne_zero hne)) (sq_nonneg _)
        exact div_pos hnum_pos (sq_pos_of_ne_zero hne)
      have hden_ne : Real.sqrt (g_sig (J6_lim ω') * (J6_lim ω').2 3) ≠ 0 :=
        (Real.sqrt_pos.mpr hrad_pos).ne'
      exact (hciv.mul hc1).div ((hcsig.mul hq3).sqrt) hden_ne
    -- Apply Continuous Mapping Theorem (Ch06.theorem_6_7)!
    have hiv_approx_clt := Ch06.theorem_6_7 hJ6_clt hgiv_meas hgiv_cont_ae
    have hsig_approx_clt := Ch06.theorem_6_7 hJ6_clt hgsig_meas hgsig_cont_ae
    have hT_approx_clt := Ch06.theorem_6_7 hJ6_clt hgT_meas hgT_cont_ae
    -- Show remainders vanish in probability because they are 0 on {n ≥ 1, S_pair n ω 1 ≠ 0}
    -- and P {S_pair n ω 1 = 0} → 0!
    have hrem_from_S2 : ∀ {F G : ℕ → Ω → ℝ},
        (∀ n, 1 ≤ n → ∀ ω, S_pair n ω 1 ≠ 0 → F n ω = G n ω) →
        TendstoInMeasure P (fun n ω => F n ω - G n ω) atTop (fun _ => 0) := by
      intro F G hFG
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP_S2_zero
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine measure_mono fun ω hω => ?_
      by_contra hne
      have heq := hFG n hn ω hne
      simp [heq, hε.not_ge] at hω
    -- Verify exact sample identities on {n ≥ 1, S_pair n ω 1 ≠ 0}!
    have hiv_eq_on : ∀ n, 1 ≤ n → ∀ ω, S_pair n ω 1 ≠ 0 →
        ivScalar n ω - β = g_iv (J6 n ω) := by
      intro n hn ω hS2_ne
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hZX_ne : (∑ i ∈ Finset.range n, Z i ω * X i ω) ≠ 0 := by
        intro hz
        apply hS2_ne
        simp [S_pair, hz]
      dsimp [ivScalar, g_iv, J6, S_pair]
      have hnum : (∑ i ∈ Finset.range n, Z i ω * Y i ω) =
          (∑ i ∈ Finset.range n, Z i ω * X i ω) * β +
          ∑ i ∈ Finset.range n, Z i ω * (Y i ω - X i ω * β) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hnum, add_div, mul_div_cancel_left₀ _ hZX_ne, add_sub_cancel_left,
        mul_div_mul_left _ _ (inv_ne_zero hp.ne')]
    have hsig_eq_on : ∀ n, 1 ≤ n → ∀ ω, S_pair n ω 1 ≠ 0 →
        sigHatSq n ω = g_sig (J6 n ω) := by
      intro n hn ω hS2_ne
      have hd := hiv_eq_on n hn ω hS2_ne
      dsimp [sigHatSq, g_sig, J6, W4, Q_ee, Q_eX, Q_XX, e]
      have hgiv_eq : (J6 n ω).1 0 / (J6 n ω).1 1 = ivScalar n ω - β := hd.symm
      change (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - X i ω * ivScalar n ω) ^ 2 =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (Y i ω - X i ω * β) ^ 2) -
          2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - X i ω * β) * X i ω) *
            ((J6 n ω).1 0 / (J6 n ω).1 1) +
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ 2) * ((J6 n ω).1 0 / (J6 n ω).1 1) ^ 2
      rw [hgiv_eq]
      have hsum_id : (∑ i ∈ Finset.range n, (Y i ω - X i ω * ivScalar n ω) ^ 2) =
          (∑ i ∈ Finset.range n, (Y i ω - X i ω * β) ^ 2) -
            2 * (∑ i ∈ Finset.range n, (Y i ω - X i ω * β) * X i ω) * (ivScalar n ω - β) +
            (∑ i ∈ Finset.range n, (X i ω) ^ 2) * (ivScalar n ω - β) ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_id]; ring
    have hT_eq_on : ∀ n, 1 ≤ n → ∀ ω, S_pair n ω 1 ≠ 0 →
        tStatIV n ω = g_T (J6 n ω) := by
      intro n hn ω hS2_ne
      have hd := hiv_eq_on n hn ω hS2_ne
      have hs := hsig_eq_on n hn ω hS2_ne
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hn_sumZ : (∑ i ∈ Finset.range n, (Z i ω) ^ 2) = (n : ℝ) * Q_ZZ n ω := by
        dsimp [Q_ZZ]; rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      have habs_ZX : |∑ i ∈ Finset.range n, Z i ω * X i ω| =
          Real.sqrt (n : ℝ) * |S_pair n ω 1| := by
        have h1_eq : (∑ i ∈ Finset.range n, Z i ω * X i ω) =
            Real.sqrt (n : ℝ) * S_pair n ω 1 := by
          dsimp [S_pair]; rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
        rw [h1_eq, abs_mul, abs_of_pos hp]
      have habs_S2_ne : |S_pair n ω 1| ≠ 0 := abs_ne_zero.mpr hS2_ne
      dsimp [tStatIV, g_T, g_iv]
      rw [hd, hs, hn_sumZ, habs_ZX]
      change g_iv (J6 n ω) /
          (Real.sqrt (g_sig (J6 n ω) * ((n : ℝ) * (J6 n ω).2 3)) /
            (Real.sqrt (n : ℝ) * |(J6 n ω).1 1|)) =
        (g_iv (J6 n ω) * |(J6 n ω).1 1|) / Real.sqrt (g_sig (J6 n ω) * (J6 n ω).2 3)
      have hsqrt_scale : Real.sqrt (g_sig (J6 n ω) * ((n : ℝ) * (J6 n ω).2 3)) =
          Real.sqrt (n : ℝ) * Real.sqrt (g_sig (J6 n ω) * (J6 n ω).2 3) := by
        have hcomm : g_sig (J6 n ω) * ((n : ℝ) * (J6 n ω).2 3) =
            (n : ℝ) * (g_sig (J6 n ω) * (J6 n ω).2 3) := by ring
        rw [hcomm, Real.sqrt_mul (Nat.cast_nonneg n)]
      rw [hsqrt_scale, mul_div_mul_left _ _ hp.ne']
      by_cases hrad0 : Real.sqrt (g_sig (J6 n ω) * (J6 n ω).2 3) = 0
      · rw [hrad0, zero_div, div_zero, div_zero]
      · rw [div_div_eq_mul_div]
    -- Measurability of ivScalar - β, sigHatSq, tStatIV
    have hiv_aem : ∀ n, AEMeasurable (ivScalar n) P := fun n =>
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        (hZ_aem i).mul (hY_aem i)).div
        (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          (hZ_aem i).mul (hX_aem i))
    have hsig_aem : ∀ n, AEMeasurable (sigHatSq n) P := fun n =>
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        ((hY_aem i).sub ((hX_aem i).mul (hiv_aem n))).pow_const 2).const_mul _
    have hT_aem : ∀ n, AEMeasurable (tStatIV n) P := fun n =>
      ((hiv_aem n).sub_const β).div
        (((hsig_aem n).mul (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          (hZ_aem i).pow_const 2)).sqrt.div
          ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
            (hZ_aem i).mul (hX_aem i)).abs))
    -- Upgrade approximate CLTs to exact ivScalar - β, sigHatSq, tStatIV CLTs via Slutsky!
    have hiv_clt : TendstoInDistribution (fun n ω => ivScalar n ω - β) atTop
        (fun ω' => ξ₁ ω' / ξ₂ ω') (fun _ => P) P' := by
      have hr := hrem_from_S2 hiv_eq_on
      have hra : ∀ n, AEMeasurable (fun ω => (ivScalar n ω - β) - g_iv (J6 n ω)) P :=
        fun n => ((hiv_aem n).sub_const β).sub (hiv_approx_clt.forall_aemeasurable n)
      exact (hiv_approx_clt.add_of_tendstoInMeasure_const hr hra).congr
        (fun n => Eventually.of_forall fun ω => by dsimp; ring)
        (Eventually.of_forall fun ω' => by simp [g_iv, J6_lim, ξ₁, ξ₂])
    have hsig_clt : TendstoInDistribution sigHatSq atTop
        (fun ω' => 1 - 2 * ρ * (ξ₁ ω' / ξ₂ ω') + (ξ₁ ω' / ξ₂ ω') ^ 2) (fun _ => P) P' := by
      have hr := hrem_from_S2 hsig_eq_on
      have hra : ∀ n, AEMeasurable (fun ω => sigHatSq n ω - g_sig (J6 n ω)) P :=
        fun n => (hsig_aem n).sub (hsig_approx_clt.forall_aemeasurable n)
      exact (hsig_approx_clt.add_of_tendstoInMeasure_const hr hra).congr
        (fun n => Eventually.of_forall fun ω => by dsimp; ring)
        (Eventually.of_forall fun ω' => by
          simp [g_sig, J6_lim, w4₀, ξ₁, ξ₂])
    have hT_clt : TendstoInDistribution tStatIV atTop
        (fun ω' => (ξ₁ ω' * ξ₂ ω') /
          Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2))
        (fun _ => P) P' := by
      have hr := hrem_from_S2 hT_eq_on
      have hra : ∀ n, AEMeasurable (fun ω => tStatIV n ω - g_T (J6 n ω)) P :=
        fun n => (hT_aem n).sub (hT_approx_clt.forall_aemeasurable n)
      refine (hT_approx_clt.add_of_tendstoInMeasure_const hr hra).congr
        (fun n => Eventually.of_forall fun ω => by dsimp; ring) ?_
      filter_upwards [hξ₂_ne0_ae] with ω' hne
      dsimp only [g_T, g_sig, J6_lim, w4₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_one, one_mul, add_zero]
      change ((ξ₁ ω' / ξ₂ ω') * |ξ₂ ω'|) /
          Real.sqrt (1 - 2 * ρ * (ξ₁ ω' / ξ₂ ω') + (ξ₁ ω' / ξ₂ ω') ^ 2) = _
      have hrad_quot : 1 - 2 * ρ * (ξ₁ ω' / ξ₂ ω') + (ξ₁ ω' / ξ₂ ω') ^ 2 =
          ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2) / (ξ₂ ω') ^ 2 := by
        field_simp [hne]
      have hQ_nn : 0 ≤ (ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2 := by
        have hid : (ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2 =
            (1 - ρ ^ 2) * (ξ₂ ω') ^ 2 + (ξ₁ ω' - ρ * ξ₂ ω') ^ 2 := by ring
        rw [hid]
        exact add_nonneg (mul_nonneg h1mρ2.le (sq_nonneg _)) (sq_nonneg _)
      rw [hrad_quot, Real.sqrt_div hQ_nn, Real.sqrt_sq_eq_abs]
      have habs_ne : |ξ₂ ω'| ≠ 0 := abs_ne_zero.mpr hne
      calc ((ξ₁ ω' / ξ₂ ω') * |ξ₂ ω'|) /
            (Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2) / |ξ₂ ω'|)
          = ((ξ₁ ω' / ξ₂ ω') * (|ξ₂ ω'| ^ 2)) /
              Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2) := by
                rw [div_div_eq_mul_div]; congr 1; ring
        _ = (ξ₁ ω' * ξ₂ ω') /
              Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2) := by
                rw [sq_abs, div_mul_eq_mul_div, mul_div_assoc, sq,
                  mul_div_cancel_right₀ _ hne]
    have habsT_clt : TendstoInDistribution (fun n ω => |tStatIV n ω|) atTop
        (fun ω' => (|ξ₁ ω'| * |ξ₂ ω'|) /
          Real.sqrt ((ξ₂ ω') ^ 2 - 2 * ρ * ξ₁ ω' * ξ₂ ω' + (ξ₁ ω') ^ 2))
        (fun _ => P) P' :=
      (hT_clt.continuous_comp continuous_abs).congr
        (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun ω' => by
          dsimp
          rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
    exact ⟨hSpair_clt, hind_ξ₀_ξ₂, hZ0_std, hZ1_std, hcauchy, hshift_ae,
      hiv_clt, hsig_clt, hT_clt, habsT_clt⟩
  -- 5. Deduce IV inconsistency ¬ TendstoInMeasure P ivScalar atTop (fun _ => β)!
  have hiv_incons : ¬ TendstoInMeasure P ivScalar atTop (fun _ => β) := by
    intro hiv_inm
    have hiv0_inm : TendstoInMeasure P (fun n ω => ivScalar n ω - β) atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun x : ℝ => x - β)
        (continuous_id.sub continuous_const).continuousAt hiv_inm
      rw [sub_self] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    -- Realize the Gaussian limit on a sample space in the universe of the statement.
    let μ2 : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Sigma_ρ
    let P_mv : Measure (ULift.{v} (EuclideanSpace ℝ (Fin 2))) := μ2.comap ULift.down
    have : IsProbabilityMeasure P_mv := by dsimp only [P_mv]; infer_instance
    have hξ_id : HasLaw (fun z : ULift.{v} (EuclideanSpace ℝ (Fin 2)) => z.down) μ2 P_mv := by
      refine ⟨measurable_down.aemeasurable, ?_⟩
      have hm := (MeasurableEquiv.ulift.{0, v} (α := EuclideanSpace ℝ (Fin 2))).measurableEmbedding.map_comap μ2
      rw [MeasurableEquiv.ulift.surjective.range_eq, Measure.restrict_univ] at hm
      exact hm
    obtain ⟨_, _, _, _, hcauchy, hshift_ae, hiv_clt, _, _, _⟩ := hcore hξ_id
    -- Consider threshold c = -1: P.real {ivScalar - β ≤ -1} → 0 from hiv0_inm,
    -- yet P.real {ivScalar - β ≤ -1} → P_mv.real {ξ₁ / ξ₂ ≤ -1} > 0 from Cauchy tail!
    set s_ρ := Real.sqrt (1 - ρ ^ 2)
    have hsρ_pos : 0 < s_ρ := Real.sqrt_pos.mpr h1mρ2
    let L_iv : ULift.{v} (EuclideanSpace ℝ (Fin 2)) → ℝ := fun z => z.down 0 / z.down 1
    let C_rv : ULift.{v} (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun z => ((z.down 0 - ρ * z.down 1) / s_ρ) / z.down 1
    have hC_law : HasLaw C_rv (cauchyMeasure 0 1) P_mv := hcauchy
    have hLiv_eq_ae : L_iv =ᵐ[P_mv] fun z => ρ + s_ρ * C_rv z := by
      filter_upwards [hshift_ae] with z hz
      have hz' : z.down 0 / z.down 1 = ρ + (z.down 0 - ρ * z.down 1) / z.down 1 := hz
      change z.down 0 / z.down 1 = ρ + s_ρ * (((z.down 0 - ρ * z.down 1) / s_ρ) / z.down 1)
      rw [hz', div_div, mul_div_assoc', mul_div_mul_left _ _ hsρ_pos.ne']
    have hg_meas : Measurable (fun x : ℝ => ρ + s_ρ * x) := (measurable_const_mul s_ρ).const_add ρ
    have hmap_Liv : P_mv.map L_iv = (cauchyMeasure 0 1).map (fun x => ρ + s_ρ * x) := by
      have h1_map : P_mv.map L_iv = P_mv.map ((fun x => ρ + s_ρ * x) ∘ C_rv) :=
        Measure.map_congr hLiv_eq_ae
      rw [h1_map, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        hC_law.aemeasurable, hC_law.map_eq]
    have hnull_m1 : (P_mv.map L_iv) {-1} = 0 := by
      rw [hmap_Liv, Measure.map_apply hg_meas (measurableSet_singleton (-1))]
      have hpre : (fun x : ℝ => ρ + s_ρ * x) ⁻¹' ({-1} : Set ℝ) = {(-1 - ρ) / s_ρ} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hx; field_simp [hsρ_pos.ne']; linarith
        · rintro rfl; field_simp [hsρ_pos.ne']; ring
      rw [hpre, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (measure_singleton _)]
      simp
    have ht_m1 := tendsto_probReal_Iic_of_tendstoInDistribution_c hiv_clt hnull_m1
    -- Lower-bound (P_mv.map L_iv).real (Iic (-1)) > 0!
    have hlim_pos : 0 < (P_mv.map L_iv).real (Iic (-1)) := by
      rw [hmap_Liv, Measure.real,
        Measure.map_apply hg_meas measurableSet_Iic]
      set a_hi := (-1 - ρ) / s_ρ
      set a_lo := a_hi - 1
      have hsub_ivl : Ioo a_lo a_hi ⊆ (fun x : ℝ => ρ + s_ρ * x) ⁻¹' Iic (-1) := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_Iic]
        have hlt : x < (-1 - ρ) / s_ρ := hx.2
        have hm := mul_lt_mul_of_pos_left hlt hsρ_pos
        have h1s : s_ρ * ((-1 - ρ) / s_ρ) = -1 - ρ := mul_div_cancel₀ _ hsρ_pos.ne'
        linarith
      -- Lower-bound cauchyMeasure 0 1 (Ioo a_lo a_hi) > 0 since cauchyPDFReal > 0 on [a_lo, a_hi]!
      set M_max := max (|a_lo|) (|a_hi|) + 1
      have hpdf_ge : ∀ x ∈ Ioo a_lo a_hi,
          ENNReal.ofReal ((Real.pi * (1 + M_max ^ 2))⁻¹) ≤ cauchyPDF 0 1 x := by
        intro x hx
        rw [cauchyPDF_def, cauchyPDFReal_def]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
        have habs_lt : |x| ≤ M_max := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have h1l : -|a_lo| ≤ a_lo := neg_abs_le a_lo
            have h2l : |a_lo| ≤ M_max := by dsimp [M_max]; linarith [le_max_left |a_lo| |a_hi|]
            linarith [hx.1]
          · have h1u : a_hi ≤ |a_hi| := le_abs_self a_hi
            have h2u : |a_hi| ≤ M_max := by dsimp [M_max]; linarith [le_max_right |a_lo| |a_hi|]
            linarith [hx.2]
        have hsq_le : x ^ 2 ≤ M_max ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) habs_lt 2
        have hden_pos : 0 < Real.pi * (1 + x ^ 2) := mul_pos Real.pi_pos (by positivity)
        have hden_le : Real.pi * (1 + x ^ 2) ≤ Real.pi * (1 + M_max ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
        rw [show Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ = (Real.pi * (1 + x ^ 2))⁻¹ by rw [mul_inv, add_comm (x ^ 2) 1]]
        exact inv_anti₀ hden_pos hden_le
      have hcauchy_pos : 0 < (cauchyMeasure 0 1) (Ioo a_lo a_hi) := by
        rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
        have hvol_eq : volume (Ioo a_lo a_hi) = 1 := by
          rw [Real.volume_Ioo]
          have hd : a_hi - a_lo = 1 := by dsimp [a_lo]; ring
          rw [hd, ENNReal.ofReal_one]
        have hpos_c : 0 < ENNReal.ofReal ((Real.pi * (1 + M_max ^ 2))⁻¹) :=
          ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos Real.pi_pos (by positivity)))
        calc 0 < ENNReal.ofReal ((Real.pi * (1 + M_max ^ 2))⁻¹) * 1 := by rw [mul_one]; exact hpos_c
          _ = ∫⁻ _x in Ioo a_lo a_hi,
                ENNReal.ofReal ((Real.pi * (1 + M_max ^ 2))⁻¹) ∂volume := by
                rw [setLIntegral_const, hvol_eq]
          _ ≤ ∫⁻ x in Ioo a_lo a_hi, cauchyPDF 0 1 x ∂volume :=
                setLIntegral_mono' measurableSet_Ioo hpdf_ge
      have hle_meas := (lt_of_lt_of_le hcauchy_pos (measure_mono hsub_ivl))
      exact ENNReal.toReal_pos hle_meas.ne' (measure_ne_top _ _)
    -- Yet P.real {ivScalar - β ≤ -1} → 0 from hiv0_inm!
    have ht0 : Tendsto (fun n => P.real {ω | ivScalar n ω - β ≤ -1}) atTop (𝓝 0) := by
      have hb := (tendstoInMeasure_iff_norm.mp hiv0_inm) 1 zero_lt_one
      have hbr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
      rw [ENNReal.toReal_zero] at hbr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbr
        (fun _ => measureReal_nonneg) fun n => ?_
      refine measureReal_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      exact le_trans (by linarith : 1 ≤ -(ivScalar n ω - β)) (neg_le_abs _)
    have heq_lim : (P_mv.map L_iv).real (Iic (-1)) = 0 := tendsto_nhds_unique ht_m1 ht0
    linarith
  exact ⟨hSigma_pd, hols_inm, hols_incons, hiv_incons, hcore⟩

end Hansen_METRICS.Ch12



