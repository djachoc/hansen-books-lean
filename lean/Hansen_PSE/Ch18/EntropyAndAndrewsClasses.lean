import StatLean.AsymptoticStatistics.EmpiricalProcess.DonskerBracketing
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformEntropyChaining
import StatLean.AsymptoticStatistics.EmpiricalProcess.ParametricClassDonsker
import StatLean.AsymptoticStatistics.EmpiricalProcess.VCUniformEntropyAssembly
import StatLean.AsymptoticStatistics.ForMathlib.AntitoneLintegral
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open AsymptoticStatistics.EmpiricalProcess.UniformEntropyStructural
open scoped ENNReal NNReal Topology BigOperators

namespace Hansen_PSE.Ch18

/-! ## Entropy Integral Monotonicity and Scale Helpers -/

private lemma bracketingEntropyIntegral_lt_top_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {F : Set (Ω → ℝ)} {P : Measure Ω} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h_int : bracketingEntropyIntegral δ₀ F P < ⊤) (δ : ℝ) :
    bracketingEntropyIntegral δ F P < ⊤ := by
  rw [bracketingEntropyIntegral_eq_setLIntegral] at h_int ⊢
  have hle := AsymptoticStatistics.ForMathlib.setLIntegral_Ioc_le_initial_add_ratio_mul_initial_of_antitone
    (fun ε => entropyIntegrand ε F P)
    (fun _ _ hε => entropyIntegrand_antitone_eps hε) hδ₀ (t := δ)
  refine lt_of_le_of_lt hle ?_
  exact ENNReal.add_lt_top.mpr ⟨h_int, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_int⟩

private lemma uniformEntropyIntegral_lt_top_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {F : Set (Ω → ℝ)} {G : Ω → ℝ} {r δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h_int : uniformEntropyIntegral δ₀ F G r < ⊤) (δ : ℝ) :
    uniformEntropyIntegral δ F G r < ⊤ := by
  unfold uniformEntropyIntegral at h_int ⊢
  have hant : Antitone (fun ε => entropyWeight (uniformLpCoveringNumber F G r ε)) :=
    fun _ _ hε => entropyWeight_mono (uniformLpCoveringNumber_antitone_eps hε)
  have hle := AsymptoticStatistics.ForMathlib.setLIntegral_Ioc_le_initial_add_ratio_mul_initial_of_antitone
    (fun ε => entropyWeight (uniformLpCoveringNumber F G r ε)) hant hδ₀ (t := δ)
  refine lt_of_le_of_lt hle ?_
  exact ENNReal.add_lt_top.mpr ⟨h_int, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_int⟩

private lemma setLIntegral_antitone_comp_mul_eq {g : ℝ → ℝ≥0∞} (hg : Antitone g)
    {c δ : ℝ} (hc : 0 < c) :
    (∫⁻ ε in Set.Ioc 0 δ, g (c * ε) ∂volume) =
      ENNReal.ofReal c⁻¹ * ∫⁻ y in Set.Ioc 0 (c * δ), g y ∂volume := by
  have hg_meas : Measurable g := hg.measurable
  let φ : ℝ → ℝ≥0∞ := (Set.Ioc 0 (c * δ)).indicator g
  have hφ_meas : Measurable φ := hg_meas.indicator measurableSet_Ioc
  have hind_eq : (∫⁻ ε in Set.Ioc 0 δ, g (c * ε) ∂volume) =
      ∫⁻ ε, φ (c * ε) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun ε => ?_
    by_cases hε : ε ∈ Set.Ioc 0 δ
    · have hcε : c * ε ∈ Set.Ioc 0 (c * δ) :=
        ⟨mul_pos hc hε.1, mul_le_mul_of_nonneg_left hε.2 hc.le⟩
      simp [φ, hε, hcε]
    · have hcε : c * ε ∉ Set.Ioc 0 (c * δ) := by
        intro hmem
        apply hε
        exact ⟨pos_of_mul_pos_right hmem.1 hc.le, le_of_mul_le_mul_left hmem.2 hc⟩
      simp [φ, hε, hcε]
  rw [hind_eq]
  have hmap : ∫⁻ y, φ y ∂(volume.map (fun ε : ℝ => c • ε)) = ∫⁻ ε, φ (c * ε) ∂volume := by
    simpa [smul_eq_mul] using lintegral_map hφ_meas (measurable_const_smul c)
  rw [← hmap, Measure.map_addHaar_smul volume hc.ne']
  rw [CommSemiring.finrank_self ℝ, pow_one, abs_of_pos (inv_pos.mpr hc),
    lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_Ioc]

private lemma outerLpNorm_two_lt_top_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℝ} (hG : MemLp G 2 P) :
    outerLpNorm P G 2 < ⊤ := by
  rw [outerLpNorm_eq_eLpNorm_of_aemeasurable (by norm_num : (0 : ℝ) < 2)
    hG.aestronglyMeasurable.aemeasurable]
  simpa using hG.eLpNorm_lt_top

private lemma sqrt_add_le' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [show a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]]
  calc
    Real.sqrt (Real.sqrt a ^ 2 + Real.sqrt b ^ 2)
        ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := by
          apply Real.sqrt_le_sqrt; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)

private lemma setLIntegral_entropyWeight_lt_top_of_poly {f : ℝ → ℕ∞}
    {A : ℝ} (hA : 0 ≤ A) (q : ℕ)
    (hpoly : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∃ N : ℕ, f s ≤ (N : ℕ∞) ∧ (N : ℝ) ≤ A * (1 / s) ^ q) :
    (∫⁻ s in Set.Ioc (0 : ℝ) 1, entropyWeight (f s) ∂volume) < ⊤ := by
  let L0 : ℝ := Real.log (1 + A)
  have hL0_nn : 0 ≤ L0 := Real.log_nonneg (by linarith)
  let B : ℝ := Real.sqrt L0 + Real.sqrt (q : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hdom : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      entropyWeight (f s) ≤ ENNReal.ofReal (B * s ^ (-(1 / 2 : ℝ))) := by
    intro s ⟨hs0, hs1⟩
    obtain ⟨N, hNf, hNle⟩ := hpoly s ⟨hs0, hs1⟩
    have hxpos : (0 : ℝ) < 1 / s := by positivity
    have hx1 : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
    have hpow1 : (1 : ℝ) ≤ (1 / s) ^ q := one_le_pow₀ hx1
    have hstep1 : 1 + (N : ℝ) ≤ (1 + A) * (1 / s) ^ q := by
      calc
        1 + (N : ℝ) ≤ 1 + A * (1 / s) ^ q := by linarith
        _ ≤ (1 / s) ^ q + A * (1 / s) ^ q := by linarith
        _ = (1 + A) * (1 / s) ^ q := by ring
    have hlog : Real.log (1 + (N : ℝ)) ≤ L0 + (q : ℝ) * (1 / s) := by
      calc
        Real.log (1 + (N : ℝ)) ≤ Real.log ((1 + A) * (1 / s) ^ q) :=
          Real.log_le_log (by positivity) hstep1
        _ = L0 + (q : ℝ) * Real.log (1 / s) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ L0 + (q : ℝ) * (1 / s) := by
          have hls : Real.log (1 / s) ≤ 1 / s - 1 := Real.log_le_sub_one_of_pos hxpos
          nlinarith [Nat.cast_nonneg (α := ℝ) q, hls]
    have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hsqrt_s_le : Real.sqrt s ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hs1
    have hss : s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le]
    have hpt : Real.sqrt (Real.log (1 + (N : ℝ))) ≤ B * s ^ (-(1 / 2 : ℝ)) := by
      calc
        Real.sqrt (Real.log (1 + (N : ℝ)))
            ≤ Real.sqrt (L0 + (q : ℝ) * (1 / s)) := Real.sqrt_le_sqrt hlog
        _ ≤ Real.sqrt L0 + Real.sqrt ((q : ℝ) * (1 / s)) :=
          sqrt_add_le' L0 _ hL0_nn (by positivity)
        _ = Real.sqrt L0 + Real.sqrt (q : ℝ) / Real.sqrt s := by
          rw [Real.sqrt_mul (Nat.cast_nonneg q), one_div, Real.sqrt_inv]; ring
        _ ≤ Real.sqrt L0 / Real.sqrt s + Real.sqrt (q : ℝ) / Real.sqrt s := by
          have : Real.sqrt L0 ≤ Real.sqrt L0 / Real.sqrt s := by
            rw [le_div_iff₀ hsqrt_s_pos]; nlinarith [Real.sqrt_nonneg L0, hsqrt_s_le]
          linarith
        _ = B * s ^ (-(1 / 2 : ℝ)) := by rw [hss]; ring
    exact (entropyWeight_mono hNf).trans (by
      rw [entropyWeight_coe]
      exact ENNReal.ofReal_le_ofReal hpt)
  have hII : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg hs.1.le _
  have hInt_rpow : ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hnn).mp hII.2
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hdom) ?_
  have hsplit : (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (B * s ^ (-(1 / 2 : ℝ))) ∂volume) =
      ENNReal.ofReal B * ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [← ENNReal.ofReal_mul hB0]
  rw [hsplit]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInt_rpow

/-! ## Theorem 18.4: Asymptotic Equicontinuity from Bracketing or Uniform Entropy -/

/-- PSE Theorem 18.4.
Part 1 (Ossiander bracketing branch): if `𝓕` is a class of measurable real functions and
`J_{[]}(δ₀, 𝓕, L₂(P)) < ⊤` for some `δ₀ > 0` (with `L₂(P)` bracket endpoints as bundled in
`IsEpsBracket`), then `𝓕` is `d₂`-asymptotically equicontinuous (`IsAsymptoticallyEquicontinuous 𝓕 P`). -/
theorem theorem_18_4_part1 {Ω : Type*} [MeasurableSpace Ω]
    (𝓕 : Set (Ω → ℝ)) (P : Measure Ω) [IsProbabilityMeasure P]
    (hF_meas : ∀ f ∈ 𝓕, Measurable f)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hJ_br : bracketingEntropyIntegral δ₀ 𝓕 P < ⊤) :
    IsAsymptoticallyEquicontinuous 𝓕 P :=
  (isPDonsker_of_finite_bracketing_entropy_integral 𝓕 P hF_meas
    (bracketingEntropyIntegral_lt_top_of_pos hδ₀ hJ_br 1)).asymptoticallyEquicontinuous

/-- PSE Theorem 18.4.
Part 2 (Pollard uniform-entropy branch): if `𝓕` is a pointwise-measurable class of measurable
real functions with envelope `G` satisfying `outerLpNorm P G 2 < ⊤` and
`uniformEntropyIntegral δ₀ 𝓕 G 2 < ⊤` for some `δ₀ > 0`, then `IsAsymptoticallyEquicontinuous 𝓕 P`. -/
theorem theorem_18_4_part2 {Ω : Type*} [MeasurableSpace Ω]
    (𝓕 : Set (Ω → ℝ)) (G : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hF_meas : ∀ f ∈ 𝓕, Measurable f)
    (hPM : IsPointwiseMeasurable 𝓕)
    (hEnv : UniformEntropyStructural.IsEnvelope 𝓕 G)
    (hG2 : outerLpNorm P G 2 < ⊤)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hJ_unif : uniformEntropyIntegral δ₀ 𝓕 G 2 < ⊤) :
    IsAsymptoticallyEquicontinuous 𝓕 P :=
  uniformEntropy_asymptoticallyEquicontinuous 𝓕 G P hF_meas hPM hEnv hG2
    (uniformEntropyIntegral_lt_top_of_pos hδ₀ hJ_unif 1)

/-- PSE Theorem 18.4.
Asymptotic equicontinuity of the empirical process in `d₂` from either a finite `L₂(P)`
bracketing entropy integral `J_{[]}(δ₀, L₂(P)) < ⊤` or a finite uniform `L₂` entropy integral
`J₂(δ₀) < ⊤` with square-integrable envelope `MemLp G 2 P` and `IsPointwiseMeasurable 𝓕`. -/
theorem theorem_18_4 {Ω : Type*} [MeasurableSpace Ω]
    (𝓕 : Set (Ω → ℝ)) (P : Measure Ω) [IsProbabilityMeasure P]
    (hF_meas : ∀ f ∈ 𝓕, Measurable f)
    (h : (∃ δ₀ > 0, bracketingEntropyIntegral δ₀ 𝓕 P < ⊤) ∨
         (∃ δ₀ > 0, ∃ G : Ω → ℝ, IsPointwiseMeasurable 𝓕 ∧
            UniformEntropyStructural.IsEnvelope 𝓕 G ∧ MemLp G 2 P ∧
            uniformEntropyIntegral δ₀ 𝓕 G 2 < ⊤)) :
    IsAsymptoticallyEquicontinuous 𝓕 P := by
  rcases h with ⟨δ₀, hδ₀, hJ⟩ | ⟨δ₀, hδ₀, G, hPM, hEnv, hG2, hJ⟩
  · exact theorem_18_4_part1 𝓕 P hF_meas hδ₀ hJ
  · exact theorem_18_4_part2 𝓕 G P hF_meas hPM hEnv (outerLpNorm_two_lt_top_of_memLp hG2) hδ₀ hJ

/-! ## Theorem 18.5: `L₂`-Oscillation Modulus on Bounded `Θ ⊂ ℝ^k` ⇒ Finite Bracketing & AEC -/

/-- PSE Theorem 18.5.
Function class `{x ↦ g x θ : θ ∈ Θ}` indexed by parameters `θ ∈ Θ`. -/
def paramFunctionClass {Ω Θ_T : Type*} (g : Ω → Θ_T → ℝ) (Θ : Set Θ_T) : Set (Ω → ℝ) :=
  {f | ∃ θ ∈ Θ, f = fun x => g x θ}

/-- PSE Theorem 18.5.
Andrews Type IV `L₂`-oscillation modulus criterion: if `Θ ⊆ ℝ^k` is bounded, `g(·, θ₀) ∈ L₂(P)`
at an anchor `θ₀ ∈ Θ` (when `Θ` is nonempty), and for every `θ₁ ∈ Θ` and `δ > 0` there is a
measurable local oscillation majorant `M θ₁ δ` dominating `|g(x, θ) - g(x, θ₁)|` for `‖θ - θ₁‖ < δ`
with `‖M θ₁ δ‖_{L₂(P)} ≤ C δ^ψ` (`C ≥ 0`, `ψ > 0`), then `J_{[]}(1, L₂(P)) < ⊤` (and for all `δ₁`)
and `paramFunctionClass g Θ` is `d₂`-asymptotically equicontinuous. -/
theorem theorem_18_5 {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (hΘ : Bornology.IsBounded Θ)
    (hg_meas : ∀ θ ∈ Θ, Measurable (fun x => g x θ))
    (h_anchor : Θ.Nonempty → ∃ θ₀ ∈ Θ, MemLp (fun x => g x θ₀) 2 P)
    {C ψ : ℝ} (hC : 0 ≤ C) (hψ : 0 < ψ)
    (M : EuclideanSpace ℝ (Fin k) → ℝ → Ω → ℝ)
    (hM_meas : ∀ θ₁ ∈ Θ, ∀ δ > 0, Measurable (M θ₁ δ))
    (hM_osc : ∀ θ₁ ∈ Θ, ∀ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₁‖ < δ → ∀ x, |g x θ - g x θ₁| ≤ M θ₁ δ x)
    (hM_L2 : ∀ θ₁ ∈ Θ, ∀ δ > 0, eLpNorm (M θ₁ δ) 2 P ≤ ENNReal.ofReal (C * δ ^ ψ)) :
    bracketingEntropyIntegral 1 (paramFunctionClass g Θ) P < ⊤ ∧
    (∀ δ₁ : ℝ, bracketingEntropyIntegral δ₁ (paramFunctionClass g Θ) P < ⊤) ∧
    IsAsymptoticallyEquicontinuous (paramFunctionClass g Θ) P := by
  classical
  have hF_meas : ∀ f ∈ paramFunctionClass g Θ, Measurable f := by
    rintro f ⟨θ, hθ, rfl⟩; exact hg_meas θ hθ
  suffices hJ1 : bracketingEntropyIntegral 1 (paramFunctionClass g Θ) P < ⊤ by
    exact ⟨hJ1,
      fun δ₁ => bracketingEntropyIntegral_lt_top_of_pos one_pos hJ1 δ₁,
      theorem_18_4_part1 _ P hF_meas one_pos hJ1⟩
  have hM_memLp : ∀ θ₁ ∈ Θ, ∀ δ > 0, MemLp (M θ₁ δ) 2 P :=
    fun θ₁ hθ₁ δ hδ => lt_of_le_of_lt (hM_L2 θ₁ hθ₁ δ hδ) ENNReal.ofReal_lt_top
  have hM_nonneg : ∀ θ₁ ∈ Θ, ∀ δ > 0, ∀ x, 0 ≤ M θ₁ δ x := by
    intro θ₁ hθ₁ δ hδ x
    have h0 := hM_osc θ₁ hθ₁ δ hδ θ₁ hθ₁ (by simp [hδ]) x
    simpa using h0
  -- Whole-class `MemLp · 2 P` from the anchor + bounded `Θ`
  have hg_L2 : ∀ θ ∈ Θ, MemLp (fun x => g x θ) 2 P := by
    intro θ hθ
    obtain ⟨θ₀, hθ₀, hg0⟩ := h_anchor ⟨θ, hθ⟩
    obtain ⟨R₀, hR₀⟩ := hΘ.subset_closedBall θ₀
    let δ₀ : ℝ := max R₀ 0 + 1
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hdist : ‖θ - θ₀‖ < δ₀ := by
      rw [← dist_eq_norm]
      have hle := Metric.mem_closedBall.mp (hR₀ hθ)
      have hRle : R₀ ≤ max R₀ 0 := le_max_left _ _
      dsimp only [δ₀]; linarith
    have hdiff : MemLp (fun x => g x θ - g x θ₀) 2 P := by
      refine MemLp.mono' (hM_memLp θ₀ hθ₀ δ₀ hδ₀_pos)
        (((hg_meas θ hθ).sub (hg_meas θ₀ hθ₀)).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hM_osc θ₀ hθ₀ δ₀ hδ₀_pos θ hθ hdist x
    have heq : (fun x => g x θ) = fun x => g x θ₀ + (g x θ - g x θ₀) := by funext x; ring
    rw [heq]
    exact hg0.add hdiff
  obtain ⟨Ce, hCe_pos, hcover⟩ := coveringNumber_le_of_bounded_euclidean Θ hΘ
  let C₁ : ℝ := 2 * C + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_ge1 : 1 ≤ C₁ := by linarith
  let q : ℕ := Nat.ceil ((k : ℝ) / ψ)
  let A : ℝ := (Ce * C₁ ^ (1 / ψ)) ^ k
  have hA_nn : 0 ≤ A := by positivity
  rw [bracketingEntropyIntegral_eq_setLIntegral]
  unfold entropyIntegrand
  refine setLIntegral_entropyWeight_lt_top_of_poly hA_nn q ?_
  intro s ⟨hs0, hs1⟩
  let δ : ℝ := (s / C₁) ^ (1 / ψ)
  have hsC₁_pos : 0 < s / C₁ := div_pos hs0 hC₁_pos
  have hsC₁_le1 : s / C₁ ≤ 1 := (div_le_one hC₁_pos).mpr (hs1.trans hC₁_ge1)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hsC₁_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one hsC₁_pos.le hsC₁_le1 (by positivity)
  obtain ⟨S, hSΘ, hSnet, hScard⟩ := hcover δ hδ_pos hδ_le1
  refine ⟨S.card, ?_, ?_⟩
  · -- Construct `S.card` `s`-brackets `[g(·, c) - M_{c, δ}, g(·, c) + M_{c, δ}]`
    let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
    refine iInf_le_of_le S.card (iInf_le_of_le ?_ le_rfl)
    refine ⟨fun i x => g x (e i).1 - M (e i).1 δ x,
            fun i x => g x (e i).1 + M (e i).1 δ x, ?_, ?_⟩
    · intro i
      have hcΘ : (e i).1 ∈ Θ := hSΘ (e i).2
      refine ⟨fun x => by linarith [hM_nonneg (e i).1 hcΘ δ hδ_pos x],
        (hg_meas (e i).1 hcΘ).sub (hM_meas (e i).1 hcΘ δ hδ_pos),
        (hg_meas (e i).1 hcΘ).add (hM_meas (e i).1 hcΘ δ hδ_pos),
        (hg_L2 (e i).1 hcΘ).sub (hM_memLp (e i).1 hcΘ δ hδ_pos),
        (hg_L2 (e i).1 hcΘ).add (hM_memLp (e i).1 hcΘ δ hδ_pos), ?_⟩
      have huml : (fun x => (g x (e i).1 + M (e i).1 δ x) - (g x (e i).1 - M (e i).1 δ x)) =
          (2 : ℝ) • M (e i).1 δ := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hδψ : δ ^ ψ = s / C₁ := by
        dsimp only [δ]
        rw [← Real.rpow_mul hsC₁_pos.le, one_div_mul_cancel hψ.ne', Real.rpow_one]
      have h2C_lt : 2 * (C * δ ^ ψ) < s := by
        rw [hδψ]
        have : 2 * (C * (s / C₁)) = (2 * C) * s / C₁ := by ring
        rw [this, div_lt_iff₀ hC₁_pos]
        dsimp only [C₁]
        nlinarith [hs0]
      rw [huml, eLpNorm_const_smul]
      have h2e : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 := by rw [Real.enorm_eq_ofReal (by norm_num)]
      rw [h2e]
      calc
        ENNReal.ofReal 2 * eLpNorm (M (e i).1 δ) 2 P
            ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C * δ ^ ψ) :=
              mul_le_mul_right (hM_L2 (e i).1 hcΘ δ hδ_pos) _
        _ = ENNReal.ofReal (2 * (C * δ ^ ψ)) := (ENNReal.ofReal_mul (by norm_num)).symm
        _ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff hs0).mpr h2C_lt
    · rintro f ⟨θ, hθ, rfl⟩
      obtain ⟨c, hcS, hθc⟩ := Set.mem_iUnion₂.mp (hSnet hθ)
      refine ⟨e.symm ⟨c, hcS⟩, fun x => ?_⟩
      simp only [Equiv.apply_symm_apply]
      have hcΘ : c ∈ Θ := hSΘ hcS
      have hdist : ‖θ - c‖ < δ := by rwa [← dist_eq_norm, ← Metric.mem_ball]
      have habs := abs_le.mp (hM_osc c hcΘ δ hδ_pos θ hθ hdist x)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  · -- Polynomial bound `(S.card : ℝ) ≤ A * (1 / s) ^ q`
    have hdiv : Ce / δ = (Ce * C₁ ^ (1 / ψ)) * (1 / s) ^ (1 / ψ) := by
      dsimp only [δ]
      have h2 : (C₁ : ℝ) ^ (1 / ψ) * (1 / s) ^ (1 / ψ) = ((s / C₁) ^ (1 / ψ))⁻¹ := by
        rw [← Real.mul_rpow hC₁_pos.le (by positivity),
          show C₁ * (1 / s) = (s / C₁)⁻¹ by field_simp [hs0.ne', hC₁_pos.ne'],
          Real.inv_rpow hsC₁_pos.le]
      rw [div_eq_mul_inv, ← h2]
      ring
    have hx1 : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
    have hpow_eq : ((Ce / δ) ^ k : ℝ) = A * (1 / s) ^ ((k : ℝ) / ψ) := by
      rw [hdiv, mul_pow]
      congr 1
      rw [← Real.rpow_natCast ((1 / s) ^ (1 / ψ)) k,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 / s)]
      congr 1
      ring
    have hq_ge : (k : ℝ) / ψ ≤ (q : ℝ) := Nat.le_ceil _
    calc
      (S.card : ℝ) ≤ (Ce / δ) ^ k := hScard
      _ = A * (1 / s) ^ ((k : ℝ) / ψ) := hpow_eq
      _ ≤ A * (1 / s) ^ (q : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hq_ge) hA_nn
      _ = A * (1 / s) ^ q := by rw [Real.rpow_natCast]

/-- PSE Theorem 18.5.
Euclidean asymptotic equicontinuity (the default metric of PSE Definition 18.7): under the
hypotheses of `theorem_18_5`, for every i.i.d. sample with law `P` and all `ε, η > 0` there is
`δ > 0` with `limsup_n P*(∃ θ₁, θ₂ ∈ Θ, ‖θ₁ - θ₂‖ < δ, |ν_n(θ₁) - ν_n(θ₂)| > ε) ≤ η`. -/
theorem theorem_18_5_euclidean {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (hΘ : Bornology.IsBounded Θ)
    (hg_meas : ∀ θ ∈ Θ, Measurable (fun x => g x θ))
    (h_anchor : Θ.Nonempty → ∃ θ₀ ∈ Θ, MemLp (fun x => g x θ₀) 2 P)
    {C ψ : ℝ} (hC : 0 ≤ C) (hψ : 0 < ψ)
    (M : EuclideanSpace ℝ (Fin k) → ℝ → Ω → ℝ)
    (hM_meas : ∀ θ₁ ∈ Θ, ∀ δ > 0, Measurable (M θ₁ δ))
    (hM_osc : ∀ θ₁ ∈ Θ, ∀ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₁‖ < δ → ∀ x, |g x θ - g x θ₁| ≤ M θ₁ δ x)
    (hM_L2 : ∀ θ₁ ∈ Θ, ∀ δ > 0, eLpNorm (M θ₁ δ) 2 P ≤ ENNReal.ofReal (C * δ ^ ψ))
    {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX_meas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (X 0) = P) :
    ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ limsup (fun n => μ.outerMeasureStar
        {ξ | ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ < δ ∧
          ε < |empiricalProcess P n (fun i : Fin n => X i.val ξ) (fun x => g x θ₁)
                - empiricalProcess P n (fun i : Fin n => X i.val ξ) (fun x => g x θ₂)|}) atTop
        ≤ ENNReal.ofReal η := by
  intro ε η hε hη
  obtain ⟨-, -, hAEC⟩ :=
    theorem_18_5 P g Θ hΘ hg_meas h_anchor hC hψ M hM_meas hM_osc hM_L2
  obtain ⟨δ', hδ', hlim⟩ := hAEC μ X hX_meas hindep hident hlaw ε η hε hη
  set δ : ℝ := (δ' / (C + 1)) ^ (1 / ψ) with hδ_def
  have hq_pos : 0 < δ' / (C + 1) := div_pos hδ' (by linarith)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hq_pos _
  have hδψ : δ ^ ψ = δ' / (C + 1) := by
    rw [hδ_def, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hψ.ne', Real.rpow_one]
  have hCδ : C * δ ^ ψ < δ' := by
    rw [hδψ, mul_div_assoc']
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨δ, hδ_pos, le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_)) hlim⟩
  apply outerMeasureStar_mono μ
  rintro ξ ⟨θ₁, hθ₁, θ₂, hθ₂, hd, hlt⟩
  refine ⟨⟨fun x => g x θ₁, θ₁, hθ₁, rfl⟩, ⟨fun x => g x θ₂, θ₂, hθ₂, rfl⟩, ?_, hlt⟩
  have hosc : ∀ x, |g x θ₁ - g x θ₂| ≤ M θ₂ δ x := hM_osc θ₂ hθ₂ δ hδ_pos θ₁ hθ₁ hd
  have hmeas : AEStronglyMeasurable
      ((fun x => g x θ₁) - (fun x => g x θ₂)) P :=
    ((hg_meas θ₁ hθ₁).sub (hg_meas θ₂ hθ₂)).aestronglyMeasurable
  have hle : eLpNorm ((fun x => g x θ₁) - (fun x => g x θ₂)) 2 P ≤
      ENNReal.ofReal (C * δ ^ ψ) := by
    refine le_trans (eLpNorm_mono_real hmeas fun x => ?_) (hM_L2 θ₂ hθ₂ δ hδ_pos)
    simpa [Real.norm_eq_abs] using hosc x
  change distL2 P (fun x => g x θ₁) (fun x => g x θ₂) < δ'
  rw [distL2_eq_eLpNorm hmeas]
  exact lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity) hle) hCδ

/-! ## Theorem 18.7: VC-Subgraph Classes Have Finite Uniform Entropy and Are AEC -/

/-- PSE Theorem 18.7.
Part 1: every VC-subgraph class `IsVCSubgraphClass 𝓕 V` with envelope `G` has finite uniform
`L₂` entropy integral `uniformEntropyIntegral δ 𝓕 G 2 < ⊤` at every upper limit `δ : ℝ`. -/
theorem theorem_18_7_part1 {Ω : Type*} [MeasurableSpace Ω]
    {𝓕 : Set (Ω → ℝ)} {G : Ω → ℝ} {V : ℕ}
    (hVC : IsVCSubgraphClass 𝓕 V)
    (hEnv : UniformEntropyStructural.IsEnvelope 𝓕 G)
    (δ : ℝ) :
    uniformEntropyIntegral δ 𝓕 G 2 < ⊤ :=
  uniformEntropyIntegral_lt_top_of_pos one_pos
    (vcSubgraph_uniformEntropyIntegral_lt_top hVC hEnv) δ

/-- PSE Theorem 18.7.
If `𝓕` is a VC-subgraph class (`IsVCSubgraphClass 𝓕 V`) with envelope `G` (`IsEnvelope 𝓕 G`),
then `uniformEntropyIntegral 1 𝓕 G 2 < ⊤` (and `uniformEntropyIntegral δ 𝓕 G 2 < ⊤` for all `δ`).
If additionally `IsPointwiseMeasurable 𝓕` and `MemLp G 2 P` hold, then `𝓕` is
`d₂`-asymptotically equicontinuous (`IsAsymptoticallyEquicontinuous 𝓕 P`). -/
theorem theorem_18_7 {Ω : Type*} [MeasurableSpace Ω]
    {𝓕 : Set (Ω → ℝ)} {G : Ω → ℝ} {V : ℕ}
    (hVC : IsVCSubgraphClass 𝓕 V)
    (hEnv : UniformEntropyStructural.IsEnvelope 𝓕 G) :
    uniformEntropyIntegral 1 𝓕 G 2 < ⊤ ∧
    (∀ δ : ℝ, uniformEntropyIntegral δ 𝓕 G 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      IsPointwiseMeasurable 𝓕 → MemLp G 2 P → IsAsymptoticallyEquicontinuous 𝓕 P) :=
  ⟨vcSubgraph_uniformEntropyIntegral_lt_top hVC hEnv,
   theorem_18_7_part1 hVC hEnv,
   fun P _ hPM hG2 =>
     theorem_18_4_part2 𝓕 G P hVC.1 hPM hEnv
       (outerLpNorm_two_lt_top_of_memLp hG2) one_pos
       (vcSubgraph_uniformEntropyIntegral_lt_top hVC hEnv)⟩

/-! ## Theorem 18.6 Building Blocks: `outerLpNorm`, VC Single-Index, Jordan BV, and Permanence -/

private lemma outerLpNorm_mono_abs {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {f g : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ x, |f x| ≤ |g x|) :
    outerLpNorm Q f r ≤ outerLpNorm Q g r := by
  unfold outerLpNorm
  refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hr.le)
  refine outerExpectation_mono fun x => ?_
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hfg x)) hr.le

private lemma outerLpNorm_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {c : ℝ} (hc : 0 ≤ c) (f : Ω → ℝ) {r : ℝ} (hr : 0 < r) :
    outerLpNorm Q (fun x => c * f x) r = ENNReal.ofReal c * outerLpNorm Q f r := by
  unfold outerLpNorm
  have hfun : (fun x => ENNReal.ofReal |c * f x| ^ r) =
      (ENNReal.ofReal c ^ r) • (fun x => ENNReal.ofReal |f x| ^ r) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [hfun, outerExpectation_const_smul _ (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top),
    smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]

/-- Minkowski's triangle inequality for `outerLpNorm · · 2` on arbitrary (not necessarily
measurable) functions, proved via measurable majorants and `eLpNorm_add_le`. -/
private lemma outerLpNorm_two_add_le {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (f g : Ω → ℝ) :
    outerLpNorm Q (f + g) 2 ≤ outerLpNorm Q f 2 + outerLpNorm Q g 2 := by
  -- Equivalent to `outerExpectation ≤ (‖f‖* + ‖g‖*)^2`
  have hmain : outerExpectation Q (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ)) ≤
      (outerLpNorm Q f 2 + outerLpNorm Q g 2) ^ (2 : ℝ) := by
    by_cases htop : outerLpNorm Q f 2 + outerLpNorm Q g 2 = ⊤
    · rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]; exact le_top
    have hf_top : outerLpNorm Q f 2 ≠ ⊤ := fun h => htop (by simp [h])
    have hg_top : outerLpNorm Q g 2 ≠ ⊤ := fun h => htop (by simp [h])
    -- Pull infima over measurable majorants `U` of `ofReal |f|^2` and `V` of `ofReal |g|^2`
    have hpull : ∀ (U : {U : Ω → ℝ≥0∞ // Measurable U ∧ (fun x => ENNReal.ofReal |f x| ^ (2 : ℝ)) ≤ U})
        (V : {V : Ω → ℝ≥0∞ // Measurable V ∧ (fun x => ENNReal.ofReal |g x| ^ (2 : ℝ)) ≤ V}),
        (∫⁻ x, U.1 x ∂Q) < ⊤ → (∫⁻ x, V.1 x ∂Q) < ⊤ →
        outerExpectation Q (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ)) ≤
          ((∫⁻ x, U.1 x ∂Q) ^ (2 : ℝ)⁻¹ + (∫⁻ x, V.1 x ∂Q) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
      intro U V hUfin hVfin
      have hU_ae_lt : ∀ᵐ x ∂Q, U.1 x < ⊤ := ae_lt_top U.2.1 hUfin.ne
      have hV_ae_lt : ∀ᵐ x ∂Q, V.1 x < ⊤ := ae_lt_top V.2.1 hVfin.ne
      let u : Ω → ℝ := fun x => (U.1 x ^ (2 : ℝ)⁻¹).toReal
      let v : Ω → ℝ := fun x => (V.1 x ^ (2 : ℝ)⁻¹).toReal
      have hu_meas : Measurable u := (U.2.1.pow_const _).ennreal_toReal
      have hv_meas : Measurable v := (V.2.1.pow_const _).ennreal_toReal
      let W : Ω → ℝ≥0∞ := fun x =>
        if U.1 x = ⊤ ∨ V.1 x = ⊤ then ⊤ else ENNReal.ofReal ((u x + v x) ^ 2)
      have hW_meas : Measurable W := by
        refine Measurable.ite ((MeasurableSet.preimage (measurableSet_singleton ⊤) U.2.1).union
          (MeasurableSet.preimage (measurableSet_singleton ⊤) V.2.1)) measurable_const ?_
        exact ENNReal.measurable_ofReal.comp ((hu_meas.add hv_meas).pow_const 2)
      have hW_maj : (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ)) ≤ W := by
        intro x
        dsimp only [W]
        split_ifs with hinf
        · exact le_top
        push Not at hinf
        have hUx_fin : U.1 x ^ (2 : ℝ)⁻¹ ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) hinf.1
        have hVx_fin : V.1 x ^ (2 : ℝ)⁻¹ ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) hinf.2
        have hfx : |f x| ≤ u x := by
          have h1 : ENNReal.ofReal |f x| ≤ U.1 x ^ (2 : ℝ)⁻¹ := by
            have := ENNReal.rpow_le_rpow (U.2.2 x) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one] at this
          exact (ENNReal.ofReal_le_iff_le_toReal hUx_fin).mp h1
        have hgx : |g x| ≤ v x := by
          have h1 : ENNReal.ofReal |g x| ≤ V.1 x ^ (2 : ℝ)⁻¹ := by
            have := ENNReal.rpow_le_rpow (V.2.2 x) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one] at this
          exact (ENNReal.ofReal_le_iff_le_toReal hVx_fin).mp h1
        have hfgx : |(f + g) x| ≤ u x + v x :=
          (abs_add_le (f x) (g x)).trans (add_le_add hfx hgx)
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hfgx 2)
      have hW_ae : W =ᵐ[Q] fun x => ENNReal.ofReal ((u x + v x) ^ 2) := by
        filter_upwards [hU_ae_lt, hV_ae_lt] with x hUx hVx
        simp [W, hUx.ne, hVx.ne]
      have heLp_u : eLpNorm u 2 Q = (∫⁻ x, U.1 x ∂Q) ^ (2 : ℝ)⁻¹ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          hu_meas.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hU_ae_lt] with x hUx
        have hfin : U.1 x ^ (2 : ℝ)⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hUx.ne
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      have heLp_v : eLpNorm v 2 Q = (∫⁻ x, V.1 x ∂Q) ^ (2 : ℝ)⁻¹ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          hv_meas.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hV_ae_lt] with x hVx
        have hfin : V.1 x ^ (2 : ℝ)⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVx.ne
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      have heLp_uv : (∫⁻ x, ENNReal.ofReal ((u x + v x) ^ 2) ∂Q) =
          (eLpNorm (u + v) 2 Q) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (hu_meas.add hv_meas).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        refine lintegral_congr fun x => ?_
        have hnn : 0 ≤ u x + v x := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        rw [Pi.add_apply, Real.enorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
          Real.rpow_two]
      calc
        outerExpectation Q (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ))
            ≤ ∫⁻ x, W x ∂Q := iInf_le (fun Z : {Z : Ω → ℝ≥0∞ // Measurable Z ∧
                (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ)) ≤ Z} => ∫⁻ x, Z.1 x ∂Q)
                ⟨W, hW_meas, hW_maj⟩
        _ = ∫⁻ x, ENNReal.ofReal ((u x + v x) ^ 2) ∂Q := lintegral_congr_ae hW_ae
        _ = (eLpNorm (u + v) 2 Q) ^ (2 : ℝ) := heLp_uv
        _ ≤ (eLpNorm u 2 Q + eLpNorm v 2 Q) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eLpNorm_add_le (by norm_num)) (by norm_num)
        _ = ((∫⁻ x, U.1 x ∂Q) ^ (2 : ℝ)⁻¹ + (∫⁻ x, V.1 x ∂Q) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
          rw [heLp_u, heLp_v]
    -- Use `ε`-optimality of `iInf`
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let a := (outerLpNorm Q f 2).toReal
    let b := (outerLpNorm Q g 2).toReal
    have ha_eq : outerLpNorm Q f 2 = ENNReal.ofReal a := (ENNReal.ofReal_toReal hf_top).symm
    have hb_eq : outerLpNorm Q g 2 = ENNReal.ofReal b := (ENNReal.ofReal_toReal hg_top).symm
    let η : ℝ := min 1 ((ε : ℝ) / (4 * (a + b + 2)))
    have hε_pos : 0 < (ε : ℝ) := by exact_mod_cast hε
    have hη_pos : 0 < η := lt_min one_pos (div_pos hε_pos (by positivity))
    have hUf_lt : outerExpectation Q (fun x => ENNReal.ofReal |f x| ^ (2 : ℝ)) <
        ENNReal.ofReal ((a + η) ^ 2) := by
      have h1 : outerExpectation Q (fun x => ENNReal.ofReal |f x| ^ (2 : ℝ)) =
          ENNReal.ofReal (a ^ 2) := by
        have h := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) ha_eq
        dsimp only [outerLpNorm] at h
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.rpow_two] at h
      rw [h1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by nlinarith [ENNReal.toReal_nonneg (a := outerLpNorm Q f 2), hη_pos])
    have hVg_lt : outerExpectation Q (fun x => ENNReal.ofReal |g x| ^ (2 : ℝ)) <
        ENNReal.ofReal ((b + η) ^ 2) := by
      have h1 : outerExpectation Q (fun x => ENNReal.ofReal |g x| ^ (2 : ℝ)) =
          ENNReal.ofReal (b ^ 2) := by
        have h := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) hb_eq
        dsimp only [outerLpNorm] at h
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.rpow_two] at h
      rw [h1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by nlinarith [ENNReal.toReal_nonneg (a := outerLpNorm Q g 2), hη_pos])
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp hUf_lt
    obtain ⟨V, hV⟩ := iInf_lt_iff.mp hVg_lt
    have hU_sqrt : (∫⁻ x, U.1 x ∂Q) ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal (a + η) := by
      calc
        (∫⁻ x, U.1 x ∂Q) ^ (2 : ℝ)⁻¹ ≤ (ENNReal.ofReal ((a + η) ^ 2)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hU.le (by norm_num)
        _ = ENNReal.ofReal (a + η) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by norm_num),
            Real.rpow_one]
    have hV_sqrt : (∫⁻ x, V.1 x ∂Q) ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal (b + η) := by
      calc
        (∫⁻ x, V.1 x ∂Q) ^ (2 : ℝ)⁻¹ ≤ (ENNReal.ofReal ((b + η) ^ 2)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hV.le (by norm_num)
        _ = ENNReal.ofReal (b + η) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by norm_num),
            Real.rpow_one]
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η ≤ (ε : ℝ) / (4 * (a + b + 2)) := min_le_right _ _
    have hexpand : (a + b + 2 * η) ^ 2 ≤ (a + b) ^ 2 + (ε : ℝ) := by
      have hden : 0 < 4 * (a + b + 2) := by positivity
      have hmul : η * (4 * (a + b + 2)) ≤ (ε : ℝ) := (le_div_iff₀ hden).mp hη2
      nlinarith [ENNReal.toReal_nonneg (a := outerLpNorm Q f 2),
        ENNReal.toReal_nonneg (a := outerLpNorm Q g 2), hη_pos, hη1, hmul]
    calc
      outerExpectation Q (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ))
          ≤ ((∫⁻ x, U.1 x ∂Q) ^ (2 : ℝ)⁻¹ + (∫⁻ x, V.1 x ∂Q) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) :=
            hpull U V (hU.trans ENNReal.ofReal_lt_top) (hV.trans ENNReal.ofReal_lt_top)
      _ ≤ (ENNReal.ofReal (a + η) + ENNReal.ofReal (b + η)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (add_le_add hU_sqrt hV_sqrt) (by norm_num)
      _ = ENNReal.ofReal ((a + b + 2 * η) ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show a + η + (b + η) = a + b + 2 * η by ring,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]
      _ ≤ ENNReal.ofReal ((a + b) ^ 2 + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hexpand
      _ = ENNReal.ofReal ((a + b) ^ 2) + ε := by
        rw [ENNReal.ofReal_add (by positivity) hε_pos.le, ENNReal.ofReal_coe_nnreal]
      _ = (outerLpNorm Q f 2 + outerLpNorm Q g 2) ^ (2 : ℝ) + ε := by
        rw [ha_eq, hb_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]
  calc
    outerLpNorm Q (f + g) 2
        = (outerExpectation Q (fun x => ENNReal.ofReal |(f + g) x| ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ := rfl
    _ ≤ ((outerLpNorm Q f 2 + outerLpNorm Q g 2) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
      ENNReal.rpow_le_rpow hmain (by norm_num)
    _ = outerLpNorm Q f 2 + outerLpNorm Q g 2 := by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one]

private lemma outerLpNorm_two_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    outerLpNorm Q (fun x => ∑ i ∈ s, f i x) 2 ≤ ∑ i ∈ s, outerLpNorm Q (f i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [outerLpNorm, outerExpectation_const]
  | @insert a s has ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
      funext x; simp [Finset.sum_insert has]
    rw [hfun, Finset.sum_insert has]
    exact (outerLpNorm_two_add_le Q _ _).trans (add_le_add le_rfl ih)

/-! ### VC-subgraph index of linear-index classes and monotone compositions -/

private lemma hasVCSubgraphIndexLE_mono {Ω : Type*} {F₁ F₂ : Set (Ω → ℝ)} {V : ℕ}
    (hsub : F₁ ⊆ F₂) (hV : HasVCSubgraphIndexLE F₂ V) : HasVCSubgraphIndexLE F₁ V := by
  intro s hs hsh
  refine hV s hs fun t ht => ?_
  obtain ⟨A, ⟨f, hf, rfl⟩, hAt⟩ := hsh t ht
  exact ⟨strictSubgraph f, ⟨f, hsub hf, rfl⟩, hAt⟩

/-- Van der Vaart & Wellner Lemma 2.6.15 / 2.6.16: the linear-index class
`{x ↦ ⟪θ, ψ x⟫_ℝ : θ ∈ Θ}` in `ℝ^k` has VC-subgraph index at most `k + 2`. -/
private lemma linearIndexClass_hasVCSubgraphIndexLE {k : ℕ} {Ω : Type*}
    (ψ : Ω → EuclideanSpace ℝ (Fin k)) (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    HasVCSubgraphIndexLE (paramFunctionClass (fun x θ => inner ℝ θ (ψ x)) Θ) (k + 2) := by
  classical
  refine hasVCSubgraphIndexLE_mono
    (F₂ := paramFunctionClass (fun x θ => inner ℝ θ (ψ x)) Set.univ)
    (fun f ⟨θ, _, hf⟩ => ⟨θ, Set.mem_univ θ, hf⟩) ?_
  intro s hs hsh
  let v : ↥s → Option (Fin k) → ℝ := fun p q =>
    match q with
    | none => -p.1.2
    | some j => (ψ p.1.1).ofLp j
  have hvdep : ¬ LinearIndependent ℝ v := by
    intro hv
    have hle := hv.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at hle
    omega
  obtain ⟨a, ha0, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.mp hvdep
  let g : ↥s → ℝ := if 0 < a p₀ then a else fun p => -a p
  have hg0 : ∑ p : ↥s, g p • v p = 0 := by
    dsimp only [g]
    split_ifs
    · exact ha0
    · simp_rw [neg_smul, Finset.sum_neg_distrib, ha0, neg_zero]
  have hgp₀ : 0 < g p₀ := by
    dsimp only [g]
    split_ifs with h
    · exact h
    · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hp₀)
  let t : Finset (Ω × ℝ) := (s.attach.filter fun p => 0 < g p).image Subtype.val
  have hts : t ⊆ s := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.2
  obtain ⟨A, ⟨f, ⟨θ, _, rfl⟩, rfl⟩, hAt⟩ := hsh t hts
  have hmem_t : ∀ p : ↥s, p.1 ∈ t ↔ 0 < g p := by
    intro p
    simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨q, hq, hgp, hqp⟩ => by
      have : (⟨q, hq⟩ : ↥s) = p := Subtype.ext hqp
      rwa [← this], fun hgp => ⟨p.1, p.2, hgp, rfl⟩⟩
  let e : ↥s → ℝ := fun p => inner ℝ θ (ψ p.1.1) - p.1.2
  have he_iff : ∀ p : ↥s, 0 < g p ↔ 0 < e p := by
    intro p
    rw [← hmem_t p, hAt p.1 p.2]
    dsimp only [strictSubgraph, e]
    exact ⟨fun h => sub_pos.mpr h, fun h => sub_pos.mp h⟩
  have hprod_nn : ∀ p : ↥s, 0 ≤ g p * e p := by
    intro p
    by_cases hgp : 0 < g p
    · exact (mul_pos hgp ((he_iff p).mp hgp)).le
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hgp)
        (le_of_not_gt fun hep => hgp ((he_iff p).mpr hep))
  have hsum_pos : 0 < ∑ p : ↥s, g p * e p :=
    Finset.sum_pos' (fun p _ => hprod_nn p)
      ⟨p₀, Finset.mem_univ p₀, mul_pos hgp₀ ((he_iff p₀).mp hgp₀)⟩
  have hsum_zero : ∑ p : ↥s, g p * e p = 0 := by
    have hcoord : ∀ q : Option (Fin k), ∑ p : ↥s, g p * v p q = 0 := by
      intro q
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hg0 q
    have hexpand : ∑ p : ↥s, g p * e p =
        ∑ q : Option (Fin k), (match q with | none => (1 : ℝ) | some j => θ.ofLp j) *
          ∑ p : ↥s, g p * v p q := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [e]
      rw [PiLp.inner_apply, Fintype.sum_option, mul_sub, Finset.mul_sum]
      simp only [v, RCLike.inner_apply, conj_trivial]
      rw [sub_eq_neg_add, one_mul, mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexpand]
    simp_rw [hcoord, mul_zero, Finset.sum_const_zero]
  linarith

/-- Van der Vaart & Wellner Lemma 2.6.20(viii): post-composing a function class `F` with a
monotone function `φ : ℝ → ℝ` preserves its VC-subgraph index bound. -/
private lemma monotoneComp_hasVCSubgraphIndexLE {Ω : Type*} {F : Set (Ω → ℝ)} {V : ℕ}
    (hF : HasVCSubgraphIndexLE F V) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    HasVCSubgraphIndexLE {g : Ω → ℝ | ∃ f ∈ F, g = fun x => φ (f x)} V := by
  classical
  intro s hs hsh
  -- First, `Prod.fst` is injective on any set shattered by strict subgraphs!
  have hfst_inj : ∀ p₁ ∈ s, ∀ p₂ ∈ s, p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hfst
    by_contra hne
    have hsnd_ne : p₁.2 ≠ p₂.2 := fun hsnd => hne (Prod.ext hfst hsnd)
    rcases lt_or_gt_of_ne hsnd_ne with hlt | hgt
    · obtain ⟨A, ⟨g, _, rfl⟩, hA⟩ := hsh {p₂} (Finset.singleton_subset_iff.mpr hp₂)
      have hp₂_in : p₂.2 < g p₂.1 := (hA p₂ hp₂).mp (Finset.mem_singleton_self p₂)
      have hp₁_out : ¬ (p₁.2 < g p₁.1) := fun h =>
        absurd ((hA p₁ hp₁).mpr h) (Finset.mem_singleton.not.mpr hne)
      rw [hfst] at hp₁_out
      linarith
    · obtain ⟨A, ⟨g, _, rfl⟩, hA⟩ := hsh {p₁} (Finset.singleton_subset_iff.mpr hp₁)
      have hp₁_in : p₁.2 < g p₁.1 := (hA p₁ hp₁).mp (Finset.mem_singleton_self p₁)
      have hp₂_out : ¬ (p₂.2 < g p₂.1) := fun h =>
        absurd ((hA p₂ hp₂).mpr h) (Finset.mem_singleton.not.mpr (Ne.symm hne))
      rw [← hfst] at hp₂_out
      linarith
  -- Choose one witnessing `f_t ∈ F` for each subset `t ⊆ s`
  have hreal : ∀ t : Finset (Ω × ℝ), t ⊆ s →
      ∃ f ∈ F, ∀ p ∈ s, (p ∈ t ↔ p.2 < φ (f p.1)) := by
    intro t ht
    obtain ⟨A, ⟨g, ⟨f, hf, rfl⟩, rfl⟩, hAt⟩ := hsh t ht
    exact ⟨f, hf, hAt⟩
  obtain ⟨f_empty, hf_empty, _⟩ := hreal ∅ (Finset.empty_subset s)
  let pick : Finset (Ω × ℝ) → (Ω → ℝ) := fun t =>
    if ht : t ⊆ s then (hreal t ht).choose else f_empty
  have hpick_mem : ∀ t, pick t ∈ F := by
    intro t; dsimp only [pick]; split_ifs with ht
    · exact (hreal t ht).choose_spec.1
    · exact hf_empty
  have hpick_spec : ∀ t (ht : t ⊆ s) p (hp : p ∈ s), p ∈ t ↔ p.2 < φ (pick t p.1) := by
    intro t ht p hp
    simpa only [pick, dite_eq_left ht] using (hreal t ht).choose_spec.2 p hp
  -- Thresholds on `s`
  let negSubsets (p : Ω × ℝ) : Finset (Finset (Ω × ℝ)) :=
    s.powerset.filter fun u => p ∉ u
  have hneg_ne : ∀ p, (negSubsets p).Nonempty := fun p =>
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, Finset.notMem_empty p⟩⟩
  let thresh (p : Ω × ℝ) : ℝ :=
    (negSubsets p).sup' (hneg_ne p) (fun u => pick u p.1)
  let mapPt : (Ω × ℝ) → (Ω × ℝ) := fun p => (p.1, thresh p)
  have hmap_inj : Set.InjOn mapPt ↑s := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact hfst_inj p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂)
      (Prod.ext_iff.mp heq).1
  let s' : Finset (Ω × ℝ) := s.image mapPt
  have hs'_card : V ≤ s'.card := by
    rwa [Finset.card_image_of_injOn hmap_inj]
  -- `s'` is shattered by `strictSubgraphFamily F`, contradicting `hF`
  refine hF s' hs'_card fun t' ht' => ?_
  let t : Finset (Ω × ℝ) := s.filter fun p => mapPt p ∈ t'
  have hts : t ⊆ s := Finset.filter_subset _ _
  refine ⟨strictSubgraph (pick t), ⟨pick t, hpick_mem t, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hp_iff : mapPt p ∈ t' ↔ p ∈ t := by
    simp [t, hp]
  rw [hp_iff]
  change p ∈ t ↔ thresh p < pick t p.1
  constructor
  · intro hpt
    dsimp only [thresh]
    rw [Finset.sup'_lt_iff]
    intro u hu
    have hus : u ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
    have hpu : p ∉ u := (Finset.mem_filter.mp hu).2
    have hneg_u : ¬ (p.2 < φ (pick u p.1)) := (hpick_spec u hus p hp).not.mp hpu
    have hpos_t : p.2 < φ (pick t p.1) := (hpick_spec t hts p hp).mp hpt
    exact lt_of_not_ge fun hle => hneg_u (hpos_t.trans_le (hφ hle))
  · intro hlt
    by_contra hpt
    have ht_neg : t ∈ negSubsets p :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, hpt⟩
    have hle : pick t p.1 ≤ thresh p :=
      Finset.le_sup' (fun u => pick u p.1) ht_neg
    exact (not_lt_of_ge hle) hlt

/-! ### Jordan Decomposition of Functions of Bounded Variation on `ℝ` -/

private noncomputable def bvJordanPos (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  (variationOnFromTo h Set.univ 0 u + h u) / 2

private noncomputable def bvJordanNeg (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  (variationOnFromTo h Set.univ 0 u - h u) / 2

private lemma bvJordan_sub_eq (h : ℝ → ℝ) (u : ℝ) :
    bvJordanPos h u - bvJordanNeg h u = h u := by
  unfold bvJordanPos bvJordanNeg; ring

private lemma bvJordanPos_monotone {h : ℝ → ℝ} (hh : BoundedVariationOn h Set.univ) :
    Monotone (bvJordanPos h) := by
  intro x y hxy
  have hm := variationOnFromTo.add_self_monotoneOn hh.locallyBoundedVariationOn
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) (Set.mem_univ y) hxy
  exact div_le_div_of_nonneg_right hm (by norm_num)

private lemma bvJordanNeg_monotone {h : ℝ → ℝ} (hh : BoundedVariationOn h Set.univ) :
    Monotone (bvJordanNeg h) := by
  intro x y hxy
  have hm := variationOnFromTo.sub_self_monotoneOn hh.locallyBoundedVariationOn
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) (Set.mem_univ y) hxy
  exact div_le_div_of_nonneg_right hm (by norm_num)

private lemma bv_abs_bounds {h : ℝ → ℝ} (hh : BoundedVariationOn h Set.univ) (u : ℝ) :
    |h u| ≤ |h 0| + (eVariationOn h Set.univ).toReal ∧
    |bvJordanPos h u| ≤ |h 0| + (eVariationOn h Set.univ).toReal ∧
    |bvJordanNeg h u| ≤ |h 0| + (eVariationOn h Set.univ).toReal := by
  have hdist : |h u - h 0| ≤ (eVariationOn h Set.univ).toReal := by
    simpa only [Real.dist_eq] using hh.dist_le (Set.mem_univ u) (Set.mem_univ 0)
  have hhu : |h u| ≤ |h 0| + (eVariationOn h Set.univ).toReal := by
    have := abs_add_le (h 0) (h u - h 0)
    rw [add_sub_cancel] at this
    linarith
  have hvar : |variationOnFromTo h Set.univ 0 u| ≤ (eVariationOn h Set.univ).toReal :=
    variationOnFromTo.abs_le_eVariationOn hh
  have hpos : |bvJordanPos h u| ≤ |h 0| + (eVariationOn h Set.univ).toReal := by
    unfold bvJordanPos
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    have := abs_add_le (variationOnFromTo h Set.univ 0 u) (h u)
    linarith [abs_nonneg (h 0)]
  have hneg : |bvJordanNeg h u| ≤ |h 0| + (eVariationOn h Set.univ).toReal := by
    unfold bvJordanNeg
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    have := abs_sub (variationOnFromTo h Set.univ 0 u) (h u)
    linarith [abs_nonneg (h 0)]
  exact ⟨hhu, hpos, hneg⟩

/-! ### Uniform-Entropy Permanence Lemmas (vdV&W Theorem 2.10.22) -/

private lemma entropyWeight_one_eq :
    entropyWeight 1 = ENNReal.ofReal (Real.sqrt (Real.log 2)) := by
  change entropyWeight ((1 : ℕ) : ℕ∞) = _
  rw [entropyWeight_coe]
  norm_num

private lemma entropyWeight_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    entropyWeight (∏ i ∈ s, f i) ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2)) + ∑ i ∈ s, entropyWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [entropyWeight_one_eq]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ← add_assoc, add_comm _ (entropyWeight (f a)),
      add_assoc]
    exact (entropyWeight_mul_le _ _).trans (add_le_add le_rfl ih)

private lemma entropyWeight_max_one_le (N : ℕ∞) :
    entropyWeight (max 1 N) ≤ ENNReal.ofReal (Real.sqrt (Real.log 2)) + entropyWeight N := by
  cases N with
  | top => simp
  | coe n =>
    cases n with
    | zero =>
      change entropyWeight (max 1 0) ≤ _
      rw [max_eq_left zero_le, entropyWeight_one_eq]
      exact le_self_add
    | succ m =>
      have h1 : (1 : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_pos m
      rw [max_eq_right h1]
      exact le_add_of_nonneg_left zero_le

private lemma exists_strict_cover_or_zero {Ω : Type*} [MeasurableSpace Ω]
    {F : Set (Ω → ℝ)} {G : Ω → ℝ} (hEnv : UniformEntropyStructural.IsEnvelope F G)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (hG_top : outerLpNorm Q G 2 < ⊤)
    {δ : ℝ}
    (hN : uniformLpCoveringNumber F G 2 δ < ⊤) :
    ∃ S : Finset (Ω → ℝ),
      (∀ g ∈ S, MemLp g 2 Q) ∧
      (S.card : ℕ∞) ≤ max 1 (uniformLpCoveringNumber F G 2 δ) ∧
      (∀ f ∈ F, ∃ g ∈ S,
        outerLpNorm Q (f - g) 2 ≤ ENNReal.ofReal δ * outerLpNorm Q G 2 ∧
        (0 < outerLpNorm Q G 2 →
          outerLpNorm Q (f - g) 2 < ENNReal.ofReal δ * outerLpNorm Q G 2)) := by
  classical
  by_cases hG0 : outerLpNorm Q G 2 = 0
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact memLp_const 0
    · simp
    · intro f hf
      refine ⟨0, Finset.mem_singleton_self 0, ?_, fun hpos => absurd hG0 hpos.ne'⟩
      have hle : outerLpNorm Q (f - 0) 2 ≤ outerLpNorm Q G 2 :=
        outerLpNorm_mono_abs Q (by norm_num) fun x => by
          simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
          exact (hEnv.2 f hf x).trans (le_abs_self _)
      rw [hG0] at hle
      rw [hG0, mul_zero]
      exact hle
  · have hG_pos : 0 < outerLpNorm Q G 2 := pos_iff_ne_zero.mpr hG0
    have hadm : IsAdmissibleMeasure G 2 Q := ⟨inferInstance, hG_pos, hG_top⟩
    have hfin_le : finiteLpCoveringNumber F G Q 2 δ ≤ uniformLpCoveringNumber F G 2 δ :=
      le_iSup_of_le Q (le_iSup (fun _ : IsAdmissibleMeasure G 2 Q =>
        finiteLpCoveringNumber F G Q 2 δ) hadm)
    have hfin_lt : finiteLpCoveringNumber F G Q 2 δ < ⊤ := lt_of_le_of_lt hfin_le hN
    obtain ⟨S, hS_eq⟩ := ENat.exists_eq_iInf
      (fun S : Finset (Ω → ℝ) => ⨅ (_ : IsStrictFiniteLpCover F G Q 2 δ S), (S.card : ℕ∞))
    have hcov : IsStrictFiniteLpCover F G Q 2 δ S := by
      by_contra hnot
      have htop : finiteLpCoveringNumber F G Q 2 δ = ⊤ := by
        unfold finiteLpCoveringNumber
        rw [← hS_eq]
        simp [hnot]
      exact hfin_lt.ne htop
    have hScard : (S.card : ℕ∞) = finiteLpCoveringNumber F G Q 2 δ := by
      unfold finiteLpCoveringNumber
      rw [← hS_eq]
      simp [hcov]
    refine ⟨S, fun g hg => ?_, ?_, fun f hf => ?_⟩
    · simpa using hcov.1 g hg
    · exact (hScard.le.trans hfin_le).trans (le_max_right 1 _)
    · obtain ⟨g, hgS, hfg⟩ := hcov.2 f hf
      exact ⟨g, hgS, hfg.le, fun _ => hfg⟩

/-- PSE Theorem 18.6.
m-ary Lipschitz composition class `{x ↦ φ (fun r => f r x) : ∀ r, f r ∈ 𝓕 r}`. -/
def lipschitzCompClass {Ω : Type*} {m : ℕ} (φ : (Fin m → ℝ) → ℝ)
    (𝓕 : Fin m → Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {h | ∃ f : Fin m → (Ω → ℝ), (∀ r, f r ∈ 𝓕 r) ∧ h = fun x => φ (fun r => f r x)}

/-- Uniform-entropy permanence under m-ary globally Lipschitz composition (vdV&W Theorem 2.10.22):
if `|φ u - φ v| ≤ L * ∑ r, |u r - v r|`, `IsEnvelope (𝓕 r) (G r)`, `H` envelopes any subset
`𝓕' ⊆ lipschitzCompClass φ 𝓕` with `∀ r x, L * G r x ≤ C * H x` (`C > 0`), and each `𝓕 r` has
finite uniform `L₂` entropy integral, then `uniformEntropyIntegral δ 𝓕' H 2 < ⊤` for all `δ : ℝ`. -/
private lemma uniformEntropyIntegral_lipschitzComp_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ u v : Fin m → ℝ, |φ u - φ v| ≤ L * ∑ r : Fin m, |u r - v r|)
    {𝓕 : Fin m → Set (Ω → ℝ)} {G : Fin m → Ω → ℝ}
    (hEnv : ∀ r, UniformEntropyStructural.IsEnvelope (𝓕 r) (G r))
    (hJ : ∀ r, uniformEntropyIntegral 1 (𝓕 r) (G r) 2 < ⊤)
    {𝓕' : Set (Ω → ℝ)} (hsub : 𝓕' ⊆ lipschitzCompClass φ 𝓕)
    {H : Ω → ℝ} (hH_nn : ∀ x, 0 ≤ H x)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ r x, L * G r x ≤ K * H x)
    (δ : ℝ) :
    uniformEntropyIntegral δ 𝓕' H 2 < ⊤ := by
  classical
  refine uniformEntropyIntegral_lt_top_of_pos one_pos ?_ δ
  -- Continuity of `φ` from `hφ`
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let D : ℝ := (L + 1) * (m + 1 : ℝ)
    have hD : 0 < D := by positivity
    refine ⟨ε / D, div_pos hε hD, fun v hv => ?_⟩
    rw [Real.dist_eq]
    have hcoord : ∀ r : Fin m, |v r - u r| < ε / D := fun r => by
      have := dist_le_pi_dist v u r
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using this) hv
    have hsum : ∑ r : Fin m, |v r - u r| ≤ (m : ℝ) * (ε / D) := by
      calc
        ∑ r : Fin m, |v r - u r| ≤ ∑ _r : Fin m, (ε / D) :=
          Finset.sum_le_sum fun r _ => (hcoord r).le
        _ = (m : ℝ) * (ε / D) := by simp
    calc
      |φ v - φ u| ≤ L * ∑ r : Fin m, |v r - u r| := hφ v u
      _ ≤ L * ((m : ℝ) * (ε / D)) := mul_le_mul_of_nonneg_left hsum hL
      _ = (L * m) * ε / D := by ring
      _ < ε := by
        rw [div_lt_iff₀ hD]
        dsimp only [D]
        nlinarith [hL, hε, Nat.cast_nonneg (α := ℝ) m]
  -- Choose scale factor `c := 1 / (2 * (m + 1) * max K 1) > 0`
  let K₁ : ℝ := max K 1
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le hK (le_max_left _ _)
  let c : ℝ := 1 / (2 * ((m : ℝ) + 1) * K₁)
  have hc_pos : 0 < c := by positivity
  -- Finite covering numbers `uniformLpCoveringNumber (𝓕 r) (G r) 2 s < ⊤` for all `s > 0`
  have hN_lt_top : ∀ r {s : ℝ}, 0 < s → uniformLpCoveringNumber (𝓕 r) (G r) 2 s < ⊤ := by
    intro r s hs
    have hJs : uniformEntropyIntegral s (𝓕 r) (G r) 2 < ⊤ :=
      uniformEntropyIntegral_lt_top_of_pos one_pos (hJ r) s
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hall : ∀ ε ∈ Set.Ioc 0 s, entropyWeight (uniformLpCoveringNumber (𝓕 r) (G r) 2 ε) = ⊤ := by
      intro ε hε
      have hge : ⊤ ≤ uniformLpCoveringNumber (𝓕 r) (G r) 2 ε :=
        htop ▸ uniformLpCoveringNumber_antitone_eps hε.2
      rw [top_unique hge, entropyWeight_top]
    have hJt : uniformEntropyIntegral s (𝓕 r) (G r) 2 = ⊤ := by
      unfold uniformEntropyIntegral
      rw [setLIntegral_congr_fun measurableSet_Ioc hall, setLIntegral_const,
        Real.volume_Ioc, sub_zero, ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hs)]
    exact hJs.ne hJt
  -- Bound `uniformLpCoveringNumber 𝓕' H 2 ε ≤ ∏ r, max 1 (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε))`
  have hcov_le : ∀ ε > (0 : ℝ),
      uniformLpCoveringNumber 𝓕' H 2 ε ≤
        ∏ r : Fin m, max 1 (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε)) := by
    intro ε hε
    refine (uniformLpCoveringNumber_mono_class hsub).trans ?_
    unfold uniformLpCoveringNumber
    refine iSup_le fun Q => iSup_le fun hQ => ?_
    have : IsProbabilityMeasure Q := hQ.1
    have hQH_pos : 0 < outerLpNorm Q H 2 := hQ.2.1
    have hQH_top : outerLpNorm Q H 2 < ⊤ := hQ.2.2
    -- Note: what if `L = 0`? If `L = 0`, `φ` is constant `φ 0`, so `{fun _ => φ 0}` covers!
    by_cases hL0 : L = 0
    · refine (finiteLpCoveringNumber_le_of_cover (S := {fun _ => φ 0}) ?_).trans ?_
      · refine ⟨fun g hg => ?_, ?_⟩
        · rw [Finset.mem_singleton.mp hg]
          simpa using memLp_const (φ 0)
        · rintro h ⟨f, _, rfl⟩
          refine ⟨fun _ => φ 0, Finset.mem_singleton_self _, ?_⟩
          have hzero : (fun x => φ (fun r => f r x)) - (fun _ => φ 0) = 0 := by
            funext x
            have := hφ (fun r => f r x) 0
            rw [hL0, zero_mul] at this
            simp only [Pi.sub_apply, Pi.zero_apply]
            exact abs_nonpos_iff.mp this
          rw [hzero]
          have h0norm : outerLpNorm Q (0 : Ω → ℝ) 2 = 0 := by
            simp [outerLpNorm, outerExpectation_const]
          rw [h0norm]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' hQH_pos.ne'
      · simp only [Finset.card_singleton, Nat.cast_one]
        exact Finset.one_le_prod fun r _ => le_max_left 1 _
    have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hGr_le : ∀ r, outerLpNorm Q (G r) 2 ≤ ENNReal.ofReal (K / L) * outerLpNorm Q H 2 := by
      intro r
      rw [← outerLpNorm_const_mul Q (div_nonneg hK.le hL_pos.le) H (by norm_num)]
      refine outerLpNorm_mono_abs Q (by norm_num) fun x => ?_
      rw [abs_of_nonneg ((hEnv r).1 x), abs_of_nonneg (mul_nonneg (div_nonneg hK.le hL_pos.le) (hH_nn x))]
      rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos, mul_comm (G r x)]
      exact hdom r x
    have hGr_top : ∀ r, outerLpNorm Q (G r) 2 < ⊤ := fun r =>
      lt_of_le_of_lt (hGr_le r) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQH_top)
    have hex_r := fun r => exists_strict_cover_or_zero (hEnv r) Q (hGr_top r)
      (hN_lt_top r (mul_pos hc_pos hε))
    let S : Fin m → Finset (Ω → ℝ) := fun r => (hex_r r).choose
    have hS_memLp : ∀ r, ∀ g ∈ S r, MemLp g 2 Q := fun r => (hex_r r).choose_spec.1
    have hS_card : ∀ r, ((S r).card : ℕ∞) ≤ max 1 (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε)) :=
      fun r => (hex_r r).choose_spec.2.1
    have hS_cov : ∀ r, ∀ f ∈ 𝓕 r, ∃ g ∈ S r,
        outerLpNorm Q (f - g) 2 ≤ ENNReal.ofReal (c * ε) * outerLpNorm Q (G r) 2 :=
      fun r f hf =>
        let ⟨g, hg, hle, _⟩ := (hex_r r).choose_spec.2.2 f hf
        ⟨g, hg, hle⟩
    -- Build Cartesian product finset `P_S : Finset (Fin m → (Ω → ℝ))`
    let P_S : Finset (Fin m → (Ω → ℝ)) := Fintype.piFinset S
    let T : Finset (Ω → ℝ) := P_S.image (fun tup x => φ (fun r => tup r x))
    refine (finiteLpCoveringNumber_le_of_cover (S := T) ?_).trans ?_
    · refine ⟨fun k hk => ?_, ?_⟩
      · obtain ⟨tup, htup, rfl⟩ := Finset.mem_image.mp hk
        have htup_mem : ∀ r, tup r ∈ S r := fun r => Fintype.mem_piFinset.mp htup r
        have hall_m : ∀ r, MemLp (tup r) 2 Q := fun r => hS_memLp r (tup r) (htup_mem r)
        have h_aem : AEMeasurable (fun x => fun r : Fin m => tup r x) Q :=
          AEMeasurable.of_eval fun r => (hall_m r).aemeasurable
        have hcomp_asm : AEStronglyMeasurable (fun x => φ (fun r => tup r x)) Q :=
          (hφ_cont.measurable.comp_aemeasurable h_aem).aestronglyMeasurable
        have hdom_m : MemLp (fun x => |φ 0| + L * ∑ r : Fin m, |tup r x|) 2 Q := by
          simp_rw [← Real.norm_eq_abs (tup _ _)]
          exact (memLp_const |φ 0|).add
            ((memLp_finsetSum Finset.univ fun r _ => (hall_m r).norm).const_mul L)
        have hm2 : MemLp (fun x => φ (fun r => tup r x)) 2 Q := by
          refine MemLp.mono' hdom_m hcomp_asm (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs]
          have h1 := abs_add_le (φ 0) (φ (fun r => tup r x) - φ 0)
          rw [add_sub_cancel] at h1
          have h2 := hφ (fun r => tup r x) 0
          simp only [Pi.zero_apply, sub_zero] at h2
          linarith
        simpa using hm2
      · rintro h ⟨f, hf, rfl⟩
        have hex_tup : ∀ r, ∃ g ∈ S r,
            outerLpNorm Q (f r - g) 2 ≤ ENNReal.ofReal (c * ε) * outerLpNorm Q (G r) 2 :=
          fun r => hS_cov r (f r) (hf r)
        let tup : Fin m → (Ω → ℝ) := fun r => (hex_tup r).choose
        have htup_in : tup ∈ P_S := Fintype.mem_piFinset.mpr fun r => (hex_tup r).choose_spec.1
        refine ⟨fun x => φ (fun r => tup r x), Finset.mem_image_of_mem _ htup_in, ?_⟩
        -- Bound `outerLpNorm Q ((φ ∘ f) - (φ ∘ tup)) 2`
        have hpt : ∀ x, |φ (fun r => f r x) - φ (fun r => tup r x)| ≤
            |(L * ∑ r : Fin m, |(f r - tup r) x|)| := by
          intro x
          rw [abs_of_nonneg (mul_nonneg hL (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
          exact hφ (fun r => f r x) (fun r => tup r x)
        calc
          outerLpNorm Q ((fun x => φ (fun r => f r x)) - (fun x => φ (fun r => tup r x))) 2
              ≤ outerLpNorm Q (fun x => L * ∑ r : Fin m, |(f r - tup r) x|) 2 :=
                outerLpNorm_mono_abs Q (by norm_num) hpt
          _ = ENNReal.ofReal L * outerLpNorm Q (fun x => ∑ r : Fin m, |(f r - tup r) x|) 2 :=
            outerLpNorm_const_mul Q hL _ (by norm_num)
          _ ≤ ENNReal.ofReal L * ∑ r : Fin m, outerLpNorm Q (fun x => |(f r - tup r) x|) 2 :=
            mul_le_mul_right (outerLpNorm_two_finset_sum_le Q Finset.univ
              (fun r x => |(f r - tup r) x|)) _
          _ = ENNReal.ofReal L * ∑ r : Fin m, outerLpNorm Q (f r - tup r) 2 := by
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            unfold outerLpNorm; simp_rw [abs_abs]
          _ ≤ ENNReal.ofReal L * ∑ r : Fin m,
                ENNReal.ofReal (c * ε) * outerLpNorm Q (G r) 2 :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ => (hex_tup r).choose_spec.2) _
          _ ≤ ENNReal.ofReal L * ∑ _r : Fin m,
                ENNReal.ofReal (c * ε) * (ENNReal.ofReal (K / L) * outerLpNorm Q H 2) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ =>
              mul_le_mul_right (hGr_le r) _) _
          _ = ENNReal.ofReal (L * (m : ℝ) * (c * ε) * (K / L)) * outerLpNorm Q H 2 := by
            rw [Finset.sum_const, Finset.card_fin]
            have hm_cast : (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) :=
              (ENNReal.ofReal_natCast m).symm
            rw [nsmul_eq_mul, hm_cast, ← mul_assoc, ← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
          _ < ENNReal.ofReal ε * outerLpNorm Q H 2 := by
            have hcoef_lt : L * (m : ℝ) * (c * ε) * (K / L) < ε := by
              have h1 : L * (m : ℝ) * (c * ε) * (K / L) = ((m : ℝ) * K) * c * ε := by
                field_simp [hL_pos.ne']
              rw [h1]
              dsimp only [c]
              have hden : 0 < 2 * ((m : ℝ) + 1) * K₁ := by positivity
              have hmK : (m : ℝ) * K < 2 * ((m : ℝ) + 1) * K₁ := by
                have hKK₁ : K ≤ K₁ := le_max_left _ _
                nlinarith [hK₁_pos, hKK₁, Nat.cast_nonneg (α := ℝ) m]
              have hfrac : ((m : ℝ) * K) * (1 / (2 * ((m : ℝ) + 1) * K₁)) < 1 := by
                rw [mul_one_div, div_lt_one hden]; exact hmK
              nlinarith [hε, hfrac]
            exact (ENNReal.mul_lt_mul_iff_left hQH_pos.ne' hQH_top.ne).mpr
              ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hcoef_lt)
    · calc
        (T.card : ℕ∞) ≤ (P_S.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
        _ = ∏ r : Fin m, ((S r).card : ℕ∞) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
        _ ≤ ∏ r : Fin m, max 1 (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε)) :=
          Finset.prod_le_prod fun r _ => hS_card r
  -- Integrate the product bound over `Set.Ioc 0 1`
  unfold uniformEntropyIntegral
  have hpt_int : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      entropyWeight (uniformLpCoveringNumber 𝓕' H 2 ε) ≤
        ENNReal.ofReal (Real.sqrt (Real.log 2)) +
        ∑ r : Fin m, (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          entropyWeight (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε))) := by
    intro ε hε
    calc
      entropyWeight (uniformLpCoveringNumber 𝓕' H 2 ε)
          ≤ entropyWeight (∏ r : Fin m, max 1 (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε))) :=
            entropyWeight_mono (hcov_le ε hε.1)
      _ ≤ ENNReal.ofReal (Real.sqrt (Real.log 2)) +
            ∑ r : Fin m, entropyWeight (max 1 (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε))) :=
        entropyWeight_finset_prod_le _ _
      _ ≤ ENNReal.ofReal (Real.sqrt (Real.log 2)) +
            ∑ r : Fin m, (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
              entropyWeight (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun _ _ => entropyWeight_max_one_le _)
  refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt_int)) ?_
  have hmeas_term : ∀ r : Fin m, Measurable (fun ε => ENNReal.ofReal (Real.sqrt (Real.log 2)) +
      entropyWeight (uniformLpCoveringNumber (𝓕 r) (G r) 2 (c * ε))) := by
    intro r
    have hant : Antitone (fun y => entropyWeight (uniformLpCoveringNumber (𝓕 r) (G r) 2 y)) :=
      fun _ _ hy => entropyWeight_mono (uniformLpCoveringNumber_antitone_eps hy)
    exact (hant.measurable.comp (measurable_const_mul c)).const_add _
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  rw [lintegral_finsetSum Finset.univ fun r _ => hmeas_term r]
  refine ENNReal.sum_lt_top.mpr fun r _ => ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  have hant_r : Antitone (fun y => entropyWeight (uniformLpCoveringNumber (𝓕 r) (G r) 2 y)) :=
    fun _ _ hy => entropyWeight_mono (uniformLpCoveringNumber_antitone_eps hy)
  rw [setLIntegral_antitone_comp_mul_eq hant_r hc_pos]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (uniformEntropyIntegral_lt_top_of_pos one_pos (hJ r) (c * 1))

/-- PSE Theorem 18.6.
Pairwise product class `{x ↦ f₁ x * f₂ x : f₁ ∈ 𝓕₁, f₂ ∈ 𝓕₂}`. -/
def mulFunctionClass {Ω : Type*} (𝓕₁ 𝓕₂ : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = fun x => f₁ x * f₂ x}

/-- Uniform-entropy permanence under pointwise products (vdV&W Theorem 2.10.22):
uses bounded-truncation `A_M = {G₁ ≤ M ∧ G₂ ≤ M}` and probability-measure tilting by `G₂_M²` and
`G₁_M²` so no extra integrability of `G₁` or `G₂` under arbitrary admissible `Q` is needed. -/
private lemma uniformEntropyIntegral_mul_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} (hsub : 𝓕' ⊆ mulFunctionClass 𝓕₁ 𝓕₂)
    (hF₁_meas : ∀ f ∈ 𝓕₁, Measurable f) (hF₂_meas : ∀ f ∈ 𝓕₂, Measurable f)
    {G₁ G₂ H : Ω → ℝ}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hEnv₁ : UniformEntropyStructural.IsEnvelope 𝓕₁ G₁)
    (hEnv₂ : UniformEntropyStructural.IsEnvelope 𝓕₂ G₂)
    (hH_dom : ∀ x, G₁ x * G₂ x ≤ H x)
    (hJ₁ : uniformEntropyIntegral 1 𝓕₁ G₁ 2 < ⊤)
    (hJ₂ : uniformEntropyIntegral 1 𝓕₂ G₂ 2 < ⊤)
    (δ : ℝ) :
    uniformEntropyIntegral δ 𝓕' H 2 < ⊤ := by
  classical
  refine uniformEntropyIntegral_lt_top_of_pos one_pos ?_ δ
  have hN_lt_top : ∀ {F : Set (Ω → ℝ)} {G : Ω → ℝ},
      uniformEntropyIntegral 1 F G 2 < ⊤ → ∀ {s : ℝ}, 0 < s →
      uniformLpCoveringNumber F G 2 s < ⊤ := by
    intro F G hJ s hs
    have hJs := uniformEntropyIntegral_lt_top_of_pos one_pos hJ s
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hall : ∀ ε ∈ Set.Ioc 0 s, entropyWeight (uniformLpCoveringNumber F G 2 ε) = ⊤ := by
      intro ε hε
      have hge : ⊤ ≤ uniformLpCoveringNumber F G 2 ε :=
        htop ▸ uniformLpCoveringNumber_antitone_eps hε.2
      rw [top_unique hge, entropyWeight_top]
    have hJt : uniformEntropyIntegral s F G 2 = ⊤ := by
      unfold uniformEntropyIntegral
      rw [setLIntegral_congr_fun measurableSet_Ioc hall, setLIntegral_const,
        Real.volume_Ioc, sub_zero, ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hs)]
    exact hJs.ne hJt
  have hcov_le : ∀ ε > (0 : ℝ),
      uniformLpCoveringNumber 𝓕' H 2 ε ≤
        max 1 (uniformLpCoveringNumber 𝓕₁ G₁ 2 (ε / 3)) *
        max 1 (uniformLpCoveringNumber 𝓕₂ G₂ 2 (ε / 3)) := by
    intro ε hε
    refine (uniformLpCoveringNumber_mono_class hsub).trans ?_
    unfold uniformLpCoveringNumber
    refine iSup_le fun Q => iSup_le fun hQ => ?_
    have : IsProbabilityMeasure Q := hQ.1
    have hQH_pos : 0 < outerLpNorm Q H 2 := hQ.2.1
    have hQH_top : outerLpNorm Q H 2 < ⊤ := hQ.2.2
    let P_G : Ω → ℝ := fun x => G₁ x * G₂ x
    have hPG_meas : Measurable P_G := hG₁_meas.mul hG₂_meas
    have hPG_nn : ∀ x, 0 ≤ P_G x := fun x => mul_nonneg (hEnv₁.1 x) (hEnv₂.1 x)
    have hPG_le_H : outerLpNorm Q P_G 2 ≤ outerLpNorm Q H 2 :=
      outerLpNorm_mono_abs Q (by norm_num) fun x => by
        rw [abs_of_nonneg (hPG_nn x)]
        exact (hH_dom x).trans (le_abs_self _)
    have hPG_eLp : eLpNorm P_G 2 Q = outerLpNorm Q P_G 2 := by
      rw [outerLpNorm_eq_eLpNorm_of_aemeasurable (by norm_num : (0 : ℝ) < 2) hPG_meas.aemeasurable]
      norm_num
    have hPG_top : eLpNorm P_G 2 Q < ⊤ := by
      rw [hPG_eLp]; exact lt_of_le_of_lt hPG_le_H hQH_top
    -- Case 0: `eLpNorm P_G 2 Q = 0` -> `{0}` covers!
    by_cases hPG0 : eLpNorm P_G 2 Q = 0
    · refine (finiteLpCoveringNumber_le_of_cover (S := {0}) ?_).trans ?_
      · refine ⟨fun g hg => ?_, ?_⟩
        · rw [Finset.mem_singleton.mp hg]; exact memLp_const 0
        · rintro h ⟨f₁, hf₁, f₂, hf₂, rfl⟩
          refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
          have hle : outerLpNorm Q ((fun x => f₁ x * f₂ x) - 0) 2 ≤ outerLpNorm Q P_G 2 :=
            outerLpNorm_mono_abs Q (by norm_num) fun x => by
              simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, abs_mul, abs_of_nonneg (hPG_nn x)]
              exact mul_le_mul (hEnv₁.2 f₁ hf₁ x) (hEnv₂.2 f₂ hf₂ x) (abs_nonneg _) (hEnv₁.1 x)
          rw [← hPG_eLp, hPG0] at hle
          exact lt_of_le_of_lt hle (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' hQH_pos.ne')
      · simp only [Finset.card_singleton, Nat.cast_one]
        exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (le_max_left 1 _)
    have hPG_pos : 0 < eLpNorm P_G 2 Q := pos_iff_ne_zero.mpr hPG0
    -- Choose truncation level `M : ℕ` so tail on `A_Mᶜ` has `L²(Q)` norm `< (ε/3) * eLpNorm P_G 2 Q`
    let A : ℕ → Set Ω := fun M => {x | G₁ x ≤ M ∧ G₂ x ≤ M}
    have hA_meas : ∀ M, MeasurableSet (A M) := fun M =>
      (measurableSet_le hG₁_meas measurable_const).inter
        (measurableSet_le hG₂_meas measurable_const)
    have htail_tendsto : Tendsto
        (fun M : ℕ => ∫⁻ x, ENNReal.ofReal (((A M)ᶜ.indicator P_G x) ^ 2) ∂Q) atTop (𝓝 0) := by
      have h_int_PG2 : (∫⁻ x, ENNReal.ofReal (P_G x ^ 2) ∂Q) ≠ ⊤ := by
        have := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
          hPG_meas.aestronglyMeasurable (μ := Q)
        have hfin : (∫⁻ x, ‖P_G x‖ₑ ^ (2 : ℝ) ∂Q) < ⊤ := by
          by_contra hinf
          rw [not_lt, top_le_iff] at hinf
          simp only [ENNReal.toReal_ofNat, one_div] at this
          rw [hinf, ENNReal.top_rpow_of_pos (by norm_num)] at this
          exact hPG_top.ne this
        refine (lt_of_eq_of_lt ?_ hfin).ne
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal (hPG_nn x), ENNReal.ofReal_rpow_of_nonneg (hPG_nn x) (by norm_num),
          Real.rpow_two]
      simpa using tendsto_lintegral_of_dominated_convergence
        (F := fun M x => ENNReal.ofReal (((A M)ᶜ.indicator P_G x) ^ 2))
        (f := fun _ => 0)
        (fun x => ENNReal.ofReal (P_G x ^ 2))
        (fun M => ENNReal.measurable_ofReal.comp
          (((hPG_meas.indicator (hA_meas M).compl)).pow_const 2))
        (fun M => Eventually.of_forall fun x => by by_cases hx : x ∈ (A M)ᶜ <;> simp [hx])
        h_int_PG2
        (Eventually.of_forall fun x => by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max (G₁ x) (G₂ x))
          filter_upwards [Filter.Ici_mem_atTop M₀] with M hM
          have hxA : x ∈ A M := by
            have hM_real : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            exact ⟨(le_max_left _ _).trans (hM₀.trans hM_real),
              (le_max_right _ _).trans (hM₀.trans hM_real)⟩
          simp [hxA])
    have htarget_sq_pos : 0 < (ENNReal.ofReal (min (ε / 3) (1 / 2)) * eLpNorm P_G 2 Q) ^ (2 : ℝ) :=
      ENNReal.rpow_pos (ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (lt_min (by positivity) (by norm_num))).ne' hPG_pos.ne')
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPG_top.ne)
    obtain ⟨M, hM_tail⟩ := (htail_tendsto.eventually (Iio_mem_nhds htarget_sq_pos)).exists
    let G₁M : Ω → ℝ := (A M).indicator G₁
    let G₂M : Ω → ℝ := (A M).indicator G₂
    have hG₁M_meas : Measurable G₁M := hG₁_meas.indicator (hA_meas M)
    have hG₂M_meas : Measurable G₂M := hG₂_meas.indicator (hA_meas M)
    have heLp_tail : eLpNorm ((A M)ᶜ.indicator P_G) 2 Q <
        ENNReal.ofReal (min (ε / 3) (1 / 2)) * eLpNorm P_G 2 Q := by
      have hlhs : eLpNorm ((A M)ᶜ.indicator P_G) 2 Q =
          (∫⁻ x, ENNReal.ofReal (((A M)ᶜ.indicator P_G x) ^ 2) ∂Q) ^ (2 : ℝ)⁻¹ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (hPG_meas.indicator (hA_meas M).compl).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1; refine lintegral_congr fun x => ?_
        have hnn : 0 ≤ (A M)ᶜ.indicator P_G x := Set.indicator_nonneg (fun y _ => hPG_nn y) x
        rw [Real.enorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.rpow_two]
      rw [hlhs]
      calc
        (∫⁻ x, ENNReal.ofReal (((A M)ᶜ.indicator P_G x) ^ 2) ∂Q) ^ (2 : ℝ)⁻¹
            < ((ENNReal.ofReal (min (ε / 3) (1 / 2)) * eLpNorm P_G 2 Q) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
              ENNReal.rpow_lt_rpow hM_tail (by norm_num)
        _ = ENNReal.ofReal (min (ε / 3) (1 / 2)) * eLpNorm P_G 2 Q := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one]
    -- `eLpNorm (A_M.indicator P_G) 2 Q > 0`, so `∫⁻ G₂M^2 ∂Q > 0` and `∫⁻ G₁M^2 ∂Q > 0`
    have hAM_PG_pos : 0 < eLpNorm ((A M).indicator P_G) 2 Q := by
      by_contra h0
      have h0' : eLpNorm ((A M).indicator P_G) 2 Q = 0 := le_antisymm (le_of_not_gt h0) zero_le
      have hsplit_PG : P_G = (A M).indicator P_G + (A M)ᶜ.indicator P_G := by
        funext x; by_cases hx : x ∈ A M <;> simp [hx]
      have htri : eLpNorm P_G 2 Q ≤ eLpNorm ((A M)ᶜ.indicator P_G) 2 Q := by
        calc
          eLpNorm P_G 2 Q = eLpNorm ((A M).indicator P_G + (A M)ᶜ.indicator P_G) 2 Q := by
            rw [← hsplit_PG]
          _ ≤ eLpNorm ((A M).indicator P_G) 2 Q + eLpNorm ((A M)ᶜ.indicator P_G) 2 Q :=
            eLpNorm_add_le (by norm_num)
          _ = eLpNorm ((A M)ᶜ.indicator P_G) 2 Q := by rw [h0', zero_add]
      have hlt_half : eLpNorm ((A M)ᶜ.indicator P_G) 2 Q < ENNReal.ofReal (1 / 2) * eLpNorm P_G 2 Q :=
        heLp_tail.trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _)
      have h1 : ENNReal.ofReal 1 * eLpNorm P_G 2 Q < ENNReal.ofReal (1 / 2) * eLpNorm P_G 2 Q := by
        simpa using lt_of_le_of_lt htri hlt_half
      have h2 := (ENNReal.mul_lt_mul_iff_left hPG_pos.ne' hPG_top.ne).mp h1
      have h3 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp h2
      linarith
    let c₁ : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (G₂M x ^ 2) ∂Q
    let c₂ : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (G₁M x ^ 2) ∂Q
    have hc₁_top : c₁ < ⊤ := by
      calc
        c₁ ≤ ∫⁻ _x, ENNReal.ofReal ((M : ℝ) ^ 2) ∂Q := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          by_cases hx : x ∈ A M
          · simp only [G₂M, Set.indicator_of_mem hx]
            exact sq_le_sq₀ (hEnv₂.1 x) (Nat.cast_nonneg M) |>.mpr hx.2
          · simp [G₂M, hx]
        _ < ⊤ := by simp
    have hc₂_top : c₂ < ⊤ := by
      calc
        c₂ ≤ ∫⁻ _x, ENNReal.ofReal ((M : ℝ) ^ 2) ∂Q := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          by_cases hx : x ∈ A M
          · simp only [G₁M, Set.indicator_of_mem hx]
            exact sq_le_sq₀ (hEnv₁.1 x) (Nat.cast_nonneg M) |>.mpr hx.1
          · simp [G₁M, hx]
        _ < ⊤ := by simp
    have hAM_PG_le : eLpNorm ((A M).indicator P_G) 2 Q ≤ eLpNorm P_G 2 Q :=
      eLpNorm_mono (hPG_meas.indicator (hA_meas M)).aestronglyMeasurable fun x => by
        by_cases hx : x ∈ A M <;> simp [hx]
    have hprod_pos : 0 < ∫⁻ x, ENNReal.ofReal ((G₁M x * G₂M x) ^ 2) ∂Q := by
      have heq_ind : (fun x => G₁M x * G₂M x) = (A M).indicator P_G := by
        funext x; by_cases hx : x ∈ A M <;> simp [G₁M, G₂M, P_G, hx]
      have hpos2 : 0 < (eLpNorm ((A M).indicator P_G) 2 Q) ^ (2 : ℝ) :=
        ENNReal.rpow_pos hAM_PG_pos (lt_of_le_of_lt hAM_PG_le hPG_top).ne
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (hPG_meas.indicator (hA_meas M)).aestronglyMeasurable,
        ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num),
        ENNReal.rpow_one] at hpos2
      refine lt_of_lt_of_eq hpos2 ?_
      refine lintegral_congr fun x => ?_
      rw [← congrFun heq_ind x]
      have hnn : 0 ≤ G₁M x * G₂M x := mul_nonneg
        (Set.indicator_nonneg (fun y _ => hEnv₁.1 y) x)
        (Set.indicator_nonneg (fun y _ => hEnv₂.1 y) x)
      rw [Real.enorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.rpow_two]
    have hc₁_pos : 0 < c₁ := by
      by_contra h0
      have hc₁0 : c₁ = 0 := le_antisymm (le_of_not_gt h0) zero_le
      have hle : ∫⁻ x, ENNReal.ofReal ((G₁M x * G₂M x) ^ 2) ∂Q ≤
          ENNReal.ofReal ((M : ℝ) ^ 2) * c₁ := by
        dsimp only [c₁]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        by_cases hx : x ∈ A M
        · simp only [G₁M, Set.indicator_of_mem hx]
          exact (sq_le_sq₀ (hEnv₁.1 x) (Nat.cast_nonneg M)).mpr hx.1
        · simp [G₁M, hx]
      rw [hc₁0, mul_zero] at hle
      exact (not_lt_of_ge hle) hprod_pos
    have hc₂_pos : 0 < c₂ := by
      by_contra h0
      have hc₂0 : c₂ = 0 := le_antisymm (le_of_not_gt h0) zero_le
      have hle : ∫⁻ x, ENNReal.ofReal ((G₁M x * G₂M x) ^ 2) ∂Q ≤
          ENNReal.ofReal ((M : ℝ) ^ 2) * c₂ := by
        dsimp only [c₂]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, mul_comm (G₁M x ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        by_cases hx : x ∈ A M
        · simp only [G₂M, Set.indicator_of_mem hx]
          exact (sq_le_sq₀ (hEnv₂.1 x) (Nat.cast_nonneg M)).mpr hx.2
        · simp [G₂M, hx]
      rw [hc₂0, mul_zero] at hle
      exact (not_lt_of_ge hle) hprod_pos
    -- Define tilted probability measures `Q₁` and `Q₂`
    let Q₁ : Measure Ω := c₁⁻¹ • Q.withDensity (fun x => ENNReal.ofReal (G₂M x ^ 2))
    let Q₂ : Measure Ω := c₂⁻¹ • Q.withDensity (fun x => ENNReal.ofReal (G₁M x ^ 2))
    have hQ₁_prob : IsProbabilityMeasure Q₁ := by
      refine ⟨?_⟩
      simp only [Q₁, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel hc₁_pos.ne' hc₁_top.ne
    have hQ₂_prob : IsProbabilityMeasure Q₂ := by
      refine ⟨?_⟩
      simp only [Q₂, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel hc₂_pos.ne' hc₂_top.ne
    -- Weighted `L²` norm identity for `Q₁` and `Q₂`
    have hl2_Q₁ : ∀ φ : Ω → ℝ, Measurable φ →
        outerLpNorm Q₁ φ 2 = (c₁⁻¹) ^ (2 : ℝ)⁻¹ * eLpNorm (fun x => φ x * G₂M x) 2 Q := by
      intro φ hφ
      rw [outerLpNorm_eq_eLpNorm_of_aemeasurable (by norm_num : (0 : ℝ) < 2) hφ.aemeasurable,
        show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (f := φ) (p := 2) (by norm_num) (by norm_num)
          hφ.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => φ x * G₂M x) (p := 2)
          (by norm_num) (by norm_num) (hφ.mul hG₂M_meas).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, Q₁, lintegral_smul_measure, smul_eq_mul]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 2
      rw [lintegral_withDensity_eq_lintegral_mul Q
        (hG₂M_meas.pow_const 2).ennreal_ofReal (hφ.enorm.pow_const (2 : ℝ))]
      refine lintegral_congr fun x => ?_
      have hG2nn : 0 ≤ G₂M x := Set.indicator_nonneg (fun y _ => hEnv₂.1 y) x
      rw [Pi.mul_apply, Real.enorm_eq_ofReal_abs (φ x), Real.enorm_eq_ofReal_abs (φ x * G₂M x),
        abs_mul, abs_of_nonneg hG2nn, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, Real.rpow_two,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      ring_nf
    have hl2_Q₂ : ∀ φ : Ω → ℝ, Measurable φ →
        outerLpNorm Q₂ φ 2 = (c₂⁻¹) ^ (2 : ℝ)⁻¹ * eLpNorm (fun x => G₁M x * φ x) 2 Q := by
      intro φ hφ
      rw [outerLpNorm_eq_eLpNorm_of_aemeasurable (by norm_num : (0 : ℝ) < 2) hφ.aemeasurable,
        show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (f := φ) (p := 2) (by norm_num) (by norm_num)
          hφ.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => G₁M x * φ x) (p := 2)
          (by norm_num) (by norm_num) (hG₁M_meas.mul hφ).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, Q₂, lintegral_smul_measure, smul_eq_mul]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 2
      rw [lintegral_withDensity_eq_lintegral_mul Q
        (hG₁M_meas.pow_const 2).ennreal_ofReal (hφ.enorm.pow_const (2 : ℝ))]
      refine lintegral_congr fun x => ?_
      have hG1nn : 0 ≤ G₁M x := Set.indicator_nonneg (fun y _ => hEnv₁.1 y) x
      rw [Pi.mul_apply, Real.enorm_eq_ofReal_abs (φ x), Real.enorm_eq_ofReal_abs (G₁M x * φ x),
        abs_mul, abs_of_nonneg hG1nn, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, Real.rpow_two,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      ring_nf
    have hG₁_G₂M_eq : (fun x => G₁ x * G₂M x) = (A M).indicator P_G := by
      funext x; by_cases hx : x ∈ A M <;> simp [G₂M, P_G, hx]
    have hG₁M_G₂_eq : (fun x => G₁M x * G₂ x) = (A M).indicator P_G := by
      funext x; by_cases hx : x ∈ A M <;> simp [G₁M, P_G, hx]
    have hc₁_inv_pos : 0 < (c₁⁻¹) ^ (2 : ℝ)⁻¹ :=
      ENNReal.rpow_pos (ENNReal.inv_pos.mpr hc₁_top.ne) (ENNReal.inv_ne_top.mpr hc₁_pos.ne')
    have hc₁_inv_top : (c₁⁻¹) ^ (2 : ℝ)⁻¹ < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.mpr hc₁_pos.ne')
    have hc₂_inv_pos : 0 < (c₂⁻¹) ^ (2 : ℝ)⁻¹ :=
      ENNReal.rpow_pos (ENNReal.inv_pos.mpr hc₂_top.ne) (ENNReal.inv_ne_top.mpr hc₂_pos.ne')
    have hc₂_inv_top : (c₂⁻¹) ^ (2 : ℝ)⁻¹ < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.mpr hc₂_pos.ne')
    have hQ₁G₁_top : outerLpNorm Q₁ G₁ 2 < ⊤ := by
      rw [hl2_Q₁ G₁ hG₁_meas, hG₁_G₂M_eq]
      exact ENNReal.mul_lt_top hc₁_inv_top (lt_of_le_of_lt hAM_PG_le hPG_top)
    have hQ₂G₂_top : outerLpNorm Q₂ G₂ 2 < ⊤ := by
      rw [hl2_Q₂ G₂ hG₂_meas, hG₁M_G₂_eq]
      exact ENNReal.mul_lt_top hc₂_inv_top (lt_of_le_of_lt hAM_PG_le hPG_top)
    -- Extract `(ε / 3)`-covers under `Q₁` and `Q₂`
    have := hQ₁_prob
    have := hQ₂_prob
    obtain ⟨S₁, hS₁_memLp, hS₁_card, hS₁_cov⟩ :=
      exists_strict_cover_or_zero hEnv₁ Q₁ hQ₁G₁_top
        (hN_lt_top hJ₁ (by positivity : 0 < ε / 3))
    obtain ⟨S₂, hS₂_memLp, hS₂_card, hS₂_cov⟩ :=
      exists_strict_cover_or_zero hEnv₂ Q₂ hQ₂G₂_top
        (hN_lt_top hJ₂ (by positivity : 0 < ε / 3))
    -- Clamp measurable versions of `S₁, S₂` to `[-G₁, G₁]` and `[-G₂, G₂]` on `A_M`
    let mk₁ : ↥S₁ → Ω → ℝ := fun g x =>
      max (-G₁ x) (min ((hS₁_memLp g.1 g.2).aestronglyMeasurable.aemeasurable.mk g.1 x) (G₁ x))
    let mk₂ : ↥S₂ → Ω → ℝ := fun g x =>
      max (-G₂ x) (min ((hS₂_memLp g.1 g.2).aestronglyMeasurable.aemeasurable.mk g.1 x) (G₂ x))
    have hmk₁_meas : ∀ g : ↥S₁, Measurable (mk₁ g) := fun g =>
      (hG₁_meas.neg).max (((hS₁_memLp g.1 g.2).aestronglyMeasurable.aemeasurable.measurable_mk).min hG₁_meas)
    have hmk₂_meas : ∀ g : ↥S₂, Measurable (mk₂ g) := fun g =>
      (hG₂_meas.neg).max (((hS₂_memLp g.1 g.2).aestronglyMeasurable.aemeasurable.measurable_mk).min hG₂_meas)
    have hmk₁_abs : ∀ (g : ↥S₁) x, |mk₁ g x| ≤ G₁ x := fun g x => by
      dsimp only [mk₁]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (hEnv₁.1 x)) (min_le_right _ _)⟩
    have hmk₂_abs : ∀ (g : ↥S₂) x, |mk₂ g x| ≤ G₂ x := fun g x => by
      dsimp only [mk₂]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (hEnv₂.1 x)) (min_le_right _ _)⟩
    let pairCenter : (↥S₁ × ↥S₂) → (Ω → ℝ) := fun p =>
      (A M).indicator (fun x => mk₁ p.1 x * mk₂ p.2 x)
    let T : Finset (Ω → ℝ) := Finset.univ.image pairCenter
    refine (finiteLpCoveringNumber_le_of_cover (S := T) ?_).trans ?_
    · refine ⟨fun k hk => ?_, ?_⟩
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
        have hm_ind : Measurable (pairCenter p) :=
          ((hmk₁_meas p.1).mul (hmk₂_meas p.2)).indicator (hA_meas M)
        have hm2 : MemLp (pairCenter p) 2 Q := by
          refine MemLp.mono' (memLp_const ((M : ℝ) ^ 2)) hm_ind.aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs]
          by_cases hx : x ∈ A M
          · simp only [pairCenter, Set.indicator_of_mem hx, abs_mul, sq]
            exact mul_le_mul ((hmk₁_abs p.1 x).trans hx.1) ((hmk₂_abs p.2 x).trans hx.2)
              (abs_nonneg _) (Nat.cast_nonneg M)
          · simp only [pairCenter, Set.indicator_of_notMem hx, abs_zero]
            positivity
        simpa using hm2
      · rintro h ⟨f₁, hf₁, f₂, hf₂, rfl⟩
        have hQ₁G₁_pos : 0 < outerLpNorm Q₁ G₁ 2 := by
          rw [hl2_Q₁ G₁ hG₁_meas, hG₁_G₂M_eq]
          exact ENNReal.mul_pos hc₁_inv_pos.ne' hAM_PG_pos.ne'
        have hQ₂G₂_pos : 0 < outerLpNorm Q₂ G₂ 2 := by
          rw [hl2_Q₂ G₂ hG₂_meas, hG₁M_G₂_eq]
          exact ENNReal.mul_pos hc₂_inv_pos.ne' hAM_PG_pos.ne'
        obtain ⟨g₁, hg₁S, _, hg₁_lt⟩ := hS₁_cov f₁ hf₁
        obtain ⟨g₂, hg₂S, _, hg₂_lt⟩ := hS₂_cov f₂ hf₂
        let p : ↥S₁ × ↥S₂ := (⟨g₁, hg₁S⟩, ⟨g₂, hg₂S⟩)
        refine ⟨pairCenter p, Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩
        -- Clamping only decreases `|f₁ - g₁|`
        have hclamp₁ : outerLpNorm Q₁ (f₁ - mk₁ p.1) 2 <
            ENNReal.ofReal (ε / 3) * outerLpNorm Q₁ G₁ 2 := by
          let g₁mk := (hS₁_memLp g₁ hg₁S).aestronglyMeasurable.aemeasurable.mk g₁
          have hae₁ : (fun x => ENNReal.ofReal |(f₁ - g₁mk) x| ^ (2 : ℝ)) =ᵐ[Q₁]
              (fun x => ENNReal.ofReal |(f₁ - g₁) x| ^ (2 : ℝ)) := by
            filter_upwards [(hS₁_memLp g₁ hg₁S).aestronglyMeasurable.aemeasurable.ae_eq_mk] with x hx
            simp [g₁mk, hx]
          have heq_norm : outerLpNorm Q₁ (f₁ - g₁mk) 2 = outerLpNorm Q₁ (f₁ - g₁) 2 := by
            unfold outerLpNorm; rw [outerExpectation_congr_ae hae₁]
          refine lt_of_le_of_lt (outerLpNorm_mono_abs Q₁ (by norm_num) fun x => ?_)
            (heq_norm.trans_lt (hg₁_lt hQ₁G₁_pos))
          have hf1_bd := abs_le.mp (hEnv₁.2 f₁ hf₁ x)
          dsimp only [Pi.sub_apply, mk₁, g₁mk]
          rcases le_total (g₁mk x) (G₁ x) with hmin | hmin
          · rw [min_eq_left hmin]
            rcases le_total (-G₁ x) (g₁mk x) with hmax | hmax
            · rw [max_eq_right hmax]
            · rw [max_eq_left hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              linarith
          · rw [min_eq_right hmin, max_eq_right (by linarith [hEnv₁.1 x]),
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
        have hclamp₂ : outerLpNorm Q₂ (f₂ - mk₂ p.2) 2 <
            ENNReal.ofReal (ε / 3) * outerLpNorm Q₂ G₂ 2 := by
          let g₂mk := (hS₂_memLp g₂ hg₂S).aestronglyMeasurable.aemeasurable.mk g₂
          have hae₂ : (fun x => ENNReal.ofReal |(f₂ - g₂mk) x| ^ (2 : ℝ)) =ᵐ[Q₂]
              (fun x => ENNReal.ofReal |(f₂ - g₂) x| ^ (2 : ℝ)) := by
            filter_upwards [(hS₂_memLp g₂ hg₂S).aestronglyMeasurable.aemeasurable.ae_eq_mk] with x hx
            simp [g₂mk, hx]
          have heq_norm : outerLpNorm Q₂ (f₂ - g₂mk) 2 = outerLpNorm Q₂ (f₂ - g₂) 2 := by
            unfold outerLpNorm; rw [outerExpectation_congr_ae hae₂]
          refine lt_of_le_of_lt (outerLpNorm_mono_abs Q₂ (by norm_num) fun x => ?_)
            (heq_norm.trans_lt (hg₂_lt hQ₂G₂_pos))
          have hf2_bd := abs_le.mp (hEnv₂.2 f₂ hf₂ x)
          dsimp only [Pi.sub_apply, mk₂, g₂mk]
          rcases le_total (g₂mk x) (G₂ x) with hmin | hmin
          · rw [min_eq_left hmin]
            rcases le_total (-G₂ x) (g₂mk x) with hmax | hmax
            · rw [max_eq_right hmax]
            · rw [max_eq_left hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              linarith
          · rw [min_eq_right hmin, max_eq_right (by linarith [hEnv₂.1 x]),
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
        -- Cancel `(c₁⁻¹)^(1/2)` and `(c₂⁻¹)^(1/2)` to get unweighted `Q`-bounds
        rw [hl2_Q₁ (f₁ - mk₁ p.1) ((hF₁_meas f₁ hf₁).sub (hmk₁_meas p.1)),
          hl2_Q₁ G₁ hG₁_meas, hG₁_G₂M_eq, mul_left_comm] at hclamp₁
        have hterm₁ : eLpNorm (fun x => (f₁ x - mk₁ p.1 x) * G₂M x) 2 Q <
            ENNReal.ofReal (ε / 3) * eLpNorm P_G 2 Q :=
          ((ENNReal.mul_lt_mul_iff_right hc₁_inv_pos.ne' hc₁_inv_top.ne).mp hclamp₁).trans_le
            (mul_le_mul_right hAM_PG_le _)
        rw [hl2_Q₂ (f₂ - mk₂ p.2) ((hF₂_meas f₂ hf₂).sub (hmk₂_meas p.2)),
          hl2_Q₂ G₂ hG₂_meas, hG₁M_G₂_eq, mul_left_comm] at hclamp₂
        have hterm₂ : eLpNorm (fun x => G₁M x * (f₂ x - mk₂ p.2 x)) 2 Q <
            ENNReal.ofReal (ε / 3) * eLpNorm P_G 2 Q :=
          ((ENNReal.mul_lt_mul_iff_right hc₂_inv_pos.ne' hc₂_inv_top.ne).mp hclamp₂).trans_le
            (mul_le_mul_right hAM_PG_le _)
        have hterm₃ : eLpNorm ((A M)ᶜ.indicator P_G) 2 Q <
            ENNReal.ofReal (ε / 3) * eLpNorm P_G 2 Q :=
          heLp_tail.trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _)
        -- Pointwise 3-term domination of `(f₁ * f₂) - pairCenter p`
        have herr_meas : Measurable ((fun x => f₁ x * f₂ x) - pairCenter p) :=
          ((hF₁_meas f₁ hf₁).mul (hF₂_meas f₂ hf₂)).sub
            (((hmk₁_meas p.1).mul (hmk₂_meas p.2)).indicator (hA_meas M))
        rw [outerLpNorm_eq_eLpNorm_of_aemeasurable (by norm_num : (0 : ℝ) < 2) herr_meas.aemeasurable]
        have hpt_3 : ∀ x, ‖((fun x => f₁ x * f₂ x) - pairCenter p) x‖ ≤
            ‖(fun x => |(f₁ x - mk₁ p.1 x) * G₂M x| + |G₁M x * (f₂ x - mk₂ p.2 x)| +
              (A M)ᶜ.indicator P_G x) x‖ := by
          intro x
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have hrhs_nn : 0 ≤ |(f₁ x - mk₁ p.1 x) * G₂M x| + |G₁M x * (f₂ x - mk₂ p.2 x)| +
              (A M)ᶜ.indicator P_G x :=
            add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
              (Set.indicator_nonneg (fun y _ => hPG_nn y) x)
          rw [abs_of_nonneg hrhs_nn]
          by_cases hx : x ∈ A M
          · have hx_not_c : x ∉ (A M)ᶜ := fun hc => hc hx
            simp only [Pi.sub_apply, pairCenter, G₁M, G₂M, Set.indicator_of_mem hx,
              Set.indicator_of_notMem hx_not_c, add_zero]
            calc
              |f₁ x * f₂ x - mk₁ p.1 x * mk₂ p.2 x|
                  = |(f₁ x - mk₁ p.1 x) * mk₂ p.2 x + f₁ x * (f₂ x - mk₂ p.2 x)| := by
                    congr 1; ring
              _ ≤ |(f₁ x - mk₁ p.1 x) * mk₂ p.2 x| + |f₁ x * (f₂ x - mk₂ p.2 x)| :=
                abs_add_le _ _
              _ = |f₁ x - mk₁ p.1 x| * |mk₂ p.2 x| + |f₁ x| * |f₂ x - mk₂ p.2 x| := by
                rw [abs_mul, abs_mul]
              _ ≤ |f₁ x - mk₁ p.1 x| * G₂ x + G₁ x * |f₂ x - mk₂ p.2 x| :=
                add_le_add (mul_le_mul_of_nonneg_left (hmk₂_abs p.2 x) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (hEnv₁.2 f₁ hf₁ x) (abs_nonneg _))
              _ = |(f₁ x - mk₁ p.1 x) * G₂ x| + |G₁ x * (f₂ x - mk₂ p.2 x)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hEnv₂.1 x), abs_of_nonneg (hEnv₁.1 x)]
          · simp only [Pi.sub_apply, pairCenter, G₁M, G₂M, Set.indicator_of_notMem hx,
              Set.indicator_of_mem (Set.mem_compl hx), sub_zero, mul_zero, zero_mul, abs_zero,
              zero_add, abs_mul, P_G]
            exact mul_le_mul (hEnv₁.2 f₁ hf₁ x) (hEnv₂.2 f₂ hf₂ x) (abs_nonneg _) (hEnv₁.1 x)
        calc
          eLpNorm ((fun x => f₁ x * f₂ x) - pairCenter p) (ENNReal.ofReal 2) Q
              = eLpNorm ((fun x => f₁ x * f₂ x) - pairCenter p) 2 Q := by norm_num
          _ ≤ eLpNorm (fun x => |(f₁ x - mk₁ p.1 x) * G₂M x| + |G₁M x * (f₂ x - mk₂ p.2 x)| +
                (A M)ᶜ.indicator P_G x) 2 Q :=
              eLpNorm_mono herr_meas.aestronglyMeasurable hpt_3
          _ ≤ (eLpNorm (fun x => |(f₁ x - mk₁ p.1 x) * G₂M x|) 2 Q +
                eLpNorm (fun x => |G₁M x * (f₂ x - mk₂ p.2 x)|) 2 Q) +
              eLpNorm ((A M)ᶜ.indicator P_G) 2 Q :=
            (eLpNorm_add_le (p := 2) (by norm_num)).trans
              (add_le_add (eLpNorm_add_le (p := 2) (by norm_num)) le_rfl)
          _ = (eLpNorm (fun x => (f₁ x - mk₁ p.1 x) * G₂M x) 2 Q +
                eLpNorm (fun x => G₁M x * (f₂ x - mk₂ p.2 x)) 2 Q) +
              eLpNorm ((A M)ᶜ.indicator P_G) 2 Q := by
            simp_rw [← Real.norm_eq_abs]
            rw [eLpNorm_norm (fun x => (f₁ x - mk₁ p.1 x) * G₂M x)
                (((hF₁_meas f₁ hf₁).sub (hmk₁_meas p.1)).mul hG₂M_meas).aestronglyMeasurable,
              eLpNorm_norm (fun x => G₁M x * (f₂ x - mk₂ p.2 x))
                (hG₁M_meas.mul ((hF₂_meas f₂ hf₂).sub (hmk₂_meas p.2))).aestronglyMeasurable]
          _ < (ENNReal.ofReal (ε / 3) * eLpNorm P_G 2 Q +
                ENNReal.ofReal (ε / 3) * eLpNorm P_G 2 Q) +
              ENNReal.ofReal (ε / 3) * eLpNorm P_G 2 Q :=
            ENNReal.add_lt_add (ENNReal.add_lt_add hterm₁ hterm₂) hterm₃
          _ = ENNReal.ofReal ε * eLpNorm P_G 2 Q := by
            rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
          _ ≤ ENNReal.ofReal ε * outerLpNorm Q H 2 := by
            rw [hPG_eLp]
            exact mul_le_mul_right hPG_le_H _
    · calc
        (T.card : ℕ∞) ≤ ((Finset.univ : Finset (↥S₁ × ↥S₂)).card : ℕ∞) := by
          exact_mod_cast Finset.card_image_le
        _ = (S₁.card : ℕ∞) * (S₂.card : ℕ∞) := by
          simp [Fintype.card_prod]
        _ ≤ max 1 (uniformLpCoveringNumber 𝓕₁ G₁ 2 (ε / 3)) *
            max 1 (uniformLpCoveringNumber 𝓕₂ G₂ 2 (ε / 3)) :=
          mul_le_mul' hS₁_card hS₂_card
  -- Integrate over `Set.Ioc 0 1`
  unfold uniformEntropyIntegral
  have hpt_int : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      entropyWeight (uniformLpCoveringNumber 𝓕' H 2 ε) ≤
        (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          entropyWeight (uniformLpCoveringNumber 𝓕₁ G₁ 2 ((1 / 3 : ℝ) * ε))) +
        (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          entropyWeight (uniformLpCoveringNumber 𝓕₂ G₂ 2 ((1 / 3 : ℝ) * ε))) := by
    intro ε hε
    rw [show (1 / 3 : ℝ) * ε = ε / 3 by ring]
    exact (entropyWeight_mono (hcov_le ε hε.1)).trans
      ((entropyWeight_mul_le _ _).trans (add_le_add (entropyWeight_max_one_le _)
        (entropyWeight_max_one_le _)))
  refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt_int)) ?_
  have hant₁ : Antitone (fun y => entropyWeight (uniformLpCoveringNumber 𝓕₁ G₁ 2 y)) :=
    fun _ _ hy => entropyWeight_mono (uniformLpCoveringNumber_antitone_eps hy)
  have hant₂ : Antitone (fun y => entropyWeight (uniformLpCoveringNumber 𝓕₂ G₂ 2 y)) :=
    fun _ _ hy => entropyWeight_mono (uniformLpCoveringNumber_antitone_eps hy)
  have hm₁ : Measurable (fun ε => ENNReal.ofReal (Real.sqrt (Real.log 2)) +
      entropyWeight (uniformLpCoveringNumber 𝓕₁ G₁ 2 ((1 / 3 : ℝ) * ε))) :=
    measurable_const.add (hant₁.measurable.comp (measurable_const_mul _))
  rw [lintegral_add_left hm₁, lintegral_add_left measurable_const,
    lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
    setLIntegral_antitone_comp_mul_eq hant₁ (by norm_num),
    setLIntegral_antitone_comp_mul_eq hant₂ (by norm_num)]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top
       (uniformEntropyIntegral_lt_top_of_pos one_pos hJ₁ _)⟩,
    ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top
       (uniformEntropyIntegral_lt_top_of_pos one_pos hJ₂ _)⟩⟩

/-! ## Theorem 18.6: Andrews Classes (Parts 1, 2, 3, and Inductive Closure) -/

/-- PSE Theorem 18.6.
Part 1 (Pointwise Lipschitz class on bounded `Θ ⊆ ℝ^k` with augmented envelope `G* = max G B`):
if `|g(x, θ₁) - g(x, θ₂)| ≤ B(x) ‖θ₁ - θ₂‖`, `Θ` is bounded, and `IsEnvelope 𝓕 G`, then
with `G* x = max (G x) (B x)` we have `IsPointwiseMeasurable 𝓕`,
`uniformEntropyIntegral δ 𝓕 G* 2 < ⊤` for all `δ`, and (under `MemLp G* 2 P`)
`IsAsymptoticallyEquicontinuous 𝓕 P`. -/
theorem theorem_18_6_part1 {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (hΘ : Bornology.IsBounded Θ)
    (hg_meas : ∀ θ ∈ Θ, Measurable (fun x => g x θ))
    (G B : Ω → ℝ)
    (hEnv : UniformEntropyStructural.IsEnvelope (paramFunctionClass g Θ) G)
    (_hB_nn : ∀ x, 0 ≤ B x)
    (hLip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ x, |g x θ₁ - g x θ₂| ≤ B x * ‖θ₁ - θ₂‖) :
    let Gstar : Ω → ℝ := fun x => max (G x) (B x)
    UniformEntropyStructural.IsEnvelope (paramFunctionClass g Θ) Gstar ∧
    IsPointwiseMeasurable (paramFunctionClass g Θ) ∧
    (∀ δ : ℝ, uniformEntropyIntegral δ (paramFunctionClass g Θ) Gstar 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      MemLp Gstar 2 P → IsAsymptoticallyEquicontinuous (paramFunctionClass g Θ) P) := by
  classical
  intro Gstar
  have hEnv_star : UniformEntropyStructural.IsEnvelope (paramFunctionClass g Θ) Gstar :=
    ⟨fun x => (hEnv.1 x).trans (le_max_left _ _),
     fun f hf x => (hEnv.2 f hf x).trans (le_max_left _ _)⟩
  have hF_meas : ∀ f ∈ paramFunctionClass g Θ, Measurable f := by
    rintro f ⟨θ, hθ, rfl⟩; exact hg_meas θ hθ
  -- Pointwise measurability via countable dense subset of `↥Θ`
  have hPM : IsPointwiseMeasurable (paramFunctionClass g Θ) := by
    obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ↥Θ
    let D : Set (EuclideanSpace ℝ (Fin k)) := Subtype.val '' D₀
    have hD_sub : D ⊆ Θ := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hΘ_clD : Θ ⊆ closure D := fun x hx =>
      image_closure_subset_closure_image continuous_subtype_val
        (Set.mem_image_of_mem Subtype.val (hD₀d ⟨x, hx⟩))
    refine ⟨paramFunctionClass g D, ?_, ?_, ?_⟩
    · have himg : paramFunctionClass g D = (fun θ x => g x θ) '' D := by
        ext f; simp [paramFunctionClass, eq_comm]
      rw [himg]
      exact (hD₀c.image _).image _
    · rintro f ⟨θ, hθD, rfl⟩; exact ⟨θ, hD_sub hθD, rfl⟩
    · rintro f ⟨θ, hθ, rfl⟩
      obtain ⟨θseq, hθseq_mem, hθseq_lim⟩ := mem_closure_iff_seq_limit.mp (hΘ_clD hθ)
      refine ⟨fun n x => g x (θseq n), fun n => ⟨θseq n, hθseq_mem n, rfl⟩, fun x => ?_⟩
      have hnorm : Tendsto (fun n => ‖θseq n - θ‖) atTop (𝓝 0) := by
        have hsub0 : Tendsto (fun n => θseq n - θ) atTop (𝓝 0) := by
          simpa using hθseq_lim.sub (tendsto_const_nhds (x := θ))
        simpa using hsub0.norm
      have hbd : ∀ n, ‖g x (θseq n) - g x θ‖ ≤ B x * ‖θseq n - θ‖ := fun n => by
        rw [Real.norm_eq_abs]
        exact hLip (θseq n) (hD_sub (hθseq_mem n)) θ hθ x
      exact tendsto_sub_nhds_zero_iff.mp
        (squeeze_zero_norm hbd (by simpa using hnorm.const_mul (B x)))
  -- Polynomial uniform covering bound
  obtain ⟨Ce, hCe_pos, hcover⟩ := coveringNumber_le_of_bounded_euclidean Θ hΘ
  have hJ1 : uniformEntropyIntegral 1 (paramFunctionClass g Θ) Gstar 2 < ⊤ := by
    unfold uniformEntropyIntegral
    refine setLIntegral_entropyWeight_lt_top_of_poly (pow_nonneg hCe_pos.le k) k ?_
    intro ε ⟨hε0, hε1⟩
    obtain ⟨S₀, hS₀Θ, hS₀net, hS₀card⟩ := hcover ε hε0 hε1
    refine ⟨S₀.card, ?_, ?_⟩
    · unfold uniformLpCoveringNumber
      refine iSup_le fun Q => iSup_le fun hQ => ?_
      have : IsProbabilityMeasure Q := hQ.1
      let S : Finset (Ω → ℝ) := S₀.image (fun c x => g x c)
      refine (finiteLpCoveringNumber_le_of_cover (S := S) ⟨?_, ?_⟩).trans ?_
      · intro h hh
        obtain ⟨c, hcS₀, rfl⟩ := Finset.mem_image.mp hh
        have hcΘ : c ∈ Θ := hS₀Θ hcS₀
        have heLp : eLpNorm (fun x => g x c) 2 Q < ⊤ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← outerLpNorm_eq_eLpNorm_of_aemeasurable (by norm_num : (0 : ℝ) < 2)
              (hg_meas c hcΘ).aemeasurable]
          refine lt_of_le_of_lt (outerLpNorm_mono_abs Q (by norm_num) fun x => ?_) hQ.2.2
          exact (hEnv_star.2 _ ⟨c, hcΘ, rfl⟩ x).trans (le_abs_self _)
        simpa [MemLp] using heLp
      · rintro f ⟨θ, hθ, rfl⟩
        obtain ⟨c, hcS₀, hθc⟩ := Set.mem_iUnion₂.mp (hS₀net hθ)
        refine ⟨fun x => g x c, Finset.mem_image_of_mem _ hcS₀, ?_⟩
        have hcΘ : c ∈ Θ := hS₀Θ hcS₀
        have hr_lt : ‖θ - c‖ < ε := by rwa [← dist_eq_norm, ← Metric.mem_ball]
        calc
          outerLpNorm Q ((fun x => g x θ) - (fun x => g x c)) 2
              ≤ outerLpNorm Q (fun x => ‖θ - c‖ * Gstar x) 2 :=
                outerLpNorm_mono_abs Q (by norm_num) fun x => by
                  simp only [Pi.sub_apply]
                  calc
                    |g x θ - g x c| ≤ B x * ‖θ - c‖ := hLip θ hθ c hcΘ x
                    _ ≤ Gstar x * ‖θ - c‖ :=
                      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
                    _ ≤ |‖θ - c‖ * Gstar x| := by rw [mul_comm]; exact le_abs_self _
          _ = ENNReal.ofReal ‖θ - c‖ * outerLpNorm Q Gstar 2 :=
            outerLpNorm_const_mul Q (norm_nonneg _) Gstar (by norm_num)
          _ < ENNReal.ofReal ε * outerLpNorm Q Gstar 2 :=
            (ENNReal.mul_lt_mul_iff_left hQ.2.1.ne' hQ.2.2.ne).mpr
              ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hr_lt)
      · exact_mod_cast Finset.card_image_le
    · calc
        (S₀.card : ℝ) ≤ (Ce / ε) ^ k := hS₀card
        _ = Ce ^ k * (1 / ε) ^ k := by rw [div_eq_mul_one_div, mul_pow]
  have hJ_all : ∀ δ : ℝ, uniformEntropyIntegral δ (paramFunctionClass g Θ) Gstar 2 < ⊤ :=
    uniformEntropyIntegral_lt_top_of_pos one_pos hJ1
  exact ⟨hEnv_star, hPM, hJ_all, fun P _ hG2 =>
    theorem_18_4_part2 _ Gstar P hF_meas hPM hEnv_star
      (outerLpNorm_two_lt_top_of_memLp hG2) one_pos hJ1⟩

/-- PSE Theorem 18.6.
Part 2 (Single-index bounded-variation class `g(x, θ) = h(⟪θ, ψ(x)⟫_ℝ)`):
if `ψ : Ω → ℝ^k` is measurable and `h : ℝ → ℝ` has finite total variation (`BoundedVariationOn h univ`),
then with envelope `G* x = max (G x) (|h 0| + (eVariationOn h univ).toReal)` (or the constant
envelope itself when `G = 0`), `uniformEntropyIntegral δ 𝓕 G* 2 < ⊤` for all `δ : ℝ`, and under
`IsPointwiseMeasurable 𝓕` and `MemLp G* 2 P` we obtain `IsAsymptoticallyEquicontinuous 𝓕 P`. -/
theorem theorem_18_6_part2 {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ψ : Ω → EuclideanSpace ℝ (Fin k)) (hψ : Measurable ψ)
    (h : ℝ → ℝ) (hh : BoundedVariationOn h Set.univ)
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (G : Ω → ℝ) (hG_nn : ∀ x, 0 ≤ G x) :
    let 𝓕 : Set (Ω → ℝ) := paramFunctionClass (fun x θ => h (inner ℝ θ (ψ x))) Θ
    let Mh : ℝ := |h 0| + (eVariationOn h Set.univ).toReal
    let Gstar : Ω → ℝ := fun x => max (G x) Mh
    (∀ f ∈ 𝓕, Measurable f) ∧
    UniformEntropyStructural.IsEnvelope 𝓕 Gstar ∧
    (∀ δ : ℝ, uniformEntropyIntegral δ 𝓕 Gstar 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      IsPointwiseMeasurable 𝓕 → MemLp Gstar 2 P → IsAsymptoticallyEquicontinuous 𝓕 P) := by
  intro 𝓕 Mh Gstar
  have hMh_nn : 0 ≤ Mh := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hGstar_nn : ∀ x, 0 ≤ Gstar x := fun x => (hG_nn x).trans (le_max_left _ _)
  have hh_meas : Measurable h := by
    have heq : h = fun u => bvJordanPos h u - bvJordanNeg h u := by
      funext u; exact (bvJordan_sub_eq h u).symm
    rw [heq]
    exact (bvJordanPos_monotone hh).measurable.sub (bvJordanNeg_monotone hh).measurable
  have hF_meas : ∀ f ∈ 𝓕, Measurable f := by
    rintro f ⟨θ, _, rfl⟩
    exact hh_meas.comp ((innerSL ℝ θ).continuous.measurable.comp hψ)
  have hEnv_star : UniformEntropyStructural.IsEnvelope 𝓕 Gstar :=
    ⟨hGstar_nn, by
      rintro f ⟨θ, _, rfl⟩ x
      exact ((bv_abs_bounds hh (inner ℝ θ (ψ x))).1).trans (le_max_right _ _)⟩
  -- Express `𝓕` as subset of `lipschitzCompClass (u₀ - u₁) ![𝓕_pos, 𝓕_neg]`
  let 𝓕_pos : Set (Ω → ℝ) := paramFunctionClass (fun x θ => bvJordanPos h (inner ℝ θ (ψ x))) Θ
  let 𝓕_neg : Set (Ω → ℝ) := paramFunctionClass (fun x θ => bvJordanNeg h (inner ℝ θ (ψ x))) Θ
  have hVC_lin : HasVCSubgraphIndexLE (paramFunctionClass (fun x θ => inner ℝ θ (ψ x)) Θ) (k + 2) :=
    linearIndexClass_hasVCSubgraphIndexLE ψ Θ
  have hVC_pos : IsVCSubgraphClass 𝓕_pos (k + 2) := by
    refine ⟨?_, ?_⟩
    · rintro f ⟨θ, _, rfl⟩
      exact (bvJordanPos_monotone hh).measurable.comp
        ((innerSL ℝ θ).continuous.measurable.comp hψ)
    · refine hasVCSubgraphIndexLE_mono ?_ (monotoneComp_hasVCSubgraphIndexLE hVC_lin (bvJordanPos_monotone hh))
      rintro f ⟨θ, hθ, rfl⟩
      exact ⟨fun x => inner ℝ θ (ψ x), ⟨θ, hθ, rfl⟩, rfl⟩
  have hVC_neg : IsVCSubgraphClass 𝓕_neg (k + 2) := by
    refine ⟨?_, ?_⟩
    · rintro f ⟨θ, _, rfl⟩
      exact (bvJordanNeg_monotone hh).measurable.comp
        ((innerSL ℝ θ).continuous.measurable.comp hψ)
    · refine hasVCSubgraphIndexLE_mono ?_ (monotoneComp_hasVCSubgraphIndexLE hVC_lin (bvJordanNeg_monotone hh))
      rintro f ⟨θ, hθ, rfl⟩
      exact ⟨fun x => inner ℝ θ (ψ x), ⟨θ, hθ, rfl⟩, rfl⟩
  have hEnv_pos : UniformEntropyStructural.IsEnvelope 𝓕_pos Gstar :=
    ⟨hGstar_nn, by
      rintro f ⟨θ, _, rfl⟩ x
      exact ((bv_abs_bounds hh (inner ℝ θ (ψ x))).2.1).trans (le_max_right _ _)⟩
  have hEnv_neg : UniformEntropyStructural.IsEnvelope 𝓕_neg Gstar :=
    ⟨hGstar_nn, by
      rintro f ⟨θ, _, rfl⟩ x
      exact ((bv_abs_bounds hh (inner ℝ θ (ψ x))).2.2).trans (le_max_right _ _)⟩
  have hJ_pos : uniformEntropyIntegral 1 𝓕_pos Gstar 2 < ⊤ :=
    vcSubgraph_uniformEntropyIntegral_lt_top hVC_pos hEnv_pos
  have hJ_neg : uniformEntropyIntegral 1 𝓕_neg Gstar 2 < ⊤ :=
    vcSubgraph_uniformEntropyIntegral_lt_top hVC_neg hEnv_neg
  let φsub : (Fin 2 → ℝ) → ℝ := fun u => u 0 - u 1
  let fam : Fin 2 → Set (Ω → ℝ) := ![𝓕_pos, 𝓕_neg]
  let envFam : Fin 2 → Ω → ℝ := fun _ => Gstar
  have hEnv_fam : ∀ r, UniformEntropyStructural.IsEnvelope (fam r) (envFam r) := by
    intro r; fin_cases r
    · exact hEnv_pos
    · exact hEnv_neg
  have hJ_fam : ∀ r, uniformEntropyIntegral 1 (fam r) (envFam r) 2 < ⊤ := by
    intro r; fin_cases r
    · exact hJ_pos
    · exact hJ_neg
  have hsub_comp : 𝓕 ⊆ lipschitzCompClass φsub fam := by
    rintro f ⟨θ, hθ, rfl⟩
    refine ⟨![fun x => bvJordanPos h (inner ℝ θ (ψ x)),
              fun x => bvJordanNeg h (inner ℝ θ (ψ x))], ?_, ?_⟩
    · intro r; fin_cases r <;> exact ⟨θ, hθ, rfl⟩
    · funext x
      simp only [φsub, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (bvJordan_sub_eq h (inner ℝ θ (ψ x))).symm
  have hJ_all : ∀ δ : ℝ, uniformEntropyIntegral δ 𝓕 Gstar 2 < ⊤ :=
    uniformEntropyIntegral_lipschitzComp_lt_top (𝓕 := fam) (G := envFam) (L := 1) zero_le_one
      (fun u v => by
        rw [Fin.sum_univ_two, one_mul]
        dsimp only [φsub]
        calc
          |(u 0 - u 1) - (v 0 - v 1)| = |(u 0 - v 0) - (u 1 - v 1)| := by congr 1; ring
          _ ≤ |u 0 - v 0| + |u 1 - v 1| := abs_sub _ _)
      hEnv_fam hJ_fam hsub_comp hGstar_nn one_pos (fun _ x => by simp [envFam])
  exact ⟨hF_meas, hEnv_star, hJ_all, fun P _ hPM hG2 =>
    theorem_18_4_part2 𝓕 Gstar P hF_meas hPM hEnv_star
      (outerLpNorm_two_lt_top_of_memLp hG2) one_pos (hJ_all 1)⟩

/-- PSE Theorem 18.6.
Part 3a (Permanence under m-ary globally Lipschitz composition `φ(g₁, ..., g_m)`):
if each `(𝓕 r, G r)` has finite uniform `L₂` entropy integral and `|φ u - φ v| ≤ L * ∑ r, |u r - v r|`,
then for any subclass `𝓕' ⊆ lipschitzCompClass φ 𝓕` of measurable functions with envelope
`H` dominating `|φ 0| + L * ∑ r, G r`, we have `uniformEntropyIntegral δ 𝓕' H 2 < ⊤` for all `δ`,
and under `IsPointwiseMeasurable 𝓕'` and `MemLp H 2 P` we obtain `IsAsymptoticallyEquicontinuous 𝓕' P`. -/
theorem theorem_18_6_part3_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ u v : Fin m → ℝ, |φ u - φ v| ≤ L * ∑ r : Fin m, |u r - v r|)
    {𝓕 : Fin m → Set (Ω → ℝ)} {G : Fin m → Ω → ℝ}
    (hEnv : ∀ r, UniformEntropyStructural.IsEnvelope (𝓕 r) (G r))
    (hJ : ∀ r, uniformEntropyIntegral 1 (𝓕 r) (G r) 2 < ⊤)
    {𝓕' : Set (Ω → ℝ)} (hsub : 𝓕' ⊆ lipschitzCompClass φ 𝓕)
    (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
    {H : Ω → ℝ} (hH_env : UniformEntropyStructural.IsEnvelope 𝓕' H)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ r x, L * G r x ≤ K * H x) :
    (∀ δ : ℝ, uniformEntropyIntegral δ 𝓕' H 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      IsPointwiseMeasurable 𝓕' → MemLp H 2 P → IsAsymptoticallyEquicontinuous 𝓕' P) := by
  have hJ_all := uniformEntropyIntegral_lipschitzComp_lt_top hL hφ hEnv hJ hsub hH_env.1 hK hdom
  exact ⟨hJ_all, fun P _ hPM hH2 =>
    theorem_18_4_part2 𝓕' H P hF'_meas hPM hH_env
      (outerLpNorm_two_lt_top_of_memLp hH2) one_pos (hJ_all 1)⟩

/-- PSE Theorem 18.6.
Part 3b (Permanence under addition `+`, minimum `⊓`, and maximum `⊔`):
if `(𝓕₁, G₁)` and `(𝓕₂, G₂)` have finite uniform `L₂` entropy integrals, then any measurable
subclass `𝓕'` of `{f₁ + f₂}`, `{min f₁ f₂}`, or `{max f₁ f₂}` has finite uniform `L₂` entropy
integral under `G₁ + G₂` and (under `IsPointwiseMeasurable 𝓕'` and `MemLp (G₁ + G₂) 2 P`) is AEC. -/
theorem theorem_18_6_part3_add_min_max {Ω : Type*} [MeasurableSpace Ω]
    {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} {G₁ G₂ : Ω → ℝ}
    (hEnv₁ : UniformEntropyStructural.IsEnvelope 𝓕₁ G₁)
    (hEnv₂ : UniformEntropyStructural.IsEnvelope 𝓕₂ G₂)
    (hJ₁ : uniformEntropyIntegral 1 𝓕₁ G₁ 2 < ⊤)
    (hJ₂ : uniformEntropyIntegral 1 𝓕₂ G₂ 2 < ⊤)
    (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
    (hop : (𝓕' ⊆ {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = f₁ + f₂}) ∨
           (𝓕' ⊆ {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = fun x => min (f₁ x) (f₂ x)}) ∨
           (𝓕' ⊆ {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = fun x => max (f₁ x) (f₂ x)})) :
    UniformEntropyStructural.IsEnvelope 𝓕' (G₁ + G₂) ∧
    (∀ δ : ℝ, uniformEntropyIntegral δ 𝓕' (G₁ + G₂) 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      IsPointwiseMeasurable 𝓕' → MemLp (G₁ + G₂) 2 P → IsAsymptoticallyEquicontinuous 𝓕' P) := by
  have hH_nn : ∀ x, 0 ≤ (G₁ + G₂) x := fun x => add_nonneg (hEnv₁.1 x) (hEnv₂.1 x)
  let fam : Fin 2 → Set (Ω → ℝ) := ![𝓕₁, 𝓕₂]
  let envFam : Fin 2 → Ω → ℝ := ![G₁, G₂]
  have hEnv_fam : ∀ r, UniformEntropyStructural.IsEnvelope (fam r) (envFam r) := by
    intro r; fin_cases r <;> assumption
  have hJ_fam : ∀ r, uniformEntropyIntegral 1 (fam r) (envFam r) 2 < ⊤ := by
    intro r; fin_cases r <;> assumption
  have hdom_fam : ∀ r x, (1 : ℝ) * envFam r x ≤ (1 : ℝ) * (G₁ + G₂) x := by
    intro r x
    simp only [one_mul, Pi.add_apply]
    fin_cases r
    · exact le_add_of_nonneg_right (hEnv₂.1 x)
    · exact le_add_of_nonneg_left (hEnv₁.1 x)
  rcases hop with hadd | hmin | hmax
  · have hEnv' : UniformEntropyStructural.IsEnvelope 𝓕' (G₁ + G₂) :=
      ⟨hH_nn, fun h hh x => by
        obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hadd hh
        exact (abs_add_le _ _).trans (add_le_add (hEnv₁.2 f₁ hf₁ x) (hEnv₂.2 f₂ hf₂ x))⟩
    have hsub : 𝓕' ⊆ lipschitzCompClass (fun u : Fin 2 → ℝ => u 0 + u 1) fam := by
      intro h hh
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hadd hh
      exact ⟨![f₁, f₂], fun r => by fin_cases r <;> assumption, rfl⟩
    have hres := theorem_18_6_part3_lipschitz zero_le_one
      (fun u v => by
        rw [Fin.sum_univ_two, one_mul]
        calc
          |(u 0 + u 1) - (v 0 + v 1)| = |(u 0 - v 0) + (u 1 - v 1)| := by congr 1; ring
          _ ≤ |u 0 - v 0| + |u 1 - v 1| := abs_add_le _ _)
      hEnv_fam hJ_fam hsub hF'_meas hEnv' one_pos hdom_fam
    exact ⟨hEnv', hres.1, hres.2⟩
  · have hEnv' : UniformEntropyStructural.IsEnvelope 𝓕' (G₁ + G₂) :=
      ⟨hH_nn, fun h hh x => by
        obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hmin hh
        dsimp only
        rcases min_cases (f₁ x) (f₂ x) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact (hEnv₁.2 f₁ hf₁ x).trans (le_add_of_nonneg_right (hEnv₂.1 x))
        · rw [heq]; exact (hEnv₂.2 f₂ hf₂ x).trans (le_add_of_nonneg_left (hEnv₁.1 x))⟩
    have hsub : 𝓕' ⊆ lipschitzCompClass (fun u : Fin 2 → ℝ => min (u 0) (u 1)) fam := by
      intro h hh
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hmin hh
      exact ⟨![f₁, f₂], fun r => by fin_cases r <;> assumption, rfl⟩
    have hres := theorem_18_6_part3_lipschitz zero_le_one
      (fun u v => by
        rw [Fin.sum_univ_two, one_mul]
        have h1 : |min (u 0) (u 1) - min (v 0) (v 1)| ≤ max |u 0 - v 0| |u 1 - v 1| := by
          rw [abs_le]
          constructor <;> cases le_total (u 0) (u 1) <;> cases le_total (v 0) (v 1) <;>
            simp_all only [min_eq_left, min_eq_right]
          · linarith [neg_abs_le (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [neg_abs_le (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [neg_abs_le (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [neg_abs_le (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
        exact h1.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _))))
      hEnv_fam hJ_fam hsub hF'_meas hEnv' one_pos hdom_fam
    exact ⟨hEnv', hres.1, hres.2⟩
  · have hEnv' : UniformEntropyStructural.IsEnvelope 𝓕' (G₁ + G₂) :=
      ⟨hH_nn, fun h hh x => by
        obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hmax hh
        dsimp only
        rcases max_cases (f₁ x) (f₂ x) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact (hEnv₁.2 f₁ hf₁ x).trans (le_add_of_nonneg_right (hEnv₂.1 x))
        · rw [heq]; exact (hEnv₂.2 f₂ hf₂ x).trans (le_add_of_nonneg_left (hEnv₁.1 x))⟩
    have hsub : 𝓕' ⊆ lipschitzCompClass (fun u : Fin 2 → ℝ => max (u 0) (u 1)) fam := by
      intro h hh
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hmax hh
      exact ⟨![f₁, f₂], fun r => by fin_cases r <;> assumption, rfl⟩
    have hres := theorem_18_6_part3_lipschitz zero_le_one
      (fun u v => by
        rw [Fin.sum_univ_two, one_mul]
        have h1 : |max (u 0) (u 1) - max (v 0) (v 1)| ≤ max |u 0 - v 0| |u 1 - v 1| := by
          rw [abs_le]
          constructor <;> cases le_total (u 0) (u 1) <;> cases le_total (v 0) (v 1) <;>
            simp_all only [max_eq_left, max_eq_right]
          · linarith [neg_abs_le (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [neg_abs_le (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [neg_abs_le (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [neg_abs_le (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 1 - v 1), le_max_right |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
          · linarith [le_abs_self (u 0 - v 0), le_max_left |u 0 - v 0| |u 1 - v 1|]
        exact h1.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _))))
      hEnv_fam hJ_fam hsub hF'_meas hEnv' one_pos hdom_fam
    exact ⟨hEnv', hres.1, hres.2⟩

/-- PSE Theorem 18.6.
Part 3c (Permanence under pointwise products with a square-integrable product envelope):
if `(𝓕₁, G₁)` and `(𝓕₂, G₂)` have measurable envelopes and finite uniform `L₂` entropy integrals,
then any measurable subclass `𝓕' ⊆ mulFunctionClass 𝓕₁ 𝓕₂` with envelope `H ≥ G₁ * G₂` satisfies
`uniformEntropyIntegral δ 𝓕' H 2 < ⊤` for all `δ`, and (under `IsPointwiseMeasurable 𝓕'` and
`MemLp H 2 P`) `IsAsymptoticallyEquicontinuous 𝓕' P`. -/
theorem theorem_18_6_part3_mul {Ω : Type*} [MeasurableSpace Ω]
    {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} (hsub : 𝓕' ⊆ mulFunctionClass 𝓕₁ 𝓕₂)
    (hF₁_meas : ∀ f ∈ 𝓕₁, Measurable f) (hF₂_meas : ∀ f ∈ 𝓕₂, Measurable f)
    (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
    {G₁ G₂ H : Ω → ℝ}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hEnv₁ : UniformEntropyStructural.IsEnvelope 𝓕₁ G₁)
    (hEnv₂ : UniformEntropyStructural.IsEnvelope 𝓕₂ G₂)
    (hH_dom : ∀ x, G₁ x * G₂ x ≤ H x)
    (hJ₁ : uniformEntropyIntegral 1 𝓕₁ G₁ 2 < ⊤)
    (hJ₂ : uniformEntropyIntegral 1 𝓕₂ G₂ 2 < ⊤) :
    UniformEntropyStructural.IsEnvelope 𝓕' H ∧
    (∀ δ : ℝ, uniformEntropyIntegral δ 𝓕' H 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      IsPointwiseMeasurable 𝓕' → MemLp H 2 P → IsAsymptoticallyEquicontinuous 𝓕' P) := by
  have hEnv' : UniformEntropyStructural.IsEnvelope 𝓕' H :=
    ⟨fun x => (mul_nonneg (hEnv₁.1 x) (hEnv₂.1 x)).trans (hH_dom x),
     fun h hh x => by
       obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hsub hh
       rw [abs_mul]
       exact (mul_le_mul (hEnv₁.2 f₁ hf₁ x) (hEnv₂.2 f₂ hf₂ x)
         (abs_nonneg _) (hEnv₁.1 x)).trans (hH_dom x)⟩
  have hJ_all := uniformEntropyIntegral_mul_lt_top hsub hF₁_meas hF₂_meas
    hG₁_meas hG₂_meas hEnv₁ hEnv₂ hH_dom hJ₁ hJ₂
  exact ⟨hEnv', hJ_all, fun P _ hPM hH2 =>
    theorem_18_4_part2 𝓕' H P hF'_meas hPM hEnv'
      (outerLpNorm_two_lt_top_of_memLp hH2) one_pos (hJ_all 1)⟩

/-- PSE Theorem 18.6.
Inductive closure defining Andrews (1994, Theorems 2-3) function-envelope pairs `(𝓕, G*)`:
generated from (1) pointwise Lipschitz parameter classes on bounded `Θ ⊆ ℝ^k` (`G* = max G B`)
and (2) single-index bounded-variation classes `h(⟪θ, ψ(x)⟫_ℝ)`, and closed under (3) addition,
minimum, maximum, products (with measurable component envelopes and `G* ≥ G₁ * G₂`), and
globally Lipschitz compositions `φ(g₁, ..., g_m)`. -/
inductive IsAndrewsClass {Ω : Type*} [MeasurableSpace Ω] :
    Set (Ω → ℝ) → (Ω → ℝ) → Prop where
  | lipschitz {k : ℕ} (g : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin k))) (hΘ : Bornology.IsBounded Θ)
      (hg_meas : ∀ θ ∈ Θ, Measurable (fun x => g x θ))
      (G B : Ω → ℝ)
      (hEnv : UniformEntropyStructural.IsEnvelope (paramFunctionClass g Θ) G)
      (hB_nn : ∀ x, 0 ≤ B x)
      (hLip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ x, |g x θ₁ - g x θ₂| ≤ B x * ‖θ₁ - θ₂‖) :
      IsAndrewsClass (paramFunctionClass g Θ) (fun x => max (G x) (B x))
  | singleIndexBV {k : ℕ} (ψ : Ω → EuclideanSpace ℝ (Fin k)) (hψ : Measurable ψ)
      (h : ℝ → ℝ) (hh : BoundedVariationOn h Set.univ)
      (Θ : Set (EuclideanSpace ℝ (Fin k)))
      (G : Ω → ℝ) (hG_nn : ∀ x, 0 ≤ G x) :
      IsAndrewsClass (paramFunctionClass (fun x θ => h (inner ℝ θ (ψ x))) Θ)
        (fun x => max (G x) (|h 0| + (eVariationOn h Set.univ).toReal))
  | add {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} {G₁ G₂ : Ω → ℝ}
      (h₁ : IsAndrewsClass 𝓕₁ G₁) (h₂ : IsAndrewsClass 𝓕₂ G₂)
      (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
      (hsub : 𝓕' ⊆ {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = f₁ + f₂}) :
      IsAndrewsClass 𝓕' (G₁ + G₂)
  | min {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} {G₁ G₂ : Ω → ℝ}
      (h₁ : IsAndrewsClass 𝓕₁ G₁) (h₂ : IsAndrewsClass 𝓕₂ G₂)
      (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
      (hsub : 𝓕' ⊆ {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = fun x => min (f₁ x) (f₂ x)}) :
      IsAndrewsClass 𝓕' (G₁ + G₂)
  | max {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} {G₁ G₂ : Ω → ℝ}
      (h₁ : IsAndrewsClass 𝓕₁ G₁) (h₂ : IsAndrewsClass 𝓕₂ G₂)
      (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
      (hsub : 𝓕' ⊆ {h | ∃ f₁ ∈ 𝓕₁, ∃ f₂ ∈ 𝓕₂, h = fun x => max (f₁ x) (f₂ x)}) :
      IsAndrewsClass 𝓕' (G₁ + G₂)
  | mul {𝓕₁ 𝓕₂ 𝓕' : Set (Ω → ℝ)} {G₁ G₂ H : Ω → ℝ}
      (h₁ : IsAndrewsClass 𝓕₁ G₁) (h₂ : IsAndrewsClass 𝓕₂ G₂)
      (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
      (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
      (hsub : 𝓕' ⊆ mulFunctionClass 𝓕₁ 𝓕₂)
      (hH_dom : ∀ x, G₁ x * G₂ x ≤ H x) :
      IsAndrewsClass 𝓕' H
  | lipschitzComp {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {L K : ℝ}
      {𝓕 : Fin m → Set (Ω → ℝ)} {G : Fin m → Ω → ℝ}
      {𝓕' : Set (Ω → ℝ)} {H : Ω → ℝ}
      (h_each : ∀ r, IsAndrewsClass (𝓕 r) (G r))
      (hL : 0 ≤ L) (hφ : ∀ u v : Fin m → ℝ, |φ u - φ v| ≤ L * ∑ r : Fin m, |u r - v r|)
      (hsub : 𝓕' ⊆ lipschitzCompClass φ 𝓕)
      (hF'_meas : ∀ f ∈ 𝓕', Measurable f)
      (hH_env : UniformEntropyStructural.IsEnvelope 𝓕' H)
      (hK : 0 < K) (hdom : ∀ r x, L * G r x ≤ K * H x) :
      IsAndrewsClass 𝓕' H

/-- PSE Theorem 18.6.
Andrews (1994) Uniform-Entropy Permanence Theorem: every class-envelope pair `(𝓕, G*)` in the
inductive closure `IsAndrewsClass` (covering (1) Lipschitz parameter classes on bounded `Θ`,
(2) single-index bounded-variation classes `h(θ' ψ(x))`, and (3) arbitrary combinations via
`+`, `min`, `max`, products with an `L₂` product envelope, and globally Lipschitz `φ(g₁, ..., g_m)`)
has measurable members, satisfies `IsEnvelope 𝓕 G*`, has finite uniform `L₂` entropy integral
`uniformEntropyIntegral δ 𝓕 G* 2 < ⊤` for every `δ : ℝ`, and (when `IsPointwiseMeasurable 𝓕`
and `MemLp G* 2 P` hold) is `d₂`-asymptotically equicontinuous (`IsAsymptoticallyEquicontinuous 𝓕 P`). -/
theorem theorem_18_6 {Ω : Type*} [MeasurableSpace Ω]
    {𝓕 : Set (Ω → ℝ)} {Gstar : Ω → ℝ}
    (hA : IsAndrewsClass 𝓕 Gstar) :
    (∀ f ∈ 𝓕, Measurable f) ∧
    UniformEntropyStructural.IsEnvelope 𝓕 Gstar ∧
    (∀ δ : ℝ, uniformEntropyIntegral δ 𝓕 Gstar 2 < ⊤) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P],
      IsPointwiseMeasurable 𝓕 → MemLp Gstar 2 P → IsAsymptoticallyEquicontinuous 𝓕 P) := by
  induction hA with
  | lipschitz g Θ hΘ hg_meas G B hEnv hB_nn hLip =>
    have h := theorem_18_6_part1 g Θ hΘ hg_meas G B hEnv hB_nn hLip
    exact ⟨by rintro f ⟨θ, hθ, rfl⟩; exact hg_meas θ hθ, h.1, h.2.2.1,
      fun P _ _ hG2 => h.2.2.2 P hG2⟩
  | singleIndexBV ψ hψ h hh Θ G hG_nn =>
    exact theorem_18_6_part2 ψ hψ h hh Θ G hG_nn
  | add _ _ hF'_meas hsub ih₁ ih₂ =>
    have h := theorem_18_6_part3_add_min_max ih₁.2.1 ih₂.2.1 (ih₁.2.2.1 1) (ih₂.2.2.1 1)
      hF'_meas (Or.inl hsub)
    exact ⟨hF'_meas, h.1, h.2.1, h.2.2⟩
  | min _ _ hF'_meas hsub ih₁ ih₂ =>
    have h := theorem_18_6_part3_add_min_max ih₁.2.1 ih₂.2.1 (ih₁.2.2.1 1) (ih₂.2.2.1 1)
      hF'_meas (Or.inr (Or.inl hsub))
    exact ⟨hF'_meas, h.1, h.2.1, h.2.2⟩
  | max _ _ hF'_meas hsub ih₁ ih₂ =>
    have h := theorem_18_6_part3_add_min_max ih₁.2.1 ih₂.2.1 (ih₁.2.2.1 1) (ih₂.2.2.1 1)
      hF'_meas (Or.inr (Or.inr hsub))
    exact ⟨hF'_meas, h.1, h.2.1, h.2.2⟩
  | mul _ _ hG₁_meas hG₂_meas hF'_meas hsub hH_dom ih₁ ih₂ =>
    have h := theorem_18_6_part3_mul hsub ih₁.1 ih₂.1 hF'_meas hG₁_meas hG₂_meas
      ih₁.2.1 ih₂.2.1 hH_dom (ih₁.2.2.1 1) (ih₂.2.2.1 1)
    exact ⟨hF'_meas, h.1, h.2.1, h.2.2⟩
  | lipschitzComp _ hL hφ hsub hF'_meas hH_env hK hdom ih =>
    have h := theorem_18_6_part3_lipschitz hL hφ (fun r => (ih r).2.1)
      (fun r => (ih r).2.2.1 1) hsub hF'_meas hH_env hK hdom
    exact ⟨hF'_meas, hH_env, h.1, h.2⟩

end Hansen_PSE.Ch18
