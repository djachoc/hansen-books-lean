import Hansen_PSE.Ch17.KernelBasicsAndBiasVariance
import StatLean.NonparametricStatistics.KernelDensity.ExactMISE
import Hansen_PSE.Common.StochasticOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
PSE Chapter 17, Part 2: IMSE Expansion, Optimal Convergence Rates, and Epanechnikov Optimality
(Sections 17.7-17.8).

Formalizes:
- `aimse`, `aimseOptimalBandwidth`,
- `theorem_17_3` (IMSE asymptotic expansion over `H²(ℝ) ∩ L²(ℝ)` and unique AIMSE minimization),
- `result_17_7_optimal_bandwidth_convergence` (`O(n^{-4/5})` IMSE expansion and `O_p(n^{-2/5})`
  root-`L²` convergence rate along `h_n = c n^{-1/5}`),
- `epanechnikovKernel`, `isNormalizedSecondOrderKernel_epanechnikov`,
  `epanechnikovKernel_roughness`, and `theorem_17_4` (Hodges-Lehmann / Epanechnikov AIMSE
  optimality and `L²`-uniqueness up to Lebesgue null sets).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Asymptotics
open StatLean.NonparametricStatistics Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch17

/-! ### Section 17.7: IMSE Expansion, AIMSE Minimization, and Optimal Rates -/

/-- PSE Theorem 17.3.
Asymptotic integrated mean squared error `AIMSE(h) = (1/4) * R_f2 * h^4 + R_K / (n * h)`
(PSE equation (17.10)). -/
def aimse (R_K R_f2 : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (1 / 4) * R_f2 * h ^ 4 + R_K / ((n : ℝ) * h)

/-- PSE Theorem 17.3.
AIMSE-optimal oracle bandwidth `h₀ = (R_K / R_f2)^(1/5) * n^(-1/5)` (PSE equation (17.11)). -/
def aimseOptimalBandwidth (R_K R_f2 : ℝ) (n : ℕ) : ℝ :=
  (R_K / R_f2) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))

private lemma kdeMiseMain_eq_aimse {K w : ℝ → ℝ} (hK_norm : ∫ u, u ^ 2 * K u = 1) (n : ℕ) (h : ℝ) :
    kdeMiseMain K w n h = aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h := by
  unfold kdeMiseMain aimse kernelRoughness
  rw [hK_norm]
  ring

private lemma aimse_minimization {R_K R_f2 : ℝ} {n : ℕ} (hn : 0 < n)
    (hRK : 0 < R_K) (hRf2 : 0 < R_f2) :
    let h₀ := aimseOptimalBandwidth R_K R_f2 n
    0 < h₀ ∧
      (∀ h : ℝ, 0 < h → aimse R_K R_f2 n h₀ ≤ aimse R_K R_f2 n h) ∧
      (∀ h : ℝ, 0 < h → (aimse R_K R_f2 n h = aimse R_K R_f2 n h₀ ↔ h = h₀)) := by
  dsimp only
  set h₀ := aimseOptimalBandwidth R_K R_f2 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv_pos : 0 < R_K / R_f2 := div_pos hRK hRf2
  have hh₀_pos : 0 < h₀ := by
    dsimp [h₀, aimseOptimalBandwidth]
    positivity
  have hh₀_pow5 : R_f2 * h₀ ^ 5 = R_K / (n : ℝ) := by
    have hp1 : ((R_K / R_f2) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = R_K / R_f2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_pos.le]
      norm_num
    have hp2 : ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ (5 : ℕ) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
      exact Real.rpow_neg_one (n : ℝ)
    have hmul5 : h₀ ^ 5 = (R_K / R_f2) * (n : ℝ)⁻¹ := by
      dsimp [h₀, aimseOptimalBandwidth]
      rw [mul_pow, hp1, hp2]
    rw [hmul5]
    field_simp [hRf2.ne', hn_pos.ne']
  have hdiff : ∀ h : ℝ, 0 < h →
      aimse R_K R_f2 n h - aimse R_K R_f2 n h₀ =
        (R_f2 * h₀ ^ 4 / (4 * (h / h₀))) * (h / h₀ - 1) ^ 2 *
          ((h / h₀) ^ 3 + 2 * (h / h₀) ^ 2 + 3 * (h / h₀) + 4) := by
    intro h hh
    unfold aimse
    have hrk : R_K / ((n : ℝ) * h) = (R_K / (n : ℝ)) / h := by ring
    have hrk0 : R_K / ((n : ℝ) * h₀) = (R_K / (n : ℝ)) / h₀ := by ring
    rw [hrk, hrk0, ← hh₀_pow5]
    set t : ℝ := h / h₀
    have ht_pos : 0 < t := div_pos hh hh₀_pos
    have hh_eq : h = t * h₀ := by dsimp [t]; field_simp [hh₀_pos.ne']
    rw [hh_eq]
    field_simp [hh₀_pos.ne', ht_pos.ne']
    ring
  refine ⟨hh₀_pos, fun h hh => ?_, fun h hh => ?_⟩
  · have hd := hdiff h hh
    have ht : 0 < h / h₀ := div_pos hh hh₀_pos
    have hpos1 : 0 < R_f2 * h₀ ^ 4 / (4 * (h / h₀)) := by positivity
    have hpos2 : 0 < (h / h₀) ^ 3 + 2 * (h / h₀) ^ 2 + 3 * (h / h₀) + 4 := by positivity
    have hnn : 0 ≤ (R_f2 * h₀ ^ 4 / (4 * (h / h₀))) * (h / h₀ - 1) ^ 2 *
        ((h / h₀) ^ 3 + 2 * (h / h₀) ^ 2 + 3 * (h / h₀) + 4) :=
      mul_nonneg (mul_nonneg hpos1.le (sq_nonneg _)) hpos2.le
    linarith
  · constructor
    · intro heq
      have hd := hdiff h hh
      rw [heq, sub_self] at hd
      have ht : 0 < h / h₀ := div_pos hh hh₀_pos
      have hpos1 : R_f2 * h₀ ^ 4 / (4 * (h / h₀)) ≠ 0 := by positivity
      have hpos2 : (h / h₀) ^ 3 + 2 * (h / h₀) ^ 2 + 3 * (h / h₀) + 4 ≠ 0 := by positivity
      have hsq0 : (h / h₀ - 1) ^ 2 = 0 := by
        have hm := mul_eq_zero.mp hd.symm
        rcases hm with hm1 | hm2
        · exact (mul_eq_zero.mp hm1).resolve_left hpos1
        · exact absurd hm2 hpos2
      have ht1 : h / h₀ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact (div_eq_one_iff_eq hh₀_pos.ne').mp ht1
    · rintro rfl
      rfl

private lemma kdeMise_transfer_to_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {f K : ℝ → ℝ} (hf : Measurable f) (hK : Measurable K) (h : ℝ)
    (hs : IsIIDSample P X (densityMeasure f)) :
    IsProbabilityMeasure (P.map (fun ω i => X i ω)) ∧
      IsIIDSample (P.map (fun ω i => X i ω)) (fun i (y : Fin n → ℝ) => y i) (densityMeasure f) ∧
      (∀ i : Fin n, Measurable (fun y : Fin n → ℝ => y i)) ∧
      kdeMise P X K h f =
        kdeMise (P.map (fun ω i => X i ω)) (fun i (y : Fin n → ℝ) => y i) K h f := by
  let Y : Ω → (Fin n → ℝ) := fun ω i => X i ω
  let Q : Measure (Fin n → ℝ) := P.map Y
  let coord : Fin n → (Fin n → ℝ) → ℝ := fun i y => y i
  have hY : Measurable Y := measurable_pi_iff.mpr hX
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_map_of_aemeasurable hY.aemeasurable
  have hcoord_meas : ∀ i, Measurable (coord i) := fun i => measurable_pi_apply i
  have hcoord_law : ∀ i, HasLaw (coord i) (densityMeasure f) Q := by
    intro i
    refine ⟨(hcoord_meas i).aemeasurable, ?_⟩
    dsimp [Q, coord, Y]
    rw [Measure.map_map (measurable_pi_apply i) hY]
    exact (hs.law i).map_eq
  have hcoord_indep : iIndepFun coord Q := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre_inter : Y ⁻¹' (⋂ i ∈ S, coord i ⁻¹' sets i) = ⋂ i ∈ S, X i ⁻¹' sets i := by
      ext ω; simp [Y, coord]
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, coord i ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi => (hcoord_meas i) (hsets i hi)
    rw [Measure.map_apply hY hmeas_inter, hpre_inter,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hs.indep S hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Measure.map_apply hY ((hcoord_meas i) (hsets i hi))]
    rfl
  have hΦ_meas : Measurable (fun y : Fin n → ℝ =>
      ∫⁻ x, ENNReal.ofReal ((kde coord K h y x - f x) ^ 2)) := by
    have hjoint : Measurable (fun q : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal ((kde coord K h q.1 q.2 - f q.2) ^ 2)) := by
      have hkde_m : Measurable (fun q : (Fin n → ℝ) × ℝ => kde coord K h q.1 q.2) := by
        simp only [kde, kdeData]
        refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
        exact hK.comp ((((hcoord_meas i).comp measurable_fst).sub measurable_snd).div_const h)
      exact ((hkde_m.sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
    exact hjoint.lintegral_prod_right'
  have hmise : kdeMise P X K h f = kdeMise Q coord K h f := by
    unfold kdeMise
    rw [lintegral_map hΦ_meas hY]
    rfl
  exact ⟨hQ_prob, ⟨hcoord_indep, hcoord_law⟩, hcoord_meas, hmise⟩

/-- PSE Theorem 17.3.
Asymptotic IMSE expansion (dropping uniform continuity of `f''` in favor of `f ∈ H²(ℝ) ∩ L²(ℝ)`)
and unique global minimization of AIMSE by `h₀ = (R_K / R(f''))^(1/5) * n^(-1/5)`. -/
theorem theorem_17_3 {f K w : ℝ → ℝ} {Kbar : ℝ}
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    (hf_diff : Differentiable ℝ f) (hw_meas : Measurable w)
    (hfw : ∀ a b : ℝ, deriv f b - deriv f a = ∫ s in a..b, w s)
    (hw2 : MemLp w 2 volume) (hf2 : MemLp f 2 volume)
    (hK : IsNormalizedSecondOrderKernel K Kbar) :
    (∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ} (X : Fin n → Ω → ℝ), 1 ≤ n →
        IsIIDSample P X (densityMeasure f) → (∀ i, Measurable (X i)) →
          kdeMise P X K h f ≠ ⊤ ∧
          |(kdeMise P X K h f).toReal - aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h| ≤
            ε * (((n : ℝ) * h)⁻¹ + h ^ 4)) ∧
    (0 < ∫ x, (w x) ^ 2 → ∀ n : ℕ, 0 < n →
      let h_opt := aimseOptimalBandwidth (kernelRoughness K) (∫ x, (w x) ^ 2) n
      0 < h_opt ∧
        (∀ h : ℝ, 0 < h → aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h_opt ≤
          aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h) ∧
        (∀ h : ℝ, 0 < h → (aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h =
          aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h_opt ↔ h = h_opt))) := by
  have hKu2_abs : Integrable (fun u => u ^ 2 * |K u|) := by
    refine (hK.integrable_pow_mul 2).congr (ae_of_all _ fun u => ?_)
    simp [abs_of_nonneg (hK.nonneg u)]
  have hSK_ne : (∫ u, u ^ 2 * K u) ≠ 0 := by rw [hK.second_moment_eq_one]; exact one_ne_zero
  have hexact := kde_exact_mise hf_meas hf0 hf1 hf_diff hw_meas hfw hw2 hf2
    hK.isKernelOfOrder_one hSK_ne hK.measurable hK.integrable_sq hKu2_abs
  refine ⟨fun ε hε => ?_, fun hRf_pos n hn =>
    aimse_minimization hn hK.kernelRoughness_pos hRf_pos⟩
  obtain ⟨h₀, hh₀, hbound⟩ := hexact ε hε
  refine ⟨h₀, hh₀, fun h hh hlt Ω _ P _ n X hn1 hs hX => ?_⟩
  obtain ⟨hQ_prob, hsQ, hcoord_meas, hmise_eq⟩ :=
    kdeMise_transfer_to_pi P X hX hf_meas hK.measurable h hs
  let Q : Measure (Fin n → ℝ) := P.map (fun ω i => X i ω)
  let coord : Fin n → (Fin n → ℝ) → ℝ := fun i y => y i
  have hb := @hbound h hh hlt (Fin n → ℝ) _ Q hQ_prob n coord hn1 hsQ hcoord_meas
  rw [← hmise_eq, kdeMiseMain_eq_aimse hK.second_moment_eq_one n h] at hb
  set A := aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h
  set δ := ε * (((n : ℝ) * h)⁻¹ + h ^ 4)
  have hA_nn : 0 ≤ A := by
    dsimp [A, aimse]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hw_nn : 0 ≤ ∫ x, (w x) ^ 2 := integral_nonneg fun x => sq_nonneg (w x)
    have hK_nn : 0 ≤ kernelRoughness K := kernelRoughness_nonneg K
    positivity
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hne_top : kdeMise P X K h f ≠ ⊤ :=
    (lt_of_le_of_lt hb.2 ENNReal.ofReal_lt_top).ne
  refine ⟨hne_top, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.2
    rw [ENNReal.toReal_ofReal (add_nonneg hA_nn hδ_nn)] at hle
    linarith
  · by_cases hAd : 0 ≤ A - δ
    · have hle := ENNReal.toReal_mono hne_top hb.1
      rw [ENNReal.toReal_ofReal hAd] at hle
      linarith
    · have htr_nn : 0 ≤ (kdeMise P X K h f).toReal := ENNReal.toReal_nonneg
      linarith

/-- PSE Result (17.7 optimal bandwidth and convergence rates).
Along `h n = c * n^(-1/5)` (`c > 0`) under the hypotheses of Theorem 17.3:
(1) `IMSE(h_n) = ((1/4) * R(f'') * c^4 + R_K / c) * n^(-4/5) + o(n^(-4/5))`, and
(2) the `L²(ℝ)` estimation error `√(∫ (f̂_n(x) - f(x))^2 dx)` is `O_p(n^(-2/5))`. -/
theorem result_17_7_optimal_bandwidth_convergence
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Fin n → Ω n → ℝ}
    {f K w : ℝ → ℝ} {Kbar c : ℝ} (hc : 0 < c)
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    (hf_diff : Differentiable ℝ f) (hw_meas : Measurable w)
    (hfw : ∀ a b : ℝ, deriv f b - deriv f a = ∫ s in a..b, w s)
    (hw2 : MemLp w 2 volume) (hf2 : MemLp f 2 volume)
    (hK : IsNormalizedSecondOrderKernel K Kbar)
    (hs : ∀ᶠ n in atTop, IsIIDSample (P n) (X n) (densityMeasure f))
    (hX : ∀ n i, Measurable (X n i)) :
    let h : ℕ → ℝ := fun n => c * (n : ℝ) ^ (-(1 / 5 : ℝ))
    (∀ᶠ n in atTop, kdeMise (P n) (X n) K (h n) f ≠ ⊤) ∧
      ((fun n : ℕ => (kdeMise (P n) (X n) K (h n) f).toReal -
          ((1 / 4) * (∫ x, (w x) ^ 2) * c ^ 4 + kernelRoughness K / c) *
            (n : ℝ) ^ (-(4 / 5 : ℝ))) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(4 / 5 : ℝ)))) ∧
      BoundedInProbability P
        (fun n ω => Real.sqrt (∫ x, (kde (X n) K (h n) ω x - f x) ^ 2))
        atTop (fun n => (n : ℝ) ^ (-(2 / 5 : ℝ))) := by
  dsimp only
  set h : ℕ → ℝ := fun n => c * (n : ℝ) ^ (-(1 / 5 : ℝ))
  have ht3 := (theorem_17_3 hf_meas hf0 hf1 hf_diff hw_meas hfw hw2 hf2 hK).1
  have hh_tendsto : Tendsto h atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
    simpa [h] using hr.const_mul c
  have hh_pos_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < h n := by
    filter_upwards [Ici_mem_atTop 1] with n (hn1 : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    exact ⟨hn1, by dsimp [h]; positivity⟩
  have hrate_ident : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) * h n)⁻¹ + (h n) ^ 4) = (c⁻¹ + c ^ 4) * (n : ℝ) ^ (-(4 / 5 : ℝ)) ∧
      aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n (h n) =
        ((1 / 4) * (∫ x, (w x) ^ 2) * c ^ 4 + kernelRoughness K / c) *
          (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnh : (n : ℝ) * h n = c * (n : ℝ) ^ (4 / 5 : ℝ) := by
      dsimp [h]
      have hrp : (n : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ (4 / 5 : ℝ) := by
        have h1 : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          norm_num
        rwa [Real.rpow_one] at h1
      calc (n : ℝ) * (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))
          = c * ((n : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by ring
        _ = c * (n : ℝ) ^ (4 / 5 : ℝ) := by rw [hrp]
    have hnh_inv : ((n : ℝ) * h n)⁻¹ = c⁻¹ * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      rw [hnh, mul_inv, ← Real.rpow_neg hn_pos.le]
    have hh4 : (h n) ^ 4 = c ^ 4 * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      dsimp [h]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      norm_num
    refine ⟨by rw [hnh_inv, hh4]; ring, ?_⟩
    unfold aimse
    rw [div_eq_mul_inv (kernelRoughness K) ((n : ℝ) * h n), hnh_inv, hh4]
    ring
  obtain ⟨h₀_1, hh₀_1_pos, hb1⟩ := ht3 1 one_pos
  have hev_h₀_1 : ∀ᶠ n : ℕ in atTop, h n < h₀_1 :=
    hh_tendsto.eventually (Iio_mem_nhds hh₀_1_pos)
  have hfin_ev : ∀ᶠ n : ℕ in atTop, kdeMise (P n) (X n) K (h n) f ≠ ⊤ := by
    filter_upwards [hh_pos_ev, hev_h₀_1, hs] with n ⟨hn1, hhn⟩ hlt hsn
    exact (hb1 (h n) hhn hlt (P n) (X n) hn1 hsn (hX n)).1
  have ho : (fun n : ℕ => (kdeMise (P n) (X n) K (h n) f).toReal -
      ((1 / 4) * (∫ x, (w x) ^ 2) * c ^ 4 + kernelRoughness K / c) *
        (n : ℝ) ^ (-(4 / 5 : ℝ))) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(4 / 5 : ℝ))) := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    set ε := η / (c⁻¹ + c ^ 4)
    have hε_pos : 0 < ε := div_pos hη (by positivity)
    obtain ⟨h₀, hh₀_pos, hb⟩ := ht3 ε hε_pos
    filter_upwards [hh_pos_ev, hh_tendsto.eventually (Iio_mem_nhds hh₀_pos), hs]
      with n ⟨hn1, hhn⟩ hlt hsn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hr_pos : 0 < (n : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    obtain ⟨hr1, hr2⟩ := hrate_ident n hn1
    have hbn := (hb (h n) hhn hlt (P n) (X n) hn1 hsn (hX n)).2
    rw [hr1, hr2] at hbn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc |(kdeMise (P n) (X n) K (h n) f).toReal -
          ((1 / 4) * (∫ x, (w x) ^ 2) * c ^ 4 + kernelRoughness K / c) *
            (n : ℝ) ^ (-(4 / 5 : ℝ))|
        ≤ ε * ((c⁻¹ + c ^ 4) * (n : ℝ) ^ (-(4 / 5 : ℝ))) := hbn
      _ = η * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
          dsimp [ε]
          have hpos : c⁻¹ + c ^ 4 ≠ 0 := by positivity
          field_simp [hpos]
  refine ⟨hfin_ev, ho, ?_⟩
  set Z : ∀ n : ℕ, Ω n → ℝ := fun n ω => Real.sqrt (∫ x, (kde (X n) K (h n) ω x - f x) ^ 2)
  have hZ_meas : ∀ n : ℕ, AEMeasurable (Z n) (P n) := by
    intro n
    have hjoint : Measurable (fun q : Ω n × ℝ => (kde (X n) K (h n) q.1 q.2 - f q.2) ^ 2) := by
      have hkde_m : Measurable (fun q : Ω n × ℝ => kde (X n) K (h n) q.1 q.2) := by
        simp only [kde, kdeData]
        refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
        exact hK.measurable.comp ((((hX n i).comp measurable_fst).sub measurable_snd).div_const (h n))
      exact (hkde_m.sub (hf_meas.comp measurable_snd)).pow_const 2
    have hint_m : Measurable (fun ω : Ω n => ∫ x, (kde (X n) K (h n) ω x - f x) ^ 2) :=
      (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    exact hint_m.sqrt.aemeasurable
  have hkde_L2 : ∀ (n : ℕ), 1 ≤ n → ∀ ω : Ω n,
      Integrable (fun x => (kde (X n) K (h n) ω x - f x) ^ 2) volume := by
    intro n hn1 ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hhn_pos : 0 < h n := by dsimp [h]; positivity
    have hterm_mem2 : ∀ i : Fin n, MemLp (fun x => K ((X n i ω - x) / h n)) 2 volume := by
      intro i
      have haesm : AEStronglyMeasurable (fun x => K ((X n i ω - x) / h n)) volume :=
        (hK.measurable.comp ((measurable_const.sub measurable_id).div_const (h n))).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq haesm]
      have hdiv : Integrable (fun y => (K (y / h n)) ^ 2) :=
        (integrable_comp_mul_right_iff (fun u => (K u) ^ 2) (inv_ne_zero hhn_pos.ne')).mpr hK.integrable_sq
      have hneg : Integrable (fun y => (K (((-1 : ℝ) * y) / h n)) ^ 2) :=
        (integrable_comp_mul_left_iff (fun y => (K (y / h n)) ^ 2) (by norm_num : (-1 : ℝ) ≠ 0)).mpr hdiv
      have hsub := hneg.comp_add_left (-X n i ω)
      refine hsub.congr (ae_of_all _ fun x => ?_)
      dsimp; congr 2; ring
    have hsum_mem2 : MemLp (fun x => kde (X n) K (h n) ω x) 2 volume := by
      have h1 : MemLp (∑ i : Fin n, fun x => K ((X n i ω - x) / h n)) 2 volume :=
        memLp_finsetSum' Finset.univ fun i _ => hterm_mem2 i
      have h2 := h1.const_mul (((n : ℝ) * h n)⁻¹)
      exact h2.ae_eq (ae_of_all _ fun x => by simp [kde, kdeData])
    exact (hsum_mem2.sub hf2).integrable_sq
  set M_const : ℝ := ((1 / 4) * (∫ x, (w x) ^ 2) * c ^ 4 + kernelRoughness K / c) +
    (c⁻¹ + c ^ 4)
  have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
    filter_upwards [Ici_mem_atTop 1] with n (hn1 : 1 ≤ n)
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have hl2_bound : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖Z n ω‖ₑ ^ (2 : ℝ) ∂(P n) ≤ ENNReal.ofReal (M_const * (n : ℝ) ^ (-(4 / 5 : ℝ))) := by
    filter_upwards [hh_pos_ev, hev_h₀_1, hs] with n ⟨hn1, hhn⟩ hlt hsn
    obtain ⟨hr1, hr2⟩ := hrate_ident n hn1
    have hb_n := hb1 (h n) hhn hlt (P n) (X n) hn1 hsn (hX n)
    have hlin_eq : ∀ ω : Ω n,
        ‖Z n ω‖ₑ ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal ((kde (X n) K (h n) ω x - f x) ^ 2) := by
      intro ω
      have hnn : 0 ≤ ∫ x, (kde (X n) K (h n) ω x - f x) ^ 2 :=
        integral_nonneg fun x => sq_nonneg _
      have hzn : 0 ≤ Z n ω := Real.sqrt_nonneg _
      rw [Real.enorm_eq_ofReal hzn, ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul hzn,
        ← sq, Real.sq_sqrt hnn,
        ofReal_integral_eq_lintegral_ofReal (hkde_L2 n hn1 ω) (ae_of_all _ fun x => sq_nonneg _)]
    simp_rw [hlin_eq]
    change kdeMise (P n) (X n) K (h n) f ≤ _
    have hle_tr : (kdeMise (P n) (X n) K (h n) f).toReal ≤
        M_const * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      have habs := (abs_sub_le_iff.mp hb_n.2).1
      rw [one_mul, hr1, hr2] at habs
      dsimp [M_const]
      linarith
    rw [← ENNReal.ofReal_toReal hb_n.1]
    exact ENNReal.ofReal_le_ofReal hle_tr
  have hbp := boundedInProbability_of_lintegral_rpow_le hZ_meas two_pos ha_pos hl2_bound
  refine hbp.congr_rate ?_
  filter_upwards [Ici_mem_atTop 1] with n (hn1 : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [← Real.rpow_mul hn_pos.le]
  norm_num

/-! ### Section 17.8: Epanechnikov Kernel Optimality (Theorem 17.4) -/

/-- PSE Theorem 17.4.
Normalized Epanechnikov kernel `K*(u) = (3 / (4√5)) * (1 - u^2 / 5)` for `|u| ≤ √5` and `0`
otherwise (Table 17.1). -/
def epanechnikovKernel (u : ℝ) : ℝ :=
  if |u| ≤ Real.sqrt 5 then (3 / (4 * Real.sqrt 5)) * (1 - u ^ 2 / 5) else 0

private lemma epanechnikovKernel_nonneg (u : ℝ) : 0 ≤ epanechnikovKernel u := by
  unfold epanechnikovKernel
  split_ifs with hu
  · have hsq : u ^ 2 ≤ 5 := by
      have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [← h5, sq_le_sq, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      exact hu
    have h1 : 0 ≤ 1 - u ^ 2 / 5 := by linarith
    positivity
  · exact le_rfl

private lemma epanechnikovKernel_le (u : ℝ) : epanechnikovKernel u ≤ 3 / (4 * Real.sqrt 5) := by
  unfold epanechnikovKernel
  split_ifs with hu
  · have h1 : 1 - u ^ 2 / 5 ≤ 1 := by nlinarith [sq_nonneg u]
    have hc : 0 ≤ 3 / (4 * Real.sqrt 5) := by positivity
    nlinarith
  · positivity

private lemma epanechnikovKernel_measurable : Measurable epanechnikovKernel := by
  unfold epanechnikovKernel
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    (by fun_prop) measurable_const

private lemma epanechnikovKernel_integrable_abs_pow (r : ℕ) :
    Integrable (fun u => |u| ^ r * epanechnikovKernel u) := by
  let g : ℝ → ℝ := fun u => |u| ^ r * ((3 / (4 * Real.sqrt 5)) * (1 - u ^ 2 / 5))
  have hg_cont : Continuous g := by fun_prop
  have hg_intOn : IntegrableOn g (Icc (-Real.sqrt 5) (Real.sqrt 5)) volume :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hind : Integrable ((Icc (-Real.sqrt 5) (Real.sqrt 5)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg_intOn
  refine hind.congr (ae_of_all _ fun u => ?_)
  by_cases hu : |u| ≤ Real.sqrt 5
  · have hmem : u ∈ Icc (-Real.sqrt 5) (Real.sqrt 5) := abs_le.mp hu
    simp [epanechnikovKernel, hu, hmem, g]
  · have hnot : u ∉ Icc (-Real.sqrt 5) (Real.sqrt 5) := fun hm => hu (abs_le.mpr hm)
    simp [epanechnikovKernel, hu, hnot]

private lemma epanechnikovKernel_integral_eq_one : ∫ u, epanechnikovKernel u = 1 := by
  let g : ℝ → ℝ := fun u => (3 / (4 * Real.sqrt 5)) * (1 - u ^ 2 / 5)
  have heq : epanechnikovKernel = (Icc (-Real.sqrt 5) (Real.sqrt 5)).indicator g := by
    ext u
    by_cases hu : |u| ≤ Real.sqrt 5
    · simp [epanechnikovKernel, hu, abs_le.mp hu, g]
    · have hnot : u ∉ Icc (-Real.sqrt 5) (Real.sqrt 5) := fun hm => hu (abs_le.mpr hm)
      simp [epanechnikovKernel, hu, hnot]
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hle : -Real.sqrt 5 ≤ Real.sqrt 5 := by linarith
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun u => (3 / (4 * Real.sqrt 5)) * (u - u ^ 3 / 15)
  have hderiv : ∀ u ∈ uIcc (-Real.sqrt 5) (Real.sqrt 5), HasDerivAt F (g u) u := by
    intro u _
    dsimp [F, g]
    have hd1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 15) (1 - u ^ 2 / 5) u := by
      have hp3 : HasDerivAt (fun v : ℝ => v ^ 3 / 15) (u ^ 2 / 5) u := by
        convert (hasDerivAt_pow 3 u).div_const 15 using 1
        ring
      exact (hasDerivAt_id u).sub hp3
    exact hd1.const_mul (3 / (4 * Real.sqrt 5))
  have hg_cont : Continuous g := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
  dsimp [F]
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpow3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq5]
  have hnpow3 : (-Real.sqrt 5) ^ 3 = -(5 * Real.sqrt 5) := by
    calc (-Real.sqrt 5) ^ 3 = -((Real.sqrt 5) ^ 3) := by ring
      _ = -(5 * Real.sqrt 5) := by rw [hpow3]
  rw [hpow3, hnpow3]
  field_simp [hs5.ne']
  ring

private lemma epanechnikovKernel_second_moment_eq_one :
    ∫ u, u ^ 2 * epanechnikovKernel u = 1 := by
  let g : ℝ → ℝ := fun u => u ^ 2 * ((3 / (4 * Real.sqrt 5)) * (1 - u ^ 2 / 5))
  have heq : (fun u => u ^ 2 * epanechnikovKernel u) =
      (Icc (-Real.sqrt 5) (Real.sqrt 5)).indicator g := by
    ext u
    by_cases hu : |u| ≤ Real.sqrt 5
    · simp [epanechnikovKernel, hu, abs_le.mp hu, g]
    · have hnot : u ∉ Icc (-Real.sqrt 5) (Real.sqrt 5) := fun hm => hu (abs_le.mpr hm)
      simp [epanechnikovKernel, hu, hnot]
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hle : -Real.sqrt 5 ≤ Real.sqrt 5 := by linarith
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun u => (3 / (4 * Real.sqrt 5)) * (u ^ 3 / 3 - u ^ 5 / 25)
  have hderiv : ∀ u ∈ uIcc (-Real.sqrt 5) (Real.sqrt 5), HasDerivAt F (g u) u := by
    intro u _
    dsimp [F, g]
    have hp3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
    have hp5 : HasDerivAt (fun v : ℝ => v ^ 5 / 25) (u ^ 4 / 5) u := by
      convert (hasDerivAt_pow 5 u).div_const 25 using 1; ring
    convert (hp3.sub hp5).const_mul (3 / (4 * Real.sqrt 5)) using 1
    ring
  have hg_cont : Continuous g := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
  dsimp [F]
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpow3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq5]
  have hpow5 : (Real.sqrt 5) ^ 5 = 25 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 5 = ((Real.sqrt 5) ^ 2) ^ 2 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [hsq5]; ring
  have hnpow3 : (-Real.sqrt 5) ^ 3 = -(5 * Real.sqrt 5) := by
    calc (-Real.sqrt 5) ^ 3 = -((Real.sqrt 5) ^ 3) := by ring
      _ = -(5 * Real.sqrt 5) := by rw [hpow3]
  have hnpow5 : (-Real.sqrt 5) ^ 5 = -(25 * Real.sqrt 5) := by
    calc (-Real.sqrt 5) ^ 5 = -((Real.sqrt 5) ^ 5) := by ring
      _ = -(25 * Real.sqrt 5) := by rw [hpow5]
  rw [hpow3, hpow5, hnpow3, hnpow5]
  field_simp [hs5.ne']
  ring

/-- PSE Theorem 17.4.
`epanechnikovKernel` is a normalized second-order kernel bounded by `3 / (4√5)`. -/
theorem isNormalizedSecondOrderKernel_epanechnikov :
    IsNormalizedSecondOrderKernel epanechnikovKernel (3 / (4 * Real.sqrt 5)) where
  measurable := epanechnikovKernel_measurable
  nonneg := epanechnikovKernel_nonneg
  le_bound := epanechnikovKernel_le
  symm u := by simp [epanechnikovKernel]
  integrable := by simpa using epanechnikovKernel_integrable_abs_pow 0
  integral_eq_one := epanechnikovKernel_integral_eq_one
  integrable_abs_pow_mul := epanechnikovKernel_integrable_abs_pow
  second_moment_eq_one := epanechnikovKernel_second_moment_eq_one

/-- PSE Theorem 17.4.
Exact roughness of the normalized Epanechnikov kernel: `∫ (K*(u))^2 du = 3√5 / 25`. -/
theorem epanechnikovKernel_roughness :
    kernelRoughness epanechnikovKernel = 3 * Real.sqrt 5 / 25 := by
  unfold kernelRoughness
  have hpt : (fun u => (epanechnikovKernel u) ^ 2) =
      fun u => (3 / (4 * Real.sqrt 5)) * epanechnikovKernel u -
        (3 / (20 * Real.sqrt 5)) * (u ^ 2 * epanechnikovKernel u) := by
    ext u
    unfold epanechnikovKernel
    split_ifs with hu <;> ring
  have hk0 : Integrable epanechnikovKernel := isNormalizedSecondOrderKernel_epanechnikov.integrable
  have hk2 : Integrable (fun u => u ^ 2 * epanechnikovKernel u) :=
    isNormalizedSecondOrderKernel_epanechnikov.integrable_pow_mul 2
  rw [hpt, integral_sub (hk0.const_mul _) (hk2.const_mul _),
    integral_const_mul, integral_const_mul,
    epanechnikovKernel_integral_eq_one, epanechnikovKernel_second_moment_eq_one]
  have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp [hs5]
  rw [hsq5]
  norm_num

/-- PSE Theorem 17.4.
Among all nonnegative measurable kernels `K` with `∫ K = 1`, `∫ u^2 K = 1`, and `Integrable (K^2)`,
the Epanechnikov kernel `epanechnikovKernel` uniquely (up to Lebesgue a.e. equality) minimizes
`∫ K^2` at `3√5 / 25`, and hence minimizes `kdeMiseMain` for all `h > 0` and `n : ℕ`. -/
theorem theorem_17_4 {K : ℝ → ℝ} (_hK_meas : Measurable K) (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_int : Integrable K) (hK_one : ∫ u, K u = 1)
    (hKu2_int : Integrable (fun u => u ^ 2 * K u)) (hKu2_one : ∫ u, u ^ 2 * K u = 1)
    (hK2_int : Integrable (fun u => (K u) ^ 2)) :
    3 * Real.sqrt 5 / 25 ≤ ∫ u, (K u) ^ 2 ∧
      ((∫ u, (K u) ^ 2 = 3 * Real.sqrt 5 / 25) ↔ K =ᵐ[volume] epanechnikovKernel) ∧
      (∀ (w : ℝ → ℝ) (n : ℕ) (h : ℝ), 0 < h →
        kdeMiseMain epanechnikovKernel w n h ≤ kdeMiseMain K w n h) := by
  let Kstar := epanechnikovKernel
  let q : ℝ → ℝ := fun u => (3 / (4 * Real.sqrt 5)) * (1 - u ^ 2 / 5)
  have hKstar := isNormalizedSecondOrderKernel_epanechnikov
  have hKstar_sq : Integrable (fun u => (Kstar u) ^ 2) := hKstar.integrable_sq
  have hKstar_rough : ∫ u, (Kstar u) ^ 2 = 3 * Real.sqrt 5 / 25 := epanechnikovKernel_roughness
  have hKq_int : Integrable (fun u => K u * q u) := by
    have hrew : (fun u => K u * q u) =
        fun u => (3 / (4 * Real.sqrt 5)) * K u - (3 / (20 * Real.sqrt 5)) * (u ^ 2 * K u) := by
      ext u; dsimp [q]; ring
    rw [hrew]
    exact (hK_int.const_mul _).sub (hKu2_int.const_mul _)
  have hKstarq_int : Integrable (fun u => Kstar u * q u) := by
    have hrew : (fun u => Kstar u * q u) = fun u => (Kstar u) ^ 2 := by
      ext u
      dsimp [Kstar, epanechnikovKernel, q]
      split_ifs <;> ring
    rwa [hrew]
  have hdiff_q_zero : ∫ u, (K u - Kstar u) * q u = 0 := by
    have hi_a : Integrable (fun u => (3 / (4 * Real.sqrt 5)) * (K u - Kstar u)) :=
      (hK_int.sub hKstar.integrable).const_mul _
    have hi_b : Integrable (fun u => (3 / (20 * Real.sqrt 5)) * (u ^ 2 * K u - u ^ 2 * Kstar u)) :=
      (hKu2_int.sub (hKstar.integrable_pow_mul 2)).const_mul _
    have hrew : (fun u => (K u - Kstar u) * q u) =
        fun u => (3 / (4 * Real.sqrt 5)) * (K u - Kstar u) -
          (3 / (20 * Real.sqrt 5)) * (u ^ 2 * K u - u ^ 2 * Kstar u) := by
      ext u; dsimp [q]; ring
    have hs1 : ∫ u, (K u - Kstar u) * q u =
        (∫ u, (3 / (4 * Real.sqrt 5)) * (K u - Kstar u)) -
          ∫ u, (3 / (20 * Real.sqrt 5)) * (u ^ 2 * K u - u ^ 2 * Kstar u) := by
      rw [hrew]
      exact integral_sub hi_a hi_b
    rw [hs1, integral_const_mul, integral_const_mul,
      integral_sub hK_int hKstar.integrable,
      integral_sub hKu2_int (hKstar.integrable_pow_mul 2),
      hK_one, epanechnikovKernel_integral_eq_one,
      hKu2_one, epanechnikovKernel_second_moment_eq_one]
    ring
  have hKstar_sub_q_nn : ∀ u, 0 ≤ Kstar u - q u := by
    intro u
    dsimp [Kstar, epanechnikovKernel, q]
    split_ifs with hu
    · linarith
    · have hgt : Real.sqrt 5 < |u| := not_le.mp hu
      have hsq : 5 < u ^ 2 := by
        have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        rw [← h5, sq_lt_sq, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact hgt
      have hneg : 1 - u ^ 2 / 5 < 0 := by linarith
      have hc : 0 < 3 / (4 * Real.sqrt 5) := by positivity
      nlinarith
  have hpt_ident : ∀ u,
      (K u - Kstar u) ^ 2 + 2 * K u * (Kstar u - q u) =
        (K u) ^ 2 - (Kstar u) ^ 2 - 2 * ((K u - Kstar u) * q u) := by
    intro u
    by_cases hu : |u| ≤ Real.sqrt 5
    · simp [Kstar, epanechnikovKernel, hu, q]
      ring
    · simp [Kstar, epanechnikovKernel, hu, q]
      ring
  let Φ : ℝ → ℝ := fun u => (K u - Kstar u) ^ 2 + 2 * K u * (Kstar u - q u)
  have hΦ_nn : ∀ u, 0 ≤ Φ u := fun u =>
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (hK_nonneg u)) (hKstar_sub_q_nn u))
  have hsubq_int : Integrable (fun u => (K u - Kstar u) * q u) := by
    rw [show (fun u => (K u - Kstar u) * q u) = fun u => K u * q u - Kstar u * q u from by
      ext u; ring]
    exact hKq_int.sub hKstarq_int
  have hΦ_int : Integrable Φ := by
    rw [show Φ = fun u => ((K u) ^ 2 - (Kstar u) ^ 2) - 2 * ((K u - Kstar u) * q u) from
      funext hpt_ident]
    exact (hK2_int.sub hKstar_sq).sub (hsubq_int.const_mul 2)
  have hR_diff : (∫ u, (K u) ^ 2) - ∫ u, (Kstar u) ^ 2 = ∫ u, Φ u := by
    have hs1 : ∫ u, Φ u =
        (∫ u, ((K u) ^ 2 - (Kstar u) ^ 2)) - ∫ u, 2 * ((K u - Kstar u) * q u) := by
      rw [show Φ = fun u => ((K u) ^ 2 - (Kstar u) ^ 2) - 2 * ((K u - Kstar u) * q u) from
        funext hpt_ident]
      exact integral_sub (hK2_int.sub hKstar_sq) (hsubq_int.const_mul 2)
    rw [hs1, integral_sub hK2_int hKstar_sq, integral_const_mul, hdiff_q_zero]
    ring
  have hge : 3 * Real.sqrt 5 / 25 ≤ ∫ u, (K u) ^ 2 := by
    have hΦ_int_nn : 0 ≤ ∫ u, Φ u := integral_nonneg hΦ_nn
    linarith [hR_diff, hKstar_rough]
  refine ⟨hge, ?_, fun w n h hh => ?_⟩
  · constructor
    · intro heq
      have hΦ0 : ∫ u, Φ u = 0 := by linarith [hR_diff, hKstar_rough, heq]
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hΦ_nn) hΦ_int).mp hΦ0
      refine hae.mono fun u hu => ?_
      dsimp [Φ] at hu
      have hterm2 : 0 ≤ 2 * K u * (Kstar u - q u) :=
        mul_nonneg (mul_nonneg zero_le_two (hK_nonneg u)) (hKstar_sub_q_nn u)
      have hsq0 : (K u - Kstar u) ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hae
      have hsq_ae : (fun u => (K u) ^ 2) =ᵐ[volume] fun u => (Kstar u) ^ 2 :=
        hae.mono fun u hu => by dsimp only [Kstar]; rw [hu]
      rw [integral_congr_ae hsq_ae, hKstar_rough]
  · unfold kdeMiseMain
    rw [epanechnikovKernel_second_moment_eq_one, hKu2_one]
    have hinv_nn : 0 ≤ ((n : ℝ) * h)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hh.le)
    have hrough_le : ∫ u, (epanechnikovKernel u) ^ 2 ≤ ∫ u, (K u) ^ 2 := by
      rwa [hKstar_rough]
    gcongr

/-- PSE Theorem 17.3.
The `H²(ℝ)` hypotheses of `theorem_17_3` already give `f ∈ L²(ℝ)`.
On `[x₀ - T, x₀ + T]` with `T = 3 / f(x₀)` the bound `|w| ≤ w²/(2M) + M/2` controls the
oscillation of `f'`, so `f ≥ f(x₀)/2` on a one-sided interval of length `T`. Then `∫ f = 1`
forces `f ≤ 3 ∫ w² + 19`, and `∫ f² ≤ ‖f‖_∞ ∫ f < ∞`. -/
theorem theorem_17_3_memLp_two {f w : ℝ → ℝ}
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    (hf_diff : Differentiable ℝ f)
    (hfw : ∀ a b : ℝ, deriv f b - deriv f a = ∫ s in a..b, w s)
    (hw2 : MemLp w 2 volume) :
    MemLp f 2 volume := by
  have hf_int : Integrable f := by
    by_contra hni
    rw [integral_undef hni] at hf1
    exact zero_ne_one hf1
  have hw_sq : Integrable (fun s => (w s) ^ 2) := hw2.integrable_sq
  set W : ℝ := ∫ s, (w s) ^ 2 with hW_def
  have hW0 : 0 ≤ W := integral_nonneg fun s => sq_nonneg _
  have hw_loc : ∀ a b : ℝ, IntegrableOn w (Icc a b) := fun a b =>
    (hw2.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc
  have hconst : ∀ a b c : ℝ, a ≤ b → ∫ _r in Icc a b, c = c * (b - a) := by
    intro a b c hab
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    simp [Measure.real, Real.volume_Icc, hab]
  set B : ℝ := 3 * W + 19 with hB_def
  have hbound : ∀ x0, f x0 ≤ B := by
    intro x0
    by_contra hlt0
    have hlt : B < f x0 := not_le.mp hlt0
    set Mx : ℝ := f x0 with hMx
    have hM19 : 19 ≤ Mx := by linarith
    have hMpos : 0 < Mx := by linarith
    set T : ℝ := 3 / Mx with hT
    have hTpos : 0 < T := by positivity
    set d : ℝ := deriv f x0 with hd
    set Cd : ℝ := W / (2 * Mx) + Mx * T with hCd
    have hCd0 : 0 ≤ Cd := by positivity
    have hx0 : x0 ∈ Icc (x0 - T) (x0 + T) := ⟨by linarith, by linarith⟩
    -- oscillation of `f'` on `[x0 - T, x0 + T]`
    have hderiv : ∀ s ∈ Icc (x0 - T) (x0 + T), |deriv f s - d| ≤ Cd := by
      intro s hs
      rw [hd, hfw x0 s]
      have hsub : Set.uIoc x0 s ⊆ Icc (x0 - T) (x0 + T) :=
        Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hx0 hs)
      have hamgm : ∀ r, ‖w r‖ ≤ (w r) ^ 2 / (2 * Mx) + Mx / 2 := by
        intro r
        rw [Real.norm_eq_abs, ← sq_abs (w r), div_add_div _ _ (by positivity) (by norm_num),
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|w r| - Mx)]
      have hint_ub : IntegrableOn (fun r => (w r) ^ 2 / (2 * Mx) + Mx / 2)
          (Icc (x0 - T) (x0 + T)) :=
        Integrable.add (f := fun r => (w r) ^ 2 / (2 * Mx)) (g := fun _ => Mx / 2)
          (hw_sq.integrableOn.div_const _) continuous_const.integrableOn_Icc
      have hsq_le : ∫ r in Icc (x0 - T) (x0 + T), (w r) ^ 2 ≤ W :=
        setIntegral_le_integral hw_sq (ae_of_all _ fun r => sq_nonneg (w r))
      calc |∫ r in x0..s, w r| = ‖∫ r in x0..s, w r‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ r in Set.uIoc x0 s, ‖w r‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ r in Icc (x0 - T) (x0 + T), ‖w r‖ :=
            setIntegral_mono_set (hw_loc _ _).norm (ae_of_all _ fun r => norm_nonneg _)
              hsub.eventuallyLE
        _ ≤ ∫ r in Icc (x0 - T) (x0 + T), ((w r) ^ 2 / (2 * Mx) + Mx / 2) :=
            setIntegral_mono_on (hw_loc _ _).norm hint_ub measurableSet_Icc (fun r _ => hamgm r)
        _ = (∫ r in Icc (x0 - T) (x0 + T), (w r) ^ 2) / (2 * Mx) +
              ∫ _r in Icc (x0 - T) (x0 + T), Mx / 2 := by
            rw [integral_add (hw_sq.integrableOn.div_const _) continuous_const.integrableOn_Icc,
              integral_div]
        _ ≤ W / (2 * Mx) + Mx * T := by
            rw [hconst _ _ _ (by linarith)]
            have h1 : (∫ r in Icc (x0 - T) (x0 + T), (w r) ^ 2) / (2 * Mx) ≤ W / (2 * Mx) := by
              gcongr
            nlinarith
    -- mean value inequality for `y ↦ f y - d * y`
    have hmvt : ∀ s ∈ Icc (x0 - T) (x0 + T), |f s - f x0 - d * (s - x0)| ≤ Cd * |s - x0| := by
      intro s hs
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y => f y - d * y) (f' := fun y => deriv f y - d)
        (fun y _ => (((hf_diff y).hasDerivAt.sub ((hasDerivAt_id' y).const_mul d)).congr_deriv
          (by ring)).hasDerivWithinAt)
        (fun y hy => by rw [Real.norm_eq_abs]; exact hderiv y hy) (convex_Icc _ _) hx0 hs
      have heq : (f s - d * s) - (f x0 - d * x0) = f s - f x0 - d * (s - x0) := by ring
      simpa only [Real.norm_eq_abs, heq] using hm
    -- `C_d T ≤ f(x0) / 2`
    have hM2 : 361 ≤ Mx ^ 2 := by nlinarith
    have hM3 : 361 * Mx ≤ Mx ^ 3 := by nlinarith
    have hpoly : 3 * W + 18 * Mx ≤ Mx ^ 3 := by nlinarith
    have hCT : Cd * T ≤ Mx / 2 := by
      have e : Cd * T = (3 * W + 18 * Mx) / (2 * Mx ^ 2) := by
        rw [hCd, hT]
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    -- `f ≥ f(x0) / 2` on a one-sided interval of length `T`
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ s ∈ Icc a (a + T), Mx / 2 ≤ f s := by
      rcases le_total 0 d with hd0 | hd0
      · refine ⟨x0, fun s hs => ?_⟩
        have hs' : s ∈ Icc (x0 - T) (x0 + T) := ⟨by linarith [hs.1], hs.2⟩
        have hm := hmvt s hs'
        have habs : |s - x0| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have hdpos : 0 ≤ d * (s - x0) := mul_nonneg hd0 (by linarith [hs.1])
        have h1 := (abs_le.mp hm).1
        have h2 : Cd * |s - x0| ≤ Cd * T := mul_le_mul_of_nonneg_left habs hCd0
        linarith
      · refine ⟨x0 - T, fun s hs => ?_⟩
        have hs' : s ∈ Icc (x0 - T) (x0 + T) := ⟨hs.1, by linarith [hs.2]⟩
        have hm := hmvt s hs'
        have habs : |s - x0| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have hdpos : 0 ≤ d * (s - x0) := mul_nonneg_of_nonpos_of_nonpos hd0 (by linarith [hs.2])
        have h1 := (abs_le.mp hm).1
        have h2 : Cd * |s - x0| ≤ Cd * T := mul_le_mul_of_nonneg_left habs hCd0
        linarith
    have hI : Mx / 2 * T ≤ ∫ s in Icc a (a + T), f s := by
      have h1 := hconst a (a + T) (Mx / 2) (by linarith)
      rw [add_sub_cancel_left] at h1
      rw [← h1]
      exact setIntegral_mono_on continuous_const.integrableOn_Icc hf_int.integrableOn
        measurableSet_Icc ha
    have hle : ∫ s in Icc a (a + T), f s ≤ ∫ s, f s :=
      setIntegral_le_integral hf_int (ae_of_all _ fun s => hf0 s)
    have h32 : Mx / 2 * T = 3 / 2 := by
      rw [hT]
      field_simp
    linarith
  rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
  refine (hf_int.const_mul B).mono' (hf_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbound x) (hf0 x)

/-- PSE Theorem 17.3.
Version of `theorem_17_3` without the hypothesis `MemLp f 2 volume`, which the `H²(ℝ)`
hypotheses imply (`theorem_17_3_memLp_two`). -/
theorem theorem_17_3_of_H2 {f K w : ℝ → ℝ} {Kbar : ℝ}
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    (hf_diff : Differentiable ℝ f) (hw_meas : Measurable w)
    (hfw : ∀ a b : ℝ, deriv f b - deriv f a = ∫ s in a..b, w s)
    (hw2 : MemLp w 2 volume)
    (hK : IsNormalizedSecondOrderKernel K Kbar) :
    (∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ} (X : Fin n → Ω → ℝ), 1 ≤ n →
        IsIIDSample P X (densityMeasure f) → (∀ i, Measurable (X i)) →
          kdeMise P X K h f ≠ ⊤ ∧
          |(kdeMise P X K h f).toReal - aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h| ≤
            ε * (((n : ℝ) * h)⁻¹ + h ^ 4)) ∧
    (0 < ∫ x, (w x) ^ 2 → ∀ n : ℕ, 0 < n →
      let h_opt := aimseOptimalBandwidth (kernelRoughness K) (∫ x, (w x) ^ 2) n
      0 < h_opt ∧
        (∀ h : ℝ, 0 < h → aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h_opt ≤
          aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h) ∧
        (∀ h : ℝ, 0 < h → (aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h =
          aimse (kernelRoughness K) (∫ x, (w x) ^ 2) n h_opt ↔ h = h_opt))) :=
  theorem_17_3 hf_meas hf0 hf1 hf_diff hw_meas hfw hw2
    (theorem_17_3_memLp_two hf_meas hf0 hf1 hf_diff hfw hw2) hK

/-- PSE Result (17.7 optimal bandwidth and convergence rates).
Version of `result_17_7_optimal_bandwidth_convergence` without the hypothesis
`MemLp f 2 volume`, which the `H²(ℝ)` hypotheses imply (`theorem_17_3_memLp_two`). -/
theorem result_17_7_optimal_bandwidth_convergence_of_H2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Fin n → Ω n → ℝ}
    {f K w : ℝ → ℝ} {Kbar c : ℝ} (hc : 0 < c)
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    (hf_diff : Differentiable ℝ f) (hw_meas : Measurable w)
    (hfw : ∀ a b : ℝ, deriv f b - deriv f a = ∫ s in a..b, w s)
    (hw2 : MemLp w 2 volume)
    (hK : IsNormalizedSecondOrderKernel K Kbar)
    (hs : ∀ᶠ n in atTop, IsIIDSample (P n) (X n) (densityMeasure f))
    (hX : ∀ n i, Measurable (X n i)) :
    let h : ℕ → ℝ := fun n => c * (n : ℝ) ^ (-(1 / 5 : ℝ))
    (∀ᶠ n in atTop, kdeMise (P n) (X n) K (h n) f ≠ ⊤) ∧
      ((fun n : ℕ => (kdeMise (P n) (X n) K (h n) f).toReal -
          ((1 / 4) * (∫ x, (w x) ^ 2) * c ^ 4 + kernelRoughness K / c) *
            (n : ℝ) ^ (-(4 / 5 : ℝ))) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(4 / 5 : ℝ)))) ∧
      BoundedInProbability P
        (fun n ω => Real.sqrt (∫ x, (kde (X n) K (h n) ω x - f x) ^ 2))
        atTop (fun n => (n : ℝ) ^ (-(2 / 5 : ℝ))) :=
  result_17_7_optimal_bandwidth_convergence hc hf_meas hf0 hf1 hf_diff hw_meas hfw hw2
    (theorem_17_3_memLp_two hf_meas hf0 hf1 hf_diff hfw hw2) hK hs hX

end Hansen_PSE.Ch17
