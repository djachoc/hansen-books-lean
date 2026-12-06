import Hansen_METRICS.Ch20.SeriesGramInputs
import Hansen_METRICS.Ch20.SeriesGramRankOne
import Hansen_METRICS.Ch20.SeriesGramSymmetrization
import Hansen_METRICS.Ch20.SeriesInversion
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

abbrev GramMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

local instance gramConcentrationMeasurable (d : ℕ) : MeasurableSpace (GramMat d) := borel _
local instance gramConcentrationBorel (d : ℕ) : BorelSpace (GramMat d) := ⟨rfl⟩

private theorem gram_average_expected_error {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (X : Fin n → Ξ → EuclideanSpace ℝ (Fin d)) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X μ) {b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hBound : ∀ i x, ‖X i x‖ ≤ b) (hIso : ∀ i j l,
      (∫ x, (X i x).ofLp j * (X i x).ofLp l ∂μ) = (1 : GramMat d) j l)
    (hLog : 0 ≤ Real.log (d : ℝ))
    (hSigned : ∀ A : Fin n → GramMat d, (∀ i, (A i).IsHermitian) →
      (∫ s, ‖∑ i, s i • A i‖ ∂signVec n) ≤
        C * Real.sqrt (Real.log (d : ℝ) * ‖∑ i, (A i)^2‖)) :
    let V (x : Ξ) := ‖(n : ℝ)⁻¹ • (∑ i, gramRankOne (X i x)) - 1‖
    let q := b^2 * Real.log (d : ℝ) / n
    Integrable V μ ∧ (∫ x, V x ∂μ) ≤ (4*C + 4*C^2) * (Real.sqrt q + q) := by
  let A (i : Fin n) (x : Ξ) := gramRankOne (X i x)
  let S (x : Ξ) := ∑ i, A i x
  let G (x : Ξ) := (n : ℝ)⁻¹ • S x
  let V (x : Ξ) := ‖G x - 1‖
  let e := ∫ x, V x ∂μ
  let q := b^2 * Real.log (d : ℝ) / n
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA (i : Fin n) : Measurable (A i) := continuous_gramRankOne.measurable.comp (hX i)
  have hAn (i : Fin n) (x : Ξ) : ‖A i x‖ ≤ b^2 :=
    (norm_gramRankOne_le _).trans ((pow_le_pow_left₀ (norm_nonneg _) (hBound i x)) 2)
  have hAi (i : Fin n) : Integrable (A i) μ :=
    Integrable.of_bound (hA i).aestronglyMeasurable _ (ae_of_all _ (hAn i))
  have hId (i : Fin n) : (∫ x, A i x ∂μ) = 1 :=
    integral_gramRankOne_eq_identity (hAi i) (hIso i)
  have hAInd : iIndepFun A μ := hInd.comp (fun _ => gramRankOne)
    (fun _ => continuous_gramRankOne.measurable)
  have hSi : Integrable S μ := integrable_finsetSum _ (fun i _ => hAi i)
  have hVi : Integrable V μ := ((hSi.smul ((n : ℝ)⁻¹)).sub (integrable_const _)).norm
  have hSn (x : Ξ) : ‖S x‖ ≤ (n : ℝ)*b^2 := calc
    _ ≤ ∑ i, ‖A i x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, b^2 := Finset.sum_le_sum (fun i _ => hAn i x)
    _ = _ := by simp
  have hGscale (x : Ξ) : S x = (n : ℝ) • G x := by
    dsimp only [G]
    rw [smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hCtr (x : Ξ) : ‖∑ i, (A i x - (1 : GramMat d))‖ = (n : ℝ) * V x := by
    rw [Finset.sum_sub_distrib]
    change ‖S x - ∑ i : Fin n, (1 : GramMat d)‖ = _
    rw [hGscale, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sub, norm_smul, Real.norm_of_nonneg hnR.le]
  have hR := integral_centered_norm_le_two_signVec hA hAi hAInd
  have hR' : (n : ℝ) * e ≤ 2 * ∫ z, ‖∑ i, z.2 i • A i z.1‖ ∂(μ.prod (signVec n)) := by
    simp_rw [hId, hCtr, integral_const_mul] at hR
    exact hR
  let R (z : Ξ × (Fin n → ℝ)) := ‖∑ i, z.2 i • A i z.1‖
  have hMeasR : Measurable R :=
    (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).smul ((hA i).comp measurable_fst)).norm
  have hIntR : Integrable R (μ.prod (signVec n)) := by
    apply Integrable.of_bound hMeasR.aestronglyMeasurable ((n : ℝ)*b^2)
    have hs := (measurePreserving_snd (μ := μ) (ν := signVec n)).quasiMeasurePreserving.ae
      (signVec_ae_pm n)
    filter_upwards [hs] with z hz
    change ‖‖∑ i, z.2 i • A i z.1‖‖ ≤ _
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ∑ i, ‖z.2 i • A i z.1‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, b^2 := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        have hsign : ‖z.2 i‖ = 1 := (hz i).elim (fun h => by rw [h, norm_one])
          (fun h => by rw [h, norm_neg, norm_one])
        rw [hsign, one_mul]
        exact hAn i z.1
      _ = _ := by simp
  have hSsqrt : Integrable (fun x => Real.sqrt ‖S x‖) μ :=
    Integrable.of_bound (Real.continuous_sqrt.measurable.comp_aemeasurable
      hSi.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable _
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hSn x))
  have hJ : (∫ x, Real.sqrt ‖S x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖S x‖ ∂μ) :=
    Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn isClosed_Ici
      (ae_of_all _ (fun _ => norm_nonneg _)) hSi.norm hSsqrt
  have hRlim : (∫ z, R z ∂(μ.prod (signVec n))) ≤
      (C*b*Real.sqrt (Real.log (d : ℝ))) * Real.sqrt (∫ x, ‖S x‖ ∂μ) := by
    rw [integral_prod R hIntR]
    calc
      _ ≤ ∫ x, (C*b*Real.sqrt (Real.log (d : ℝ))) * Real.sqrt ‖S x‖ ∂μ := by
        apply integral_mono hIntR.integral_prod_left (hSsqrt.const_mul _)
        intro x
        change (∫ s, ‖∑ i, s i • A i x‖ ∂signVec n) ≤ _
        have hh := hSigned (fun i => A i x) (fun i => (gramRankOne_posSemidef (X i x)).isHermitian)
        apply hh.trans
        have hSum := norm_sum_gramRankOne_sq_le (fun i => X i x) (fun i => hBound i x)
        calc
          _ ≤ C * Real.sqrt (Real.log (d : ℝ) * (b^2 * ‖S x‖)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSum hLog)) hC
          _ = _ := by
            rw [Real.sqrt_mul hLog, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
            ring
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hJ (by positivity)
  have hSmean : (∫ x, ‖S x‖ ∂μ) ≤ (n : ℝ) * (e+1) := by
    calc
      _ ≤ ∫ x, (n : ℝ) * (V x + 1) ∂μ := by
        apply integral_mono hSi.norm ((hVi.add (integrable_const _)).const_mul _)
        intro x
        change ‖S x‖ ≤ (n : ℝ) * (V x + 1)
        rw [hGscale, norm_smul, Real.norm_of_nonneg hnR.le]
        apply mul_le_mul_of_nonneg_left _ hnR.le
        have hTriangle := norm_add_le (G x - 1) (1 : GramMat d)
        simpa only [V, sub_add_cancel, norm_one] using hTriangle
      _ = _ := by rw [integral_const_mul, integral_add hVi (integrable_const _), integral_const,
        probReal_univ, one_smul]
  have he : 0 ≤ e := integral_nonneg (fun _ => norm_nonneg _)
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (sq_nonneg _) hLog) hnR.le
  let α := 2*C*Real.sqrt q
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hrootq : Real.sqrt q = b * Real.sqrt (Real.log (d : ℝ)) / Real.sqrt n := by
    dsimp [q]
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg b) hLog),
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  have hQuad : e ≤ α * Real.sqrt (e+1) := by
    have hMain := hR'.trans
      (mul_le_mul_of_nonneg_left
        (hRlim.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSmean) (by positivity))) (by norm_num))
    have hnS : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    calc
      e ≤ (2 * ((C*b*Real.sqrt (Real.log (d : ℝ))) *
          Real.sqrt ((n : ℝ)*(e+1)))) / (n : ℝ) :=
        (le_div_iff₀ hnR).2 (by simpa only [mul_comm e (n : ℝ)] using hMain)
      _ = _ := by
        rw [Real.sqrt_mul hnR.le]
        dsimp only [α]
        rw [hrootq]
        calc
          _ = (2 * ((C*b*Real.sqrt (Real.log (d : ℝ))) *
              (Real.sqrt n * Real.sqrt (e+1)))) / (Real.sqrt n)^2 := by
            rw [Real.sq_sqrt hnR.le]
          _ = _ := by field_simp [hnS.ne']
  have hBoundE : e ≤ 2*α + α^2 := by
    have hS : Real.sqrt (e+1) ≤ Real.sqrt e + 1 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt he, Real.sqrt_nonneg e]⟩
    have h1 := hQuad.trans (mul_le_mul_of_nonneg_left hS hα)
    have h2 := sq_nonneg (α - Real.sqrt e)
    nlinarith [Real.sq_sqrt he]
  refine ⟨hVi, hBoundE.trans ?_⟩
  have hsq : α^2 = 4*C^2*q := by
    dsimp [α]
    rw [mul_pow, mul_pow, Real.sq_sqrt hq]
    norm_num
  rw [hsq]
  dsimp [α]
  nlinarith [mul_nonneg hC (Real.sqrt_nonneg q), mul_nonneg (sq_nonneg C) (Real.sqrt_nonneg q),
    mul_nonneg hC hq, mul_nonneg (sq_nonneg C) hq]

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ] {k : ℕ → ℕ}

/-- An expected operator-norm error bound for the sample whitened Gram. -/
theorem series_gram_expected_error_bound (D : SeriesDesign Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map D.regressor) k D.basis) :
    let V (n : ℕ) (ξ : Ξ) := ‖sampleWhitenedGram D n ξ - 1‖
    let q (n : ℕ) := (seriesEnvelope (P.map D.regressor) (D.basis (k n)))^2 *
      Real.log (k n : ℝ) / n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (V n) μ ∧ (∫ ξ, V n ξ ∂μ) ≤ C * (Real.sqrt (q n) + q n) := by
  intro V q
  let C := Real.exp (1/2) * Real.sqrt 8
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨4*C + 4*C^2, by positivity, ?_⟩
  obtain ⟨K,hK⟩ := exists_nat_ge (Real.exp 1)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hA.dimension.eventually (eventually_ge_atTop K)] with n hn hk
  have hk' : Real.exp 1 ≤ (k n : ℝ) := hK.trans (by exact_mod_cast hk)
  have hdR : 0 < (k n : ℝ) := (Real.exp_pos _).trans_le hk'
  have hd : 0 < k n := Nat.cast_pos.mp hdR
  have hLog : 1 ≤ Real.log (k n : ℝ) := (Real.le_log_iff_exp_le hdR).2 hk'
  have : Nonempty (Fin (k n)) := ⟨⟨0,hd⟩⟩
  let X (i : Fin n) (ξ : Ξ) := whitenedSeries (P.map D.regressor)
    (D.basis (k n)) (D.regressor (D.draw i ξ))
  let b := seriesEnvelope (P.map D.regressor) (D.basis (k n))
  obtain ⟨hX,hInd,hXb,hIso⟩ := D.whitened_inputs hA n
  obtain ⟨ξ, _⟩ : (Set.univ : Set Ξ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hEmpty
    have hMeasure := measure_univ (μ := μ)
    rw [hEmpty, measure_empty] at hMeasure
    exact zero_ne_one hMeasure
  have hb : 0 ≤ b := (norm_nonneg (X ⟨0,hn⟩ ξ)).trans (hXb ⟨0,hn⟩ ξ)
  have hR (A : Fin n → GramMat (k n)) (hA : ∀ i, (A i).IsHermitian) :
      (∫ s, ‖∑ i, s i • A i‖ ∂signVec n) ≤
        C * Real.sqrt (Real.log (k n : ℝ) * ‖∑ i, (A i)^2‖) := by
    rw [integral_signVec_finite_average]
    · have hCard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ)^n := by
        simp
      have hh : (1 : ℝ) ≤ Real.log (Fintype.card (Fin (k n)) : ℝ) := by simpa using hLog
      simpa only [matrixRademacherAverage, hCard, inv_pow, matrixRademacherSeries,
        booleanSign, one_smul, neg_smul, Fintype.card_fin, C] using
        matrixRademacherSeries_average_norm_log hA hh
    · exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).smul_const (A i)).norm
  have hSample (x : Ξ) : sampleWhitenedGram D n x =
      (n : ℝ)⁻¹ • ∑ i, gramRankOne (X i x) := by
    ext j l
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    rfl
  simpa only [V, q, hSample] using
    gram_average_expected_error hn hd X hX hInd hb hC hXb hIso (zero_le_one.trans hLog) hR


/-- ECON Theorem 20.4. The sample whitened Gram converges to identity in
operator norm under the logarithmic leverage rate. -/
theorem theorem_20_4 (D : SeriesDesign Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map D.regressor) k D.basis) :
    TendstoInMeasure μ (fun n ξ => ‖sampleWhitenedGram D n ξ - 1‖) atTop (fun _ => 0) := by
  let V (n : ℕ) (ξ : Ξ) := ‖sampleWhitenedGram D n ξ - 1‖
  let q (n : ℕ) := (seriesEnvelope (P.map D.regressor) (D.basis (k n)))^2 *
    Real.log (k n : ℝ) / n
  obtain ⟨C, _, hC⟩ := series_gram_expected_error_bound D hA
  have hq : Tendsto q atTop (𝓝 0) := hA.leverageRate
  have hg : Tendsto (fun n => C * (Real.sqrt (q n) + q n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, add_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (hq.sqrt.add hq)
  have hgE : Tendsto (fun n => ENNReal.ofReal (C * (Real.sqrt (q n) + q n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
  have hL₁ : Tendsto (fun n => eLpNorm (V n) 1 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgE
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hC] with n hn
    rw [eLpNorm_one_eq_lintegral_enorm hn.1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hn.1]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), V] using hn.2)
  have hf (n : ℕ) : ((fun ξ => ‖sampleWhitenedGram D n ξ - 1‖) - fun _ => (0 : ℝ)) = V n := by
    funext ξ
    simp only [Pi.sub_apply, sub_zero, V]
  exact tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (by simpa only [hf] using hL₁)

/-- ECON Theorem 20.5. The whitened sample Gram is invertible with probability
approaching one, and its inverse and inverse operator norm converge to identity
and one, respectively. -/
theorem theorem_20_5 (D : SeriesDesign Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map D.regressor) k D.basis) :
    Tendsto (fun n => μ {ξ | ¬ IsUnit (sampleWhitenedGram D n ξ)}) atTop (𝓝 0) ∧
      TendstoInMeasure μ (fun n ξ => ‖(sampleWhitenedGram D n ξ)⁻¹ - 1‖) atTop (fun _ => 0) ∧
      TendstoInMeasure μ (fun n ξ => ‖(sampleWhitenedGram D n ξ)⁻¹‖) atTop (fun _ => 1) := by
  have hk : ∀ᶠ n in atTop, 0 < k n := hA.dimension.eventually (eventually_gt_atTop 0)
  apply series_inverse_limits μ k (sampleWhitenedGram D) hk
  exact theorem_20_4 D hA

end Hansen_METRICS.Ch20


