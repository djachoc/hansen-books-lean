import Hansen_METRICS.Ch29.PartialLinearRates
import Hansen_METRICS.Ch29.PartialLinearGram
import Hansen_PSE.Common.TendstoInMeasure

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open Hansen_PSE.Common StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch29

/-- ECON Theorems 29.5 and 29.6. The heteroskedasticity-robust variance for
the root-sample-size coefficient, from the fitted treatment and outcome residuals. -/
def partialLinearHC0 {I : Type*} [Fintype I] (v u : I → ℝ) (t : ℝ) : ℝ :=
  ((Fintype.card I : ℝ)⁻¹ * ∑ i, (v i * (u i - t * v i)) ^ 2) /
    (((Fintype.card I : ℝ)⁻¹ * ∑ i, (v i) ^ 2) ^ 2)

private def scoreEnvelope (v e : ℝ) : ℝ := 1 + |v| + |e|

private theorem scoreEnvelope_one_le (v e : ℝ) : 1 ≤ scoreEnvelope v e := by
  dsimp [scoreEnvelope]
  linarith [abs_nonneg v, abs_nonneg e]

private theorem fitted_squared_scores_close {v e dv de d a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hv : |dv| ≤ a) (he : |de| ≤ a) (hd : |d| ≤ a) :
    |((v + dv) * (e + de - d * (v + dv)))^2 - (v * e)^2| ≤
      9 * a * scoreEnvelope v e ^ 4 ∧
    |(v + dv)^2 - v^2| ≤ 9 * a * scoreEnvelope v e ^ 4 := by
  let H := scoreEnvelope v e
  have hH1 : 1 ≤ H := scoreEnvelope_one_le v e
  have hH : 0 ≤ H := by linarith
  have hV : |v| ≤ H := by dsimp [H, scoreEnvelope]; linarith [abs_nonneg e]
  have hE : |e| + 1 ≤ H := by dsimp [H, scoreEnvelope]; linarith [abs_nonneg v]
  have hVH : |v + dv| ≤ H := (abs_add_le _ _).trans (by
    dsimp [H, scoreEnvelope]
    linarith [abs_nonneg e])
  have hVd : |d * (v + dv)| ≤ a * H := by
    rw [abs_mul]
    exact mul_le_mul hd hVH (abs_nonneg _) ha
  have hDE : |de - d * (v + dv)| ≤ 2 * a * H := by
    calc
      _ ≤ |de| + |d * (v + dv)| := by simpa [sub_eq_add_neg] using abs_add_le de (-(d * (v + dv)))
      _ ≤ a + a * H := add_le_add he hVd
      _ ≤ _ := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hH1)]
  have hEH : |e + de - d * (v + dv)| ≤ 2 * H := by
    rw [add_sub_assoc]
    calc
      _ ≤ |e| + |de - d * (v + dv)| := abs_add_le _ _
      _ ≤ |e| + (a + a * H) := by
        gcongr
        calc
          _ ≤ |de| + |d * (v + dv)| := by simpa [sub_eq_add_neg] using abs_add_le de (-(d * (v + dv)))
          _ ≤ _ := add_le_add he hVd
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right ha₁ hH
        linarith
  let Q := (v + dv) * (e + de - d * (v + dv))
  have hQ : |Q - v * e| ≤ 3 * a * H^2 := by
    rw [show Q - v * e = dv * e + (v + dv) * (de - d * (v + dv)) by dsimp [Q]; ring]
    calc
      _ ≤ |dv * e| + |(v + dv) * (de - d * (v + dv))| := abs_add_le _ _
      _ ≤ a * H + H * (2 * a * H) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hv (by linarith : |e| ≤ H) (abs_nonneg _) ha)
          (mul_le_mul hVH hDE (abs_nonneg _) hH)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha hH) (sub_nonneg.mpr hH1)]
  have hSum : |Q + v * e| ≤ 3 * H^2 := by
    calc
      _ ≤ |Q| + |v * e| := abs_add_le _ _
      _ ≤ H * (2 * H) + H * H := by
        dsimp [Q]
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hVH hEH (abs_nonneg _) hH)
          (mul_le_mul hV (by linarith : |e| ≤ H) (abs_nonneg _) hH)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · change |Q^2 - (v * e)^2| ≤ 9 * a * H^4
    rw [sq_sub_sq, abs_mul]
    calc
      _ ≤ (3 * H ^ 2) * (3 * a * H ^ 2) := mul_le_mul hSum hQ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · change |(v + dv)^2 - v^2| ≤ 9 * a * H^4
    rw [sq_sub_sq, show v + dv - v = dv from by ring, abs_mul]
    have h2 : |v + dv + v| ≤ 2 * H := (abs_add_le _ _).trans (by linarith)
    calc
      _ ≤ 2 * H * a := mul_le_mul h2 hv (abs_nonneg _) (by positivity)
      _ ≤ 9 * a * H^4 := by
        have hpow : H ≤ H^4 := by
          calc H = H * 1 := (mul_one _).symm
            _ ≤ H * H^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hH1) hH
            _ = H^4 := by ring
        have hg := mul_le_mul_of_nonneg_left hpow ha
        have hh : 0 ≤ a * H^4 := by positivity
        linarith

private theorem fitted_residual_squares_close {v e vh uh θ th a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hv : |vh - v| ≤ a) (he : |uh - θ * vh - e| ≤ a) (hd : |th - θ| ≤ a) :
    |(vh * (uh - th * vh))^2 - (v * e)^2| ≤ 9 * a * scoreEnvelope v e ^ 4 ∧
      |vh^2 - v^2| ≤ 9 * a * scoreEnvelope v e ^ 4 := by
  have H := fitted_squared_scores_close (v := v) (e := e) ha ha₁ hv he hd
  have h1 : v + (vh - v) = vh := by ring
  have h2 : e + (uh - θ * vh - e) - (th - θ) * vh = uh - th * vh := by ring
  rw [h1, h2] at H
  exact H

private theorem averaged_error_bound {I : Type*} [Fintype I] {a : ℝ} {f g b : I → ℝ}
    (h : ∀ i, |f i - g i| ≤ 9 * a * b i) :
    |(Fintype.card I : ℝ)⁻¹ * (∑ i, f i) - (Fintype.card I : ℝ)⁻¹ * (∑ i, g i)| ≤
      9 * a * ((Fintype.card I : ℝ)⁻¹ * ∑ i, b i) := by
  have hn : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hn, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, |f i - g i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, 9 * a * b i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) hn
    _ = _ := by rw [← Finset.mul_sum, mul_left_comm]

private theorem variance_limit_of_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A E F G : ℕ → Ω → ℝ} {b x : ℝ}
    (hA : TendstoInMeasure μ A atTop (fun _ => 0))
    (hE : TendstoInMeasure μ E atTop (fun _ => b))
    (hG : TendstoInMeasure μ G atTop (fun _ => x))
    (happrox : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, A n ω ≤ 1 → |F n ω - G n ω| ≤ 9 * A n ω * E n ω) :
    TendstoInMeasure μ F atTop (fun _ => x) := by
  have hP : TendstoInMeasure μ (fun n ω => 9 * A n ω * E n ω) atTop (fun _ => 0) := by
    simpa only [mul_zero, zero_mul] using
      (tendstoInMeasure_comp_continuousAt_const (h := fun z : ℝ × ℝ => 9 * z.1 * z.2)
        (by fun_prop) (tendstoInMeasure_prodMk_const hA hE))
  have hdiff : TendstoInMeasure μ (fun n ω => F n ω - G n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist] at hA hP ⊢
    intro ε hε
    have hsum : Tendsto (fun n => μ {ω | 1 ≤ dist (A n ω) 0} +
        μ {ω | ε ≤ dist (9 * A n ω * E n ω) 0}) atTop (𝓝 0) := by
      simpa only [add_zero] using (hA 1 one_pos).add (hP ε hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [happrox] with n hn
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hn] with ω hω hbad
    change ε ≤ dist (F n ω - G n ω) 0 at hbad
    by_cases ha : A n ω ≤ 1
    · right
      change ε ≤ dist (9 * A n ω * E n ω) 0
      rw [Real.dist_eq, sub_zero] at hbad ⊢
      exact hbad.trans ((hω ha).trans (le_abs_self _))
    · left
      change 1 ≤ dist (A n ω) 0
      rw [Real.dist_eq, sub_zero]
      exact (le_of_not_ge ha).trans (le_abs_self _)
  have h := tendstoInMeasure_comp_continuousAt_const (h := fun z : ℝ × ℝ => z.1 + z.2)
    (by fun_prop) (tendstoInMeasure_prodMk_const hdiff hG)
  simpa only [sub_add_cancel, zero_add] using h

/-- ECON Theorems 29.5 and 29.6. The i.i.d. strong law is invariant under the indexing of a finite sample. -/
theorem partialLinear_sample_mean {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ → ℕ} {I : ℕ → Type*}
    [∀ n, Fintype (I n)]
    {Z : ℕ → Ω → Ζ} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hN : Tendsto N atTop atTop)
    (index : ∀ n, I n ≃ Fin (N n)) {g : Ζ → ℝ} (hg : Measurable g)
    (hi : Integrable (g ∘ Z 0) μ) :
    TendstoInMeasure μ
      (fun n ω => (Fintype.card (I n) : ℝ)⁻¹ * ∑ i, g (Z (index n i).val ω))
      atTop (fun _ => ∫ ω, g (Z 0 ω) ∂μ) := by
  let W : ℕ → Ω → ℝ := fun i => g ∘ Z i
  have hW (i : ℕ) : Measurable (W i) := hg.comp (hZ i)
  have hInd : iIndepFun W μ := hind.comp (fun _ => g) (fun _ => hg)
  have hLaw (i : ℕ) : IdentDistrib (W i) (W 0) μ μ := (hlaw i).comp hg
  have strong := strong_law_ae W hi (fun _ _ hij => hInd.indepFun hij) hLaw
  have hsum (n : ℕ) (ω : Ω) :
      (∑ i, g (Z (index n i).val ω)) = ∑ i ∈ Finset.range (N n), W i ω := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (index n) _ _ (fun _ => rfl)
  have hcard (n : ℕ) : Fintype.card (I n) = N n :=
    (Fintype.card_congr (index n)).trans (Fintype.card_fin (N n))
  simp_rw [hsum, hcard]
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((Finset.measurable_sum _ fun i _ => hW i).const_mul _).aestronglyMeasurable
  · filter_upwards [strong] with ω hω
    simpa only [smul_eq_mul, W, Function.comp_def] using hω.comp hN

private theorem variance_ratio_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U D : ℕ → Ω → ℝ} {u d : ℝ} (hd : 0 < d)
    (hU : TendstoInMeasure μ U atTop (fun _ => u))
    (hD : TendstoInMeasure μ D atTop (fun _ => d)) :
    TendstoInMeasure μ (fun n ω => U n ω / (D n ω)^2) atTop (fun _ => u / d^2) := by
  let f : ℝ × ℝ → ℝ := fun q => q.1 / q.2^2
  have hc : ContinuousAt f (u,d) := continuous_fst.continuousAt.div
    (continuous_snd.continuousAt.pow 2) (pow_ne_zero _ hd.ne')
  have hp := tendstoInMeasure_prodMk_const hU hD
  have h := tendstoInMeasure_comp_continuousAt_const (α := Ω) (ι := ℕ)
    (E := ℝ × ℝ) (F := ℝ) (μ := μ) (l := atTop)
    (Z := fun n ω => (U n ω, D n ω)) (c := (u,d)) (h := f) hc hp
  simpa only [f] using h

set_option maxHeartbeats 700000 in
/-- ECON Theorems 29.5 and 29.6. Uniformly consistent fits and an integrable
fourth-moment envelope imply consistency of the residual-based sandwich variance.
The index equivalence covers both a single sample and its equal-fold partition. -/
theorem partialLinearHC0_tendstoInMeasure {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ → ℕ} {I : ℕ → Type*}
    [∀ n, Fintype (I n)]
    {Z : ℕ → Ω → Ζ} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hlaw : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hN : Tendsto N atTop atTop)
    (index : ∀ n, I n ≃ Fin (N n))
    {V e : Ζ → ℝ} (hmV : Measurable V) (hme : Measurable e)
    (hV : Integrable (fun ω => (V (Z 0 ω))^2) μ)
    (hScore : Integrable (fun ω => (V (Z 0 ω) * e (Z 0 ω))^2) μ)
    (hEnv : Integrable (fun ω => (1 + |V (Z 0 ω)| + |e (Z 0 ω)|)^4) μ)
    (hb : 0 < ∫ ω, (V (Z 0 ω))^2 ∂μ)
    {θ : ℝ} (vhat uhat : (n : ℕ) → Ω → I n → ℝ) (θhat A : ℕ → Ω → ℝ)
    (hA : TendstoInMeasure μ A atTop (fun _ => 0))
    (hfit : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, 0 ≤ A n ω ∧ |θhat n ω - θ| ≤ A n ω ∧
      ∀ i, |vhat n ω i - V (Z (index n i).val ω)| ≤ A n ω ∧
        |uhat n ω i - θ * vhat n ω i - e (Z (index n i).val ω)| ≤ A n ω) :
    TendstoInMeasure μ (fun n ω => partialLinearHC0 (vhat n ω) (uhat n ω) (θhat n ω))
      atTop (fun _ => (∫ ω, (V (Z 0 ω) * e (Z 0 ω))^2 ∂μ) /
        (∫ ω, (V (Z 0 ω))^2 ∂μ)^2) := by
  let avg (n : ℕ) (F : I n → ℝ) := (Fintype.card (I n) : ℝ)⁻¹ * ∑ i, F i
  let v (n : ℕ) (ω : Ω) (i : I n) := V (Z (index n i).val ω)
  let z (n : ℕ) (ω : Ω) (i : I n) := e (Z (index n i).val ω)
  let env (n : ℕ) (ω : Ω) := avg n (fun i => scoreEnvelope (v n ω i) (z n ω i)^4)
  let qhat (n : ℕ) (ω : Ω) (i : I n) := vhat n ω i * (uhat n ω i - θhat n ω * vhat n ω i)
  have hEnvM : Measurable (fun a => scoreEnvelope (V a) (e a)^4) :=
    ((measurable_const.add (continuous_abs.measurable.comp hmV)).add
      (continuous_abs.measurable.comp hme)).pow_const _
  have hEnvW := partialLinear_sample_mean hZ hind hlaw hN index hEnvM hEnv
  have hQW := partialLinear_sample_mean hZ hind hlaw hN index ((hmV.mul hme).pow_const 2) hScore
  have hVW := partialLinear_sample_mean hZ hind hlaw hN index (hmV.pow_const 2) hV
  have hbnd : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, A n ω ≤ 1 → ∀ i,
      |(qhat n ω i)^2 - (v n ω i * z n ω i)^2| ≤ 9 * A n ω * scoreEnvelope (v n ω i) (z n ω i)^4 ∧
      |(vhat n ω i)^2 - (v n ω i)^2| ≤ 9 * A n ω * scoreEnvelope (v n ω i) (z n ω i)^4 := by
    filter_upwards [hfit] with n hn
    filter_upwards [hn] with ω ⟨ha, hθ, hi⟩ ha₁ i
    apply fitted_residual_squares_close ha ha₁ (hi i).1 (hi i).2 hθ
  have hQlim : TendstoInMeasure μ (fun n ω => avg n fun i => (qhat n ω i)^2) atTop
      (fun _ => ∫ ω, (V (Z 0 ω) * e (Z 0 ω))^2 ∂μ) := by
    refine variance_limit_of_envelope (A := A) (E := env)
      (G := fun n ω => avg n fun i => (v n ω i * z n ω i)^2) hA hEnvW hQW ?_
    filter_upwards [hbnd] with n hn
    filter_upwards [hn] with ω hω ha
    exact averaged_error_bound (fun i => (hω ha i).1)
  have hVlim : TendstoInMeasure μ (fun n ω => avg n fun i => (vhat n ω i)^2) atTop
      (fun _ => ∫ ω, (V (Z 0 ω))^2 ∂μ) := by
    refine variance_limit_of_envelope (A := A) (E := env)
      (G := fun n ω => avg n fun i => (v n ω i)^2) hA hEnvW hVW ?_
    filter_upwards [hbnd] with n hn
    filter_upwards [hn] with ω hω ha
    exact averaged_error_bound (fun i => (hω ha i).2)
  let Q (n : ℕ) (ω : Ω) := avg n (fun i => (qhat n ω i)^2)
  let H (n : ℕ) (ω : Ω) := avg n (fun i => (vhat n ω i)^2)
  have hLim : TendstoInMeasure μ (fun n ω => Q n ω / (H n ω)^2) atTop
      (fun _ => (∫ ω, (V (Z 0 ω) * e (Z 0 ω))^2 ∂μ) / (∫ ω, (V (Z 0 ω))^2 ∂μ)^2) :=
    variance_ratio_limit (U := Q) (D := H) hb hQlim hVlim
  have hEq : (fun n ω => partialLinearHC0 (vhat n ω) (uhat n ω) (θhat n ω)) =
      (fun n ω => Q n ω / (H n ω)^2) := rfl
  rw [hEq]
  exact hLim

end Hansen_METRICS.Ch29
