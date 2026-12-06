import Hansen_METRICS.Ch14.NeweyWestAux

/-! # ECON Theorem 14.34: mixing covariance bounds for score windows -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Hansen_METRICS.Ch14.NeweyWestAux

/-- ECON Theorem 14.34. The window of the current and `p` previous observations. -/
def win {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (t : ℤ) (ω : Ω) : Fin (p + 1) → ℝ :=
  fun c => Y (t - ((c : ℕ) : ℤ)) ω

/-- ECON Theorem 14.34. Linear envelope of a window. -/
def envH {p : ℕ} (w : Fin (p + 1) → ℝ) : ℝ := 1 + ∑ c, |w c|

/-- ECON Theorem 14.34. Fourth-power envelope of a window. -/
def env {p : ℕ} (w : Fin (p + 1) → ℝ) : ℝ := envH w ^ 4

/-- ECON Theorem 14.34. The linear envelope is at least one. -/
theorem one_le_envH {p : ℕ} (w : Fin (p + 1) → ℝ) : 1 ≤ envH w := by
  unfold envH
  have := Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ) => abs_nonneg (w c))
  linarith

/-- ECON Theorem 14.34. Each window coordinate is bounded by the envelope. -/
theorem abs_le_envH {p : ℕ} (w : Fin (p + 1) → ℝ) (c : Fin (p + 1)) : |w c| ≤ envH w := by
  unfold envH
  have := Finset.single_le_sum (fun c (_ : c ∈ Finset.univ) => abs_nonneg (w c))
    (Finset.mem_univ c)
  linarith

/-- ECON Theorem 14.34. The envelope is nonnegative. -/
theorem env_nonneg {p : ℕ} (w : Fin (p + 1) → ℝ) : 0 ≤ env w := by
  unfold env
  have := one_le_envH w
  positivity

/-- ECON Theorem 14.34. Measurability of the linear envelope. -/
theorem measurable_envH {p : ℕ} : Measurable (envH (p := p)) := by
  unfold envH
  exact measurable_const.add (Finset.measurable_sum _ fun c _ => (measurable_pi_apply c).abs)

/-- ECON Theorem 14.34. Measurability of the fourth-power envelope. -/
theorem measurable_env {p : ℕ} : Measurable (env (p := p)) := by
  unfold env
  exact measurable_envH.pow_const 4

/-- ECON Theorem 14.34. Future sigma algebras decrease with the starting date. -/
theorem futureSigma_anti {Ω E : Type*} [MeasurableSpace E] (Y : ℤ → Ω → E) {s t : ℤ}
    (h : s ≤ t) : futureSigma Y t ≤ futureSigma Y s := by
  apply iSup_le
  intro u
  exact (futureSigma_measurable (Y := Y) (h.trans u.2)).comap_le

/-- ECON Theorem 14.34. The window at date `t` is measurable for the past at `t`. -/
theorem measurable_win_past {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (t : ℤ) :
    Measurable[pastSigma Y t] (win Y p t) := by
  let _ : MeasurableSpace Ω := pastSigma Y t
  exact measurable_pi_iff.mpr fun c =>
    pastSigma_measurable (Y := Y) (show t - ((c : ℕ) : ℤ) ≤ t by omega)

/-- ECON Theorem 14.34. The window at date `t` is measurable for the future
from `t - p`. -/
theorem measurable_win_future {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (t : ℤ) :
    Measurable[futureSigma Y (t - p)] (win Y p t) := by
  let _ : MeasurableSpace Ω := futureSigma Y (t - p)
  exact measurable_pi_iff.mpr fun c =>
    futureSigma_measurable (Y := Y) (show t - (p : ℤ) ≤ t - ((c : ℕ) : ℤ) by
      have := c.isLt
      omega)

/-- ECON Theorem 14.34. Measurability of the window. -/
theorem measurable_win {Ω : Type*} [MeasurableSpace Ω] {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (p : ℕ) (t : ℤ) : Measurable (win Y p t) :=
  measurable_pi_iff.mpr fun _ => hY _

/-- ECON Theorem 14.34. The window process is strictly stationary. -/
theorem strictlyStationary_win {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) (p : ℕ) :
    StrictlyStationary P (win Y p) := by
  let φ : (ℕ → ℝ) → (Fin (p + 1) → ℝ) := fun y c => y c
  have hφ : Measurable φ := measurable_pi_iff.mpr fun c => measurable_pi_apply _
  exact theorem_14_2 hY hS hφ

/-- ECON Theorem 14.34. Integrals of functions of two dates of a strictly
stationary process are invariant under a common time shift. -/
theorem integral_pair_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {V : ℤ → Ω → E} (hV : ∀ t, Measurable (V t))
    (hS : StrictlyStationary P V) {F : E × E → ℝ} (hF : Measurable F) (s t j : ℤ) :
    ∫ ω, F (V (s + j) ω, V (t + j) ω) ∂P = ∫ ω, F (V s ω, V t ω) ∂P := by
  have hPath : Measurable (fun ω u => V u ω) := measurable_pi_iff.mpr hV
  have hΦ (a b : ℤ) : Measurable (fun y : ℤ → E => F (y a, y b)) :=
    hF.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have hmap (a b : ℤ) :
      ∫ ω, F (V a ω, V b ω) ∂P = ∫ y, F (y a, y b) ∂(processLaw P V) := by
    unfold processLaw
    rw [integral_map hPath.aemeasurable (hΦ a b).aestronglyMeasurable]
  have hshift := strictlyStationary_shiftBy hS j
  rw [hmap, hmap]
  have h1 : ∫ y, F (y (s + j), y (t + j)) ∂(processLaw P V) =
      ∫ y, F (y s, y t) ∂((processLaw P V).map (timeShiftBy j)) := by
    rw [integral_map hshift.measurable.aemeasurable (hΦ s t).aestronglyMeasurable]
    rfl
  rw [h1, hshift.map_eq]

/-- ECON Theorem 14.34. The strong mixing coefficient is at most one. -/
theorem alphaMix_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℤ → Ω → E) (l : ℕ) :
    alphaMix P Y l ≤ 1 := by
  unfold alphaMix
  refine Real.sSup_le ?_ zero_le_one
  rintro z ⟨t, A, B, -, -, rfl⟩
  have h₀ : 0 ≤ P.real (A ∩ B) := measureReal_nonneg
  have h₁ : P.real (A ∩ B) ≤ 1 := measureReal_le_one
  have hA₀ : 0 ≤ P.real A := measureReal_nonneg
  have hB₀ : 0 ≤ P.real B := measureReal_nonneg
  have hA₁ : P.real A ≤ 1 := measureReal_le_one
  have hB₁ : P.real B ≤ 1 := measureReal_le_one
  have h₂ : 0 ≤ P.real A * P.real B := mul_nonneg hA₀ hB₀
  have h₃ : P.real A * P.real B ≤ 1 := by nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- ECON Theorem 14.34. Mixing weight for window covariances at date gap `g`. -/
def gapA {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (Y : ℤ → Ω → E) (p : ℕ) (θ : ℝ) (g : ℕ) : ℝ :=
  if g ≤ p then 1 else alphaMix P Y (g - p) ^ θ

/-- ECON Theorem 14.34. The mixing weights are nonnegative. -/
theorem gapA_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℤ → Ω → E) (p : ℕ) (θ : ℝ) (g : ℕ) :
    0 ≤ gapA P Y p θ g := by
  unfold gapA
  split_ifs
  · norm_num
  · exact Real.rpow_nonneg (alphaMix_nonneg _ _ _) _

/-- ECON Theorem 14.34. The mixing weights are at most one. -/
theorem gapA_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℤ → Ω → E) (p : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (g : ℕ) :
    gapA P Y p θ g ≤ 1 := by
  unfold gapA
  split_ifs
  · exact le_rfl
  · exact Real.rpow_le_one (alphaMix_nonneg _ _ _) (alphaMix_le_one _ _ _) hθ

/-- ECON Theorem 14.34. The mixing weights are summable. -/
theorem summable_gapA {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (p : ℕ) {r : ℝ} (hr : 8 < r)
    (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r))) :
    Summable (gapA P Y p (1 - 8 / r)) := by
  have hr0 : 0 < r := by linarith
  have h4 : 4 / r < 1 / 2 := by
    rw [div_lt_div_iff₀ hr0 (by norm_num)]
    linarith
  apply (summable_nat_add_iff (p + 1)).mp
  refine hMix.of_nonneg_of_le (fun g => gapA_nonneg _ _ _ _ _) (fun g => ?_)
  have h8 : 8 / r = 2 * (4 / r) := by ring
  unfold gapA
  split_ifs with hg
  · omega
  rw [show g + (p + 1) - p = g + 1 by omega]
  exact Real.rpow_le_rpow_of_exponent_ge' (alphaMix_nonneg _ _ _) (alphaMix_le_one _ _ _)
    (by linarith) (by linarith)

/-- ECON Theorem 14.34. Two-sided version of the mixing weights. -/
def gapZ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (Y : ℤ → Ω → E) (p : ℕ) (θ : ℝ) (k : ℤ) : ℝ := gapA P Y p θ k.natAbs

/-- ECON Theorem 14.34. The two-sided mixing weights are summable. -/
theorem summable_gapZ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (p : ℕ) {r : ℝ} (hr : 8 < r)
    (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r))) :
    Summable (gapZ P Y p (1 - 8 / r)) := by
  have h := summable_gapA p hr hMix
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [gapZ, Int.natAbs_natCast] using h
  · simpa only [gapZ, Int.natAbs_neg, Int.natAbs_natCast] using h

/-- ECON Theorem 14.34. Davydov's inequality at a date gap measured on the
score windows. -/
theorem abs_cov_le_gap {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (p : ℕ)
    {F G : Ω → ℝ} {s : ℤ} {g : ℕ}
    (hF : Measurable[pastSigma Y s] F) (hG : Measurable[futureSigma Y (s + g - p)] G)
    {q : ℝ} (hq : 2 < q) (hFq : MemLp F (ENNReal.ofReal q) P)
    (hGq : MemLp G (ENNReal.ofReal q) P) :
    |cov[F, G; P]| ≤ 8 * lpNorm F (ENNReal.ofReal q) P * lpNorm G (ENNReal.ofReal q) P *
      gapA P Y p (1 - 2 / q) g := by
  have hq0 : 0 < q := by linarith
  have h2q : 2 / q < 1 := (div_lt_one hq0).mpr hq
  have hN₁ : 0 ≤ lpNorm F (ENNReal.ofReal q) P := lpNorm_nonneg
  have hN₂ : 0 ≤ lpNorm G (ENNReal.ofReal q) P := lpNorm_nonneg
  unfold gapA
  split_ifs with hg
  · have hD := StatLean.TimeSeries.abs_covariance_le_davydov (m₁ := mΩ) (m₂ := mΩ)
      (mΩ := mΩ) (μ := P) le_rfl le_rfl
      (hF.mono (pastSigma_le hY s) le_rfl) (hG.mono (futureSigma_le hY _) le_rfl)
      (show 1 < q by linarith) (show 1 < q by linarith)
      (by linarith [show 1 / q + 1 / q = 2 / q by ring]) hFq hGq
    rw [toReal_eLpNorm, toReal_eLpNorm] at hD
    have hα0 := StatLean.TimeSeries.alphaMixCoeff_nonneg (m₁ := mΩ) (m₂ := mΩ) (mΩ := mΩ)
      (μ := P)
    have hα1 := StatLean.TimeSeries.alphaMixCoeff_le_one (m₁ := mΩ) (m₂ := mΩ) (mΩ := mΩ)
      (μ := P)
    have hpow : StatLean.TimeSeries.alphaMixCoeff P mΩ mΩ ^ (1 - 1 / q - 1 / q) ≤ 1 :=
      Real.rpow_le_one hα0 hα1 (by linarith [show 1 / q + 1 / q = 2 / q by ring])
    calc _ ≤ _ := hD
      _ ≤ 8 * 1 * lpNorm F (ENNReal.ofReal q) P * lpNorm G (ENNReal.ofReal q) P := by gcongr
      _ = _ := by ring
  · push Not at hg
    have hE : s + (g : ℤ) - (p : ℤ) - ((g - p : ℕ) : ℤ) = s := by omega
    have hF' : Measurable[pastSigma Y (s + g - p - ((g - p : ℕ) : ℤ))] F := by
      rw [hE]
      exact hF
    have h := abs_covariance_le_alphaMix hY hF' hG (show 1 < q by linarith)
      (show 1 < q by linarith) (by linarith [show q⁻¹ + q⁻¹ = 2 / q by ring]) hFq hGq
    rw [show 1 - q⁻¹ - q⁻¹ = 1 - 2 / q by ring] at h
    exact h

/-- ECON Theorem 14.34. The envelope of a window lies in `L^r`. -/
theorem memLp_envH {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) {r : ℝ}
    (hMom : MemLp (Y 0) (ENNReal.ofReal r) P) (p : ℕ) (t : ℤ) :
    MemLp (fun ω => envH (win Y p t ω)) (ENNReal.ofReal r) P := by
  have hYt (s : ℤ) : MemLp (Y s) (ENNReal.ofReal r) P :=
    (strictlyStationary_identDistrib hY hS s).memLp_iff.mpr hMom
  have hs : MemLp (fun ω => ∑ c : Fin (p + 1), |Y (t - ((c : ℕ) : ℤ)) ω|)
      (ENNReal.ofReal r) P :=
    memLp_finsetSum _ (fun c _ => (hYt (t - ((c : ℕ) : ℤ))).abs)
  have h1 := (memLp_const (1 : ℝ)).add hs
  exact h1

/-- ECON Theorem 14.34. The fourth-power envelope lies in `L^(r/4)`. -/
theorem memLp_env {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) {r : ℝ}
    (hMom : MemLp (Y 0) (ENNReal.ofReal r) P) (p : ℕ) (t : ℤ) :
    MemLp (fun ω => env (win Y p t ω)) (ENNReal.ofReal (r / 4)) P := by
  have h := (memLp_envH hY hS hMom p t).norm_rpow_div 4
  have he : ENNReal.ofReal r / 4 = ENNReal.ofReal (r / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [he] at h
  convert h using 2 with ω
  have h1 := one_le_envH (win Y p t ω)
  rw [Real.norm_of_nonneg (by linarith), env]
  norm_num

/-- ECON Theorem 14.34. The envelope norm does not depend on the date. -/
theorem lpNorm_env_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) (p : ℕ)
    (t : ℤ) (q : ℝ≥0∞) :
    lpNorm (fun ω => env (win Y p t ω)) q P = lpNorm (fun ω => env (win Y p 0 ω)) q P := by
  have hid := (strictlyStationary_identDistrib (measurable_win hY p) (strictlyStationary_win hY hS p)
    t).comp (measurable_env (p := p))
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (hid.eLpNorm_eq q)

/-- ECON Theorem 14.34. Functions dominated by two envelopes lie in `L^(r/4)`
with a uniform norm bound. -/
theorem memLp_lpNorm_le_env {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hS : StrictlyStationary P Y) {r : ℝ} (hr : 8 < r) (hMom : MemLp (Y 0) (ENNReal.ofReal r) P)
    (p : ℕ) {K0 : ℝ} (hK0 : 0 ≤ K0) {F : Ω → ℝ} (hFm : AEStronglyMeasurable F P) {s1 s2 : ℤ}
    (hFb : ∀ ω, |F ω| ≤ K0 * (env (win Y p s1 ω) + env (win Y p s2 ω))) :
    MemLp F (ENNReal.ofReal (r / 4)) P ∧ lpNorm F (ENNReal.ofReal (r / 4)) P ≤
      2 * K0 * lpNorm (fun ω => env (win Y p 0 ω)) (ENNReal.ofReal (r / 4)) P := by
  have hE (t : ℤ) := memLp_env hY hS hMom p t
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r / 4) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsum := (hE s1).add (hE s2)
  have hg : MemLp (K0 • ((fun ω => env (win Y p s1 ω)) + fun ω => env (win Y p s2 ω)))
      (ENNReal.ofReal (r / 4)) P := hsum.const_smul K0
  have hgv (ω : Ω) : (K0 • ((fun ω => env (win Y p s1 ω)) + fun ω => env (win Y p s2 ω))) ω =
      K0 * (env (win Y p s1 ω) + env (win Y p s2 ω)) := rfl
  have hFb' (ω : Ω) : ‖F ω‖ ≤
      (K0 • ((fun ω => env (win Y p s1 ω)) + fun ω => env (win Y p s2 ω))) ω := by
    rw [hgv, Real.norm_eq_abs]
    exact hFb ω
  refine ⟨hg.of_le hFm (ae_of_all _ fun ω => (hFb' ω).trans (le_abs_self _)), ?_⟩
  calc lpNorm F (ENNReal.ofReal (r / 4)) P ≤ lpNorm
        (K0 • ((fun ω => env (win Y p s1 ω)) + fun ω => env (win Y p s2 ω)))
        (ENNReal.ofReal (r / 4)) P := lpNorm_mono_real hg hFb'
    _ = ‖K0‖ * lpNorm ((fun ω => env (win Y p s1 ω)) + fun ω => env (win Y p s2 ω))
        (ENNReal.ofReal (r / 4)) P := lpNorm_const_smul _ _ _
    _ ≤ ‖K0‖ * (lpNorm (fun ω => env (win Y p s1 ω)) (ENNReal.ofReal (r / 4)) P +
        lpNorm (fun ω => env (win Y p s2 ω)) (ENNReal.ofReal (r / 4)) P) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_le (hE s1) hp1) (norm_nonneg _)
    _ = _ := by
      rw [lpNorm_env_eq hY hS p s1, lpNorm_env_eq hY hS p s2, Real.norm_of_nonneg hK0]
      ring

/-- ECON Theorem 14.34. Davydov's inequality for enveloped functions of
separated window histories. -/
theorem abs_cov_le_env {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hS : StrictlyStationary P Y) {r : ℝ} (hr : 8 < r) (hMom : MemLp (Y 0) (ENNReal.ofReal r) P)
    (p : ℕ) {K0 : ℝ} (hK0 : 0 ≤ K0) {F G : Ω → ℝ} {s : ℤ} {g : ℕ}
    (hF : Measurable[pastSigma Y s] F) (hG : Measurable[futureSigma Y (s + g - p)] G)
    {s1 s2 s3 s4 : ℤ}
    (hFb : ∀ ω, |F ω| ≤ K0 * (env (win Y p s1 ω) + env (win Y p s2 ω)))
    (hGb : ∀ ω, |G ω| ≤ K0 * (env (win Y p s3 ω) + env (win Y p s4 ω))) :
    |cov[F, G; P]| ≤ 8 * (2 * K0 * lpNorm (fun ω => env (win Y p 0 ω))
      (ENNReal.ofReal (r / 4)) P) ^ 2 * gapA P Y p (1 - 8 / r) g := by
  have hFm : AEStronglyMeasurable F P :=
    (hF.mono (pastSigma_le hY s) le_rfl).aestronglyMeasurable
  have hGm : AEStronglyMeasurable G P :=
    (hG.mono (futureSigma_le hY _) le_rfl).aestronglyMeasurable
  obtain ⟨hFq, hFn⟩ := memLp_lpNorm_le_env hY hS hr hMom p hK0 hFm hFb
  obtain ⟨hGq, hGn⟩ := memLp_lpNorm_le_env hY hS hr hMom p hK0 hGm hGb
  have h := abs_cov_le_gap hY p hF hG (show 2 < r / 4 by linarith) hFq hGq
  rw [show 1 - 2 / (r / 4) = 1 - 8 / r by field_simp; ring] at h
  have hA := gapA_nonneg P Y p (1 - 8 / r) g
  refine h.trans ?_
  have hN₁ : 0 ≤ lpNorm F (ENNReal.ofReal (r / 4)) P := lpNorm_nonneg
  have hN₂ : 0 ≤ lpNorm G (ENNReal.ofReal (r / 4)) P := lpNorm_nonneg
  set N := 2 * K0 * lpNorm (fun ω => env (win Y p 0 ω)) (ENNReal.ofReal (r / 4)) P
  have hN : 0 ≤ N := hN₁.trans hFn
  have hB : lpNorm F (ENNReal.ofReal (r / 4)) P * lpNorm G (ENNReal.ofReal (r / 4)) P ≤ N * N :=
    mul_le_mul hFn hGn hN₂ hN
  calc 8 * lpNorm F (ENNReal.ofReal (r / 4)) P * lpNorm G (ENNReal.ofReal (r / 4)) P *
        gapA P Y p (1 - 8 / r) g
      = (8 * gapA P Y p (1 - 8 / r) g) * (lpNorm F (ENNReal.ofReal (r / 4)) P *
        lpNorm G (ENNReal.ofReal (r / 4)) P) := by ring
    _ ≤ (8 * gapA P Y p (1 - 8 / r) g) * (N * N) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

end Hansen_METRICS.Ch14.NeweyWestAux
