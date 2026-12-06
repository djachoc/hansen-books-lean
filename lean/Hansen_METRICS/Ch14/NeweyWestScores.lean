import Hansen_METRICS.Ch14.NeweyWestMixing

/-! # ECON Theorem 14.34: score windows and uniform second-moment bounds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Hansen_METRICS.Ch14.NeweyWestAux

/-- ECON Theorem 14.34. Intercept and lags of a window. -/
def lagW {p : ℕ} (w : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  Fin.cons 1 (fun i : Fin p => w i.succ)

/-- ECON Theorem 14.34. Score coordinate of a window at a coefficient vector. -/
def gU {p : ℕ} (β : Fin (p + 1) → ℝ) (a : Fin (p + 1)) (w : Fin (p + 1) → ℝ) : ℝ :=
  (w 0 - dotProduct (lagW w) β) * lagW w a

/-- ECON Theorem 14.34. Envelope constant of a coefficient vector. -/
def cbeta {p : ℕ} (β : Fin (p + 1) → ℝ) : ℝ := 1 + ∑ c, |β c|

/-- ECON Theorem 14.34. The envelope constant is at least one. -/
theorem one_le_cbeta {p : ℕ} (β : Fin (p + 1) → ℝ) : 1 ≤ cbeta β := by
  unfold cbeta
  have := Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ) => abs_nonneg (β c))
  linarith

/-- ECON Theorem 14.34. Regressor coordinates are bounded by the envelope. -/
theorem abs_lagW_le {p : ℕ} (w : Fin (p + 1) → ℝ) (c : Fin (p + 1)) :
    |lagW w c| ≤ envH w := by
  refine Fin.cases ?_ (fun i => ?_) c
  · have h : lagW w 0 = 1 := rfl
    rw [h, abs_one]
    exact one_le_envH w
  · have h : lagW w i.succ = w i.succ := rfl
    rw [h]
    exact abs_le_envH w i.succ

/-- ECON Theorem 14.34. Projection residuals are bounded by the envelope. -/
theorem abs_resid_le {p : ℕ} (β : Fin (p + 1) → ℝ) (w : Fin (p + 1) → ℝ) :
    |w 0 - dotProduct (lagW w) β| ≤ cbeta β * envH w := by
  have h1 : |dotProduct (lagW w) β| ≤ (∑ c, |β c|) * envH w := by
    unfold dotProduct
    calc |∑ c, lagW w c * β c| ≤ ∑ c, |lagW w c * β c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, envH w * |β c| := Finset.sum_le_sum fun c _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_lagW_le w c) (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have h2 := abs_le_envH w 0
  calc _ ≤ |w 0| + |dotProduct (lagW w) β| := abs_sub _ _
    _ ≤ envH w + (∑ c, |β c|) * envH w := add_le_add h2 h1
    _ = _ := by unfold cbeta; ring

/-- ECON Theorem 14.34. Score coordinates are bounded by the squared envelope. -/
theorem abs_gU_le {p : ℕ} (β : Fin (p + 1) → ℝ) (a : Fin (p + 1)) (w : Fin (p + 1) → ℝ) :
    |gU β a w| ≤ cbeta β * envH w ^ 2 := by
  unfold gU
  rw [abs_mul]
  have h1 := one_le_cbeta β
  have h2 := one_le_envH w
  calc _ ≤ (cbeta β * envH w) * envH w :=
        mul_le_mul (abs_resid_le β w) (abs_lagW_le w a) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- ECON Theorem 14.34. Products of two regressor coordinates are bounded by the
squared envelope. -/
theorem abs_lagW_mul_le {p : ℕ} (w : Fin (p + 1) → ℝ) (a b : Fin (p + 1)) :
    |lagW w a * lagW w b| ≤ 1 * envH w ^ 2 := by
  rw [abs_mul, one_mul, sq]
  exact mul_le_mul (abs_lagW_le w a) (abs_lagW_le w b) (abs_nonneg _)
    (by linarith [one_le_envH w])

/-- ECON Theorem 14.34. The regressor map of a window is continuous. -/
theorem continuous_lagW {p : ℕ} : Continuous (lagW (p := p)) :=
  continuous_pi fun j => Fin.cases continuous_const (fun _ => continuous_apply _) j

/-- ECON Theorem 14.34. Score coordinates are continuous in the window. -/
theorem continuous_gU {p : ℕ} (β : Fin (p + 1) → ℝ) (a : Fin (p + 1)) :
    Continuous (gU β a) := by
  unfold gU
  exact ((continuous_apply 0).sub (continuous_lagW.dotProduct continuous_const)).mul
    ((continuous_apply a).comp continuous_lagW)

/-- ECON Theorem 14.34. A squared-envelope bound gives a doubled fourth-power
envelope bound. -/
theorem single_env_bound {p : ℕ} {c1 x : ℝ} (hc1 : 1 ≤ c1) {w : Fin (p + 1) → ℝ}
    (h : |x| ≤ c1 * envH w ^ 2) : |x| ≤ c1 ^ 2 * (env w + env w) := by
  have hH := one_le_envH w
  have hH2 : envH w ^ 2 ≤ envH w ^ 4 := by
    have h1 : 1 ≤ envH w ^ 2 := one_le_pow₀ hH
    calc envH w ^ 2 = envH w ^ 2 * 1 := by ring
      _ ≤ envH w ^ 2 * envH w ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = envH w ^ 4 := by ring
  have hc : c1 ≤ c1 ^ 2 := by nlinarith
  unfold env
  calc |x| ≤ c1 * envH w ^ 2 := h
    _ ≤ c1 ^ 2 * envH w ^ 4 := mul_le_mul hc hH2 (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [pow_nonneg (show (0:ℝ) ≤ envH w by linarith) 4]

/-- ECON Theorem 14.34. Product of two squared-envelope bounds. -/
theorem pair_env_bound {p : ℕ} {c1 x y : ℝ} {w w' : Fin (p + 1) → ℝ} (hc0 : 0 ≤ c1)
    (hx : |x| ≤ c1 * envH w ^ 2) (hy : |y| ≤ c1 * envH w' ^ 2) :
    |x * y| ≤ c1 ^ 2 * (env w + env w') := by
  have hH := one_le_envH w
  have hH' := one_le_envH w'
  rw [abs_mul]

  unfold env
  have hsq : envH w ^ 2 * envH w' ^ 2 ≤ envH w ^ 4 + envH w' ^ 4 := by
    nlinarith [sq_nonneg (envH w ^ 2 - envH w' ^ 2), sq_nonneg (envH w), sq_nonneg (envH w')]
  calc |x| * |y| ≤ (c1 * envH w ^ 2) * (c1 * envH w' ^ 2) :=
        mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ = c1 ^ 2 * (envH w ^ 2 * envH w' ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- ECON Theorem 14.34. Uniform norm constant for the covariance bounds. -/
def nwConst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ) (p : ℕ) (r c1 : ℝ) :
    ℝ := 2 * c1 ^ 2 * lpNorm (fun ω => env (win Y p 0 ω)) (ENNReal.ofReal (r / 4)) P

/-- ECON Theorem 14.34. The uniform norm constant is nonnegative. -/
theorem nwConst_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ)
    (p : ℕ) (r c1 : ℝ) : 0 ≤ nwConst P Y p r c1 := by
  unfold nwConst
  have : 0 ≤ lpNorm (fun ω => env (win Y p 0 ω)) (ENNReal.ofReal (r / 4)) P := lpNorm_nonneg
  positivity
/-- ECON Theorem 14.34. Mean-zero window functions: the cross moment is the
covariance. -/
theorem integral_mul_eq_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P)
    (hF0 : ∫ ω, F ω ∂P = 0) :
    ∫ ω, F ω * G ω ∂P = cov[F, G; P] := by
  rw [covariance_eq_sub hF hG]
  change _ = (∫ ω, F ω * G ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P)
  rw [hF0, zero_mul, sub_zero]
section Covariances

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) {r : ℝ}
  (hr : 8 < r) (hMom : MemLp (Y 0) (ENNReal.ofReal r) P) (p : ℕ)

include hY hS hr hMom


/-- ECON Theorem 14.34. Enveloped functions are square integrable. -/
theorem memLp_two_of_env {c1 : ℝ} {F : Ω → ℝ} (hFm : AEStronglyMeasurable F P) {s1 s2 : ℤ}
    (hFb : ∀ ω, |F ω| ≤ c1 ^ 2 * (env (win Y p s1 ω) + env (win Y p s2 ω))) :
    MemLp F 2 P := by
  have h := (memLp_lpNorm_le_env hY hS hr hMom p (sq_nonneg c1) hFm hFb).1
  refine h.mono_exponent ?_
  have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [this]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- ECON Theorem 14.34. Covariance bound for functions of two single windows. -/
theorem abs_cov_single_le {φ ψ : (Fin (p + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) {c1 : ℝ} (hφb : ∀ w, |φ w| ≤ c1 ^ 2 * (env w + env w))
    (hψb : ∀ w, |ψ w| ≤ c1 ^ 2 * (env w + env w)) (i j : ℤ) :
    |cov[fun ω => φ (win Y p i ω), fun ω => ψ (win Y p j ω); P]| ≤
      8 * nwConst P Y p r c1 ^ 2 * gapZ P Y p (1 - 8 / r) (j - i) := by
  unfold nwConst gapZ
  rcases le_total i j with hij | hji
  · have hg : (i + ((j - i).natAbs : ℤ) - p) = j - p := by
      rw [Int.natAbs_of_nonneg (by omega)]
      ring
    have hG : Measurable[futureSigma Y (i + ((j - i).natAbs : ℤ) - p)]
        (fun ω => ψ (win Y p j ω)) := by
      rw [hg]
      exact hψ.comp (measurable_win_future Y p j)
    exact abs_cov_le_env hY hS hr hMom p (sq_nonneg c1)
      (hφ.comp (measurable_win_past Y p i)) hG
      (fun ω => hφb _) (fun ω => hψb _)
  · have hg : (j + ((j - i).natAbs : ℤ) - p) = i - p := by
      rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      ring
    have hG : Measurable[futureSigma Y (j + ((j - i).natAbs : ℤ) - p)]
        (fun ω => φ (win Y p i ω)) := by
      rw [hg]
      exact hφ.comp (measurable_win_future Y p i)
    rw [covariance_comm]
    exact abs_cov_le_env hY hS hr hMom p (sq_nonneg c1)
      (hψ.comp (measurable_win_past Y p j)) hG
      (fun ω => hψb _) (fun ω => hφb _)


/-- ECON Theorem 14.34. Core one-sided covariance bound for lag products. -/
theorem cov_lagProd_le_core {φ ψ : (Fin (p + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) {c1 : ℝ} (hc1 : 1 ≤ c1) (hφb : ∀ w, |φ w| ≤ c1 * envH w ^ 2)
    (hψb : ∀ w, |ψ w| ≤ c1 * envH w ^ 2)
    (hφ0 : ∀ t, ∫ ω, φ (win Y p t ω) ∂P = 0) (hψ0 : ∀ t, ∫ ω, ψ (win Y p t ω) ∂P = 0)
    (L : ℕ) {x x' y y' : ℤ} (hx : x' = x + L) (hy : y' = y + L) (hxy : x ≤ y) :
    cov[fun ω => φ (win Y p x ω) * ψ (win Y p x' ω),
        fun ω => φ (win Y p y ω) * ψ (win Y p y' ω); P] ≤
      (8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4) *
        (gapZ P Y p (1 - 8 / r) (y - x - L) + gapZ P Y p (1 - 8 / r) (y - x)) := by
  set N := nwConst P Y p r c1
  have hN : 0 ≤ N := nwConst_nonneg P Y p r c1
  have hA0 (k : ℤ) : 0 ≤ gapZ P Y p (1 - 8 / r) k := gapA_nonneg _ _ _ _ _
  have hθ : 0 ≤ 1 - 8 / r := by
    have : 8 / r < 1 := (div_lt_one (by linarith)).mpr hr
    linarith
  have hA1 (k : ℤ) : gapZ P Y p (1 - 8 / r) k ≤ 1 := gapA_le_one _ _ _ hθ _
  have hWm (t : ℤ) := measurable_win hY p t
  have hc0 : (0 : ℝ) ≤ 8 * N ^ 2 := by positivity
  have hc0' : (0 : ℝ) ≤ 64 * N ^ 4 := by positivity
  by_cases hkL : (L : ℤ) ≤ y - x
  · -- the middle gap separates the two lag products
    have hg : (x' + ((y - x - L).natAbs : ℤ) - p) = y - p := by
      rw [Int.natAbs_of_nonneg (by omega)]
      omega
    have hF : Measurable[pastSigma Y x'] (fun ω => φ (win Y p x ω) * ψ (win Y p x' ω)) :=
      ((hφ.comp (measurable_win_past Y p x)).mono (pastSigma_mono Y (by omega)) le_rfl).mul
        (hψ.comp (measurable_win_past Y p x'))
    have hG : Measurable[futureSigma Y (x' + ((y - x - L).natAbs : ℤ) - p)]
        (fun ω => φ (win Y p y ω) * ψ (win Y p y' ω)) := by
      rw [hg]
      exact (hφ.comp (measurable_win_future Y p y)).mul
        ((hψ.comp (measurable_win_future Y p y')).mono (futureSigma_anti Y (by omega)) le_rfl)
    have h := abs_cov_le_env hY hS hr hMom p (sq_nonneg c1) hF hG
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hψb _)) (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hψb _))
    have h' : cov[fun ω => φ (win Y p x ω) * ψ (win Y p x' ω),
        fun ω => φ (win Y p y ω) * ψ (win Y p y' ω); P] ≤
        8 * N ^ 2 * gapZ P Y p (1 - 8 / r) (y - x - L) := (le_abs_self _).trans h
    nlinarith [hA0 (y - x - L), hA0 (y - x)]
  · push Not at hkL
    let Zx := fun ω => φ (win Y p x ω) * ψ (win Y p x' ω)
    let Zy := fun ω => φ (win Y p y ω) * ψ (win Y p y' ω)
    let Fp := fun ω => φ (win Y p x ω) * φ (win Y p y ω)
    let Gf := fun ω => ψ (win Y p x' ω) * ψ (win Y p y' ω)
    have hZx : MemLp Zx 2 P := memLp_two_of_env hY hS hr hMom p
      ((hφ.comp (hWm x)).mul (hψ.comp (hWm x'))).aestronglyMeasurable
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hψb _))
    have hZy : MemLp Zy 2 P := memLp_two_of_env hY hS hr hMom p
      ((hφ.comp (hWm y)).mul (hψ.comp (hWm y'))).aestronglyMeasurable
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hψb _))
    have hFp : MemLp Fp 2 P := memLp_two_of_env hY hS hr hMom p
      ((hφ.comp (hWm x)).mul (hφ.comp (hWm y))).aestronglyMeasurable
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hφb _))
    have hGf : MemLp Gf 2 P := memLp_two_of_env hY hS hr hMom p
      ((hψ.comp (hWm x')).mul (hψ.comp (hWm y'))).aestronglyMeasurable
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hψb _) (hψb _))
    -- equal means by stationarity
    have hmean : ∫ ω, Zy ω ∂P = ∫ ω, Zx ω ∂P := by
      have h := integral_pair_shift (measurable_win hY p) (strictlyStationary_win hY hS p)
        ((hφ.comp measurable_fst).mul (hψ.comp measurable_snd)) x x' (y - x)
      rw [show x + (y - x) = y by ring, show x' + (y - x) = y' by omega] at h
      exact h
    have hcov : cov[Zx, Zy; P] = ∫ ω, Zx ω * Zy ω ∂P - (∫ ω, Zx ω ∂P) ^ 2 := by
      rw [covariance_eq_sub hZx hZy]
      change (∫ ω, Zx ω * Zy ω ∂P) - (∫ ω, Zx ω ∂P) * (∫ ω, Zy ω ∂P) = _
      rw [hmean]
      ring
    have hprod : ∫ ω, Zx ω * Zy ω ∂P = cov[Fp, Gf; P] + (∫ ω, Fp ω ∂P) * (∫ ω, Gf ω ∂P) := by
      rw [covariance_eq_sub hFp hGf]
      change _ = (∫ ω, Fp ω * Gf ω ∂P) - (∫ ω, Fp ω ∂P) * (∫ ω, Gf ω ∂P) +
        (∫ ω, Fp ω ∂P) * (∫ ω, Gf ω ∂P)
      rw [sub_add_cancel]
      congr 1
      funext ω
      simp only [Zx, Zy, Fp, Gf]
      ring
    -- middle-gap covariance
    have hg : (y + ((y - x - L).natAbs : ℤ) - p) = x' - p := by
      rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      omega
    have hFpm : Measurable[pastSigma Y y] Fp :=
      ((hφ.comp (measurable_win_past Y p x)).mono (pastSigma_mono Y hxy) le_rfl).mul
        (hφ.comp (measurable_win_past Y p y))
    have hGfm : Measurable[futureSigma Y (y + ((y - x - L).natAbs : ℤ) - p)] Gf := by
      rw [hg]
      exact (hψ.comp (measurable_win_future Y p x')).mul
        ((hψ.comp (measurable_win_future Y p y')).mono (futureSigma_anti Y (by omega)) le_rfl)
    have hmid := abs_cov_le_env hY hS hr hMom p (sq_nonneg c1) hFpm hGfm
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hφb _)) (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hψb _) (hψb _))
    -- the lag-k means
    have hφm (t : ℤ) : MemLp (fun ω => φ (win Y p t ω)) 2 P :=
      memLp_two_of_env hY hS hr hMom p (hφ.comp (hWm t)).aestronglyMeasurable
        (fun ω => single_env_bound hc1 (hφb _)) (s1 := t) (s2 := t)
    have hψm (t : ℤ) : MemLp (fun ω => ψ (win Y p t ω)) 2 P :=
      memLp_two_of_env hY hS hr hMom p (hψ.comp (hWm t)).aestronglyMeasurable
        (fun ω => single_env_bound hc1 (hψb _)) (s1 := t) (s2 := t)
    have hEF : |∫ ω, Fp ω ∂P| ≤ 8 * N ^ 2 * gapZ P Y p (1 - 8 / r) (y - x) := by
      have h := integral_mul_eq_cov (hφm x) (hφm y) (hφ0 x)
      change |∫ ω, φ (win Y p x ω) * φ (win Y p y ω) ∂P| ≤ _
      rw [h]
      exact abs_cov_single_le hY hS hr hMom p hφ hφ (fun w => single_env_bound hc1 (hφb w))
        (fun w => single_env_bound hc1 (hφb w)) x y
    have hEG : |∫ ω, Gf ω ∂P| ≤ 8 * N ^ 2 := by
      have h := integral_mul_eq_cov (hψm x') (hψm y') (hψ0 x')
      change |∫ ω, ψ (win Y p x' ω) * ψ (win Y p y' ω) ∂P| ≤ _
      rw [h]
      refine (abs_cov_single_le hY hS hr hMom p hψ hψ (fun w => single_env_bound hc1 (hψb w))
        (fun w => single_env_bound hc1 (hψb w)) x' y').trans ?_
      have := hA1 (y' - x')
      nlinarith
    have hprodle : (∫ ω, Fp ω ∂P) * (∫ ω, Gf ω ∂P) ≤
        64 * N ^ 4 * gapZ P Y p (1 - 8 / r) (y - x) := by
      calc _ ≤ |(∫ ω, Fp ω ∂P) * (∫ ω, Gf ω ∂P)| := le_abs_self _
        _ = |∫ ω, Fp ω ∂P| * |∫ ω, Gf ω ∂P| := abs_mul _ _
        _ ≤ (8 * N ^ 2 * gapZ P Y p (1 - 8 / r) (y - x)) * (8 * N ^ 2) :=
          mul_le_mul hEF hEG (abs_nonneg _) (mul_nonneg (by positivity) (hA0 _))
        _ = _ := by ring
    have hmid' : cov[Fp, Gf; P] ≤ 8 * N ^ 2 * gapZ P Y p (1 - 8 / r) (y - x - L) :=
      (le_abs_self _).trans hmid
    change cov[Zx, Zy; P] ≤ _
    rw [hcov, hprod]
    nlinarith [sq_nonneg (∫ ω, Zx ω ∂P), hA0 (y - x - L), hA0 (y - x)]

/-- ECON Theorem 14.34. Two-sided covariance bound for lag products. -/
theorem cov_lagProd_le {φ ψ : (Fin (p + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) {c1 : ℝ} (hc1 : 1 ≤ c1) (hφb : ∀ w, |φ w| ≤ c1 * envH w ^ 2)
    (hψb : ∀ w, |ψ w| ≤ c1 * envH w ^ 2)
    (hφ0 : ∀ t, ∫ ω, φ (win Y p t ω) ∂P = 0) (hψ0 : ∀ t, ∫ ω, ψ (win Y p t ω) ∂P = 0)
    (L : ℕ) {x x' y y' : ℤ} (hx : x' = x + L) (hy : y' = y + L) :
    cov[fun ω => φ (win Y p x ω) * ψ (win Y p x' ω),
        fun ω => φ (win Y p y ω) * ψ (win Y p y' ω); P] ≤
      (8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4) *
        (gapZ P Y p (1 - 8 / r) (y - x - L) + gapZ P Y p (1 - 8 / r) (y - x + L) +
          gapZ P Y p (1 - 8 / r) (y - x)) := by
  have hN := nwConst_nonneg P Y p r c1
  have hc : 0 ≤ 8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4 := by positivity
  have hA0 (k : ℤ) : 0 ≤ gapZ P Y p (1 - 8 / r) k := gapA_nonneg _ _ _ _ _
  rcases le_total x y with hxy | hyx
  · have h := cov_lagProd_le_core hY hS hr hMom p hφ hψ hc1 hφb hψb hφ0 hψ0 L hx hy hxy
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith [hA0 (y - x + L)]
  · rw [covariance_comm]
    have h := cov_lagProd_le_core hY hS hr hMom p hφ hψ hc1 hφb hψb hφ0 hψ0 L hy hx hyx
    have e1 : gapZ P Y p (1 - 8 / r) (x - y - L) = gapZ P Y p (1 - 8 / r) (y - x + L) := by
      unfold gapZ
      rw [show x - y - (L : ℤ) = -(y - x + L) by ring, Int.natAbs_neg]
    have e2 : gapZ P Y p (1 - 8 / r) (x - y) = gapZ P Y p (1 - 8 / r) (y - x) := by
      unfold gapZ
      rw [show x - y = -(y - x) by ring, Int.natAbs_neg]
    rw [e1, e2] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith [hA0 (y - x - L)]

/-- ECON Theorem 14.34. Second-moment bound for centered sums of a single-window
function. -/
theorem integral_sq_single_sum_le
    (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r)))
    {φ : (Fin (p + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    {c1 : ℝ} (hφb : ∀ w, |φ w| ≤ c1 ^ 2 * (env w + env w)) (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, (φ (win Y p i ω) - ∫ ω', φ (win Y p i ω') ∂P)) ^ 2 ∂P ≤
      s.card * (8 * nwConst P Y p r c1 ^ 2 * ∑' k, gapZ P Y p (1 - 8 / r) k) := by
  have hsum := summable_gapZ (P := P) (Y := Y) p hr hMix
  have hZ (i : ℕ) : MemLp (fun ω => φ (win Y p i ω)) 2 P :=
    memLp_two_of_env hY hS hr hMom p (hφ.comp (measurable_win hY p i)).aestronglyMeasurable
      (fun ω => hφb _)
  have hcov : ∀ i ∈ s, ∀ j ∈ s, cov[fun ω => φ (win Y p (i : ℤ) ω),
      fun ω => φ (win Y p (j : ℤ) ω); P] ≤
      8 * nwConst P Y p r c1 ^ 2 * gapZ P Y p (1 - 8 / r) ((j : ℤ) - i) :=
    fun i _ j _ => (le_abs_self _).trans (abs_cov_single_le hY hS hr hMom p hφ hφ hφb hφb i j)
  have hA0 (k : ℤ) : 0 ≤ gapZ P Y p (1 - 8 / r) k := gapA_nonneg _ _ _ _ _
  have hN : 0 ≤ 8 * nwConst P Y p r c1 ^ 2 := by positivity
  generalize gapZ P Y p (1 - 8 / r) = A at hsum hcov hA0 ⊢
  have hB0 : ∀ k, 0 ≤ 8 * nwConst P Y p r c1 ^ 2 * A k := fun k => mul_nonneg hN (hA0 k)
  have h := integral_sq_centered_sum_le hZ s hB0 (hsum.mul_left _) hcov
  rw [tsum_mul_left] at h
  exact h

/-- ECON Theorem 14.34. Second-moment bound, uniform in the lag, for centered
sums of lag products of mean-zero window functions. -/
theorem integral_sq_lagProd_sum_le
    (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r)))
    {φ ψ : (Fin (p + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) {c1 : ℝ} (hc1 : 1 ≤ c1) (hφb : ∀ w, |φ w| ≤ c1 * envH w ^ 2)
    (hψb : ∀ w, |ψ w| ≤ c1 * envH w ^ 2)
    (hφ0 : ∀ t, ∫ ω, φ (win Y p t ω) ∂P = 0) (hψ0 : ∀ t, ∫ ω, ψ (win Y p t ω) ∂P = 0)
    (L : ℕ) (e : ℤ) (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, (φ (win Y p ((i : ℤ) + e) ω) * ψ (win Y p ((i : ℤ) + e + L) ω) -
        ∫ ω', φ (win Y p ((i : ℤ) + e) ω') * ψ (win Y p ((i : ℤ) + e + L) ω') ∂P)) ^ 2 ∂P ≤
      s.card * (3 * ((8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4) *
        ∑' k, gapZ P Y p (1 - 8 / r) k)) := by
  have hc : 0 ≤ 8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4 := by positivity
  have hsum := summable_gapZ (P := P) (Y := Y) p hr hMix
  have hA0 (k : ℤ) : 0 ≤ gapZ P Y p (1 - 8 / r) k := gapA_nonneg _ _ _ _ _
  have hWm (t : ℤ) := measurable_win hY p t
  have hZ (i : ℕ) : MemLp (fun ω => φ (win Y p ((i : ℤ) + e) ω) *
      ψ (win Y p ((i : ℤ) + e + L) ω)) 2 P :=
    memLp_two_of_env hY hS hr hMom p
      ((hφ.comp (hWm _)).mul (hψ.comp (hWm _))).aestronglyMeasurable
      (fun ω => pair_env_bound (le_trans zero_le_one hc1) (hφb _) (hψb _))
  have hcov : ∀ i ∈ s, ∀ j ∈ s, cov[fun ω => φ (win Y p ((i : ℤ) + e) ω) *
      ψ (win Y p ((i : ℤ) + e + L) ω), fun ω => φ (win Y p ((j : ℤ) + e) ω) *
      ψ (win Y p ((j : ℤ) + e + L) ω); P] ≤
      (8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4) *
        (gapZ P Y p (1 - 8 / r) (((j : ℤ) - i) - L) +
          gapZ P Y p (1 - 8 / r) (((j : ℤ) - i) + L) + gapZ P Y p (1 - 8 / r) ((j : ℤ) - i)) := by
    intro i _ j _
    have h1 := cov_lagProd_le hY hS hr hMom p hφ hψ hc1 hφb hψb hφ0 hψ0 L
      (x := (i : ℤ) + e) (x' := (i : ℤ) + e + L) (y := (j : ℤ) + e)
      (y' := (j : ℤ) + e + L) rfl rfl
    rw [show (j : ℤ) + e - ((i : ℤ) + e) = (j : ℤ) - i by ring] at h1
    exact h1
  generalize 8 * nwConst P Y p r c1 ^ 2 + 64 * nwConst P Y p r c1 ^ 4 = c at hc hcov ⊢
  generalize gapZ P Y p (1 - 8 / r) = A at hsum hcov hA0 ⊢
  have hs1 : Summable (fun k : ℤ => A (k - L)) := hsum.comp_injective sub_left_injective
  have hs2 : Summable (fun k : ℤ => A (k + L)) := hsum.comp_injective (add_left_injective _)
  have ht1 : ∑' k : ℤ, A (k - L) = ∑' k, A k := by
    have h := (Equiv.subRight (L : ℤ)).tsum_eq A
    simpa only [Equiv.subRight_apply] using h
  have ht2 : ∑' k : ℤ, A (k + L) = ∑' k, A k := by
    have h := (Equiv.addRight (L : ℤ)).tsum_eq A
    simpa only [Equiv.coe_addRight] using h
  have hB0 : ∀ k, 0 ≤ c * (A (k - L) + A (k + L) + A k) :=
    fun k => mul_nonneg hc (by linarith [hA0 (k - L), hA0 (k + L), hA0 k])
  have h := integral_sq_centered_sum_le hZ s hB0 (((hs1.add hs2).add hsum).mul_left c) hcov
  rw [tsum_mul_left, (hs1.add hs2).tsum_add hsum, hs1.tsum_add hs2, ht1, ht2] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end Covariances

end Hansen_METRICS.Ch14.NeweyWestAux