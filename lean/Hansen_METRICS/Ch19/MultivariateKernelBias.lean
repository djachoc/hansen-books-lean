import Hansen_METRICS.Ch19.MultivariateKernelAux

/-! Local little-o calculus and the bias expansions of the multivariate product-kernel
Nadaraya-Watson and local linear estimators. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch19

section LocalOrder

variable {E : Type*} [NormedAddCommGroup E]

/-- ECON Proposition 19.1. A function of the displacement that is `o(‖w‖²)` at zero. -/
def LocO2 (g : E → ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ w : E, ‖w‖ < δ → |g w| ≤ ε * ‖w‖ ^ 2

/-- ECON Proposition 19.1. A function of the displacement that is `o(‖w‖)` at zero. -/
def LocO1 (g : E → ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ w : E, ‖w‖ < δ → |g w| ≤ ε * ‖w‖

/-- ECON Proposition 19.1. A function of the displacement that is `o(1)` at zero. -/
def LocSmall (g : E → ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ w : E, ‖w‖ < δ → |g w| ≤ ε

theorem LocO2.add {g₁ g₂ : E → ℝ} (h₁ : LocO2 g₁) (h₂ : LocO2 g₂) :
    LocO2 (fun w => g₁ w + g₂ w) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁ (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂ (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
  have a := hb₁ w (hw.trans_le (min_le_left _ _))
  have b := hb₂ w (hw.trans_le (min_le_right _ _))
  calc |g₁ w + g₂ w| ≤ |g₁ w| + |g₂ w| := abs_add_le _ _
    _ ≤ ε / 2 * ‖w‖ ^ 2 + ε / 2 * ‖w‖ ^ 2 := add_le_add a b
    _ = ε * ‖w‖ ^ 2 := by ring

theorem LocO2.congr {g₁ g₂ : E → ℝ} (h₁ : LocO2 g₁) (h : ∀ w, g₁ w = g₂ w) : LocO2 g₂ := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h₁ ε hε
  exact ⟨δ, hδ, fun w hw => (h w) ▸ hb w hw⟩

theorem LocO2.mul_bdd {g a : E → ℝ} (hg : LocO2 g) {C δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (ha : ∀ w : E, ‖w‖ < δ₀ → |a w| ≤ C) : LocO2 (fun w => g w * a w) := by
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨δ, hδ, hb⟩ := hg (ε / (|C| + 1)) (by positivity)
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun w hw => ?_⟩
  have h1 := hb w (hw.trans_le (min_le_left _ _))
  have h2 := (ha w (hw.trans_le (min_le_right _ _))).trans (le_abs_self C)
  rw [abs_mul]
  calc |g w| * |a w| ≤ (ε / (|C| + 1) * ‖w‖ ^ 2) * (|C| + 1) :=
        mul_le_mul h1 (by linarith) (abs_nonneg _) (by positivity)
    _ = ε * ‖w‖ ^ 2 := by field_simp

theorem LocO2.of_lin_mul {g a : E → ℝ} (hg : LocO1 g) {C : ℝ}
    (ha : ∀ w : E, |a w| ≤ C * ‖w‖) : LocO2 (fun w => a w * g w) := by
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨δ, hδ, hb⟩ := hg (ε / (|C| + 1)) (by positivity)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h1 := hb w hw
  have h2 : |a w| ≤ (|C| + 1) * ‖w‖ :=
    (ha w).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _))
  rw [abs_mul]
  calc |a w| * |g w| ≤ ((|C| + 1) * ‖w‖) * (ε / (|C| + 1) * ‖w‖) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = ε * ‖w‖ ^ 2 := by field_simp

theorem LocO2.of_quad_mul {g a : E → ℝ} (hg : LocSmall g) {C : ℝ}
    (ha : ∀ w : E, |a w| ≤ C * ‖w‖ ^ 2) : LocO2 (fun w => a w * g w) := by
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨δ, hδ, hb⟩ := hg (ε / (|C| + 1)) (by positivity)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h1 := hb w hw
  have h2 : |a w| ≤ (|C| + 1) * ‖w‖ ^ 2 :=
    (ha w).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))
  rw [abs_mul]
  calc |a w| * |g w| ≤ ((|C| + 1) * ‖w‖ ^ 2) * (ε / (|C| + 1)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = ε * ‖w‖ ^ 2 := by field_simp

theorem locSmall_of_continuousAt {g : E → ℝ} {x : E} (hg : ContinuousAt g x) :
    LocSmall (fun w => g (x + w) - g x) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have : dist (x + w) x < δ := by rwa [dist_eq_norm, add_sub_cancel_left]
  have h := hb this
  rw [Real.dist_eq] at h
  exact h.le

theorem bdd_of_continuousAt {g : E → ℝ} {x : E} (hg : ContinuousAt g x) :
    ∃ δ > 0, ∀ w : E, ‖w‖ < δ → |g (x + w)| ≤ |g x| + 1 := by
  obtain ⟨δ, hδ, hb⟩ := locSmall_of_continuousAt hg 1 one_pos
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h := hb w hw
  have := abs_sub_abs_le_abs_sub (g (x + w)) (g x)
  linarith

end LocalOrder

variable {d : ℕ}

/-- ECON Proposition 19.1. The coordinatewise scaled displacement. -/
def mvShift (h : Fin d → ℝ) (u : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => h j * u j)

theorem mvPoint_eq_shift (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    mvPoint h x u = x + mvShift h u := mvPoint_eq_add h x u

theorem continuous_mvShift (h : Fin d → ℝ) : Continuous (mvShift h) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_const.mul (continuous_apply j))

/-- ECON Proposition 19.1. A local `o(‖w‖²)` bound holds uniformly on the shrinking box as `o(∑ h_j²)`. -/
theorem LocO2.box {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LocO2 g) {h : ℕ → Fin d → ℝ}
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) →
      |g (mvShift (h n) u)| ≤ ε * ∑ j, h n j ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := hg (ε / (r ^ 2 + 1)) (by positivity)
  filter_upwards [eventually_box_close h0 0 r hδ] with n hn u hu
  have hlt : ‖mvShift (h n) u‖ < δ := by
    have := hn u hu
    rwa [mvPoint_eq_shift, zero_add, dist_zero_right] at this
  have hsq : ‖mvShift (h n) u‖ ^ 2 ≤ r ^ 2 * ∑ j, h n j ^ 2 := norm_toLp_sq_le (h n) hu
  have hs : 0 ≤ ∑ j, h n j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc |g (mvShift (h n) u)| ≤ ε / (r ^ 2 + 1) * ‖mvShift (h n) u‖ ^ 2 := hb _ hlt
    _ ≤ ε / (r ^ 2 + 1) * (r ^ 2 * ∑ j, h n j ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ ε / (r ^ 2 + 1) * ((r ^ 2 + 1) * ∑ j, h n j ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hs) (by positivity)
    _ = ε * ∑ j, h n j ^ 2 := by field_simp

/-- ECON Proposition 19.1. A bound valid near zero holds eventually on the shrinking box. -/
theorem near_box {g : EuclideanSpace ℝ (Fin d) → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (hg : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ < δ → |g w| ≤ C) {h : ℕ → Fin d → ℝ}
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) → |g (mvShift (h n) u)| ≤ C := by
  filter_upwards [eventually_box_close h0 0 r hδ] with n hn u hu
  have := hn u hu
  rw [mvPoint_eq_shift, zero_add, dist_zero_right] at this
  exact hg _ this

theorem clm_shift (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (h u : Fin d → ℝ) :
    L (mvShift h u) = ∑ j, (h j * L (EuclideanSpace.basisFun (Fin d) ℝ j)) * u j := by
  rw [clm_euclid_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mvShift, PiLp.toLp_apply]
  ring

theorem clm₂_shift (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (h u : Fin d → ℝ) : L (mvShift h u) (mvShift h u) =
      ∑ j, ∑ l, (h j * h l * L (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ l)) * (u j * u l) := by
  rw [clm₂_euclid_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [mvShift, PiLp.toLp_apply]
  ring

theorem integrable_piKernel_mul_continuous {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    Integrable (fun u => piKernel K u * g u) := by
  let S : Set (Fin d → ℝ) := Set.pi univ fun _ => Icc (-r) r
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  refine integrable_piKernel_mul hK hg.measurable (C := C) (fun u hu => ?_)
  have := hC u (fun j _ => abs_le.mp (hu j))
  rwa [Real.norm_eq_abs] at this

/-- ECON Proposition 19.1. The two-term quadratic moment identity of the product kernel. -/
theorem piKernel_clm₂ {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (h : Fin d → ℝ) :
    (∫ u, piKernel K u * L (mvShift h u) (mvShift h u)) =
      ∑ j, h j ^ 2 * L (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  simp_rw [clm₂_shift]
  rw [piKernel_quadratic hK]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem piKernel_clm_mul {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (L M : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (h : Fin d → ℝ) :
    (∫ u, piKernel K u * (L (mvShift h u) * M (mvShift h u))) =
      ∑ j, h j ^ 2 * (L (EuclideanSpace.basisFun (Fin d) ℝ j) *
        M (EuclideanSpace.basisFun (Fin d) ℝ j)) := by
  have hprod (u : Fin d → ℝ) : L (mvShift h u) * M (mvShift h u) =
      ∑ j, ∑ l, ((h j * L (EuclideanSpace.basisFun (Fin d) ℝ j)) *
        (h l * M (EuclideanSpace.basisFun (Fin d) ℝ l))) * (u j * u l) := by
    rw [clm_shift, clm_shift, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hprod]
  rw [piKernel_quadratic hK]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem piKernel_clm {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (h : Fin d → ℝ) :
    (∫ u, piKernel K u * L (mvShift h u)) = 0 := by
  simp_rw [clm_shift]
  exact piKernel_linear hK _

theorem norm_clm₂_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : |L w w| ≤ ‖L‖ * ‖w‖ ^ 2 := by
  have := L.le_opNorm₂ w w
  rw [Real.norm_eq_abs] at this
  calc |L w w| ≤ ‖L‖ * ‖w‖ * ‖w‖ := this
    _ = ‖L‖ * ‖w‖ ^ 2 := by ring

theorem norm_clm_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    |L w| ≤ ‖L‖ * ‖w‖ := by
  have := L.le_opNorm w
  rwa [Real.norm_eq_abs] at this

theorem sum_sq_bandwidth_abs_le (h : Fin d → ℝ) (c : Fin d → ℝ) :
    |∑ j, h j ^ 2 * c j| ≤ (∑ j, |c j|) * ∑ j, h j ^ 2 := by
  calc |∑ j, h j ^ 2 * c j| ≤ ∑ j, |h j ^ 2 * c j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, h j ^ 2 * |c j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ j, h j ^ 2 * ∑ l, |c l| := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Finset.single_le_sum (fun l _ => abs_nonneg (c l)) (Finset.mem_univ j)
    _ = (∑ j, |c j|) * ∑ j, h j ^ 2 := by rw [← Finset.sum_mul, mul_comm]

/-! ### Bias expansions -/

section Bias

variable {m f : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
  {x : EuclideanSpace ℝ (Fin d)} {K : ℝ → ℝ} {r B : ℝ} {h : ℕ → Fin d → ℝ}

/-- ECON Proposition 19.1. The local linear Taylor residual of the regression function. -/
def llResidual (m : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  m v - m x - fderiv ℝ m x (v - x)

theorem measurable_llResidual (hm : Measurable m) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (llResidual m x) := by
  unfold llResidual
  exact (hm.sub_const _).sub ((fderiv ℝ m x).continuous.measurable.comp (measurable_id.sub_const _))

theorem llResidual_shift (m : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    llResidual m x (x + w) = m (x + w) - m x - fderiv ℝ m x w := by
  simp [llResidual]

/-- ECON Proposition 19.1. Local linear intercept bias: the product-kernel integral of the
Taylor residual against the density is `f(x) ∑ h_j² Bll_j + o(∑ h_j²)`. -/
theorem ll_bias_expansion (hN : IsOpen N) (hx : x ∈ N) (hm₂ : ContDiffOn ℝ 2 m N)
    (hf : Measurable f) (hfc : ContinuousAt f x) (hmeas : Measurable m)
    (hK : Kernel19 K r B) (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      |(∫ u, piKernel K u * llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u)) -
        f x * ∑ j, h n j ^ 2 * (fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.basisFun (Fin d) ℝ j)
          (EuclideanSpace.basisFun (Fin d) ℝ j) / 2)| ≤ ε * ∑ j, h n j ^ 2 := by
  intro ε hε
  set L2 := fderiv ℝ (fderiv ℝ m) x
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun w => L2 w w / 2
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun w => llResidual m x (x + w)
  -- pointwise expansion
  have hT : LocO2 (fun w => ρ w - q w) := by
    intro η hη
    obtain ⟨δ, hδ, hb⟩ := taylor_two_local hN hx hm₂ hη
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have := hb w hw
    simp only [ρ, q, llResidual_shift]
    convert this using 2
  have hq : ∀ w, |q w| ≤ ‖L2‖ / 2 * ‖w‖ ^ 2 := fun w => by
    simp only [q, abs_div, abs_two]
    have := norm_clm₂_le L2 w
    linarith
  obtain ⟨δF, hδF, hFb⟩ := bdd_of_continuousAt hfc
  have hP : LocO2 (fun w => ρ w * f (x + w) - f x * q w) := by
    have h1 := hT.mul_bdd hδF hFb
    have h2 := LocO2.of_quad_mul (locSmall_of_continuousAt hfc) hq
    refine (h1.add h2).congr fun w => ?_
    ring
  have hev := hP.box h0 r hε
  have hρb : ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ < δ → |ρ w| ≤ 1 := by
    have hc : ContinuousAt (llResidual m x) x := by
      have hmc : ContinuousAt m x :=
        (hm₂.continuousOn.continuousAt (hN.mem_nhds hx))
      unfold llResidual
      exact (hmc.sub continuousAt_const).sub
        ((fderiv ℝ m x).continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    obtain ⟨δ, hδ, hb⟩ := bdd_of_continuousAt hc
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have := hb w hw
    show |llResidual m x (x + w)| ≤ 1
    simpa [llResidual] using this
  obtain ⟨δρ, hδρ, hρ⟩ := hρb
  filter_upwards [hev, near_box hδρ hρ h0 r, near_box hδF hFb h0 r] with n hn hnρ hnF
  have hmeasρ : Measurable (fun u => llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u)) :=
    ((measurable_llResidual hmeas x).comp (measurable_mvPoint _ x)).mul
      (hf.comp (measurable_mvPoint _ x))
  have hia : Integrable (fun u => piKernel K u *
      (llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u))) := by
    refine integrable_piKernel_mul hK hmeasρ (C := 1 * (|f x| + 1)) (fun u hu => ?_)
    rw [abs_mul]
    have h1 : |llResidual m x (mvPoint (h n) x u)| ≤ 1 := by
      rw [mvPoint_eq_shift]; exact hnρ u hu
    have h2 : |f (mvPoint (h n) x u)| ≤ |f x| + 1 := by
      rw [mvPoint_eq_shift]; exact hnF u hu
    exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  have hic : Integrable (fun u => piKernel K u * (f x * q (mvShift (h n) u))) :=
    integrable_piKernel_mul_continuous hK (continuous_const.mul
      (((L2.continuous₂.comp ((continuous_mvShift _).prodMk (continuous_mvShift _))).div_const 2)))
  have hmom : (∫ u, piKernel K u * (f x * q (mvShift (h n) u))) =
      f x * ∑ j, h n j ^ 2 * (L2 (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ j) / 2) := by
    have heq : (fun u => piKernel K u * (f x * q (mvShift (h n) u))) =
        fun u => (f x / 2) * (piKernel K u * L2 (mvShift (h n) u) (mvShift (h n) u)) := by
      funext u
      simp only [q]
      ring
    rw [heq, integral_const_mul, piKernel_clm₂ hK, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcmp := piKernel_integral_sub_le hK hia hic (η := ε * ∑ j, h n j ^ 2) (fun u hu => by
    have := hn u hu
    rw [mvPoint_eq_shift]
    exact this)
  rw [hmom] at hcmp
  simpa only [mul_assoc] using hcmp

/-- ECON Proposition 19.1. The slope-weighted Taylor residual integrals are `O(∑ h_j²)`. -/
theorem ll_slope_bound (hN : IsOpen N) (hx : x ∈ N) (hm₂ : ContDiffOn ℝ 2 m N)
    (hfc : ContinuousAt f x)
    (hK : Kernel19 K r B) (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) (k : Fin d) :
    ∃ C, ∀ᶠ n in atTop,
      |∫ u, piKernel K u * u k * llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u)|
        ≤ C * ∑ j, h n j ^ 2 := by
  set L2 := fderiv ℝ (fderiv ℝ m) x
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun w => llResidual m x (x + w)
  have hT : LocO2 (fun w => ρ w - L2 w w / 2) := by
    intro η hη
    obtain ⟨δ, hδ, hb⟩ := taylor_two_local hN hx hm₂ hη
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have := hb w hw
    simp only [ρ, llResidual_shift]
    convert this using 2
  obtain ⟨δ, hδ, hb⟩ := hT 1 one_pos
  obtain ⟨δF, hδF, hFb⟩ := bdd_of_continuousAt hfc
  let C₀ := ‖L2‖ / 2 + 1
  have hρ : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ < min δ δF →
      |ρ w * f (x + w)| ≤ C₀ * (|f x| + 1) * ‖w‖ ^ 2 := by
    intro w hw
    have h1 := hb w (hw.trans_le (min_le_left _ _))
    have h2 := hFb w (hw.trans_le (min_le_right _ _))
    have h3 := norm_clm₂_le L2 w
    have h4 : |ρ w| ≤ C₀ * ‖w‖ ^ 2 := by
      have : |ρ w| ≤ |ρ w - L2 w w / 2| + |L2 w w / 2| := by
        have := abs_add_le (ρ w - L2 w w / 2) (L2 w w / 2)
        simpa using this
      rw [abs_div, abs_two] at this
      simp only [C₀]
      nlinarith [sq_nonneg ‖w‖]
    rw [abs_mul]
    calc |ρ w| * |f (x + w)| ≤ (C₀ * ‖w‖ ^ 2) * (|f x| + 1) :=
          mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
      _ = C₀ * (|f x| + 1) * ‖w‖ ^ 2 := by ring
  refine ⟨C₀ * (|f x| + 1) * (|r| * (r ^ 2 + 1)), ?_⟩
  filter_upwards [eventually_box_close h0 0 r (lt_min hδ hδF)] with n hn
  have hs : 0 ≤ ∑ j, h n j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKi : Integrable (fun u : Fin d → ℝ => piKernel K u) :=
    integrable_box (piKernel_measurable hK) (piKernel_box hK) (fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u)]; exact piKernel_le hK u)
  have hbound := norm_integral_le_of_norm_le
    (hKi.mul_const (C₀ * (|f x| + 1) * (|r| * (r ^ 2 + 1)) * ∑ j, h n j ^ 2))
    (Eventually.of_forall fun u => by
      show ‖piKernel K u * u k * llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u)‖ ≤
        piKernel K u * (C₀ * (|f x| + 1) * (|r| * (r ^ 2 + 1)) * ∑ j, h n j ^ 2)
      by_cases hu : ∃ j, r < |u j|
      · simp [piKernel_box hK u hu]
      · push Not at hu
        have hw := hn u hu
        rw [mvPoint_eq_shift, zero_add, dist_zero_right] at hw
        have hsq : ‖mvShift (h n) u‖ ^ 2 ≤ r ^ 2 * ∑ j, h n j ^ 2 := norm_toLp_sq_le (h n) hu
        have h1 := hρ _ hw
        simp only [ρ, ← mvPoint_eq_shift] at h1
        rw [Real.norm_eq_abs, mul_assoc, mul_assoc, abs_mul, abs_of_nonneg (piKernel_nonneg hK u)]
        refine mul_le_mul_of_nonneg_left ?_ (piKernel_nonneg hK u)
        rw [abs_mul]
        have huk : |u k| ≤ |r| := (hu k).trans (le_abs_self r)
        have hC0 : 0 ≤ C₀ * (|f x| + 1) := by positivity
        calc |u k| * |llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u)|
            ≤ |r| * (C₀ * (|f x| + 1) * ‖mvShift (h n) u‖ ^ 2) :=
              mul_le_mul huk h1 (abs_nonneg _) (abs_nonneg _)
          _ ≤ |r| * (C₀ * (|f x| + 1) * (r ^ 2 * ∑ j, h n j ^ 2)) := by gcongr
          _ ≤ |r| * (C₀ * (|f x| + 1) * ((r ^ 2 + 1) * ∑ j, h n j ^ 2)) := by
              gcongr
              linarith
          _ = C₀ * (|f x| + 1) * (|r| * (r ^ 2 + 1)) * ∑ j, h n j ^ 2 := by ring)
  rw [integral_mul_const, piKernel_mass hK, one_mul, Real.norm_eq_abs] at hbound
  exact hbound

/-- ECON Proposition 19.1. Nadaraya-Watson bias: the centered product-kernel integral of the
regression function against the density is `o(∑ h_j²)` after removing `∑ h_j² Bnw_j`. -/
theorem nw_bias_expansion (hN : IsOpen N) (hx : x ∈ N) (hm₂ : ContDiffOn ℝ 2 m N)
    (hf₁ : ContDiffOn ℝ 1 f N) (hf : Measurable f) (hmeas : Measurable m) (hfx : 0 < f x)
    (hK : Kernel19 K r B) (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      |∫ u, piKernel K u * (m (mvPoint (h n) x u) - m x - ∑ j, h n j ^ 2 *
        (fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.basisFun (Fin d) ℝ j)
          (EuclideanSpace.basisFun (Fin d) ℝ j) / 2 +
          fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) *
            fderiv ℝ m x (EuclideanSpace.basisFun (Fin d) ℝ j) / f x)) *
          f (mvPoint (h n) x u)| ≤ ε * ∑ j, h n j ^ 2 := by
  intro ε hε
  set L1 := fderiv ℝ m x
  set L2 := fderiv ℝ (fderiv ℝ m) x
  set Lf := fderiv ℝ f x
  let c : Fin d → ℝ := fun j => L2 (EuclideanSpace.basisFun (Fin d) ℝ j)
    (EuclideanSpace.basisFun (Fin d) ℝ j) / 2 + Lf (EuclideanSpace.basisFun (Fin d) ℝ j) *
      L1 (EuclideanSpace.basisFun (Fin d) ℝ j) / f x
  let b := fun n => ∑ j, h n j ^ 2 * c j
  have hxN : N ∈ 𝓝 x := hN.mem_nhds hx
  have hfd : DifferentiableAt ℝ f x :=
    ((hf₁.contDiffAt hxN).differentiableAt one_ne_zero)
  have hfc : ContinuousAt f x := hfd.continuousAt
  have hmc : ContinuousAt m x := hm₂.continuousOn.continuousAt hxN
  -- the pointwise expansion of (m(x+w) - m x) f(x+w)
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun w =>
    (m (x + w) - m x) * f (x + w) - (f x * (L1 w + L2 w w / 2) + L1 w * Lf w)
  have hT : LocO2 (fun w => m (x + w) - m x - L1 w - L2 w w / 2) := by
    intro η hη
    obtain ⟨δ, hδ, hb⟩ := taylor_two_local hN hx hm₂ hη
    exact ⟨δ, hδ, fun w hw => hb w hw⟩
  have hT1 : LocO1 (fun w => f (x + w) - f x - Lf w) := fun η hη => taylor_one_local hfd hη
  obtain ⟨δF, hδF, hFb⟩ := bdd_of_continuousAt hfc
  have hP : LocO2 P := by
    have h1 := hT.mul_bdd hδF hFb
    have h2 := LocO2.of_lin_mul hT1 (a := fun w => L1 w) (fun w => norm_clm_le L1 w)
    have h3 := LocO2.of_quad_mul (locSmall_of_continuousAt hfc) (a := fun w => L2 w w / 2)
      (C := ‖L2‖ / 2) (fun w => by
        rw [abs_div, abs_two]
        have := norm_clm₂_le L2 w
        linarith)
    refine ((h1.add h2).add h3).congr fun w => ?_
    simp only [P]
    ring
  -- deterministic pieces
  have hKi : Integrable (fun u : Fin d → ℝ => piKernel K u) :=
    integrable_box (piKernel_measurable hK) (piKernel_box hK) (fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u)]; exact piKernel_le hK u)
  have hKf := mv_shift_integral_limit hKi (piKernel_box hK) hf hfc h0
  rw [piKernel_mass hK, one_mul] at hKf
  have hcs : 0 < (∑ j, |c j|) + 1 := by positivity
  have hKfev : ∀ᶠ n in atTop, |(∫ u, piKernel K u * f (mvPoint (h n) x u)) - f x| ≤
      ε / 2 / ((∑ j, |c j|) + 1) := by
    have := (Metric.tendsto_nhds.mp hKf) (ε / 2 / ((∑ j, |c j|) + 1)) (by positivity)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  have hmb : ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ < δ → |m (x + w) - m x| ≤ 1 := by
    obtain ⟨δ, hδ, hb⟩ := locSmall_of_continuousAt hmc 1 one_pos
    exact ⟨δ, hδ, hb⟩
  obtain ⟨δm, hδm, hmB⟩ := hmb
  filter_upwards [hP.box h0 r (half_pos hε), hKfev, near_box hδm hmB h0 r,
    near_box hδF hFb h0 r] with n hn hnK hnm hnF
  have hs : 0 ≤ ∑ j, h n j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ u, mvPoint (h n) x u = x + mvShift (h n) u := fun u => mvPoint_eq_shift _ _ _
  have hmeasA : Measurable (fun u => (m (mvPoint (h n) x u) - m x) * f (mvPoint (h n) x u)) :=
    ((hmeas.comp (measurable_mvPoint _ x)).sub_const _).mul (hf.comp (measurable_mvPoint _ x))
  have hia : Integrable (fun u => piKernel K u *
      ((m (mvPoint (h n) x u) - m x) * f (mvPoint (h n) x u))) := by
    refine integrable_piKernel_mul hK hmeasA (C := 1 * (|f x| + 1)) (fun u hu => ?_)
    rw [abs_mul]
    have h1 := hnm u hu
    have h2 := hnF u hu
    rw [← hpt] at h1 h2
    exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  have hcont : Continuous (fun u => f x * (L1 (mvShift (h n) u) +
      L2 (mvShift (h n) u) (mvShift (h n) u) / 2) + L1 (mvShift (h n) u) * Lf (mvShift (h n) u)) := by
    have hw := continuous_mvShift (h n)
    have hL2 := (L2.continuous₂.comp (hw.prodMk hw))
    exact (continuous_const.mul ((L1.continuous.comp hw).add (hL2.div_const 2))).add
      ((L1.continuous.comp hw).mul (Lf.continuous.comp hw))
  have hic := integrable_piKernel_mul_continuous hK hcont
  have hmom : (∫ u, piKernel K u * (f x * (L1 (mvShift (h n) u) +
      L2 (mvShift (h n) u) (mvShift (h n) u) / 2) + L1 (mvShift (h n) u) * Lf (mvShift (h n) u)))
      = f x * b n := by
    have hw := continuous_mvShift (h n)
    have i1 : Integrable (fun u => piKernel K u * L1 (mvShift (h n) u)) :=
      integrable_piKernel_mul_continuous hK (L1.continuous.comp hw)
    have i2 : Integrable (fun u => piKernel K u * L2 (mvShift (h n) u) (mvShift (h n) u)) :=
      integrable_piKernel_mul_continuous hK ((L2.continuous₂.comp (hw.prodMk hw)))
    have i3 : Integrable (fun u => piKernel K u * (L1 (mvShift (h n) u) * Lf (mvShift (h n) u))) :=
      integrable_piKernel_mul_continuous hK
        ((L1.continuous.comp hw).mul (Lf.continuous.comp hw))
    have hsplit : (fun u => piKernel K u * (f x * (L1 (mvShift (h n) u) +
        L2 (mvShift (h n) u) (mvShift (h n) u) / 2) + L1 (mvShift (h n) u) * Lf (mvShift (h n) u)))
        = fun u => f x * (piKernel K u * L1 (mvShift (h n) u)) +
          (f x / 2) * (piKernel K u * L2 (mvShift (h n) u) (mvShift (h n) u)) +
          piKernel K u * (L1 (mvShift (h n) u) * Lf (mvShift (h n) u)) := by
      funext u
      ring
    have i12 : Integrable (fun u => f x * (piKernel K u * L1 (mvShift (h n) u)) +
        f x / 2 * (piKernel K u * L2 (mvShift (h n) u) (mvShift (h n) u))) :=
      (i1.const_mul _).add (i2.const_mul _)
    rw [hsplit, integral_add i12 i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      piKernel_clm hK, piKernel_clm₂ hK, piKernel_clm_mul hK]
    simp only [b, c, Finset.mul_sum]
    rw [mul_zero, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hcmp := piKernel_integral_sub_le hK hia hic (η := ε / 2 * ∑ j, h n j ^ 2) (fun u hu => by
    have := hn u hu
    simpa only [P, ← hpt] using this)
  rw [hmom] at hcmp
  -- assemble
  have hif : Integrable (fun u => piKernel K u * f (mvPoint (h n) x u)) := by
    refine integrable_piKernel_mul hK (hf.comp (measurable_mvPoint _ x)) (C := |f x| + 1)
      (fun u hu => ?_)
    have := hnF u hu
    rwa [← hpt] at this
  have hsplit2 : (fun u => piKernel K u * (m (mvPoint (h n) x u) - m x - b n) *
      f (mvPoint (h n) x u)) = fun u => piKernel K u *
        ((m (mvPoint (h n) x u) - m x) * f (mvPoint (h n) x u)) -
          b n * (piKernel K u * f (mvPoint (h n) x u)) := by
    funext u
    ring
  have hb : |b n| ≤ (∑ j, |c j|) * ∑ j, h n j ^ 2 := sum_sq_bandwidth_abs_le (h n) c
  change |∫ u, piKernel K u * (m (mvPoint (h n) x u) - m x - b n) * f (mvPoint (h n) x u)| ≤ _
  rw [hsplit2, integral_sub hia (hif.const_mul _), integral_const_mul]
  have hdecomp : (∫ u, piKernel K u * ((m (mvPoint (h n) x u) - m x) * f (mvPoint (h n) x u))) -
      b n * ∫ u, piKernel K u * f (mvPoint (h n) x u) =
      ((∫ u, piKernel K u * ((m (mvPoint (h n) x u) - m x) * f (mvPoint (h n) x u))) - f x * b n)
        - b n * ((∫ u, piKernel K u * f (mvPoint (h n) x u)) - f x) := by ring
  rw [hdecomp]
  have hlast : |b n * ((∫ u, piKernel K u * f (mvPoint (h n) x u)) - f x)| ≤
      ε / 2 * ∑ j, h n j ^ 2 := by
    rw [abs_mul]
    calc |b n| * |(∫ u, piKernel K u * f (mvPoint (h n) x u)) - f x|
        ≤ ((∑ j, |c j|) * ∑ j, h n j ^ 2) * (ε / 2 / ((∑ j, |c j|) + 1)) :=
          mul_le_mul hb hnK (abs_nonneg _) (by positivity)
      _ ≤ (((∑ j, |c j|) + 1) * ∑ j, h n j ^ 2) * (ε / 2 / ((∑ j, |c j|) + 1)) := by
          gcongr
          linarith
      _ = ε / 2 * ∑ j, h n j ^ 2 := by field_simp
  calc _ ≤ |(∫ u, piKernel K u * ((m (mvPoint (h n) x u) - m x) * f (mvPoint (h n) x u))) -
        f x * b n| + |b n * ((∫ u, piKernel K u * f (mvPoint (h n) x u)) - f x)| :=
        abs_sub _ _
    _ ≤ ε / 2 * ∑ j, h n j ^ 2 + ε / 2 * ∑ j, h n j ^ 2 := add_le_add hcmp hlast
    _ = ε * ∑ j, h n j ^ 2 := by ring

end Bias

end Hansen_METRICS.Ch19
