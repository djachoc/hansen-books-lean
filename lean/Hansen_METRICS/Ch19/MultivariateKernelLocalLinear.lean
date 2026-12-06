import Hansen_METRICS.Ch19.MultivariateKernelSteps

/-! The `(d+1)`-dimensional local linear Gram limit, its inverse, the intercept score and the
local linear Gaussian limit for the anisotropic product kernel. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch19

variable {d : ℕ}

/-- ECON Proposition 19.1. The normalized `(d+1) × (d+1)` local linear Gram matrix. -/
def mvGram {Ω : Type*} (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (K : ℝ → ℝ)
    (h : ℕ → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
  Matrix.of fun k l => normalizedKernelSum Z (fun n => ∏ j, h n j)
    (fun n z => piKernel K (mvOffset (h n) x z.1) * mvCoord k (mvOffset (h n) x z.1) *
      mvCoord l (mvOffset (h n) x z.1)) n ω

/-- ECON Proposition 19.1. The normalized local linear score vector. -/
def mvScore {Ω : Type*} (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (K : ℝ → ℝ)
    (h : ℕ → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    Option (Fin d) → ℝ :=
  fun k => normalizedKernelSum Z (fun n => ∏ j, h n j)
    (fun n z => piKernel K (mvOffset (h n) x z.1) * mvCoord k (mvOffset (h n) x z.1) * z.2) n ω

theorem piKernel_coord_moment {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (k l : Option (Fin d)) :
    (∫ u, piKernel K u * mvCoord k u * mvCoord l u) = if k = l then 1 else 0 := by
  cases k with
  | none =>
    cases l with
    | none => simpa [mvCoord] using piKernel_mass (d := d) hK
    | some j => simpa [mvCoord] using piKernel_first (d := d) hK j
  | some j =>
    cases l with
    | none => simpa [mvCoord] using piKernel_first (d := d) hK j
    | some l =>
      simp only [mvCoord, Option.some.injEq]
      simp_rw [mul_assoc]
      exact piKernel_second hK j l

theorem norm_piKernel_mul_le {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    {g : (Fin d → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ u, (∀ j, |u j| ≤ r) → |g u| ≤ C)
    (u : Fin d → ℝ) : ‖piKernel K u * g u‖ ≤ B ^ d * C := by
  have hB := kernel19_cap_nonneg hK
  by_cases hu : ∃ j, r < |u j|
  · rw [piKernel_box hK u hu, zero_mul, norm_zero]
    positivity
  · push Not at hu
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u), Real.norm_eq_abs]
    exact mul_le_mul (piKernel_le hK u) (hg u hu) (abs_nonneg _) (pow_nonneg hB _)

theorem boxSupported_piKernel_mul {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (g : (Fin d → ℝ) → ℝ) : BoxSupported r (fun u => piKernel K u * g u) := fun u hu => by
  simp [piKernel_box hK u hu]

section InMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem inMeasure_mul_sub [IsFiniteMeasure P] {Y W : ℕ → Ω → ℝ} {y : ℝ} {w : ℕ → ℝ} {C : ℝ}
    (hY : TendstoInMeasure P Y atTop (fun _ => y))
    (hW : TendstoInMeasure P (fun n ω => W n ω - w n) atTop (fun _ => 0))
    (hw : ∀ᶠ n in atTop, |w n| ≤ C) :
    TendstoInMeasure P (fun n ω => Y n ω * W n ω - y * w n) atTop (fun _ => 0) := by
  have h1 := inMeasure_mul hY hW
  have h2 := inMeasure_sub hY (inMeasure_const (P := P) (tendsto_const_nhds (x := y)))
  rw [sub_self] at h2
  have h3 := inMeasure_bounded_mul h2 hw
  have h4 := inMeasure_add h1 h3
  rw [mul_zero, zero_add] at h4
  exact inMeasure_congr h4 (Eventually.of_forall fun n ω => by ring)

end InMeasure

theorem scaled_bigO {A a s : ℕ → ℝ} {C C' : ℝ} (hA : ∀ n, 0 ≤ A n) (hs : ∀ n, 0 ≤ s n)
    (hAs : ∀ᶠ n in atTop, A n * s n ≤ C') (ha : ∀ᶠ n in atTop, |a n| ≤ C * s n) :
    ∀ᶠ n in atTop, |A n * a n| ≤ |C| * |C'| := by
  filter_upwards [hAs, ha] with n h1 h2
  rw [abs_mul, abs_of_nonneg (hA n)]
  calc A n * |a n| ≤ A n * (|C| * s n) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hs n)))
          (hA n)
    _ = |C| * (A n * s n) := by ring
    _ ≤ |C| * |C'| := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self C')) (abs_nonneg _)

namespace MvSetting19

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ} {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
  {N : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {K : ℝ → ℝ} {r B : ℝ}
  {h : ℕ → Fin d → ℝ}

theorem gram_tendsto (hT : MvSetting19 P Z f m σ₂ N x K r B h) (k l : Option (Fin d)) :
    TendstoInMeasure P (fun n ω => mvGram Z K h x n ω k l) atTop
      (fun _ => Matrix.diagonal (fun _ : Option (Fin d) => f x) k l) := by
  have hK := hT.kernel
  have hb : ∀ u : Fin d → ℝ, ‖piKernel K u * (mvCoord k u * mvCoord l u)‖ ≤
      B ^ d * ((|r| + 1) * (|r| + 1)) :=
    norm_piKernel_mul_le hK (by positivity) (fun u hu => by
      rw [abs_mul]
      exact mul_le_mul (abs_mvCoord_le hu k) (abs_mvCoord_le hu l) (abs_nonneg _)
        (by positivity))
  have hm : Measurable (fun u : Fin d → ℝ => piKernel K u * (mvCoord k u * mvCoord l u)) :=
    (piKernel_measurable hK).mul ((measurable_mvCoord k).mul (measurable_mvCoord l))
  have hw := hT.weak hm (boxSupported_piKernel_mul hK _) hb
  have hI : (∫ u : Fin d → ℝ, piKernel K u * (mvCoord k u * mvCoord l u)) =
      if k = l then 1 else 0 := by
    simp_rw [← mul_assoc]
    exact piKernel_coord_moment hK k l
  rw [hI] at hw
  rw [Matrix.diagonal_apply]
  have hlim : ((if k = l then (1 : ℝ) else 0) * f x) = if k = l then f x else 0 := by
    split_ifs <;> simp
  rw [hlim] at hw
  refine inMeasure_congr hw (Eventually.of_forall fun n ω => ?_)
  simp only [mvGram, Matrix.of_apply, mul_assoc]

end MvSetting19

/-! ### Local linear residual and remainder sums -/

section Sums

variable {Ω : Type*}

/-- ECON Proposition 19.1. The normalized residual sum of the `k`-th design coordinate. -/
def mvE (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (K : ℝ → ℝ) (h : ℕ → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d) → ℝ) (k : Option (Fin d)) :
    ℕ → Ω → ℝ :=
  normalizedKernelSum Z (fun n => ∏ j, h n j)
    (fun n z => piKernel K (mvOffset (h n) x z.1) * mvCoord k (mvOffset (h n) x z.1) *
      (z.2 - m z.1))

/-- ECON Proposition 19.1. The normalized local linear remainder sum of the `k`-th design
coordinate. -/
def mvR (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (K : ℝ → ℝ) (h : ℕ → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d) → ℝ) (k : Option (Fin d)) :
    ℕ → Ω → ℝ :=
  normalizedKernelSum Z (fun n => ∏ j, h n j)
    (fun n z => piKernel K (mvOffset (h n) x z.1) * mvCoord k (mvOffset (h n) x z.1) *
      llResidual m x z.1)

/-- ECON Proposition 19.1. The normalized mean of the local linear remainder sum. -/
def mvMu [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ)
    (K : ℝ → ℝ) (h : ℕ → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (k : Option (Fin d)) (n : ℕ) : ℝ :=
  (∏ j, h n j)⁻¹ * ∫ ω, piKernel K (mvOffset (h n) x (Z 0 ω).1) *
    mvCoord k (mvOffset (h n) x (Z 0 ω).1) * llResidual m x (Z 0 ω).1 ∂P

end Sums

/-- ECON Proposition 19.1. The local linear leading bias. -/
def mvBll (m : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ j, h n j ^ 2 * (fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.basisFun (Fin d) ℝ j)
    (EuclideanSpace.basisFun (Fin d) ℝ j) / 2)

set_option maxHeartbeats 800000 in
/-- ECON Proposition 19.1. On the invertible event the local linear intercept is the
regression value plus the inverse-weighted residual and remainder sums. -/
theorem ll_fit_identity {Ω : Type*} (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (K : ℝ → ℝ)
    (h : ℕ → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (ω : Ω) (hh : ∀ j, 0 < h n j) (hdet : (mvGram Z K h x n ω).det ≠ 0) :
    ((mvGram Z K h x n ω)⁻¹ *ᵥ mvScore Z K h x n ω) none =
      m x + ∑ k, (mvGram Z K h x n ω)⁻¹ none k * (mvE Z K h x m k n ω + mvR Z K h x m k n ω) := by
  set L1 := fderiv ℝ m x with hL1
  let β : Option (Fin d) → ℝ := fun l => Option.elim l (m x)
    (fun j => h n j * L1 (EuclideanSpace.basisFun (Fin d) ℝ j))
  have hβ : ∀ v : EuclideanSpace ℝ (Fin d),
      ∑ l, mvCoord l (mvOffset (h n) x v) * β l = m x + L1 (v - x) := by
    intro v
    rw [Fintype.sum_option, clm_euclid_apply L1 (v - x)]
    simp only [mvCoord, β, Option.elim, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mvOffset, PiLp.sub_apply]
    field_simp [(hh j).ne']
  have hSc : ∀ k, mvScore Z K h x n ω k =
      (mvGram Z K h x n ω *ᵥ β) k + (mvE Z K h x m k n ω + mvR Z K h x m k n ω) := by
    intro k
    rw [show (mvGram Z K h x n ω *ᵥ β) k = ∑ l, mvGram Z K h x n ω k l * β l from rfl]
    simp only [mvGram, Matrix.of_apply]
    rw [nks_linear_comb]
    simp only [mvE, mvR]
    rw [nks_add, nks_add]
    simp only [mvScore]
    refine nks_congr (fun z => ?_) ω
    have hsum' : ∑ l, piKernel K (mvOffset (h n) x z.1) * mvCoord k (mvOffset (h n) x z.1) *
        mvCoord l (mvOffset (h n) x z.1) * β l = piKernel K (mvOffset (h n) x z.1) *
          mvCoord k (mvOffset (h n) x z.1) * ∑ l, mvCoord l (mvOffset (h n) x z.1) * β l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hsum', hβ]
    simp only [llResidual]
    ring
  have hScv : mvScore Z K h x n ω = mvGram Z K h x n ω *ᵥ β +
      (fun k => mvE Z K h x m k n ω + mvR Z K h x m k n ω) := by
    funext k
    rw [hSc k, Pi.add_apply]
  have hinv : (mvGram Z K h x n ω)⁻¹ * mvGram Z K h x n ω = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  rw [hScv, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Pi.add_apply]
  rfl

/-- ECON Proposition 19.1. The scalar algebra that splits the local linear error. -/
theorem ll_split {A fx bl mx fit : ℝ} (hfx : fx ≠ 0) (g E R : Option (Fin d) → ℝ)
    (μ : Fin d → ℝ) (hfit : fit = mx + ∑ k, g k * (E k + R k)) :
    A * (fit - mx - bl) - A * E none / fx = ∑ k, (A * E k * (g k -
      (if k = none then fx⁻¹ else 0)) + (g k * (A * R k) - (if k = none then fx⁻¹ else 0) *
        Option.elim k (A * (fx * bl)) (fun j => A * μ j))) := by
  have hj : ∑ j : Fin d, (A * E (some j) * (g (some j) -
      (if some j = none then fx⁻¹ else 0)) + (g (some j) * (A * R (some j)) -
        (if some j = none then fx⁻¹ else 0) *
          Option.elim (some j) (A * (fx * bl)) (fun j => A * μ j))) =
      A * ∑ j : Fin d, g (some j) * (E (some j) + R (some j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h (Option.some_ne_none j)]
    ring
  rw [hfit, Fintype.sum_option, Fintype.sum_option, hj, ite_eq_left rfl, Option.elim_none]
  field_simp
  ring

namespace MvSetting19

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ} {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
  {N : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {K : ℝ → ℝ} {r B : ℝ}
  {h : ℕ → Fin d → ℝ}

omit [IsProbabilityMeasure P] in
theorem coord_bound (hT : MvSetting19 P Z f m σ₂ N x K r B h) (k : Option (Fin d))
    (u : Fin d → ℝ) : ‖piKernel K u * mvCoord k u‖ ≤ B ^ d * (|r| + 1) :=
  norm_piKernel_mul_le hT.kernel (by positivity) (fun u hu => abs_mvCoord_le hu k) u

omit [IsProbabilityMeasure P] in
theorem coord_measurable (hT : MvSetting19 P Z f m σ₂ N x K r B h) (k : Option (Fin d)) :
    Measurable (fun u : Fin d → ℝ => piKernel K u * mvCoord k u) :=
  (piKernel_measurable hT.kernel).mul (measurable_mvCoord k)

set_option maxHeartbeats 1600000 in
/-- ECON Proposition 19.1. The centered local linear remainder sums are negligible. -/
theorem rem_negligible (hT : MvSetting19 P Z f m σ₂ N x K r B h) (k : Option (Fin d)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      (mvR Z K h x m k n ω - mvMu P Z K h x m k n)) atTop (fun _ => 0) := by
  have hS := hT.sample
  have hK := hT.kernel
  have hB := kernel19_cap_nonneg hK
  set L1 := fderiv ℝ m x with hL1
  have hcm := hT.coord_measurable k
  have hcb := hT.coord_bound k
  have hρm : Measurable (llResidual m x) := measurable_llResidual hS.regression_measurable x
  have hxN : N ∈ 𝓝 x := hS.open_set.mem_nhds hT.mem
  have hmc : ContinuousAt m x := hT.regression_C2.continuousOn.continuousAt hxN
  have hρc : ContinuousAt (llResidual m x) x := by
    show ContinuousAt (fun v => m v - m x - L1 (v - x)) x
    exact (hmc.sub continuousAt_const).sub
      (L1.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
  have hρx : llResidual m x x = 0 := by simp [llResidual]
  have hV2 : ∀ n, MemLp (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) *
      mvCoord k (mvOffset (h n) x (Z 0 ω).1) * llResidual m x (Z 0 ω).1) 2 P := by
    intro n
    have h1 := hT.memLp_weight_mean hcm hcb n
    set s := ∑ j, h n j ^ 2
    have hbound : ∀ v : EuclideanSpace ℝ (Fin d),
        |piKernel K (mvOffset (h n) x v) * mvCoord k (mvOffset (h n) x v) *
          (m x + L1 (v - x))| ≤ B ^ d * (|r| + 1) * (|m x| + ‖L1‖ * (r ^ 2 * s + 1)) := by
      intro v
      have hv : v - x = mvShift (h n) (mvOffset (h n) x v) := by
        have := mvPoint_mvOffset (fun j => (hT.bandwidth_pos n j).ne') x v
        rw [mvPoint_eq_shift] at this
        exact (eq_sub_of_add_eq' this).symm
      rw [abs_mul]
      have hc1 := hcb (mvOffset (h n) x v)
      rw [Real.norm_eq_abs] at hc1
      by_cases hu : ∃ j, r < |mvOffset (h n) x v j|
      · rw [piKernel_box hK _ hu]
        simp only [zero_mul, abs_zero]
        positivity
      · push Not at hu
        refine mul_le_mul hc1 ?_ (abs_nonneg _) (by positivity)
        rw [hv]
        have hw2 : ‖mvShift (h n) (mvOffset (h n) x v)‖ ^ 2 ≤ r ^ 2 * s :=
          norm_toLp_sq_le (h n) hu
        have hw : ‖mvShift (h n) (mvOffset (h n) x v)‖ ≤ r ^ 2 * s + 1 := by
          have : ‖mvShift (h n) (mvOffset (h n) x v)‖ ≤
              ‖mvShift (h n) (mvOffset (h n) x v)‖ ^ 2 + 1 := by
            nlinarith [sq_nonneg (‖mvShift (h n) (mvOffset (h n) x v)‖ - 1)]
          exact this.trans (by linarith [hw2])
        calc |m x + L1 (mvShift (h n) (mvOffset (h n) x v))|
            ≤ |m x| + |L1 (mvShift (h n) (mvOffset (h n) x v))| := abs_add_le _ _
          _ ≤ |m x| + ‖L1‖ * ‖mvShift (h n) (mvOffset (h n) x v)‖ := by
              gcongr
              exact norm_clm_le L1 _
          _ ≤ |m x| + ‖L1‖ * (r ^ 2 * s + 1) := by gcongr
    have h2 := hT.memLp_of_abs_le (F := fun v => piKernel K (mvOffset (h n) x v) *
      mvCoord k (mvOffset (h n) x v) * (m x + L1 (v - x)))
      ((hcm.comp (measurable_mvOffset _ x)).mul
        (measurable_const.add (L1.continuous.measurable.comp (measurable_id.sub_const _))))
      hbound
    have heq : (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) *
        mvCoord k (mvOffset (h n) x (Z 0 ω).1) * llResidual m x (Z 0 ω).1) =
        (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) *
          mvCoord k (mvOffset (h n) x (Z 0 ω).1) * m (Z 0 ω).1) -
        (fun ω => piKernel K (mvOffset (h n) x (Z 0 ω).1) *
          mvCoord k (mvOffset (h n) x (Z 0 ω).1) * (m x + L1 ((Z 0 ω).1 - x))) := by
      funext ω
      simp only [llResidual, Pi.sub_apply]
      ring
    rw [heq]
    exact h1.sub h2
  have hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) →
      |(fun (_ : ℕ) => llResidual m x) n (mvPoint (h n) x u)| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := locSmall_of_continuousAt hρc ε hε
    filter_upwards [near_box hδ hb hT.bandwidth_zero r] with n hn u hu
    have := hn u hu
    rw [hρx, sub_zero, ← mvPoint_eq_shift] at this
    exact this
  exact hT.negligible hcm (boxSupported_piKernel_mul hK _) hcb
    (g := fun _ => llResidual m x) (fun _ => hρm) hV2 hsmall

omit [IsProbabilityMeasure P] in
/-- ECON Proposition 19.1. The intercept remainder mean matches the density-weighted
local linear bias to `o(∑ h_j²)` at the root effective sample size. -/
theorem mu_none (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      (mvMu P Z K h x m none n - f x * mvBll m x h n)) atTop (𝓝 0) := by
  have hS := hT.sample
  obtain ⟨Cs, hCs⟩ := hT.scale_bound
  refine tendsto_scaled_small (fun n => root_nonneg n) hCs (fun ε hε => ?_)
  filter_upwards [ll_bias_expansion hS.open_set hT.mem hT.regression_C2 hS.density_measurable
    hT.fcont hS.regression_measurable hT.kernel hT.bandwidth_zero ε hε,
    hT.expectation (hT.coord_measurable none) (boxSupported_piKernel_mul hT.kernel _)
      (g := fun _ => llResidual m x)
      (fun _ => measurable_llResidual hS.regression_measurable x)] with n hb hE
  have hE' : mvMu P Z K h x m none n = ∫ u, piKernel K u * mvCoord none u *
      llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u) := hE
  rw [hE']
  simpa only [mvCoord, mul_one, mvBll] using hb

omit [IsProbabilityMeasure P] in
/-- ECON Proposition 19.1. The slope remainder means are bounded at the root effective
sample size. -/
theorem mu_some (hT : MvSetting19 P Z f m σ₂ N x K r B h) (j : Fin d) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |Real.sqrt ((n : ℝ) * ∏ j, h n j) * mvMu P Z K h x m (some j) n| ≤ C := by
  have hS := hT.sample
  obtain ⟨Cs, hCs⟩ := hT.scale_bound
  obtain ⟨C, hC⟩ := ll_slope_bound hS.open_set hT.mem hT.regression_C2 hT.fcont hT.kernel
    hT.bandwidth_zero j
  refine ⟨|C| * |Cs|, scaled_bigO (fun n => root_nonneg n)
    (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hCs ?_⟩
  filter_upwards [hC, hT.expectation (hT.coord_measurable (some j))
    (boxSupported_piKernel_mul hT.kernel _) (g := fun _ => llResidual m x)
    (fun _ => measurable_llResidual hS.regression_measurable x)] with n hn hE
  have hE' : mvMu P Z K h x m (some j) n = ∫ u, piKernel K u * mvCoord (some j) u *
      llResidual m x (mvPoint (h n) x u) * f (mvPoint (h n) x u) := hE
  rw [hE']
  simpa only [mvCoord] using hn

omit [IsProbabilityMeasure P] in
/-- ECON Proposition 19.1. The scaled local linear bias is bounded. -/
theorem bll_bound (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    ∃ C, ∀ᶠ n : ℕ in atTop,
      |Real.sqrt ((n : ℝ) * ∏ j, h n j) * (f x * mvBll m x h n)| ≤ C := by
  obtain ⟨Cs, hCs⟩ := hT.scale_bound
  refine ⟨_, scaled_bigO (C := |f x| * ∑ j, |fderiv ℝ (fderiv ℝ m) x
      (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) / 2|)
    (fun n => root_nonneg n) (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hCs
    (Eventually.of_forall fun n => ?_)⟩
  simp only [mvBll]
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_sq_bandwidth_abs_le (h n) _) (abs_nonneg _)

/-- ECON Proposition 19.1. The scaled residual sums are bounded in probability. -/
theorem E_tight (hT : MvSetting19 P Z f m σ₂ N x K r B h) (k : Option (Fin d)) :
    IsBoundedInProb (fun _ => P)
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) * mvE Z K h x m k n ω) := by
  have h1 := hT.tight (hT.coord_measurable k) (boxSupported_piKernel_mul hT.kernel _)
    (hT.coord_bound k)
  unfold mvE
  exact h1

/-- ECON Proposition 19.1. The Gaussian limit of the intercept residual sum. -/
theorem ll_base (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt ((n : ℝ) * ∏ j, h n j) * mvE Z K h x m none n ω / f x) atTop (id : ℝ → ℝ)
      (fun _ => P) (gaussianReal 0 ((kernelRoughness K) ^ d * σ₂ x / f x).toNNReal) := by
  have hK := hT.kernel
  have hfx := hT.density_pos
  have hKm := piKernel_measurable (d := d) hK
  have hKs := piKernel_box (d := d) hK
  have hBd : ∀ u : Fin d → ℝ, ‖piKernel K u‖ ≤ B ^ d := fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u)]; exact piKernel_le hK u
  have hG : Measurable (fun u : Fin d → ℝ => piKernel K u / f x) := hKm.div_const _
  have hGs : BoxSupported r (fun u : Fin d → ℝ => piKernel K u / f x) := fun u hu => by
    simp [hKs u hu]
  have hGb : ∀ u : Fin d → ℝ, ‖piKernel K u / f x‖ ≤ B ^ d / f x := fun u => by
    rw [norm_div, Real.norm_eq_abs (f x), abs_of_pos hfx]
    exact div_le_div_of_nonneg_right (hBd u) hfx.le
  have hC := hT.clt hG hGs hGb
  have hv : (∫ u : Fin d → ℝ, (piKernel K u / f x) ^ 2) * (f x * σ₂ x) =
      (kernelRoughness K) ^ d * σ₂ x / f x := by
    simp_rw [div_pow, integral_div, piKernel_roughness]
    field_simp
  rw [hv] at hC
  refine hC.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  simp only [mvE, mvCoord, normalizedKernelSum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [IsProbabilityMeasure P] in
theorem measurable_fit (hT : MvSetting19 P Z f m σ₂ N x K r B h) (n : ℕ) :
    Measurable (fun ω => ((mvGram Z K h x n ω)⁻¹ *ᵥ mvScore Z K h x n ω) none) := by
  have hS := hT.sample
  have hGm : Measurable (fun ω => mvGram Z K h x n ω) := by
    refine Measurable.of_eval_matrix _ fun k l => ?_
    simp only [mvGram, Matrix.of_apply]
    exact measurable_nks hS.measurable_pair
      (((hT.coord_measurable k).comp ((measurable_mvOffset _ x).comp measurable_fst)).mul
        ((measurable_mvCoord l).comp ((measurable_mvOffset _ x).comp measurable_fst)))
  have hScm : ∀ k, Measurable (fun ω => mvScore Z K h x n ω k) := fun k =>
    measurable_nks hS.measurable_pair
      (((hT.coord_measurable k).comp ((measurable_mvOffset _ x).comp measurable_fst)).mul
        measurable_snd)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_matrix_inv_entry hGm none k).mul (hScm k)

omit [IsProbabilityMeasure P] in
theorem gram_limit_det (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    (Matrix.diagonal (fun _ : Option (Fin d) => f x)).det ≠ 0 := by
  rw [Matrix.det_diagonal, Finset.prod_const]
  exact pow_ne_zero _ hT.density_pos.ne'

theorem gram_det_tendsto (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    TendstoInMeasure P (fun n ω => (mvGram Z K h x n ω).det) atTop
      (fun _ => (Matrix.diagonal (fun _ : Option (Fin d) => f x)).det) :=
  inMeasure_matrix_det fun k l => hT.gram_tendsto k l

theorem gram_inv_tendsto (hT : MvSetting19 P Z f m σ₂ N x K r B h) (k : Option (Fin d)) :
    TendstoInMeasure P (fun n ω => (mvGram Z K h x n ω)⁻¹ none k) atTop
      (fun _ => if k = none then (f x)⁻¹ else 0) := by
  have hf0 : f x ≠ 0 := hT.density_pos.ne'
  have hinv : (Matrix.diagonal (fun _ : Option (Fin d) => f x))⁻¹ =
      Matrix.diagonal (fun _ => (f x)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ hf0]
  have h1 := inMeasure_matrix_inv hT.gram_limit_det (fun k l => hT.gram_tendsto k l) none k
  rw [hinv, Matrix.diagonal_apply] at h1
  by_cases hk : k = none
  · subst hk
    simpa using h1
  · simpa [hk, Ne.symm hk] using h1

set_option maxHeartbeats 1600000 in
/-- ECON Proposition 19.1. The local linear part, written with the normalized Gram matrix and
score vector. -/
theorem ll_limit (hT : MvSetting19 P Z f m σ₂ N x K r B h) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      (((mvGram Z K h x n ω)⁻¹ *ᵥ mvScore Z K h x n ω) none - m x -
        ∑ j, h n j ^ 2 * (fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.basisFun (Fin d) ℝ j)
          (EuclideanSpace.basisFun (Fin d) ℝ j) / 2)))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 ((kernelRoughness K) ^ d * σ₂ x / f x).toNNReal) := by
  have hf0 : f x ≠ 0 := hT.density_pos.ne'
  let A : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) * ∏ j, h n j)
  let y : Option (Fin d) → ℝ := fun k => if k = none then (f x)⁻¹ else 0
  let w : Option (Fin d) → ℕ → ℝ := fun k n =>
    Option.elim k (A n * (f x * mvBll m x h n)) (fun j => A n * mvMu P Z K h x m (some j) n)
  have hW : ∀ k, TendstoInMeasure P (fun n ω => A n * mvR Z K h x m k n ω - w k n) atTop
      (fun _ => 0) := by
    intro k
    cases k with
    | none =>
      have h1 := inMeasure_add (hT.rem_negligible none) (inMeasure_const (P := P) hT.mu_none)
      rw [zero_add] at h1
      exact inMeasure_congr h1 (Eventually.of_forall fun n ω => by
        simp only [w, A, Option.elim]; ring)
    | some j =>
      exact inMeasure_congr (U := fun (n : ℕ) ω => A n * (mvR Z K h x m (some j) n ω -
        mvMu P Z K h x m (some j) n)) (hT.rem_negligible (some j))
        (Eventually.of_forall fun n ω => by simp only [w, A, Option.elim]; ring)
  have hwb : ∀ k, ∃ C, ∀ᶠ n in atTop, |w k n| ≤ C := by
    intro k
    cases k with
    | none => exact hT.bll_bound
    | some j => exact hT.mu_some j
  let Θ : Option (Fin d) → ℕ → Ω → ℝ := fun k n ω =>
    A n * mvE Z K h x m k n ω * ((mvGram Z K h x n ω)⁻¹ none k - y k) +
      ((mvGram Z K h x n ω)⁻¹ none k * (A n * mvR Z K h x m k n ω) - y k * w k n)
  have hΘ : ∀ k, TendstoInMeasure P (Θ k) atTop (fun _ => 0) := by
    intro k
    have hd := inMeasure_sub (hT.gram_inv_tendsto k)
      (inMeasure_const (P := P) (tendsto_const_nhds (x := y k)))
    rw [sub_self] at hd
    have h1 := inMeasure_tight_mul (hT.E_tight k) hd
    obtain ⟨C, hC⟩ := hwb k
    have h2 := inMeasure_mul_sub (hT.gram_inv_tendsto k) (hW k) hC
    have h3 := inMeasure_add h1 h2
    rw [zero_add] at h3
    exact h3
  have hsum := inMeasure_sum hΘ
  simp only [Finset.sum_const_zero] at hsum
  let F := fun (n : ℕ) ω => A n * (((mvGram Z K h x n ω)⁻¹ *ᵥ mvScore Z K h x n ω) none -
    m x - mvBll m x h n)
  have hFm : ∀ n, AEMeasurable (F n) P := fun n =>
    (measurable_const.mul (((hT.measurable_fit n).sub_const _).sub_const _)).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub F id hT.ll_base
    (inMeasure_of_eq_off hT.gram_det_tendsto hT.gram_limit_det hsum
      (Eventually.of_forall fun n ω hdetne => ?_)) hFm
  exact ll_split hf0 (fun k => (mvGram Z K h x n ω)⁻¹ none k) (fun k => mvE Z K h x m k n ω)
    (fun k => mvR Z K h x m k n ω) (fun j => mvMu P Z K h x m (some j) n)
    (ll_fit_identity Z K h x m n ω (hT.bandwidth_pos n) hdetne)

end MvSetting19

end Hansen_METRICS.Ch19
