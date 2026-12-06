import Hansen_PSE.Ch09.Edgeworth.CDFLipschitz
import Hansen_PSE.Ch09.Edgeworth.UniformCDFTransfer

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Polynomial Asymptotics
open scoped Topology Interval NNReal

namespace Hansen_PSE.Ch09

open SmoothEdgeworth

private theorem studentization_gaussian_cdf_derivative (x : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x := by
  let φ := gaussianPDFReal 0 1
  have hi : Integrable φ := integrable_gaussianPDFReal _ _
  have heq : cdf (gaussianReal 0 1) =
      fun z => (∫ t in (0 : ℝ)..z, φ t) + (∫ t in Iic (0 : ℝ), φ t) := by
    funext z
    rw [edgeworth_gaussian_cdf_as_integral,← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      sub_add_cancel]
  rw [heq]
  apply HasDerivAt.add_const
  apply intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable)
  · exact hi.aestronglyMeasurable.stronglyMeasurableAtFilter
  · dsimp [φ,gaussianPDFReal_def]; fun_prop

private theorem studentization_scale_poly_bound (p : Polynomial ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 1 ≤ a → ∀ x : ℝ,
      |x ^ k * (p.eval (a * x) * gaussianPDFReal 0 1 (a * x)) -
        x ^ k * (p.eval x * gaussianPDFReal 0 1 x)| ≤ B * (a - 1) := by
  let φ := gaussianPDFReal 0 1
  let q := p.derivative - X * p
  obtain ⟨B,hB,hq⟩ := edgeworth_polynomial_gaussian_uniform_bound (X ^ (k + 1) * q)
  refine ⟨B,hB,fun a ha x => ?_⟩
  have hd (s : ℝ) : HasDerivAt (fun t => x ^ k * (p.eval (t * x) * φ (t * x)))
      (x ^ (k + 1) * (q.eval (s * x) * φ (s * x))) s := by
    convert (((edgeworth_gaussian_polynomial_hasDerivAt p (s * x)).comp s
      ((hasDerivAt_id s).mul_const x)).const_mul (x ^ k)) using 1
    · rfl
    · simp only [q,φ,pow_succ,one_mul]
      ring
  have hbound (s : ℝ) (hs : s ∈ Icc 1 a) :
      ‖x ^ (k + 1) * (q.eval (s * x) * φ (s * x))‖ ≤ B := by
    have hAbs : |x| ≤ |s * x| := by
      rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs.1)]
      exact le_mul_of_one_le_left (abs_nonneg _) hs.1
    calc
      ‖x ^ (k + 1) * (q.eval (s * x) * φ (s * x))‖ =
          |x| ^ (k + 1) * |q.eval (s * x) * φ (s * x)| := by
        rw [Real.norm_eq_abs,abs_mul,abs_pow]
      _ ≤ |s * x| ^ (k + 1) * |q.eval (s * x) * φ (s * x)| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hAbs _) (abs_nonneg _)
      _ ≤ B := by
        simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,abs_mul,
          abs_pow,mul_assoc,φ] using hq (s * x)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (1 : ℝ)) (b := a) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hbound s (Ico_subset_Icc_self hs)) a ⟨ha,le_rfl⟩
  simpa only [Real.norm_eq_abs,one_mul] using hm

private theorem studentization_scale_cdf_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 1 ≤ a → ∀ x : ℝ,
      |cdf (gaussianReal 0 1) (a * x) - cdf (gaussianReal 0 1) x -
        (a - 1) * x * gaussianPDFReal 0 1 x| ≤ B * (a - 1) ^ 2 := by
  let φ := gaussianPDFReal 0 1
  obtain ⟨B,hB,h⟩ := studentization_scale_poly_bound (1 : Polynomial ℝ) 1
  refine ⟨B,hB,fun a ha x => ?_⟩
  have hd (s : ℝ) : HasDerivAt (fun t =>
      cdf (gaussianReal 0 1) (t * x) - (t - 1) * (x * φ x))
      (x * φ (s * x) - x * φ x) s := by
    convert ((studentization_gaussian_cdf_derivative (s * x)).comp s
      ((hasDerivAt_id s).mul_const x)).sub
      (((hasDerivAt_id s).sub_const 1).mul_const (x * φ x)) using 1
    · rfl
    · simp only [one_mul,φ]
      ring
  have hb (s : ℝ) (hs : s ∈ Icc 1 a) : ‖x * φ (s * x) - x * φ x‖ ≤ B * (a - 1) := by
    exact (by simpa [φ,Real.norm_eq_abs] using h s hs.1 x :
      ‖x * φ (s * x) - x * φ x‖ ≤ B * (s - 1)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) hB)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (1 : ℝ)) (b := a) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hb s (Ico_subset_Icc_self hs)) a ⟨ha,le_rfl⟩
  convert hm using 1
  · rw [Real.norm_eq_abs]
    simp only [one_mul,sub_self,zero_mul,sub_zero,φ]
    ring_nf
  · ring

/-- PSE Theorem 9.12. The factor converting the studentized CDF threshold for divisor
$n-1$ to the threshold for divisor $n$. -/
def studentizationThresholdScale (n : ℕ) : ℝ := (Real.sqrt (1 - (n : ℝ)⁻¹))⁻¹

private theorem studentization_threshold_scale_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * (studentizationThresholdScale n - 1)) atTop (𝓝 (1 / 2)) := by
  let b : ℕ → ℝ := fun n => Real.sqrt (1 - (n : ℝ)⁻¹)
  have hb : Tendsto b atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)))
    have hs : ContinuousAt Real.sqrt (1 : ℝ) := Real.continuous_sqrt.continuousAt
    change Tendsto (Real.sqrt ∘ (fun n : ℕ => 1 - (n : ℝ)⁻¹)) atTop (𝓝 1)
    simpa only [Real.sqrt_one] using hs.tendsto.comp hn
  have hden : Tendsto (fun n => b n * (1 + b n)) atTop (𝓝 (2 : ℝ)) := by
    convert hb.mul (tendsto_const_nhds.add hb :
      Tendsto (fun n => 1 + b n) atTop (𝓝 (1 + 1))) using 1
    norm_num
  have hlim : Tendsto (fun n => (b n * (1 + b n))⁻¹) atTop (𝓝 ((2 : ℝ)⁻¹)) :=
    hden.inv₀ (by norm_num)
  rw [one_div]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hPos : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn')
  have hb' : 0 < b n := Real.sqrt_pos.mpr hPos
  have hb2 : b n ^ 2 = 1 - (n : ℝ)⁻¹ := Real.sq_sqrt hPos.le
  have hv : (n : ℝ) * (1 - b n) * (1 + b n) = 1 := by
    calc
      _ = (n : ℝ) * (1 - b n ^ 2) := by ring
      _ = 1 := by rw [hb2,sub_sub_cancel,mul_inv_cancel₀ (by positivity)]
  have hbadd : 0 < 1 + b n := by positivity
  change (b n * (1 + b n))⁻¹ = (n : ℝ) * ((b n)⁻¹ - 1)
  field_simp [hb'.ne',hbadd.ne']
  nlinarith only [hv]

private theorem studentization_threshold_scale_ge {n : ℕ} (hn : 1 < n) :
    1 ≤ studentizationThresholdScale n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < Real.sqrt (1 - (n : ℝ)⁻¹) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hn'))
  have hb₁ : Real.sqrt (1 - (n : ℝ)⁻¹) ≤ 1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self _ (inv_nonneg.mpr (by positivity)))
      _ = 1 := Real.sqrt_one
  exact (one_le_inv₀ hb).2 hb₁

/-- PSE Theorem 9.12. Rescaling the cutoff for an unbiased sample covariance adds
$x/2$ to the second correction polynomial and leaves the uniform remainder order intact. -/
theorem studentization_divisor_edgeworth_transfer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℕ → Ω → ℝ) (p₁ p₂ : Polynomial ℝ)
    (h : (fun n : ℕ => ⨆ x : ℝ,
      |P.real {ω | T n ω ≤ x} -
        (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
          (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) :
    (fun n : ℕ => ⨆ x : ℝ,
      |P.real {ω | T n ω ≤ studentizationThresholdScale n * x} -
        (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
          (n : ℝ)⁻¹ * (p₂ + C (1 / 2) * X).eval x * gaussianPDFReal 0 1 x)|)
      =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let φ := gaussianPDFReal 0 1
  let Φ := cdf (gaussianReal 0 1)
  let u : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  let v : ℕ → ℝ := fun n => (Real.sqrt (n : ℝ))⁻¹
  let Δ : ℕ → ℝ := fun n => studentizationThresholdScale n - 1
  let A : ℕ → ℝ → ℝ := fun n x => Φ x + v n * p₁.eval x * φ x + u n * p₂.eval x * φ x
  let R : ℕ → ℝ → ℝ := fun n x => P.real {ω | T n ω ≤ x} - A n x
  let e : ℕ → ℝ := fun n => ⨆ x : ℝ, |R n x|
  have he : e =o[atTop] u := h
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hv : Tendsto v atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hΔ₁ : Tendsto (fun n : ℕ => (n : ℝ) * Δ n) atTop (𝓝 (1 / 2)) :=
    studentization_threshold_scale_limit
  have hΔ₀ : Tendsto Δ atTop (𝓝 0) := by
    simpa only [mul_zero] using (hΔ₁.mul hu).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      simp [u,mul_right_comm,mul_inv_cancel₀ hn'])
  have hΔe : Tendsto (fun n : ℕ => (n : ℝ) * |Δ n - u n / 2|) atTop (𝓝 0) := by
    have ht := (hΔ₁.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).abs
    simp only [sub_self,abs_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := by positivity
    calc
      |(n : ℝ) * Δ n - 1 / 2| = |(n : ℝ) * (Δ n - u n / 2)| := by
        congr 1
        dsimp only [u]
        field_simp
      _ = _ := by rw [abs_mul,abs_of_pos hN]
  have hRe : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 0) := by
    have hQuo := (isLittleO_iff_tendsto' (f := e) (g := u) (l := atTop) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hN : (n : ℝ) ≠ 0 := by positivity
      simp [u, hN])).1 he
    simpa only [u,div_inv_eq_mul,mul_comm] using hQuo
  obtain ⟨Br₁,_,hr₁⟩ := edgeworth_polynomial_gaussian_uniform_bound p₁
  obtain ⟨Br₂,_,hr₂⟩ := edgeworth_polynomial_gaussian_uniform_bound p₂
  have her (n : ℕ) (x : ℝ) : |R n x| ≤ e n := by
    apply le_ciSup (f := fun t : ℝ => |R n t|) _ x
    refine ⟨1 + |v n| * Br₁ + |u n| * Br₂, Set.forall_mem_range.2 fun t => ?_⟩
    have hp : 0 ≤ P.real {ω | T n ω ≤ t} := measureReal_nonneg
    have hp' : P.real {ω | T n ω ≤ t} ≤ 1 := by
      simpa [measureReal_def] using
        (measureReal_mono (μ := P) (Set.subset_univ {ω | T n ω ≤ t}))
    have hΦ : 0 ≤ Φ t := cdf_nonneg _ _
    have hΦ' : Φ t ≤ 1 := cdf_le_one _ _
    have hb : |P.real {ω | T n ω ≤ t} - Φ t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hdecomp : R n t = (P.real {ω | T n ω ≤ t} - Φ t) -
        v n * (p₁.eval t * φ t) - u n * (p₂.eval t * φ t) := by
      dsimp [R,A]
      ring
    rw [hdecomp]
    calc
      _ ≤ |P.real {ω | T n ω ≤ t} - Φ t| + |v n * (p₁.eval t * φ t)| +
          |u n * (p₂.eval t * φ t)| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by
        rw [abs_mul (v n),abs_mul (u n)]
        exact add_le_add (add_le_add hb (mul_le_mul_of_nonneg_left (hr₁ t) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (hr₂ t) (abs_nonneg _))
  obtain ⟨K₀,_,h₀⟩ := studentization_scale_cdf_bound
  obtain ⟨K₁,_,h₁⟩ := studentization_scale_poly_bound p₁ 0
  obtain ⟨K₂,_,h₂⟩ := studentization_scale_poly_bound p₂ 0
  obtain ⟨B,_,hb⟩ := edgeworth_polynomial_gaussian_uniform_bound (X : Polynomial ℝ)
  let budget : ℕ → ℝ := fun n =>
    e n + K₀ * (Δ n)^2 + B * |Δ n - u n / 2| + v n * K₁ * Δ n + u n * K₂ * Δ n
  have hBudget : Tendsto (fun n : ℕ => (n : ℝ) * budget n) atTop (𝓝 0) := by
    have hC := ((hΔ₁.mul hΔ₀).const_mul K₀)
    have hL := hΔe.const_mul B
    have hP₁ := (hv.mul hΔ₁).const_mul K₁
    have hP₂ := hΔ₀.const_mul K₂
    simp only [mul_zero,zero_mul] at hC hL hP₁ hP₂
    have hAll := (((hRe.add hC).add hL).add hP₁).add hP₂
    simp only [add_zero] at hAll
    refine hAll.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := by positivity
    have heq : (n : ℝ) * u n = 1 := mul_inv_cancel₀ hN
    dsimp only [budget]
    rw [mul_add,mul_add,mul_add,mul_add]
    nlinarith only [congrArg (fun y : ℝ => K₂ * Δ n * y) heq]
  let R' : ℕ → ℝ → ℝ := fun n x => P.real {ω | T n ω ≤ studentizationThresholdScale n * x} -
    (Φ x + v n * p₁.eval x * φ x + u n * (p₂ + C (1 / 2) * X).eval x * φ x)
  have hBound : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |R' n x| ≤ budget n := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn x
    let a := studentizationThresholdScale n
    have ha : 1 ≤ a := studentization_threshold_scale_ge hn
    have hEq : R' n x = R n (a * x) +
        (Φ (a * x) - Φ x - (a - 1) * x * φ x) + (Δ n - u n / 2) * (x * φ x) +
        v n * (p₁.eval (a * x) * φ (a * x) - p₁.eval x * φ x) +
        u n * (p₂.eval (a * x) * φ (a * x) - p₂.eval x * φ x) := by
      dsimp only [R',R,A,a,Δ]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      ring
    rw [hEq]
    have hz : |x * φ x| ≤ B := by simpa [φ] using hb x
    have h₁' : |p₁.eval (a * x) * φ (a * x) - p₁.eval x * φ x| ≤ K₁ * Δ n := by
      simpa [φ,a,Δ] using h₁ a ha x
    have h₂' : |p₂.eval (a * x) * φ (a * x) - p₂.eval x * φ x| ≤ K₂ * Δ n := by
      simpa [φ,a,Δ] using h₂ a ha x
    calc
      _ ≤ |R n (a * x)| + |Φ (a * x) - Φ x - (a - 1) * x * φ x| +
          |(Δ n - u n / 2) * (x * φ x)| +
          |v n * (p₁.eval (a * x) * φ (a * x) - p₁.eval x * φ x)| +
          |u n * (p₂.eval (a * x) * φ (a * x) - p₂.eval x * φ x)| := by
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ budget n := by
        rw [abs_mul (Δ n - u n / 2) (x * φ x),abs_mul (v n),abs_mul (u n),
          abs_of_nonneg (by dsimp [v]; positivity : 0 ≤ v n),
          abs_of_nonneg (by dsimp [u]; positivity : 0 ≤ u n)]
        have h₀' : |Φ (a * x) - Φ x - (a - 1) * x * φ x| ≤ K₀ * (Δ n)^2 := h₀ a ha x
        dsimp only [budget]
        rw [mul_comm B, mul_assoc (v n), mul_assoc (u n)]
        gcongr
        exact her n _
  change (fun n : ℕ => ⨆ x : ℝ, |R' n x|) =o[atTop] u
  exact edgeworth_uniform_littleO_from_scaled_budget R' hBound hBudget

end Hansen_PSE.Ch09
