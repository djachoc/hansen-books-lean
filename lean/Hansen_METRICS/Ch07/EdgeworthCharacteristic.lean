import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch07

/-- ECON Theorem 7.15.
The characteristic function along any fixed direction has a fourth-order
Taylor polynomial with a genuine little-o remainder under four moments. -/
theorem edgeworth_projection_charFun_fourth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (h4 : MemLp id 4 μ) (v : E) :
    (fun t : ℝ => charFun μ (t • v) -
      ∑ j ∈ Finset.range 5,
        (j.factorial : ℂ)⁻¹ * ((t : ℂ) * I)^j *
          Complex.ofReal (∫ x, (⟪v,x⟫ : ℝ)^j ∂μ)) =o[𝓝 0] (fun t : ℝ => t ^ 4) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  have hL : Continuous L := L.continuous
  have hL4 : MemLp id 4 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).mpr (h4.continuousLinearMap_comp L)
  have hEq (t : ℝ) : charFun μ (t • v) = charFun (μ.map L) t := by
    rw [charFun_apply, charFun_apply_real, integral_map hL.aemeasurable (by fun_prop)]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [L, inner_smul_right, real_inner_comm]
  have hmoment (j : ℕ) : (∫ x : ℝ, x ^ j ∂μ.map L) = ∫ x : E, (⟪v,x⟫ : ℝ)^j ∂μ :=
    integral_map hL.aemeasurable (by fun_prop)
  have hTaylor (t : ℝ) : taylorWithinEval (charFun (μ.map L)) 4 univ 0 t =
      ∑ j ∈ Finset.range 5,
        (j.factorial : ℂ)⁻¹ * ((t : ℂ) * I)^j *
          Complex.ofReal (∫ x, (⟪v,x⟫ : ℝ)^j ∂μ) := by
    simpa only [hmoment] using taylorWithinEval_charFun_zero hL4 t
  simp_rw [hEq, ← hTaylor]
  simpa only [sub_zero] using
    taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_charFun hL4)

private theorem edgeworth_complex_pow_littleO {m n : ℕ} (h : m < n) :
    (fun t : ℝ => (t : ℂ)^n) =o[𝓝 0] (fun t : ℝ => (t : ℂ)^m) :=
  (isLittleO_pow_pow (𝕜 := ℂ) h).comp_tendsto (by
    simpa using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto)

/-- ECON Theorem 7.15.
For a centered characteristic function, taking the logarithm leaves the
quadratic and cubic terms unchanged and changes the quartic coefficient
from the fourth moment to the fourth cumulant. -/
theorem edgeworth_quartic_log_of_centered
    {f : ℝ → ℂ} {a b c : ℂ}
    (h : (fun t : ℝ => f t - (1 + a*(t : ℂ)^2 + b*(t : ℂ)^3 + c*(t : ℂ)^4)) =o[𝓝 0]
      (fun t : ℝ => (t : ℂ)^4)) :
    (fun t : ℝ => log (f t) -
      (a*(t : ℂ)^2 + b*(t : ℂ)^3 + (c - a^2/2)*(t : ℂ)^4)) =o[𝓝 0]
      (fun t : ℝ => (t : ℂ)^4) := by
  let g : ℝ → ℂ := fun t => f t - 1
  let p : ℝ → ℂ := fun t => a*(t : ℂ)^2
  have ha : p =O[𝓝 0] (fun t : ℝ => (t : ℂ)^2) :=
    (isBigO_refl _ _).const_mul_left a
  have hb : (fun t : ℝ => b*(t : ℂ)^3) =O[𝓝 0] (fun t : ℝ => (t : ℂ)^3) :=
    (isBigO_refl _ _).const_mul_left b
  have hc : (fun t : ℝ => c*(t : ℂ)^4) =O[𝓝 0] (fun t : ℝ => (t : ℂ)^4) :=
    (isBigO_refl _ _).const_mul_left c
  have h43 := (edgeworth_complex_pow_littleO (show 3 < 4 by decide)).isBigO
  have h32 := (edgeworth_complex_pow_littleO (show 2 < 3 by decide)).isBigO
  have hgsub : (fun t => g t - p t) =O[𝓝 0] (fun t : ℝ => (t : ℂ)^3) :=
    ((h.isBigO.trans h43).add (hb.add (hc.trans h43))).congr_left fun t => by dsimp [g,p]; ring
  have hg : g =O[𝓝 0] (fun t : ℝ => (t : ℂ)^2) :=
    ((hgsub.trans h32).add ha).congr_left fun t => by ring
  have hsq : (fun t => g t ^ 2 - p t ^ 2) =o[𝓝 0] (fun t : ℝ => (t : ℂ)^4) := by
    have h5 : (fun t : ℝ => (t : ℂ)^3 * (t : ℂ)^2) =o[𝓝 0] (fun t : ℝ => (t : ℂ)^4) :=
      (edgeworth_complex_pow_littleO (show 4 < 5 by decide)).congr_left fun t => by ring
    exact ((hgsub.mul (hg.add ha)).trans_isLittleO h5).congr_left fun t => by ring
  have hp_cont : Continuous (fun t : ℝ => (t : ℂ)^2) := by fun_prop
  have hg0 : Tendsto g (𝓝 0) (𝓝 0) := hg.trans_tendsto (by
    simpa using hp_cont.continuousAt (x := (0 : ℝ)).tendsto)
  have hlog : (fun t => log (f t) - (g t - g t ^ 2 / 2)) =o[𝓝 0]
      (fun t : ℝ => (t : ℂ)^4) := by
    have hh := ((Complex.log_sub_logTaylor_isBigO 2).comp_tendsto hg0).trans (hg.pow 3)
    have h6 : (fun t : ℝ => ((t : ℂ)^2)^3) =o[𝓝 0] (fun t : ℝ => (t : ℂ)^4) :=
      (edgeworth_complex_pow_littleO (show 4 < 6 by decide)).congr_left fun t => by ring
    refine (hh.trans_isLittleO h6).congr_left fun t => ?_
    have h1 : 1 + g t = f t := by dsimp [g]; ring
    simp only [Function.comp_apply, h1, Complex.logTaylor_succ, Complex.logTaylor_zero, 
      Pi.add_apply, zero_add]
    ring
  exact ((hlog.add h).sub (hsq.const_mul_left (1/2))).congr_left fun t => by
    dsimp [g,p]
    ring

private theorem edgeworth_invSqrt_time :
    Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem edgeworth_cast_invSqrt_sq (n : ℕ) :
    (Complex.ofReal ((Real.sqrt (n : ℝ))⁻¹))^2 = (n : ℂ)⁻¹ := by
  norm_cast
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_natCast]

/-- ECON Theorem 7.15.
At each fixed Fourier direction the characteristic function of the
normalized iid sum has both Edgeworth corrections and an (o(n^{-1}))
remainder. The argument applies to any centered characteristic function
with the displayed quartic Taylor expansion. -/
theorem edgeworth_normalized_power_two_terms
    {f : ℝ → ℂ} {a b c : ℂ}
    (hf : Tendsto f (𝓝 0) (𝓝 1))
    (h : (fun t : ℝ => f t - (1 + a*(t : ℂ)^2 + b*(t : ℂ)^3 + c*(t : ℂ)^4)) =o[𝓝 0]
      (fun t : ℝ => (t : ℂ)^4)) :
    let s := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
    (fun n : ℕ => (f (s n)) ^ n -
      exp a * (1 + b * (s n : ℂ) + (c - a^2/2 + b^2/2) * (n : ℂ)⁻¹)) =o[atTop]
      (fun n : ℕ => (n : ℂ)⁻¹) := by
  intro s
  let d := c - a^2/2
  let g := fun n : ℕ => (n : ℂ) * log (f (s n)) - a
  let p := fun n : ℕ => b * (s n : ℂ)
  have hsc (n : ℕ) (hn : 0 < n) : (n : ℂ) * (s n : ℂ)^2 = 1 := by
    rw [edgeworth_cast_invSqrt_sq n, mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  have hlog := (edgeworth_quartic_log_of_centered h).comp_tendsto edgeworth_invSqrt_time
  have hrem : (fun n => g n - (p n + d*(s n : ℂ)^2)) =o[atTop] (fun n : ℕ => (s n : ℂ)^2) := by
    refine ((isBigO_refl (fun n : ℕ => (n : ℂ)) atTop).mul_isLittleO hlog).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change (n : ℂ) * (log (f (s n)) -
        (a*(s n : ℂ)^2 + b*(s n : ℂ)^3 + d*(s n : ℂ)^4)) =
        g n - (p n + d*(s n : ℂ)^2)
      calc
        _ = g n - ((a + p n + d*(s n : ℂ)^2) * ((n : ℂ) * (s n : ℂ)^2) - a) := by
          dsimp [g,p]; ring
        _ = _ := by rw [hsc n hn, mul_one]; ring
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change (n : ℂ) * (s n : ℂ)^4 = (s n : ℂ)^2
      calc
        _ = ((n : ℂ) * (s n : ℂ)^2) * (s n : ℂ)^2 := by ring
        _ = _ := by rw [hsc n hn, one_mul]
  have hpow21 := (edgeworth_complex_pow_littleO (show 1 < 2 by decide)).comp_tendsto
    edgeworth_invSqrt_time
  have hpow32 := (edgeworth_complex_pow_littleO (show 2 < 3 by decide)).comp_tendsto
    edgeworth_invSqrt_time
  have hp : p =O[atTop] (fun n : ℕ => (s n : ℂ)) := (isBigO_refl _ _).const_mul_left b
  have hsub : (fun n => g n - p n) =O[atTop] (fun n : ℕ => (s n : ℂ)^2) :=
    (hrem.isBigO.add ((isBigO_refl _ _).const_mul_left d)).congr_left fun n => by ring
  have h2o : (fun n : ℕ => (s n : ℂ)^2) =o[atTop] (fun n : ℕ => (s n : ℂ)) :=
    hpow21.congr_right fun n => pow_one (s n : ℂ)
  have hg : g =O[atTop] (fun n : ℕ => (s n : ℂ)) :=
    ((hsub.trans h2o.isBigO).add hp).congr_left fun n => by ring
  have hsq : (fun n => g n ^ 2 - p n ^ 2) =o[atTop] (fun n : ℕ => (s n : ℂ)^2) := by
    have h3 : (fun n : ℕ => (s n : ℂ)^2 * (s n : ℂ)) =o[atTop] (fun n : ℕ => (s n : ℂ)^2) :=
      hpow32.congr (fun _ => by dsimp [s]; ring) (fun _ => rfl)
    exact ((hsub.mul (hg.add hp)).trans_isLittleO h3).congr_left fun n => by ring
  have hs0 : Tendsto (fun n : ℕ => (s n : ℂ)) atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0)
    simpa only [ofReal_zero] using (continuous_ofReal.tendsto (0 : ℝ)).comp edgeworth_invSqrt_time
  have hg0 := hg.trans_tendsto hs0
  have hExp : (fun n => exp (g n) - (1 + g n + g n^2/2)) =o[atTop]
      (fun n : ℕ => (s n : ℂ)^2) := by
    refine (((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hg0).trans_isBigO
      (hg.pow 2)).congr_left fun n => ?_
    simp [Finset.sum_range_succ]
  have hSum := ((hExp.add hrem).add (hsq.const_mul_left (1/2))).const_mul_left (exp a)
  refine hSum.congr' ?_ ?_
  · filter_upwards [(hf.comp edgeworth_invSqrt_time).eventually_ne
      (by norm_num : (1 : ℂ) ≠ 0)] with n hfn
    have hfn' : f (s n) ≠ 0 := hfn
    have hexp : exp a * exp (g n) = f (s n)^n := by
      rw [← exp_add, show a + g n = (n : ℂ) * log (f (s n)) by dsimp [g]; ring,
        exp_nat_mul, exp_log hfn']
    rw [← hexp, ← edgeworth_cast_invSqrt_sq n]
    dsimp [p,d]
    ring
  · exact Eventually.of_forall edgeworth_cast_invSqrt_sq


/-- ECON Theorem 7.15.
The normalized-iid characteristic-function expansion at a fixed Fourier
direction has the Gaussian leading term, projected third cumulant, and
the projected fourth cumulant and squared third cumulant. -/
theorem edgeworth_projected_normalized_charFun_two_terms
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (h4 : MemLp id 4 μ) (v : E)
    (hmean : (∫ x, (⟪v,x⟫ : ℝ) ∂μ) = 0) :
    let m := fun j : ℕ => ∫ x, (⟪v,x⟫ : ℝ)^j ∂μ
    let a : ℂ := -(Complex.ofReal (m 2))/2
    let b : ℂ := -I * (Complex.ofReal (m 3))/6
    let c : ℂ := (Complex.ofReal (m 4))/24
    let s := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
    (fun n : ℕ => (charFun μ (s n • v)) ^ n -
      exp a * (1 + b * (s n : ℂ) + (c - a^2/2 + b^2/2) * (n : ℂ)⁻¹)) =o[atTop]
      (fun n : ℕ => (n : ℂ)⁻¹) := by
  intro m a b c s
  have hp (t : ℝ) :
      (∑ j ∈ Finset.range 5, (j.factorial : ℂ)⁻¹ * ((t : ℂ) * I)^j * Complex.ofReal (m j)) =
        1 + a*(t : ℂ)^2 + b*(t : ℂ)^3 + c*(t : ℂ)^4 := by
    have hm0 : m 0 = 1 := by simp [m]
    have hm1 : m 1 = 0 := by simpa only [m, pow_one] using hmean
    have hi3 : I^3 = -I := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, I_sq, neg_one_mul]
    have hi4 : I^4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, I_sq]; norm_num
    dsimp [a,b,c]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hm0, hm1,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, add_zero, mul_pow, I_sq, hi3, hi4]
    norm_num [Nat.factorial]
    ring
  have hT := edgeworth_projection_charFun_fourth h4 v
  change (fun t : ℝ => charFun μ (t • v) -
    ∑ j ∈ Finset.range 5, (j.factorial : ℂ)⁻¹ * ((t : ℂ) * I)^j * Complex.ofReal (m j)) =o[𝓝 0]
    (fun t : ℝ => t ^ 4) at hT
  simp_rw [hp] at hT
  have hTC : (fun t : ℝ => charFun μ (t • v) -
      (1 + a*(t : ℂ)^2 + b*(t : ℂ)^3 + c*(t : ℂ)^4)) =o[𝓝 0] (fun t : ℝ => (t : ℂ)^4) :=
    hT.trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      simp [norm_pow]))
  have hC : ContinuousAt (fun t : ℝ => charFun μ (t • v)) 0 :=
    (continuous_charFun.comp (continuous_id.smul continuous_const)).continuousAt
  have hC0 : Tendsto (fun t : ℝ => charFun μ (t • v)) (𝓝 0) (𝓝 1) := by
    simpa [charFun_zero] using hC.tendsto
  exact edgeworth_normalized_power_two_terms hC0 hTC

end Hansen_METRICS.Ch07
