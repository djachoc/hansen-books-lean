import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Hansen_PSE.Ch09.Edgeworth.Truncation

noncomputable section

open Filter MeasureTheory Complex

namespace Hansen_PSE.Ch09.SmoothEdgeworth

def edgeworthComplexTaylorFourth (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 5, z^j / (j.factorial : ℂ)

/-- PSE Theorem 9.11.
The quartic exponential remainder has the same fourth-moment majorant
throughout the bounded real-part strip used for complex directional disks. -/
theorem edgeworth_complex_TaylorFourth_remainder
    (z : ℂ) (hz : z.re ≤ 1) :
    ‖exp z - edgeworthComplexTaylorFourth z‖ ≤ (Real.exp 1 + 5) * ‖z‖^4 * min 1 ‖z‖ := by
  by_cases h : ‖z‖ ≤ 1
  · rw [min_eq_right h, edgeworthComplexTaylorFourth]
    have h' := Complex.exp_bound (n := 5) h (by decide)
    norm_num at h'
    exact h'.trans (calc
      _ ≤ ‖z‖^5 * (Real.exp 1 + 5) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos 1]) (by positivity)
      _ = _ := by ring)
  · have h₁ : 1 ≤ ‖z‖ := by linarith
    rw [min_eq_left h₁, mul_one]
    have hpow (j : ℕ) (hj : j ∈ Finset.range 5) :
        ‖z^j / (j.factorial : ℂ)‖ ≤ ‖z‖^4 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hjf : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact (div_le_self (by positivity) hjf).trans
        (pow_le_pow_right₀ h₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    calc
      _ ≤ ‖exp z‖ + ‖edgeworthComplexTaylorFourth z‖ := norm_sub_le _ _
      _ ≤ Real.exp 1 * ‖z‖^4 + ∑ _j ∈ Finset.range 5, ‖z‖^4 := by
        apply add_le_add
        · rw [norm_exp]
          exact (Real.exp_le_exp.2 hz).trans
            (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ h₁))
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpow)
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- PSE Theorem 9.11.
The complex quartic Taylor remainder under a fourth-moment envelope is
bounded by a common modulus. The modulus does not depend on the Fourier
direction. -/
theorem edgeworth_complex_TaylorFourth_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℂ} {W : Ω → ℝ}
    {r : ℝ} (hr : 0 ≤ r)
    (hW : AEMeasurable W μ) (h4 : Integrable (fun x => W x ^ 4) μ)
    (hRe : ∀ᵐ x ∂μ, (Z x).re ≤ 1) (hW₀ : ∀ᵐ x ∂μ, 0 ≤ W x)
    (hBound : ∀ᵐ x ∂μ, ‖Z x‖ ≤ r * W x) :
    ‖∫ x, exp (Z x) - edgeworthComplexTaylorFourth (Z x) ∂μ‖ ≤
      (Real.exp 1 + 5) * r^4 * ∫ x, W x^4 * min 1 (r * W x) ∂μ := by
  let M (x : Ω) := W x^4 * min 1 (r * W x)
  have hMi : Integrable M μ := by
    apply h4.mono' (by dsimp [M]; fun_prop)
    filter_upwards [hW₀] with x hx
    have hmin : 0 ≤ min 1 (r * W x) := le_min zero_le_one (mul_nonneg hr hx)
    dsimp [M]
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx _) hmin)]
    exact mul_le_of_le_one_right (pow_nonneg hx _) (min_le_left _ _)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hMi.const_mul _)
  filter_upwards [hRe, hW₀, hBound] with x hx hx₀ hxB
  calc
    _ ≤ (Real.exp 1 + 5) * ‖Z x‖^4 * min 1 ‖Z x‖ := edgeworth_complex_TaylorFourth_remainder _ hx
    _ ≤ (Real.exp 1 + 5) * (r*W x)^4 * min 1 (r*W x) := by gcongr
    _ = _ := by dsimp [M]; rw [mul_pow]; ring


open Set
open scoped Topology
/-- PSE Theorem 9.11.
For every degree through four, clipping changes the complex normalized
directional moment by (o(n^{-2})) times the corresponding power of
the directional bound. The error sequence does not depend on the direction. -/
theorem edgeworth_clipped_complex_moment_uniform_omission
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {v : Ω → ℝ} (hv : Measurable v) (hv₀ : ∀ x, 0 ≤ v x)
    (h4 : Integrable (fun x => v x ^ 4) P) {j : ℕ} (hj : j ≤ 4) :
    ∀ n : ℕ, 0 < n → ∀ (Z : Ω → ℂ) (L : ℝ), AEMeasurable Z P → 0 ≤ L →
        (∀ᵐ x ∂P, ‖Z x‖ ≤ L * v x) →
        let T := {x | v x ≤ Real.sqrt (n : ℝ)}
        let s := (Real.sqrt (n : ℝ))⁻¹
        (n : ℝ)^2 * ‖(∫ x, ((s : ℂ) * Z x)^j ∂P) -
          (∫ x in T, ((s : ℂ) * Z x)^j ∂P)‖ ≤ L^j *
          ((Real.sqrt (n : ℝ))^(4-j) * ∫ x in {x | Real.sqrt (n : ℝ) < v x}, v x^j ∂P) := by
  let Tail (n : ℕ) := {x | Real.sqrt (n : ℝ) < v x}
  intro n hn Z L hZm hL hZ T s
  have hT : MeasurableSet T := measurableSet_le hv measurable_const
  have hTc : Tᶜ = Tail n := by ext x; simp [T,Tail,not_le]
  have hVj : Integrable (fun x => v x^j) P := by
    apply ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (hv₀ x) _)]
    rcases le_total (v x) 1 with h | h
    · exact (pow_le_one₀ (hv₀ x) h).trans (le_add_of_nonneg_right (pow_nonneg (hv₀ x) _))
    · exact (pow_le_pow_right₀ h hj).trans (le_add_of_nonneg_left zero_le_one)
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hUb : ∀ᵐ x ∂P, ‖((s : ℂ) * Z x)^j‖ ≤ (s^j * L^j) * v x^j := by
    filter_upwards [hZ] with x hx
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    calc
      _ ≤ (s * (L * v x))^j :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx hs) j
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hi : Integrable (fun x => ((s : ℂ) * Z x)^j) P :=
    (hVj.const_mul _).mono' (by fun_prop) hUb
  have hDiff : (∫ x, ((s : ℂ) * Z x)^j ∂P) - (∫ x in T, ((s : ℂ) * Z x)^j ∂P) =
      ∫ x in Tail n, ((s : ℂ) * Z x)^j ∂P := by
    rw [← hTc, ← integral_add_compl hT hi]
    exact add_sub_cancel_left _ _
  have hb : ‖∫ x in Tail n, ((s : ℂ) * Z x)^j ∂P‖ ≤ (s^j * L^j) * ∫ x in Tail n, v x^j ∂P := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hVj.const_mul _).integrableOn (ae_restrict_of_ae hUb)
  rw [hDiff]
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
  have hroot : (Real.sqrt (n : ℝ))^4 = (n : ℝ)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsRate : (n : ℝ)^2*s^j = (Real.sqrt (n : ℝ))^(4-j) := by
    have hsplit : (Real.sqrt (n : ℝ))^4 = (Real.sqrt (n : ℝ))^(4-j) * (Real.sqrt (n : ℝ))^j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [← hroot, hsplit]
    dsimp only [s]
    rw [mul_assoc]
    have hnz : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [← mul_pow, mul_inv_cancel₀ hnz, one_pow, mul_one]
  change (n : ℝ)^2 * (s^j * L^j * _) = L^j * (((Real.sqrt (n : ℝ))^(4-j)) * _)
  rw [← hsRate]
  ring

/-- PSE Theorem 9.11.
On every growing directional band whose normalized radius tends to zero,
the clipped complex characteristic function has a common fourth-order
Taylor error of order (o(n^{-2})) times the fourth power of the frequency
envelope. The reference moments are the original, unclipped moments. -/
theorem edgeworth_clipped_characteristic_uniform_local_taylor
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {v : Ω → ℝ} (hv : Measurable v) (hv₀ : ∀ x, 0 ≤ v x)
    (h4 : Integrable (fun x => v x ^ 4) P)
    (q : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n)
    (hsmall : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ * q n) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ), 0 < n → ∀ (Z : Ω → ℂ) (L : ℝ), AEMeasurable Z P →
      1 ≤ L → L ≤ q n → (∀ᵐ x ∂P, ‖Z x‖ ≤ L * v x) → (∀ᵐ x ∂P, (Z x).re ≤ v x) →
      let T := {x | v x ≤ Real.sqrt (n : ℝ)}
      let s := (Real.sqrt (n : ℝ))⁻¹
      let U := T.indicator (fun x => (s : ℂ) * Z x)
      (n : ℝ)^2 * ‖(∫ x, exp (U x) ∂P) -
        ∑ j ∈ Finset.range 5, ∫ x, ((s : ℂ) * Z x)^j / (j.factorial : ℂ) ∂P‖ ≤
          L^4 * ε n := by
  let sₙ := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
  let R (n : ℕ) (x : Ω) := v x^4 * min 1 (sₙ n * q n * v x)
  let δ (n j : ℕ) := (Real.sqrt (n : ℝ))^(4-j) *
    ∫ x in {x | Real.sqrt (n : ℝ) < v x}, v x^j ∂P
  let K := Real.exp 1 + 5
  let ε (n : ℕ) := K * (∫ x, R n x ∂P) + ∑ j ∈ Finset.range 5, δ n j
  have hsₙ (n : ℕ) : 0 ≤ sₙ n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hq₀ (n : ℕ) : 0 ≤ q n := zero_le_one.trans (hq n)
  have hRmeas (n : ℕ) : AEStronglyMeasurable (R n) P := by dsimp [R]; fun_prop
  have hRbound (n : ℕ) (x : Ω) : ‖R n x‖ ≤ v x^4 := by
    have hn : 0 ≤ min 1 (sₙ n * q n * v x) :=
      le_min zero_le_one (mul_nonneg (mul_nonneg (hsₙ n) (hq₀ n)) (hv₀ x))
    dsimp [R]
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (hv₀ x) _) hn)]
    exact mul_le_of_le_one_right (pow_nonneg (hv₀ x) _) (min_le_left _ _)
  have hRlim (x : Ω) : Tendsto (fun n => R n x) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => sₙ n * q n * v x) atTop (𝓝 0) := by
      simpa only [zero_mul] using hsmall.mul_const (v x)
    have h₂ := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).min h₁
    simpa only [R, min_eq_right zero_le_one, mul_zero] using h₂.const_mul (v x^4)
  have hR0 : Tendsto (fun n => ∫ x, R n x ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hRmeas h4
      (fun n => Eventually.of_forall (hRbound n)) (Eventually.of_forall hRlim)
  have hδ0 : Tendsto (fun n => ∑ j ∈ Finset.range 5, δ n j) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range 5)
      (fun j hj => edgeworth_scaled_omitted_moments hv hv₀ h4 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  refine ⟨ε, by simpa only [mul_zero, add_zero] using (hR0.const_mul K).add hδ0, ?_⟩
  intro n hn Z L hZm hL hLq hZv hZRe T s U
  have hT : MeasurableSet T := measurableSet_le hv measurable_const
  have hU : AEMeasurable U P := (aemeasurable_const.mul hZm).indicator hT
  have hs : 0 ≤ s := hsₙ n
  have hLm : 0 ≤ L := zero_le_one.trans hL
  have hUc : ∀ᵐ x ∂P, ‖U x‖ ≤ (s * L) * v x := by
    filter_upwards [hZv] with x hx
    by_cases hxT : x ∈ T
    · dsimp only [U]
      rw [indicator_of_mem hxT, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx hs
    · dsimp only [U]
      rw [indicator_of_notMem hxT, norm_zero]
      exact mul_nonneg (mul_nonneg hs hLm) (hv₀ x)
  have hURe : ∀ᵐ x ∂P, (U x).re ≤ 1 := by
    filter_upwards [hZRe] with x hx
    by_cases hxT : x ∈ T
    · dsimp only [U]
      rw [indicator_of_mem hxT, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact (mul_le_mul_of_nonneg_left hx hs).trans (by
        change (Real.sqrt (n : ℝ))⁻¹ * v x ≤ 1
        rw [mul_comm, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ hxT (Real.sqrt_nonneg _))
    · dsimp only [U]
      rw [indicator_of_notMem hxT, Complex.zero_re]
      exact zero_le_one
  have hExpo : Integrable (fun x => exp (U x)) P :=
    Integrable.of_bound (by fun_prop) (Real.exp 1)
      (hURe.mono fun x hx => by rw [norm_exp]; exact Real.exp_le_exp.2 hx)
  have hVj (j : ℕ) (hj : j ≤ 4) : Integrable (fun x => v x^j) P := by
    apply ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (hv₀ x) _)]
    rcases le_total (v x) 1 with h | h
    · exact (pow_le_one₀ (hv₀ x) h).trans (le_add_of_nonneg_right (pow_nonneg (hv₀ x) _))
    · exact (pow_le_pow_right₀ h hj).trans (le_add_of_nonneg_left zero_le_one)
  have hUInt (j : ℕ) (hj : j ≤ 4) : Integrable (fun x => U x^j / (j.factorial : ℂ)) P := by
    apply ((hVj j hj).const_mul ((s*L)^j)).mono' (by fun_prop)
    filter_upwards [hUc] with x hx
    rw [norm_div, norm_pow, Complex.norm_natCast, ← mul_pow]
    refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) hx j
  have hNorm (j : ℕ) (hj : j ≤ 4) : (n : ℝ)^2 *
      ‖(∫ x, U x^j / (j.factorial : ℂ) ∂P) -
        (∫ x, ((s : ℂ)*Z x)^j / (j.factorial : ℂ) ∂P)‖ ≤ L^4 * δ n j := by
    have hδ : 0 ≤ δ n j := mul_nonneg (by positivity) (integral_nonneg (fun x => pow_nonneg (hv₀ x) _))
    by_cases hj0 : j = 0
    · subst j
      simpa using mul_nonneg (pow_nonneg hLm 4) hδ
    have hId : (∫ x, U x^j ∂P) = ∫ x in T, ((s : ℂ)*Z x)^j ∂P := by
      rw [← integral_indicator hT]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases hxt : x ∈ T
      · simp [U,hxt]
      · simp [U,hxt,zero_pow hj0]
    have hcl := edgeworth_clipped_complex_moment_uniform_omission hv hv₀ h4 hj n hn
      Z L hZm hLm hZv
    rw [integral_div, integral_div, hId, ← sub_div, norm_div, Complex.norm_natCast, ← norm_neg]
    simp only [neg_sub]
    apply (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos j)) (by positivity)).trans
    exact hcl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj) hδ)
  have hSum : (n : ℝ)^2 * ‖(∑ j ∈ Finset.range 5, ∫ x, U x^j / (j.factorial : ℂ) ∂P) -
      (∑ j ∈ Finset.range 5, ∫ x, ((s : ℂ)*Z x)^j / (j.factorial : ℂ) ∂P)‖ ≤
      L^4 * ∑ j ∈ Finset.range 5, δ n j := by
    rw [← Finset.sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => hNorm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hsc : (n : ℝ)^2 * s^4 = 1 := by
    change (n : ℝ)^2 * ((Real.sqrt (n : ℝ))⁻¹)^4 = 1
    rw [inv_pow, show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn.ne'))
  have hTayRaw := edgeworth_complex_TaylorFourth_integral_bound
    (mul_nonneg hs hLm) hv.aemeasurable h4 hURe (Eventually.of_forall hv₀) hUc
  have hTay : (n : ℝ)^2 * ‖(∫ x, exp (U x) ∂P) -
      ∑ j ∈ Finset.range 5, ∫ x, U x^j / (j.factorial : ℂ) ∂P‖ ≤
        L^4 * (K * ∫ x, R n x ∂P) := by
    have hraw : ‖∫ x, exp (U x) - ∑ j ∈ Finset.range 5, U x^j / (j.factorial : ℂ) ∂P‖ ≤
        K * (s*L)^4 * ∫ x, v x^4 * min 1 (s*L*v x) ∂P := hTayRaw
    have hPolyI : Integrable (fun x => ∑ j ∈ Finset.range 5, U x^j / (j.factorial : ℂ)) P :=
      integrable_finsetSum _ fun j hj => hUInt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [integral_sub hExpo hPolyI,
      integral_finsetSum _ fun j hj => hUInt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at hraw
    apply (mul_le_mul_of_nonneg_left hraw (by positivity)).trans
    have hm : (∫ x, v x^4 * min 1 (s*L*v x) ∂P) ≤ ∫ x, R n x ∂P := by
      have hRint : Integrable (R n) P := h4.mono' (hRmeas n) (Eventually.of_forall (hRbound n))
      have hSmallInt : Integrable (fun x => v x^4 * min 1 (s*L*v x)) P := by
        refine h4.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
        have ht : 0 ≤ min 1 (s*L*v x) := le_min zero_le_one (mul_nonneg (mul_nonneg hs hLm) (hv₀ x))
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hv₀ x) _) ht)]
        exact mul_le_of_le_one_right (pow_nonneg (hv₀ x) _) (min_le_left _ _)
      apply integral_mono hSmallInt hRint
      intro x
      change v x^4 * min 1 (s*L*v x) ≤ v x^4 * min 1 (s*q n*v x)
      gcongr
      exact hv₀ x
    calc
      _ ≤ (n : ℝ)^2 * (K * (s*L)^4 * ∫ x, R n x ∂P) := by
        have hK : 0 ≤ K := by dsimp [K]; positivity
        gcongr
      _ = L^4 * (K * ∫ x, R n x ∂P) := by
        rw [mul_pow]
        calc
          _ = ((n : ℝ)^2 * s^4) * (L^4 * (K * ∫ x, R n x ∂P)) := by ring
          _ = _ := by rw [hsc, one_mul]
  let A := (∫ x, exp (U x) ∂P)
  let B := ∑ j ∈ Finset.range 5, ∫ x, U x^j / (j.factorial : ℂ) ∂P
  let C := ∑ j ∈ Finset.range 5, ∫ x, ((s : ℂ)*Z x)^j / (j.factorial : ℂ) ∂P
  change (n : ℝ)^2 * ‖A-C‖ ≤ L^4 * ε n
  rw [show A-C = (A-B)+(B-C) by ring]
  calc
    _ ≤ (n : ℝ)^2 * (‖A-B‖+‖B-C‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      dsimp [ε]
      rw [mul_add]
      exact add_le_add hTay hSum



end Hansen_PSE.Ch09.SmoothEdgeworth
