import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Convex.Mul

/-! Even-power maximal estimates for the martingale tightness argument. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Hansen_METRICS.Ch16

/-- The partial sums of adapted integrable martingale differences form a martingale. -/
theorem partialSums_martingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Filtration ℕ ‹MeasurableSpace Ω›} {ξ : ℕ → Ω → ℝ}
    (ha : ∀ i, StronglyMeasurable[G (i+1)] (ξ i)) (hi : ∀ i, Integrable (ξ i) P)
    (hc : ∀ i, P[ξ i | G i] =ᵐ[P] 0) :
    Martingale (fun n ω => ∑ i ∈ Finset.range n, ξ i ω) G P := by
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, ξ i ω
  have hS (n : ℕ) : StronglyMeasurable[G n] (S n) := by
    let _ : MeasurableSpace Ω := G n
    exact Finset.stronglyMeasurable_fun_sum _ fun i hi' => (ha i).mono
      (G.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hi')))
  have hI (n : ℕ) : Integrable (S n) P := integrable_finsetSum _ fun i _ => hi i
  apply martingale_nat hS hI
  intro n
  have hSucc : S (n+1) = S n + ξ n := by
    funext ω
    simp only [S, Finset.sum_range_succ, Pi.add_apply]
  rw [hSucc]
  have h := condExp_add (hI n) (hi n) (G n)
  rw [condExp_of_stronglyMeasurable (G.le n) (hS n) (hI n)] at h
  filter_upwards [h, hc n] with ω hω hξ
  rw [hω, Pi.add_apply, hξ, Pi.zero_apply, add_zero]

set_option maxHeartbeats 1200000 in
/-- Doob's inequality on an even power of a real martingale, with the terminal moment on the right. -/
theorem martingale_even_power_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Filtration ℕ ‹MeasurableSpace Ω›} {S : ℕ → Ω → ℝ}
    (hM : Martingale S G P) {p : ℕ} (hp : Even p)
    (hI : ∀ i, Integrable (fun ω => (S i ω)^p) P) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a^p) * P {ω | ∃ j ≤ n, a ≤ |S j ω|} ≤
      ENNReal.ofReal (∫ ω, (S n ω)^p ∂P) := by
  let f (i : ℕ) (ω : Ω) := (S i ω)^p
  have hn (i : ℕ) (ω : Ω) : 0 ≤ f i ω := hp.pow_nonneg _
  have hsub : Submartingale f G P := by
    refine ⟨fun i => (hM.stronglyMeasurable i).pow p, ?_, hI⟩
    intro i j hij
    have hJ := ConvexOn.map_condExp_le_univ (μ := P) (f := S j) (φ := fun x : ℝ => x^p)
      (G.le i) (hp.convexOn_pow (𝕜 := ℝ)) ((continuous_id.pow p).lowerSemicontinuous)
      (hM.integrable j) (hI j)
    filter_upwards [hJ, hM.condExp_ae_eq hij] with ω hj hw
    change (P[S j | G i] ω)^p ≤ P[f j | G i] ω at hj
    rwa [hw] at hj
  let ε : ℝ≥0 := NNReal.mk (a^p) (pow_nonneg ha _)
  let T := {ω | (ε : ℝ) ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun j => f j ω)}
  have hT : {ω | ∃ j ≤ n, a ≤ |S j ω|} ⊆ T := by
    rintro ω ⟨j, hj, hω⟩
    change a^p ≤ _
    apply (Finset.le_sup'_iff Finset.nonempty_range_add_one).2
    refine ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), ?_⟩
    have h := pow_le_pow_left₀ ha hω p
    rwa [hp.pow_abs] at h
  have hmax := maximal_ineq hsub hn (ε := ε) n
  have he : ENNReal.ofReal (a^p) = (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  calc
    _ ≤ (ε : ℝ≥0∞) * P T := by rw [he]; gcongr
    _ ≤ ENNReal.ofReal (∫ ω in T, f n ω ∂P) := hmax
    _ ≤ _ := ENNReal.ofReal_le_ofReal (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (hn n)) (hI n))

/-- The maximal probability bound obtained by dividing the terminal moment by the threshold power. -/
theorem martingale_even_power_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Filtration ℕ ‹MeasurableSpace Ω›} {S : ℕ → Ω → ℝ}
    (hM : Martingale S G P) {p : ℕ} (hp : Even p)
    (hI : ∀ i, Integrable (fun ω => (S i ω)^p) P) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ j ≤ n, a ≤ |S j ω|} ≤ ENNReal.ofReal ((∫ ω, (S n ω)^p ∂P) / a^p) := by
  let A := {ω | ∃ j ≤ n, a ≤ |S j ω|}
  have h := martingale_even_power_maximal hM hp hI n ha.le
  have hI₀ : 0 ≤ ∫ ω, (S n ω)^p ∂P := integral_nonneg fun ω => hp.pow_nonneg _
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change (ENNReal.ofReal (a^p) * P A).toReal ≤ _ at h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha.le _), ENNReal.toReal_ofReal hI₀] at h'
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ A)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ (pow_pos ha _)).2 (by simpa only [mul_comm] using h')

private theorem integral_predictable_mul_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hg : Integrable g P)
    (hfg : Integrable (f * g) P) (hz : P[g | m] =ᵐ[P] 0) : (∫ ω, f ω * g ω ∂P) = 0 := by
  change (∫ ω, (f*g) ω ∂P) = 0
  rw [← integral_condExp hm (f := f*g)]
  have h := condExp_mul_of_stronglyMeasurable_left hf hfg hg
  apply integral_eq_zero_of_ae
  filter_upwards [h, hz] with ω hω h0
  simp only [hω, Pi.mul_apply, h0, Pi.zero_apply, mul_zero]

/-- Square-integrable martingale differences add their second moments. -/
theorem partialSums_secondMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Filtration ℕ ‹MeasurableSpace Ω›} {ξ : ℕ → Ω → ℝ}
    (ha : ∀ i, StronglyMeasurable[G (i+1)] (ξ i)) (hi : ∀ i, MemLp (ξ i) 2 P)
    (hc : ∀ i, P[ξ i | G i] =ᵐ[P] 0) (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n, ξ i ω)^2 ∂P) =
      ∑ i ∈ Finset.range n, ∫ ω, (ξ i ω)^2 ∂P := by
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, ξ i ω
  have hSL₂ (n : ℕ) : MemLp (S n) 2 P := memLp_finsetSum _ fun i _ => hi i
  have hI (i : ℕ) : Integrable (ξ i) P := (hi i).integrable (by norm_num)
  have hM := partialSums_martingale ha hI hc
  change (∫ ω, (S n ω)^2 ∂P) = _
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have hprod : Integrable (S n * ξ n) P := (hSL₂ n).integrable_mul (hi n)
    have hcross := integral_predictable_mul_eq_zero (G.le n) (hM.stronglyMeasurable n) (hI n) hprod (hc n)
    let f := fun ω => (S n ω)^2
    let h := fun ω => (ξ n ω)^2
    have hF : (fun ω => (S (n+1) ω)^2) = f + (fun ω => 2 * (S n * ξ n) ω) + h := by
      funext ω
      simp only [S, f, h, Finset.sum_range_succ, Pi.add_apply, Pi.mul_apply]
      ring
    have hfg := (hSL₂ n).integrable_sq.add (hprod.const_mul 2)
    rw [hF, integral_add' hfg (hi n).integrable_sq,
      integral_add' (hSL₂ n).integrable_sq (hprod.const_mul 2), integral_const_mul]
    rw [show (∫ ω, (S n * ξ n) ω ∂P) = 0 from hcross, mul_zero, add_zero]
    exact (congrArg (· + ∫ ω, (ξ n ω)^2 ∂P) ih).trans (Finset.sum_range_succ _ _).symm

set_option maxHeartbeats 2000000 in
/-- Bounded martingale differences have a terminal fourth moment of order the squared number of increments. -/
theorem bounded_partialSums_fourthMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Filtration ℕ ‹MeasurableSpace Ω›} {ξ : ℕ → Ω → ℝ}
    (ha : ∀ i, StronglyMeasurable[G (i+1)] (ξ i)) (hi : ∀ i, MemLp (ξ i) 2 P)
    (hc : ∀ i, P[ξ i | G i] =ᵐ[P] 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ∀ᵐ ω ∂P, |ξ i ω| ≤ B) (n : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range n, ξ i ω)^4) P ∧
    (∫ ω, (∑ i ∈ Finset.range n, ξ i ω)^4 ∂P) ≤ 4 * (n : ℝ)^2 * B^4 := by
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, ξ i ω
  have hI (i : ℕ) : Integrable (ξ i) P := (hi i).integrable (by norm_num)
  have hM := partialSums_martingale ha hI hc
  have hS (n : ℕ) := ((hM.stronglyMeasurable n).mono (G.le n)).measurable
  have hAbs (n : ℕ) : ∀ᵐ ω ∂P, |S n ω| ≤ (n : ℝ)*B := by
    filter_upwards [ae_all_iff.2 hb] with ω hω
    calc
      _ ≤ ∑ i ∈ Finset.range n, |ξ i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, B := Finset.sum_le_sum fun i _ => hω i
      _ = _ := by simp [nsmul_eq_mul]
  have hPow (n p : ℕ) : Integrable (fun ω => (S n ω)^p) P := by
    refine (integrable_const (((n : ℝ)*B)^p)).mono' ((hS n).pow_const p).aestronglyMeasurable ?_
    filter_upwards [hAbs n] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have hConst (b : ℝ) : (∫ _ : Ω, b ∂P) = b := by simp
  have h₂ (n : ℕ) : (∫ ω, (S n ω)^2 ∂P) ≤ (n : ℝ) * B^2 := by
    rw [show (∫ ω, (S n ω)^2 ∂P) = _ from partialSums_secondMoment ha hi hc n]
    calc
      _ ≤ ∑ _i ∈ Finset.range n, B^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hConst (B^2)]
        apply integral_mono_ae (hi i).integrable_sq (integrable_const _)
        filter_upwards [hb i] with ω hω
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨hPow n 4, ?_⟩
  change (∫ ω, (S n ω)^4 ∂P) ≤ _
  induction n with
  | zero => simp [S]
  | succ n ih =>
    let f := fun ω => (S n ω)^4
    let g := (fun ω => (S n ω)^3) * ξ n
    let h := fun ω => (S n ω)^2
    have hg : Integrable g P := by
      have hξm := ((ha n).mono (G.le (n+1))).measurable
      refine (integrable_const (((n : ℝ)*B)^3*B)).mono'
        (((hS n).pow_const 3).mul hξm).aestronglyMeasurable ?_
      filter_upwards [hAbs n, hb n] with ω hSω hzω
      change ‖(S n ω)^3 * ξ n ω‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hSω _) hzω (abs_nonneg _) (by positivity)
    have hExp : (∫ ω, g ω ∂P) = 0 := integral_predictable_mul_eq_zero (G.le n)
      ((hM.stronglyMeasurable n).pow 3) (hI n) hg (hc n)
    have hdom : (fun ω => (S (n+1) ω)^4) ≤ᵐ[P]
        f + (fun ω => 4*g ω) + (fun ω => (8*B^2)*h ω) + (fun _ => 3*B^4) := by
      filter_upwards [hb n] with ω hω
      have hSq : (ξ n ω)^2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
      have hFr : (ξ n ω)^4 ≤ B^4 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (ξ n ω)) hSq 2
      have h₁ := mul_le_mul_of_nonneg_left hSq (sq_nonneg (S n ω))
      have h₃ := sq_nonneg (S n ω * ξ n ω - (ξ n ω)^2)
      have hs : S (n+1) ω = S n ω + ξ n ω := Finset.sum_range_succ _ _
      rw [hs]
      change (S n ω + ξ n ω)^4 ≤ (S n ω)^4 + 4*((S n ω)^3*ξ n ω) +
        (8*B^2)*(S n ω)^2 + 3*B^4
      nlinarith only [hFr, h₁, h₃]
    have hf := hPow n 4
    have hh := (hPow n 2).const_mul (8*B^2)
    have hiDom := (((hf.add (hg.const_mul 4)).add hh).add (integrable_const (3*B^4)))
    have hStep := integral_mono_ae (hPow (n+1) 4) hiDom hdom
    rw [integral_add' ((hf.add (hg.const_mul 4)).add hh) (integrable_const (3*B^4)),
      integral_add' (hf.add (hg.const_mul 4)) hh, integral_add' hf (hg.const_mul 4),
      integral_const_mul, integral_const_mul, hExp, mul_zero, add_zero, hConst] at hStep
    have hBound := mul_le_mul_of_nonneg_left (h₂ n) (show 0 ≤ 8*B^2 by positivity)
    push_cast
    nlinarith only [hStep, hBound, ih, show 0 ≤ B^4 by positivity]

end Hansen_METRICS.Ch16
