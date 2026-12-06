import Hansen_METRICS.Ch15.VectorLinearProcess
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Mul

/-! # ECON Chapter 15: Stability of a First-Order Vector Autoregression -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Hansen_METRICS.Ch14
open Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Hansen_METRICS.Ch15

/-- ECON Theorem 15.6. The real companion powers are absolutely summable
when the complex extension has spectral radius below one. -/
theorem summable_powers_of_complex_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℝ] E) (B : F →L[ℂ] F) (J : E →L[ℝ] F)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) (hB : ∀ x, B (J x) = J (A x))
    (hρ : spectralRadius ℂ B < 1) :
    Summable (fun n : ℕ => ‖A ^ n‖) := by
  have hPow (n : ℕ) (x : E) : (B ^ n) (J x) = J ((A ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' B, pow_succ' A, mul_apply_eq_comp, mul_apply_eq_comp, ih, hB]
  have hOp (n : ℕ) : ‖A ^ n‖ ≤ ‖B ^ n‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    calc ‖(A ^ n) x‖ = ‖(B ^ n) (J x)‖ := by rw [hPow, hJ]
      _ ≤ ‖B ^ n‖ * ‖x‖ := by rw [← hJ x]; exact (B ^ n).le_opNorm _
  have hρ₁ : (spectralRadius ℂ B).toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hρ)
  let r := ((spectralRadius ℂ B).toReal + 1) / 2
  have hr₀ : 0 < r := by unfold r; linarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ B)]
  have hr₁ : r < 1 := by unfold r; linarith
  have hr : spectralRadius ℂ B < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (hρ.trans ENNReal.one_lt_top).ne]
    exact ENNReal.ofReal_lt_ofReal_iff hr₀ |>.mpr (by unfold r; linarith)
  have hEv := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B).eventually_lt_const hr
  refine (summable_geometric_of_lt_one hr₀.le hr₁).of_norm_bounded_eventually_nat ?_
  filter_upwards [hEv, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hN : ‖B ^ n‖ ^ (1 / (n : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hr₀).mp hn
  have hRp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hN hnR
  rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hnR.ne', Real.rpow_one, Real.rpow_natCast] at hRp
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (hOp n).trans hRp.le

/-- ECON Theorem 15.10. The first-order vector autoregression equation. -/
def SatisfiesVAR1 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (A : E →L[ℝ] E) (a : E) (Y e : ℤ → Ω → E) : Prop :=
  ∀ t : ℤ, Y t =ᵐ[P] fun ω => a + A (Y (t - 1) ω) + e t ω

private lemma summable_shifted_operator_filter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (e : ℤ → E)
    (hSum : ∀ t : ℤ, Summable (fun n : ℕ => (A ^ n) (e (t - n)))) (t : ℤ) :
    (∑' n : ℕ, (A ^ n) (e (t - n))) = e t + A (∑' n : ℕ, (A ^ n) (e (t - 1 - n))) := by
  rw [← (hSum t).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero]
  rw [A.map_tsum (hSum (t - 1))]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ', mul_apply_eq_comp, Nat.cast_add, Nat.cast_one]
  congr 3
  ring

private lemma bounded_var1_unique {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {A : E →L[ℝ] E}
    {a : E} {e Y Z : ℤ → Ω → E} (hPow : Summable (fun n : ℕ => ‖A ^ n‖))
    (hy : SatisfiesVAR1 P A a Y e) (hz : SatisfiesVAR1 P A a Z e)
    (hY : ∀ t, Integrable (Y t) P) (hZ : ∀ t, Integrable (Z t) P)
    {M N : ℝ} (hYB : ∀ t, (∫ ω, ‖Y t ω‖ ∂P) ≤ M) (hZB : ∀ t, (∫ ω, ‖Z t ω‖ ∂P) ≤ N) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, Y t ω = Z t ω := by
  let D := fun t ω => Y t ω - Z t ω
  have hD (t : ℤ) : Integrable (D t) P := (hY t).sub (hZ t)
  have hDB (t : ℤ) : (∫ ω, ‖D t ω‖ ∂P) ≤ M + N := by
    exact (integral_mono (hD t).norm ((hY t).norm.add (hZ t).norm)
      (fun ω => norm_sub_le _ _)).trans (by
        change (∫ ω, ‖Y t ω‖ + ‖Z t ω‖ ∂P) ≤ M + N
        rw [integral_add (hY t).norm (hZ t).norm]
        exact add_le_add (hYB t) (hZB t))
  have hRec (t : ℤ) : D t =ᵐ[P] fun ω => A (D (t - 1) ω) := by
    filter_upwards [hy t, hz t] with ω h₁ h₂
    simp only [D, h₁, h₂, map_sub]
    abel
  have hIter (n : ℕ) (t : ℤ) : D t =ᵐ[P] fun ω => (A ^ n) (D (t - n) ω) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      filter_upwards [hRec t, ih (t - 1)] with ω h₁ h₂
      rw [h₁, h₂, pow_succ', mul_apply_eq_comp]
      congr 3
      omega
  refine ae_all_iff.mpr fun t => ?_
  have hIne (n : ℕ) : (∫ ω, ‖D t ω‖ ∂P) ≤ ‖A ^ n‖ * (M + N) := by
    calc
      (∫ ω, ‖D t ω‖ ∂P) ≤ ∫ ω, ‖A ^ n‖ * ‖D (t - n) ω‖ ∂P :=
        integral_mono_ae (hD t).norm ((hD _).norm.const_mul _) ((hIter n t).mono fun ω hω => by
          change ‖D t ω‖ ≤ _
          rw [hω]
          exact (A ^ n).le_opNorm _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hDB _) (norm_nonneg _)
  have hLim : Tendsto (fun n : ℕ => ‖A ^ n‖ * (M + N)) atTop (𝓝 0) := by
    simpa using hPow.tendsto_atTop_zero.mul_const (M + N)
  have hIntegral : (∫ ω, ‖D t ω‖ ∂P) = 0 :=
    le_antisymm (ge_of_tendsto hLim (Eventually.of_forall hIne)) (integral_nonneg fun _ => norm_nonneg _)
  have hAe := (integral_eq_zero_iff_of_nonneg (fun ω => norm_nonneg (D t ω)) (hD t).norm).mp hIntegral
  exact hAe.mono fun ω hω => sub_eq_zero.mp (norm_eq_zero.mp hω)

/-- ECON Theorem 15.6.
A VAR(1) whose complexified operator has spectral radius below one has an
absolutely convergent stationary and ergodic causal representation. Its
intercept term is the convergent resolvent series, and the solution is
unique among solutions with uniformly bounded expected norms. -/
theorem theorem_15_6 {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → E} (hMeas : ∀ t, Measurable (e t))
    (hErg : ErgodicProcess P e) (hInt : Integrable (e 0) P)
    (A : E →L[ℝ] E) (B : F →L[ℂ] F) (J : E →L[ℝ] F)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) (hB : ∀ x, B (J x) = J (A x))
    (hρ : spectralRadius ℂ B < 1) (a : E) :
    let m := ∑' n : ℕ, (A ^ n) a
    let Y := fun t ω => m + vectorLinearFilter (fun n => A ^ n) e t ω
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun n : ℕ => ‖(A ^ n) (e (t - n) ω)‖)) ∧
    StrictlyStationary P Y ∧ ErgodicProcess P Y ∧ SatisfiesVAR1 P A a Y e ∧
    m = a + A m ∧ (∀ t, Integrable (Y t) P) ∧
    (∀ Z : ℤ → Ω → E, SatisfiesVAR1 P A a Z e → (∀ t, Integrable (Z t) P) →
      (∃ N : ℝ, ∀ t, (∫ ω, ‖Z t ω‖ ∂P) ≤ N) → ∀ᵐ ω ∂P, ∀ t : ℤ, Z t ω = Y t ω) := by
  intro m Y
  have hNorm := summable_powers_of_complex_extension A B J hJ hB hρ
  obtain ⟨hSum, hL1, _, _⟩ := theorem_15_4 hMeas hErg hInt (fun n => A ^ n) hNorm
  have hmS : Summable (fun n : ℕ => (A ^ n) a) := by
    exact (hNorm.mul_right ‖a‖).of_norm_bounded fun n => (A ^ n).le_opNorm a
  have hm : m = a + A m := by
    unfold m
    nth_rw 1 [← hmS.sum_add_tsum_nat_add 1]
    rw [Finset.sum_range_one]
    simp only [pow_zero, one_apply_eq_self]
    rw [A.map_tsum hmS]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ', mul_apply_eq_comp]
  let φ := fun v : ℕ → E => m + ∑' j : ℕ, (A ^ j) (v j)
  have hφ : Measurable φ := measurable_const.add
    (Measurable.tsum fun j => (A ^ j).continuous.measurable.comp (measurable_pi_apply j))
  have hStat : StrictlyStationary P Y := theorem_14_2 hMeas hErg.toMeasurePreserving hφ
  have hRec : SatisfiesVAR1 P A a Y e := by
    intro t
    filter_upwards [hSum] with ω hω
    have hFilter := summable_shifted_operator_filter A (fun t => e t ω) (fun s => (hω s).of_norm) t
    change m + (∑' n : ℕ, (A ^ n) (e (t - n) ω)) =
      a + A (m + ∑' n : ℕ, (A ^ n) (e (t - 1 - n) ω)) + e t ω
    rw [hFilter, map_add, ← add_assoc a, ← hm]
    ac_rfl
  have hY (t : ℤ) : Integrable (Y t) P := by
    obtain ⟨L, hL, _⟩ := hL1 t
    have hI : Integrable (vectorLinearFilter (fun n => A ^ n) e t) P :=
      (memLp_one_iff_integrable.mp (Lp.memLp L)).congr hL
    exact (integrable_const m).add hI
  refine ⟨hSum, hStat, theorem_14_5 hMeas hErg hφ, hRec, hm, hY, ?_⟩
  intro Z hZ hZI ⟨N, hN⟩
  have hYm (t : ℤ) : Measurable (Y t) := hφ.comp (measurable_pi_iff.mpr fun j => hMeas _)
  have hBoundY (t : ℤ) : (∫ ω, ‖Y t ω‖ ∂P) ≤ ∫ ω, ‖Y 0 ω‖ ∂P :=
    ((strictlyStationary_identDistrib hYm hStat t).comp continuous_norm.measurable).integral_eq.le
  exact bounded_var1_unique hNorm hZ hRec hZI hY hN hBoundY

end Hansen_METRICS.Ch15
