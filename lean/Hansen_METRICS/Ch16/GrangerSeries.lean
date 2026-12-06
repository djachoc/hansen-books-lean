import Hansen_METRICS.Ch16.GrangerFilter

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.17. The coefficient sequence whose only nonzero lag is the current date. -/
def grangerCurrent {V : Type*} [Zero V] (a : V) (n : ℕ) : V :=
  if n = 0 then a else 0

/-- ECON Theorem 16.17. Shift a causal coefficient sequence up by one lag. -/
def grangerDelay {V : Type*} [Zero V] (a : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => a n

theorem granger_mapped_hasSum {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} (h : HasSum F S) :
    HasSum (fun n => (F n).map Complex.ofReal) (S.map Complex.ofReal) := by
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  exact ((Pi.hasSum.mp ((Pi.hasSum.mp h) i)) j).mapL Complex.ofRealCLM

theorem granger_complex_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A+B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal :=
  Complex.ofRealHom.mapMatrix.map_add A B

theorem granger_complex_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A-B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal :=
  Complex.ofRealHom.mapMatrix.map_sub A B

theorem granger_complex_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A*B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Complex.ofRealHom.mapMatrix.map_mul A B

theorem granger_complex_one {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal = 1 :=
  Complex.ofRealHom.mapMatrix.map_one

theorem granger_power_summable {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hF : Summable (fun n => ‖F n‖)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n => z ^ n • (F n).map Complex.ofReal) := by
  apply Summable.of_norm
  apply granger_abs_summable_of_entries
  intro i j
  refine (granger_entry_abs_summable hF i j).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

theorem granger_sum_current {V : Type*} [AddCommMonoid V] [TopologicalSpace V] (a : V) :
    HasSum (grangerCurrent a) a := by
  exact hasSum_ite_eq 0 a

theorem granger_sum_delay {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {a : ℕ → V} {x : V} (h : HasSum a x) :
    HasSum (grangerDelay a) x := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [grangerDelay] using h

theorem granger_summable_delay_norm {V : Type*} [NormedAddCommGroup V]
    {a : ℕ → V} (h : Summable (fun n => ‖a n‖)) :
    Summable (fun n => ‖grangerDelay a n‖) := by
  have heq : (fun n => ‖grangerDelay a n‖) = grangerDelay (fun n => ‖a n‖) := by
    funext n
    cases n <;> simp [grangerDelay]
  rw [heq]
  exact (granger_sum_delay h.hasSum).summable

theorem granger_summable_current_norm {V : Type*} [NormedAddCommGroup V] (a : V) :
    Summable (fun n => ‖grangerCurrent a n‖) := by
  change Summable (fun n => ‖if n = 0 then a else 0‖)
  simp only [apply_ite (fun x : V => ‖x‖), norm_zero]
  exact (granger_sum_current ‖a‖).summable

/-- ECON Theorem 16.17. Evaluate a real causal coefficient sequence at a complex argument. -/
def grangerEval {m : ℕ} (F : ℕ → Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑' n, z ^ n • (F n).map Complex.ofReal

theorem granger_eval_one {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hF : Summable F) : grangerEval F 1 = (∑' n, F n).map Complex.ofReal := by
  exact (by simpa only [one_pow, one_smul] using granger_mapped_hasSum hF.hasSum :
    HasSum (fun n => (1 : ℂ)^n • (F n).map Complex.ofReal) _).tsum_eq

theorem granger_eval_current {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    grangerEval (grangerCurrent M) z = M.map Complex.ofReal := by
  have heq : (fun n : ℕ => z ^ n • (grangerCurrent M n).map Complex.ofReal) =
      grangerCurrent (M.map Complex.ofReal) := by
    funext n
    by_cases h : n = 0
    · subst n
      simp [grangerCurrent]
    · simp [grangerCurrent, h]
  rw [grangerEval, heq, (granger_sum_current _).tsum_eq]

theorem granger_eval_delay {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {z : ℂ}
    (hF : Summable (fun n => z^n • (F n).map Complex.ofReal)) :
    grangerEval (grangerDelay F) z = z • grangerEval F z := by
  have h := granger_sum_delay (hF.hasSum.const_smul z)
  have heq : (fun n : ℕ => z ^ n • (grangerDelay F n).map Complex.ofReal) =
      grangerDelay (fun n => z • (z ^ n • (F n).map Complex.ofReal)) := by
    funext n
    cases n with
    | zero => simp [grangerDelay]
    | succ n => simp [grangerDelay, pow_succ', smul_smul]
  rw [grangerEval, heq, h.tsum_eq]
  rfl

theorem granger_eval_sub {m : ℕ} {F G : ℕ → Matrix (Fin m) (Fin m) ℝ} {z : ℂ}
    (hF : Summable (fun n => z^n • (F n).map Complex.ofReal))
    (hG : Summable (fun n => z^n • (G n).map Complex.ofReal)) :
    grangerEval (fun n => F n-G n) z = grangerEval F z - grangerEval G z := by
  unfold grangerEval
  simp_rw [granger_complex_sub, smul_sub]
  exact hF.tsum_sub hG

theorem granger_eval_mul_right {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {z : ℂ}
    (hF : Summable (fun n => z^n • (F n).map Complex.ofReal))
    (M : Matrix (Fin m) (Fin m) ℝ) :
    grangerEval (fun n => F n * M) z = grangerEval F z * M.map Complex.ofReal := by
  unfold grangerEval
  simp_rw [granger_complex_mul, ← smul_mul_assoc]
  exact hF.tsum_mul_right _

theorem granger_sum_filter_current {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (U : ℤ → TimeSeriesL2 P m) (t : ℤ) :
    HasSum (fun n : ℕ => woldApply (grangerCurrent A n) (U (t-n))) (woldApply A (U t)) := by
  apply (granger_sum_current (woldApply A (U t))).congr_fun
  intro n
  by_cases h : n = 0
  · subst n
    simp [grangerCurrent]
  · simp [grangerCurrent, h, granger_wold_zero]

theorem granger_sum_filter_delay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {U : ℤ → TimeSeriesL2 P m} {t : ℤ}
    {V : TimeSeriesL2 P m} (h : HasSum (fun n : ℕ => woldApply (A n) (U (t-1-n))) V) :
    HasSum (fun n : ℕ => woldApply (grangerDelay A n) (U (t-n))) V := by
  apply (granger_sum_delay h).congr_fun
  intro n
  cases n with
  | zero => simp [grangerDelay, granger_wold_zero]
  | succ n =>
    simp only [grangerDelay, Nat.cast_succ]
    rw [show t - 1 - (n : ℤ) = t - ((n : ℤ) + 1) by omega]

end Hansen_METRICS.Ch16
