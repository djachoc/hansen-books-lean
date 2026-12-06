import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.1. The probability law of the complete two-sided process. -/
def processLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℤ → Ω → E) : Measure (ℤ → E) :=
  P.map (fun ω t => Y t ω)

/-- ECON Theorem 14.1. Translate an entire path by the integer time shift `j`. -/
def timeShiftBy {E : Type*} (j : ℤ) (y : ℤ → E) (t : ℤ) : E := y (t + j)

/-- ECON Theorem 14.1. The unit time shift on the path space. -/
def timeShift {E : Type*} (y : ℤ → E) : ℤ → E := timeShiftBy 1 y

/-- ECON Theorem 14.1. Strict stationarity is invariance of the path law under
the unit time shift. -/
def StrictlyStationary {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℤ → Ω → E) : Prop :=
  MeasurePreserving timeShift (processLaw P Y) (processLaw P Y)

/-- ECON Theorem 14.4. Ergodicity on the canonical space of two-sided paths. -/
def ErgodicProcess {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℤ → Ω → E) : Prop := Ergodic timeShift (processLaw P Y)

/-- ECON Theorem 14.1. Integer shifts of the coordinate maps are measurable. -/
theorem measurable_timeShiftBy {E : Type*} [MeasurableSpace E] (j : ℤ) :
    Measurable (timeShiftBy (E := E) j) := measurable_pi_iff.mpr fun t => measurable_pi_apply (t + j)

/-- ECON Theorem 14.1. The unit shift is measurable. -/
theorem measurable_timeShift {E : Type*} [MeasurableSpace E] : Measurable (timeShift (E := E)) :=
  measurable_timeShiftBy 1

/-- ECON Theorem 14.1. The unit shift iterated `n` times is translation by `n`. -/
theorem iterate_timeShiftBy {E : Type*} (j : ℤ) (n : ℕ) :
    (timeShiftBy (E := E) j)^[n] = timeShiftBy ((n : ℤ) * j) := by
  induction n with
  | zero =>
      funext y t
      simp [timeShiftBy]
  | succ n ih =>
      funext y t
      rw [iterate_succ_apply, ih]
      dsimp only [timeShiftBy]
      congr 1
      push_cast
      ring

/-- ECON Theorem 14.1. The path law of an iid process is the infinite product
of its common one-time marginal law. -/
theorem iid_processLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hi : iIndepFun Y P) (hid : ∀ t, IdentDistrib (Y t) (Y 0) P P) :
    processLaw P Y = Measure.infinitePi (fun _ : ℤ => P.map (Y 0)) := by
  unfold processLaw
  rw [hi.map_fun_eq_infinitePi_map hY]
  congr 1
  funext t
  exact (hid t).map_eq

/-- ECON Theorem 14.1. An iid two-sided process is strictly stationary. -/
theorem theorem_14_1 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hi : iIndepFun Y P) (hid : ∀ t, IdentDistrib (Y t) (Y 0) P P) : StrictlyStationary P Y := by
  refine ⟨measurable_timeShift, ?_⟩
  have hPath : Measurable (fun ω t => Y t ω) := measurable_pi_iff.mpr hY
  have hShift : (processLaw P Y).map timeShift = processLaw P (fun t => Y (t + 1)) := by
    unfold processLaw
    rw [Measure.map_map measurable_timeShift hPath]
    rfl
  rw [hShift, iid_processLaw hY hi hid]
  exact iid_processLaw (fun t => hY (t + 1)) (hi.precomp (fun _ _ h => add_right_cancel h))
    (fun t => (hid (t + 1)).trans (hid (0 + 1)).symm) |>.trans (by
      congr 1
      funext t
      exact (hid (0 + 1)).map_eq)

private def shiftEquiv {E : Type*} [MeasurableSpace E] : (ℤ → E) ≃ᵐ (ℤ → E) where
  toFun := timeShift
  invFun := timeShiftBy (-1)
  left_inv y := by funext t; simp [timeShift, timeShiftBy, add_assoc]
  right_inv y := by funext t; simp [timeShift, timeShiftBy, add_assoc]
  measurable_toFun := measurable_timeShift
  measurable_invFun := measurable_timeShiftBy (-1)

/-- ECON Theorem 14.1. A strictly stationary path law is invariant under all
integer time shifts, including shifts into the past. -/
theorem strictlyStationary_shiftBy {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (h : StrictlyStationary P Y) (j : ℤ) :
    MeasurePreserving (timeShiftBy (E := E) j) (processLaw P Y) (processLaw P Y) := by
  have hp : MeasurePreserving (timeShiftBy (E := E) 1) (processLaw P Y) (processLaw P Y) := h
  have hn : MeasurePreserving (timeShiftBy (E := E) (-1)) (processLaw P Y) (processLaw P Y) :=
    MeasurePreserving.symm shiftEquiv hp
  cases j with
  | ofNat n =>
      have h := hp.iterate n
      rw [iterate_timeShiftBy, mul_one] at h
      exact h
  | negSucc n =>
      have h := hn.iterate (n + 1)
      rw [iterate_timeShiftBy, mul_neg, mul_one] at h
      have he : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rwa [← he] at h

/-- ECON Theorem 14.1. Each marginal of a strictly stationary process agrees in
distribution with the time-zero marginal. -/
theorem strictlyStationary_identDistrib {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hs : StrictlyStationary P Y) (t : ℤ) : IdentDistrib (Y t) (Y 0) P P := by
  refine ⟨(hY t).aemeasurable, (hY 0).aemeasurable, ?_⟩
  let Q := processLaw P Y
  have hPath : Measurable (fun ω t => Y t ω) := measurable_pi_iff.mpr hY
  have hE (t : ℤ) : Q.map (fun y => y t) = P.map (Y t) := by
    dsimp only [Q, processLaw]
    exact Measure.map_map (measurable_pi_apply t) hPath
  rw [← hE t, ← hE 0]
  have heq : (fun y : ℤ → E => y t) = (fun y : ℤ → E => y 0) ∘ timeShiftBy t := by
    funext y
    simp [timeShiftBy]
  conv_lhs => rw [heq, ← Measure.map_map (measurable_pi_apply 0) (measurable_timeShiftBy t)]
  rw [(strictlyStationary_shiftBy hs t).map_eq]

/-- ECON Theorem 14.2. Apply the same measurable history-dependent function
at every time on the canonical path space. -/
def historyTransform {E F : Type*} (φ : (ℕ → E) → F) (y : ℤ → E) (t : ℤ) : F :=
  φ (fun k => y (t - k))

private theorem measurable_historyTransform {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {φ : (ℕ → E) → F} (hφ : Measurable φ) : Measurable (historyTransform φ) :=
  measurable_pi_iff.mpr fun t => hφ.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (t - k))

private theorem historyTransform_semiconj {E F : Type*} (φ : (ℕ → E) → F) :
    Semiconj (historyTransform φ) timeShift timeShift := by
  intro y
  funext t
  dsimp only [historyTransform, timeShift, timeShiftBy]
  congr 1
  funext k
  congr 1
  ring

private theorem historyTransform_measurePreserving {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    MeasurePreserving (historyTransform φ) (processLaw P Y)
      (processLaw P (fun t ω => φ (fun k : ℕ => Y (t - k) ω))) := by
  refine ⟨measurable_historyTransform hφ, ?_⟩
  unfold processLaw
  exact Measure.map_map (measurable_historyTransform hφ) (measurable_pi_iff.mpr hY)

/-- ECON Theorem 14.2. The same measurable function of the present and past
preserves strict stationarity. -/
theorem theorem_14_2 {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hs : StrictlyStationary P Y) {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    StrictlyStationary P (fun t ω => φ (fun k : ℕ => Y (t - k) ω)) :=
  (historyTransform_measurePreserving hY hφ).of_semiconj hs (historyTransform_semiconj φ)
    measurable_timeShift

/-- ECON Theorem 14.3. The two-sided process obtained by applying the same
infinite linear filter at every time. -/
def linearFilter (a : ℕ → ℝ) {Ω : Type*} (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑' j : ℕ, a j * Y (t - j) ω

private theorem measurable_linearHistory (a : ℕ → ℝ) :
    Measurable (fun y : ℕ → ℝ => ∑' j : ℕ, a j * y j) :=
  Measurable.tsum fun j => measurable_const.mul (measurable_pi_apply j)

/-- ECON Theorem 14.3. An absolutely summable filter of an integrable strictly
stationary process converges almost surely and remains strictly stationary. -/
theorem theorem_14_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hs : StrictlyStationary P Y)
    (hI : Integrable (Y 0) P) {a : ℕ → ℝ} (ha : Summable (fun j => |a j|)) :
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => a j * Y (t - j) ω)) ∧
      StrictlyStationary P (linearFilter a Y) := by
  refine ⟨ae_all_iff.mpr fun t => ?_, theorem_14_2 hY hs (measurable_linearHistory a)⟩
  have hNorm (j : ℕ) : eLpNorm (fun ω => a j * Y (t - j) ω) 1 P = ‖a j‖ₑ * eLpNorm (Y 0) 1 P := by
    change eLpNorm (a j • Y (t - j)) 1 P = _
    rw [eLpNorm_const_smul, (strictlyStationary_identDistrib hY hs (t - j)).eLpNorm_eq 1]
  have hA : (∑' j, ‖a j‖ₑ) ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa using ha)
  have hfinite : (∑' j, eLpNorm (fun ω => a j * Y (t - j) ω) 1 P) ≠ ∞ := by
    simp_rw [hNorm, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hA ((memLp_one_iff_integrable.mpr hI).eLpNorm_lt_top.ne)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl hfinite] with ω hw
  exact hw.of_norm

/-- ECON Theorem 14.5. A measurable function of the present and past preserves
ergodicity. -/
theorem theorem_14_5 {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (he : ErgodicProcess P Y) {φ : (ℕ → E) → F} (hφ : Measurable φ) :
    ErgodicProcess P (fun t ω => φ (fun k : ℕ => Y (t - k) ω)) :=
  (historyTransform_measurePreserving hY hφ).ergodic_of_ergodic_semiconj he measurable_timeShift
    (historyTransform_semiconj φ)

/-- ECON Theorem 14.6. Absolute summability of the coefficients preserves both
strict stationarity and ergodicity of a linear filter. -/
theorem theorem_14_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (he : ErgodicProcess P Y) (hI : Integrable (Y 0) P)
    {a : ℕ → ℝ} (ha : Summable (fun j => |a j|)) :
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => a j * Y (t - j) ω)) ∧
      StrictlyStationary P (linearFilter a Y) ∧ ErgodicProcess P (linearFilter a Y) := by
  obtain ⟨hSum, hStat⟩ := theorem_14_3 hY he.toMeasurePreserving hI ha
  exact ⟨hSum, hStat, theorem_14_5 hY he (measurable_linearHistory a)⟩

end Hansen_METRICS.Ch14
