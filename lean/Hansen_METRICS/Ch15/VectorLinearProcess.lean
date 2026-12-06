import Hansen_METRICS.Ch14.Stationarity
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # ECON Chapter 15: Absolutely Summable Vector Linear Processes -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Hansen_METRICS.Ch14
open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Hansen_METRICS.Ch15

/-- An operator-weighted causal linear process. -/
def vectorLinearFilter {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (e : ℤ → Ω → E) (t : ℤ) (ω : Ω) : E :=
  ∑' j : ℕ, A j (e (t - j) ω)

/-- ECON Theorem 15.4.
An absolutely summable causal filter of an integrable, strictly stationary
and ergodic vector process converges absolutely almost surely and in L¹.
The resulting process is strictly stationary and ergodic. -/
theorem theorem_15_4 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {e : ℤ → Ω → E} (hMeas : ∀ t, Measurable (e t))
    (hErg : ErgodicProcess P e) (hInt : Integrable (e 0) P)
    (A : ℕ → E →L[ℝ] E) (hA : Summable (fun j => ‖A j‖)) :
    let Y := vectorLinearFilter A e
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => ‖A j (e (t - j) ω)‖)) ∧
    (∀ t : ℤ, ∃ L : Lp E 1 P, (⇑L =ᵐ[P] Y t) ∧
      ∃ S : ℕ → Lp E 1 P, (∀ j, ⇑(S j) =ᵐ[P] fun ω => A j (e (t - j) ω)) ∧ HasSum S L) ∧
    StrictlyStationary P Y ∧ ErgodicProcess P Y := by
  intro Y
  let f := fun (t : ℤ) (j : ℕ) ω => A j (e (t - j) ω)
  have hfM (t : ℤ) (j : ℕ) : Measurable (f t j) := (A j).continuous.measurable.comp (hMeas _)
  have hNorm (t : ℤ) (j : ℕ) : eLpNorm (f t j) 1 P ≤ ‖A j‖ₑ * eLpNorm (e 0) 1 P := by
    rw [← (strictlyStationary_identDistrib hMeas hErg.toMeasurePreserving (t - j)).eLpNorm_eq 1]
    rw [← ofReal_norm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hfM t j).aestronglyMeasurable
      (Eventually.of_forall fun ω => (A j).le_opNorm (e (t - j) ω)) 1
  have hBound (t : ℤ) : (∑' j, eLpNorm (f t j) 1 P) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum (hNorm t)).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top
      (tsum_enorm_ne_top_iff_summable_norm.mpr hA).lt_top
      ((memLp_one_iff_integrable.mpr hInt).eLpNorm_lt_top)
  have hF (t : ℤ) (j : ℕ) : MemLp (f t j) 1 P :=
    (ENNReal.le_tsum j).trans_lt (hBound t).lt_top
  let φ := fun v : ℕ → E => ∑' j : ℕ, A j (v j)
  have hφ : Measurable φ :=
    Measurable.tsum fun j => (A j).continuous.measurable.comp (measurable_pi_apply j)
  refine ⟨ae_all_iff.mpr fun t => summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl (hBound t),
    ?_, theorem_14_2 hMeas hErg.toMeasurePreserving hφ, theorem_14_5 hMeas hErg hφ⟩
  intro t
  let S := fun j => (hF t j).toLp (f t j)
  have hSE : (∑' j, ‖S j‖ₑ) ≠ ∞ := by
    simpa only [S, Lp.enorm_toLp] using hBound t
  have hEq (j : ℕ) : ⇑(S j) =ᵐ[P] f t j := (hF t j).coeFn_toLp
  have hEqAll : ∀ᵐ ω ∂P, ∀ j, S j ω = f t j ω := ae_all_iff.mpr hEq
  refine ⟨∑' j, S j, ?_, S, hEq, (Summable.of_enorm hSE).hasSum⟩
  filter_upwards [Lp.coeFn_tsum hSE, hEqAll] with ω hL hS
  exact hL.trans (tsum_congr hS)

end Hansen_METRICS.Ch15
