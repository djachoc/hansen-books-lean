import Hansen_METRICS.Ch16.ADFLevelCorrection
import Hansen_METRICS.Ch16.DickeyFullerLimitSupport
import Hansen_METRICS.Ch16.DickeyFullerStepIntegral

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open Hansen_METRICS.Ch14
open scoped Matrix Topology NNReal ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.13. The normalized innovation square and short-run Gram entries converge
to their time-stationary population values at every fixed starting date. -/
theorem adf_short_run_sample_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e)
    (hCausal : StationaryCausalDifferenceAR P β Y e) (s : ℤ) :
    (TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i : Fin n, (e (i.val+s) ω)^2) atTop (fun _ => ∫ ω, (e 0 ω)^2 ∂P)) ∧
    (∀ j k : Fin q, TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n,
        differenceLags q Y (i.val+s) ω j * differenceLags q Y (i.val+s) ω k)
      atTop (fun _ => ∫ ω, differenceLags q Y 0 ω j * differenceLags q Y 0 ω k ∂P)) := by
  let E : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let X (t : ℤ) (ω : Ω) := WithLp.toLp 2 (differenceLags q Y t ω)
  let Z (t : ℤ) (ω : Ω) := (e t ω, X t ω)
  have he (t : ℤ) : Measurable (e t) := E.continuous.measurable.comp (hM.measurable t)
  have he₂ (t : ℤ) : MemLp (e t) 2 P := E.comp_memLp' (hM.square_integrable t)
  have hXm (t : ℤ) : Measurable (X t) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ => (hY _).sub (hY _))
  have hZm (t : ℤ) : Measurable (Z t) := (he t).prodMk (hXm t)
  obtain ⟨hZe,hX₂⟩ := adf_causal_lag_properties hM hD hCausal (by norm_num) (he₂ 0)
  have hAvg (g : ℝ × EuclideanSpace ℝ (Fin q) → ℝ) (hg : Measurable g)
      (hgI : Integrable (g ∘ Z s) P) :
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
        ∑ i : Fin n, g (Z ((i.val : ℤ)+s) ω))
        atTop (fun _ => ∫ ω, g (Z 0 ω) ∂P) := by
    have hh := ergodic_observation_average (W := fun t => Z (t+s))
      (fun t => hZm _) (ergodicProcess_shift hZm hZe s) g hg
      (by simpa only [zero_add] using hgI)
    have hi := ((strictlyStationary_identDistrib hZm hZe.toMeasurePreserving s).comp hg).integral_eq
    simp only [zero_add] at hh
    simp only [Function.comp_apply] at hi
    rw [hi] at hh
    refine hh.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (Z ((i : ℤ)+s) ω)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (Z ((i.val : ℤ)+s) ω)
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (Z ((i : ℤ)+s) ω))]
  constructor
  · exact hAvg (fun z => z.1 ^ 2) (measurable_fst.pow_const _) (he₂ s).integrable_sq
  · intro j k
    let L (i : Fin q) : (EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ := EuclideanSpace.proj i
    let g (z : ℝ × EuclideanSpace ℝ (Fin q)) := L j z.2 * L k z.2
    have hg : Measurable g := ((L j).continuous.measurable.comp measurable_snd).mul
      ((L k).continuous.measurable.comp measurable_snd)
    exact hAvg g hg (((L j).comp_memLp' (hX₂ s).1).integrable_mul
      ((L k).comp_memLp' (hX₂ s).1))

/-- ECON Theorem 16.13. The corrected level score has a finite-sample endpoint and innovation-square identity. -/
theorem adf_level_score_identity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e) (s : ℤ) :
    let a := 1 - ∑ j, β j
    let T := adfLevelCorrection β Y
    let J := fun t ω => a * Y t ω + T t ω
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      a * (∑ i : Fin n, Y (i.val+s) ω * e ((i.val : ℤ)+s+1) ω) =
        ((J ((n : ℤ)+s) ω)^2 - (J s ω)^2 -
          ∑ i : Fin n, (e ((i.val : ℤ)+s+1) ω)^2) / 2 -
        ∑ i : Fin n, T (i.val+s) ω * e ((i.val : ℤ)+s+1) ω := by
  intro a T J
  filter_upwards [ae_all_iff.mpr (adfLevelCorrection_increment hD)] with ω hω
  intro n
  let x (i : ℕ) := J ((i : ℤ)+s) ω
  have hX (i : ℕ) : x (i+1) - x i = e ((i : ℤ)+s+1) ω := by
    have h := hω ((i : ℤ)+s+1)
    change J ((i : ℤ)+s+1) ω - J ((i : ℤ)+s+1-1) ω = _ at h
    simpa only [x, Nat.cast_add, Nat.cast_one, add_right_comm (i : ℤ) 1 s,
      add_sub_cancel_right] using h
  have h := dickeyFuller_score_identity x n
  simp_rw [hX, ← Fin.sum_univ_eq_sum_range] at h
  have hJs : (∑ i : Fin n, x i.val * e ((i.val : ℤ)+s+1) ω) =
      a * (∑ i : Fin n, Y (i.val+s) ω * e ((i.val : ℤ)+s+1) ω) +
      ∑ i : Fin n, T (i.val+s) ω * e ((i.val : ℤ)+s+1) ω := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [x, J]
    ring
  rw [hJs] at h
  simp only [x, Nat.cast_zero, zero_add] at h
  linarith

end Hansen_METRICS.Ch16

