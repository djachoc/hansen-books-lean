import Hansen_METRICS.Ch16.ADFCausalMoments
import Hansen_METRICS.Ch14.RobustAutoregression
import Hansen_METRICS.Ch06.AsymptoticReview

noncomputable section
namespace Hansen_METRICS.Ch16

open MeasureTheory ProbabilityTheory Filter Set Function
open Hansen_METRICS.Ch14
open scoped ENNReal NNReal Matrix Topology

/-- ECON Theorem 16.13. A finite correction of the integrated level eliminates
the stable difference autoregression. -/
def adfLevelCorrection {Ω : Type*} {q : ℕ} (β : Fin q → ℝ) (Y : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) : ℝ :=
  ∑ j, β j * ∑ i ∈ Finset.range (j.val+1),
    (Y (t - (i : ℤ)) ω - Y (t - (i : ℤ) - 1) ω)

/-- ECON Theorem 16.13. After the finite correction, the level process has
innovation e at every date almost surely. -/
theorem adfLevelCorrection_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e) :
    let J := fun t ω => (1 - ∑ j, β j) * Y t ω + adfLevelCorrection β Y t ω
    ∀ t : ℤ, ∀ᵐ ω ∂P, J t ω - J (t-1) ω = e t ω := by
  intro J t
  filter_upwards [hD.2 t] with ω hω
  let d (s : ℤ) := Y s ω - Y (s-1) ω
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.range k, d (t-(i : ℤ))) -
          (∑ i ∈ Finset.range k, d (t-1-(i : ℤ))) = d t - d (t-(k : ℤ)) := by
    have hstep (i : ℕ) : d (t-1-(i : ℤ)) = d (t-((i+1 : ℕ) : ℤ)) := by
      congr 1
      omega
    simp_rw [hstep]
    rw [← neg_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i : ℕ => d (t-(i : ℤ))) k]
    simp
  have hT : adfLevelCorrection β Y t ω - adfLevelCorrection β Y (t-1) ω =
      ∑ j, β j * (d t - d (t-(j.val : ℤ)-1)) := by
    unfold adfLevelCorrection
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change β j * (∑ i ∈ Finset.range (j.val+1), d (t-(i : ℤ))) -
      β j * (∑ i ∈ Finset.range (j.val+1), d (t-1-(i : ℤ))) = _
    rw [← mul_sub, hsum]
    congr 3
    omega
  have hRec : d t = (∑ j, β j * d (t-(j.val : ℤ)-1)) + e t ω := by
    change d t = _ at hω
    rw [hω]
    refine congrArg (· + e t ω) (Finset.sum_congr rfl fun j _ => ?_)
    change β j * differenceLags q Y t ω j = β j * d _
    have hh : t-(j.val : ℤ)-1-1 = t-(j.val : ℤ)-2 := by omega
    simp only [differenceLags, d, hh]
  calc
    J t ω - J (t-1) ω = (1 - ∑ j, β j) * d t +
        (adfLevelCorrection β Y t ω - adfLevelCorrection β Y (t-1) ω) := by
      dsimp [J, d]
      ring
    _ = d t - ∑ j, β j * d (t-(j.val : ℤ)-1) := by
      rw [hT]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    _ = e t ω := by rw [hRec, add_sub_cancel_left]

private def adfLagCorrection {q : ℕ} (β : Fin q → ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ j, β j * ∑ i : Fin q, if i.val ≤ j.val then v i else 0

private theorem adfLagCorrection_continuous {q : ℕ} (β : Fin q → ℝ) :
    Continuous (adfLagCorrection β) := by
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  split_ifs
  · exact PiLp.continuous_apply 2 _ i
  · exact continuous_const

private theorem adfLevelCorrection_eq_lagCorrection {Ω : Type*} {q : ℕ}
    (β : Fin q → ℝ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    adfLevelCorrection β Y (t-1) ω =
      adfLagCorrection β (WithLp.toLp 2 (differenceLags q Y t ω)) := by
  unfold adfLevelCorrection adfLagCorrection
  refine Finset.sum_congr rfl fun j _ => congrArg (β j * ·) ?_

  let v (i : ℕ) := Y (t - i - 1) ω - Y (t - i - 2) ω
  have hV (i : ℕ) : Y (t - 1 - (i : ℤ)) ω - Y (t - 1 - (i : ℤ) - 1) ω = v i := by
    dsimp [v]
    rw [show t-1-(i : ℤ) = t-i-1 by omega, show t-i-1-1 = t-i-2 by omega]
  simp_rw [hV]
  change (∑ i ∈ Finset.range (j.val+1), v i) =
    ∑ i : Fin q, if i.val ≤ j.val then v i.val else 0
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ≤ j.val then v i else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- ECON Theorem 16.13. An integer shift preserves ergodicity of the
process law and its marginal at date zero. -/
theorem ergodicProcess_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {V : ℤ → Ω → E} (hV : ∀ t, Measurable (V t))
    (hErg : ErgodicProcess P V) (s : ℤ) :
    ErgodicProcess P (fun t => V (t+s)) := by
  change Ergodic timeShift (processLaw P (fun t => V (t+s)))
  have hR := (strictlyStationary_shiftBy hErg.toMeasurePreserving s).map_eq
  change (P.map (fun ω t => V t ω)).map (timeShiftBy s) = _ at hR
  rw [Measure.map_map (measurable_timeShiftBy s) (measurable_pi_iff.mpr hV)] at hR
  change processLaw P (fun t => V (t+s)) = processLaw P V at hR
  rw [hR]
  exact hErg


private def adfLagCorrectionCLM {q : ℕ} (β : Fin q → ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ :=
  ∑ j, β j • ∑ i : Fin q, if i.val ≤ j.val then EuclideanSpace.proj i else 0

private theorem adfLagCorrectionCLM_apply {q : ℕ} (β : Fin q → ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : adfLagCorrectionCLM β v = adfLagCorrection β v := by
  simp only [adfLagCorrectionCLM, adfLagCorrection, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg (β j * ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · simp

/-- ECON Theorem 16.13. The finite level correction is square-integrable
and stationary. Its sample product with the next innovation tends to zero. -/
theorem adf_levelCorrection_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e)
    (hCausal : StationaryCausalDifferenceAR P β Y e) :
    let T := adfLevelCorrection β Y
    (∀ t, Measurable (T t) ∧ MemLp (T t) 2 P ∧ IdentDistrib (T t) (T 0) P P) ∧
    ∀ s : ℤ, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i : Fin n, T ((i.val : ℤ) + s - 1) ω * e ((i.val : ℤ) + s) ω)
      atTop (fun _ => 0) := by
  intro T
  let E : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he (t : ℤ) : Measurable (e t) := E.continuous.measurable.comp (hM.measurable t)
  have he₂ (t : ℤ) : MemLp (e t) 2 P := E.comp_memLp' (hM.square_integrable t)
  let X (t : ℤ) (ω : Ω) := WithLp.toLp 2 (differenceLags q Y t ω)
  let Z (t : ℤ) (ω : Ω) := (e t ω, X t ω)
  let L := adfLagCorrectionCLM β
  have hXm (t : ℤ) : Measurable (X t) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ => (hY _).sub (hY _))
  have hZm (t : ℤ) : Measurable (Z t) := (he t).prodMk (hXm t)
  obtain ⟨hZerg,hX₂⟩ := adf_causal_lag_properties hM hD hCausal (by norm_num) (he₂ 0)
  have hCoeff (t : ℤ) : T (t-1) = L ∘ X t := by
    funext ω
    simpa only [L, T, X, comp_apply, adfLagCorrectionCLM_apply]
      using adfLevelCorrection_eq_lagCorrection β Y t ω
  have hT' (t : ℤ) : T t = L ∘ X (t+1) := by simpa only [add_sub_cancel_right] using hCoeff (t+1)
  have hTm (t : ℤ) : Measurable (T t) := hT' t ▸ L.continuous.measurable.comp (hXm (t+1))
  have hT₂ (t : ℤ) : MemLp (T t) 2 P := hT' t ▸ L.comp_memLp' (hX₂ (t+1)).1
  refine ⟨fun t => ⟨hTm t,hT₂ t,?_⟩,fun s => ?_⟩
  · have hID (t : ℤ) : IdentDistrib (T t) (L ∘ X 0) P P := by
      rw [hT']
      exact ((strictlyStationary_identDistrib hZm hZerg.toMeasurePreserving (t+1)).comp
        measurable_snd).comp L.continuous.measurable
    exact (hID t).trans (hID 0).symm
  let g (x : ℝ × EuclideanSpace ℝ (Fin q)) := L x.2 * x.1
  have hg : Measurable g := (L.continuous.measurable.comp measurable_snd).mul measurable_fst
  have hInt (t : ℤ) : Integrable (g ∘ Z t) P := by
    change Integrable (fun ω => (L ∘ X t) ω * e t ω) P
    rw [← hCoeff]
    exact (hT₂ (t-1)).integrable_mul (he₂ t)
  have hMean (t : ℤ) : (∫ ω, (g ∘ Z t) ω ∂P) = 0 := by
    have hce := (E.comp_condExp_comm (m := F (t-1))
        ((hM.square_integrable t).integrable (by norm_num))).symm
    have he0 : P[e t | F (t-1)] =ᵐ[P] 0 := hce.trans (by
      filter_upwards [hM.zero_conditional_mean t] with ω hω
      change E ((P[scalarAsVector e t | F (t-1)]) ω) = 0
      rw [hω, Pi.zero_apply, map_zero])
    have hL : AEStronglyMeasurable[F (t-1)] (L ∘ X t) P :=
      L.continuous.comp_aestronglyMeasurable (hX₂ t).2
    have hp := condExp_mul_of_aestronglyMeasurable_left hL (hInt t)
      ((he₂ t).integrable (by norm_num))
    have hz : P[(L ∘ X t) * e t | F (t-1)] =ᵐ[P] 0 := hp.trans (by
      filter_upwards [he0] with ω hω
      change (L ∘ X t) ω * (P[e t | F (t-1)]) ω = 0
      rw [hω, Pi.zero_apply, mul_zero])
    change (∫ ω, ((L ∘ X t) * e t) ω ∂P) = 0
    rw [← integral_condExp (F.le (t-1)), integral_congr_ae hz]
    exact integral_zero _ _
  have h := ergodic_observation_average (W := fun t => Z (t+s))
    (fun t => hZm (t+s)) (ergodicProcess_shift hZm hZerg s) g hg (by simpa only [zero_add] using hInt s)
  simp only [zero_add] at h
  have hMean' : (∫ ω, g (Z s ω) ∂P) = 0 := hMean s
  rw [hMean'] at h
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (Z ((i : ℤ)+s) ω)) =
    (n : ℝ)⁻¹ * ∑ i : Fin n, T ((i.val : ℤ)+s-1) ω * e ((i.val : ℤ)+s) ω
  rw [Fin.sum_univ_eq_sum_range (fun (i : ℕ) => T ((i : ℤ)+s-1) ω * e ((i : ℤ)+s) ω)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hCoeff ((i : ℤ)+s)]
  rfl

end Hansen_METRICS.Ch16



