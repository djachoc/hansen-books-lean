import Hansen_METRICS.Ch16.ADFCausalMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

noncomputable section
namespace Hansen_METRICS.Ch16
open MeasureTheory ProbabilityTheory Filter Set Function
open Hansen_METRICS.Ch14
open scoped ENNReal

private theorem memLp_predictable_mul_of_condExp_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {x e : Ω → ℝ} (hx : StronglyMeasurable[m] x) (hx₂ : MemLp x 2 P) (he₂ : MemLp e 2 P)
    {c : ℝ} (hc : P[fun ω => e ω ^ 2 | m] =ᵐ[P] fun _ => c) :
    MemLp (fun ω => x ω * e ω) 2 P := by
  have hx' := hx.mono hm
  let f (ω : Ω) := ENNReal.ofReal (e ω ^ 2)
  let g (ω : Ω) := ENNReal.ofReal (x ω ^ 2)
  have hf : AEMeasurable f P := (he₂.aemeasurable.pow_const (2 : ℕ)).ennreal_ofReal
  have hg : Measurable[m] g := (hx.measurable.pow_const (2 : ℕ)).ennreal_ofReal
  have hgm : Measurable[mΩ] g := hg.mono hm le_rfl
  have hce : P⁻[f | m] =ᵐ[P] fun _ => ENNReal.ofReal c :=
    (condLExp_ofReal m he₂.integrable_sq (Eventually.of_forall fun ω => sq_nonneg (e ω))).trans
      (hc.fun_comp ENNReal.ofReal)
  have htrim : (P.withDensity f).trim hm = ENNReal.ofReal c • (P.trim hm) := by
    apply Measure.ext
    intro A hA
    rw [trim_measurableSet_eq hm hA, withDensity_apply f (hm A hA),
      ← setLIntegral_condLExp hm P f hA]
    have hceA := hce.filter_mono (ae_restrict_le (μ := P) (s := A))
    rw [lintegral_congr_ae hceA, lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply,
      smul_eq_mul, trim_measurableSet_eq hm hA]
  have hLg : (∫⁻ ω, g ω ∂P) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (x ω))).mp
      hx₂.integrable_sq.hasFiniteIntegral
  apply (memLp_two_iff_integrable_sq (hx'.aestronglyMeasurable.mul he₂.aestronglyMeasurable)).mpr
  refine ⟨(hx'.aestronglyMeasurable.mul he₂.aestronglyMeasurable).pow (2 : ℕ),
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (x ω * e ω))).mpr ?_⟩
  calc
    (∫⁻ ω, ENNReal.ofReal ((x ω * e ω)^2) ∂P) = ∫⁻ ω, f ω * g ω ∂P := by
      congr 1
      funext ω
      rw [mul_pow, mul_comm, ENNReal.ofReal_mul (sq_nonneg (e ω))]
    _ = ∫⁻ ω, g ω ∂(P.withDensity f) :=
      (lintegral_withDensity_eq_lintegral_mul₀ hf hgm.aemeasurable).symm
    _ = ∫⁻ ω, g ω ∂((P.withDensity f).trim hm) := (lintegral_trim hm hg).symm
    _ = ENNReal.ofReal c * ∫⁻ ω, g ω ∂P := by rw [htrim, lintegral_smul_measure, lintegral_trim hm hg]; rfl
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLg


private theorem four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

/-- ECON Theorem 16.13. The leading coordinate is the innovation. The other
coordinates are the products of the innovation with the differenced lags. -/
def adfInnovationScore {Ω : Type*} (q : ℕ) (Y e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 (Fin.cons (e t ω) (fun j => differenceLags q Y t ω j * e t ω))

private theorem scalarMDS_components {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P (scalarAsVector e) F) (t : ℤ) :
    Measurable[F t] (e t) ∧ MemLp (e t) 2 P ∧ P[e t | F (t-1)] =ᵐ[P] 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨L.continuous.measurable.comp (hM.adapted t),
    L.comp_memLp' (hM.square_integrable t), ?_⟩
  refine (L.comp_condExp_comm (m := F (t-1))
    ((hM.square_integrable t).integrable (by norm_num))).symm.trans ?_
  filter_upwards [hM.zero_conditional_mean t] with ω hω
  change L ((P[scalarAsVector e t | F (t-1)]) ω) = 0
  rw [hω, Pi.zero_apply, map_zero]

/-- ECON Theorem 16.13. Joint innovation and short-run score process as a
stationary ergodic martingale difference after taking predictable versions. -/
theorem adf_score_has_martingale_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {beta : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e)
    (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) :
    ∃ W : VectorSeries Ω (q+1), StationaryErgodicMDS P W F ∧
      ∀ t, W t =ᵐ[P] adfInnovationScore q Y e t := by
  let X (t : ℤ) (ω : Ω) := WithLp.toLp 2 (differenceLags q Y t ω)
  let Z (t : ℤ) (ω : Ω) := (e t ω, X t ω)
  let J := fun t => scalarMDS_components hM t
  have hXm (t : ℤ) : Measurable (X t) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ => (hY _).sub (hY _))
  have hZm (t : ℤ) : Measurable (Z t) := ((J t).1.mono (F.le t) le_rfl).prodMk (hXm t)
  obtain ⟨hErg, hX₂⟩ := adf_causal_lag_properties hM hD hCausal (by norm_num) (J 0).2.1
  let X' (t : ℤ) := (hX₂ t).2.mk (X t)
  have hXX (t : ℤ) : X t =ᵐ[P] X' t := (hX₂ t).2.ae_eq_mk
  have hXmasks (t : ℤ) : StronglyMeasurable[F (t-1)] (X' t) := (hX₂ t).2.stronglyMeasurable_mk
  let W (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin (q+1)) := WithLp.toLp 2 (Fin.cons (e t ω) (fun j => (X' t ω).ofLp j * e t ω))
  let fc (j : Fin q) : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hWs (t : ℤ) : Measurable[F t] (W t) := by
    let : MeasurableSpace Ω := F t
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (J t).1
    · exact (((fc i).continuous.comp_stronglyMeasurable
        ((hXmasks t).mono (F.mono (show t-1 ≤ t by omega)))).measurable).mul (J t).1
  have hW0 (t : ℤ) : W t =ᵐ[P] adfInnovationScore q Y e t := by
    filter_upwards [hXX t] with ω hω
    change WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (q+1) => ℝ) (e t ω) (fun j => (X' t ω).ofLp j * e t ω)) = _
    rw [← hω]
    rfl
  have hSq (t : ℤ) (i : Fin q) :
      MemLp (fun ω => fc i (X' t ω) * e t ω) 2 P := by
    cases hMom with
    | inl h4 =>
      have := four_four_two
      have hZt := strictlyStationary_identDistrib hZm hErg.toMeasurePreserving t
      have he4 : MemLp (e t) 4 P := (hZt.comp measurable_fst).memLp_iff.mpr h4
      have hx4 : MemLp (X' t) 4 P :=
        ((adf_causal_lag_properties hM hD hCausal (by norm_num) h4).2 t).1.ae_eq (hXX t)
      exact ((fc i).comp_memLp' hx4).fun_mul he4
    | inr hh =>
      obtain ⟨s, hs⟩ := hh
      exact memLp_predictable_mul_of_condExp_sq (F.le (t-1))
        ((fc i).continuous.comp_stronglyMeasurable (hXmasks t))
        ((fc i).comp_memLp' ((hX₂ t).1.ae_eq (hXX t))) (J t).2.1 (hs t)
  have hW₂ (t : ℤ) : MemLp (W t) 2 P := by
    apply memLp_piLp_iff.mpr
    intro j
    refine Fin.cases ((J t).2.1) (hSq t) j
  have hWZero (t : ℤ) : P[W t | F (t-1)] =ᵐ[P] 0 := by
    let L (i : Fin (q+1)) : EuclideanSpace ℝ (Fin (q+1)) →L[ℝ] ℝ :=
      EuclideanSpace.proj i
    have hCoord (i : Fin (q+1)) : P[(fun ω => L i (W t ω)) | F (t-1)] =ᵐ[P] 0 := by
      refine Fin.cases (J t).2.2 (fun j => ?_) i
      let u (ω : Ω) := fc j (X' t ω)
      change P[(fun ω => u ω * e t ω) | F (t-1)] =ᵐ[P] 0
      have hp := condExp_mul_of_stronglyMeasurable_left
        ((fc j).continuous.comp_stronglyMeasurable (hXmasks t))
        ((hSq t j).integrable (by norm_num)) ((J t).2.1.integrable (by norm_num))
      refine hp.trans ?_
      filter_upwards [(J t).2.2] with ω hω
      change u ω * (P[e t | F (t-1)]) ω = 0
      rw [hω, Pi.zero_apply, mul_zero]
    have hComm (i : Fin (q+1)) : (fun ω => L i ((P[W t | F (t-1)]) ω)) =ᵐ[P] 0 :=
      ((L i).comp_condExp_comm (m := F (t-1)) ((hW₂ t).integrable (by norm_num))).trans (hCoord i)
    filter_upwards [ae_all_iff.mpr hComm] with ω hω
    apply PiLp.ext
    exact hω
  let φ (z : ℕ → ℝ × EuclideanSpace ℝ (Fin q)) : Fin (q+1) → ℝ :=
    Fin.cons (z 0).1 (fun j => (z 0).2.ofLp j * (z 0).1)
  have hφ : Measurable φ := by
    apply measurable_pi_iff.mpr
    intro j
    have h0 : Measurable (fun z : ℕ → ℝ × EuclideanSpace ℝ (Fin q) => z 0) := measurable_pi_apply (0 : ℕ)
    have hf := measurable_fst.comp h0
    refine Fin.cases hf (fun i => ?_) j
    exact ((fc i).continuous.measurable.comp (measurable_snd.comp
      (measurable_pi_apply (0 : ℕ)))).mul hf
  have hErgRaw : ErgodicProcess P (fun t ω => (adfInnovationScore q Y e t ω).ofLp) := by
    have hh := theorem_14_5 hZm hErg hφ
    simpa only [φ, Z, X, adfInnovationScore, Nat.cast_zero, sub_zero, WithLp.ofLp_toLp] using hh
  have hLaw : timeSeriesLaw P W =
      processLaw P (fun t ω => (adfInnovationScore q Y e t ω).ofLp) := by
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr hW0] with ω hω
    exact funext fun t => congrArg WithLp.ofLp (hω t)
  have hErgW : Ergodic seriesTimeShift (timeSeriesLaw P W) := by
    rw [hLaw]
    exact hErgRaw
  exact ⟨W, ⟨fun t => (hWs t).mono (F.le t) le_rfl, hWs, hW₂, hWZero,
    hErgW.toMeasurePreserving, hErgW⟩, hW0⟩

end Hansen_METRICS.Ch16



