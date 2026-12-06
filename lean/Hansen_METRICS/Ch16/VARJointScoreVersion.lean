import Hansen_METRICS.Ch16.VARStationaryDifferences
import Hansen_METRICS.Ch14.Ergodicity
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Hansen_METRICS.Ch14
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def vectorVARCausalProcess {Ω : Type*} {m : ℕ}
    (θ : ℕ → Matrix (Fin m) (Fin m) ℝ) (e : VectorSeries Ω m) : VectorSeries Ω m :=
  fun t ω => ∑' j : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j) (e (t-j) ω)

private theorem vectorVAR_innovations_ergodic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F) :
    ErgodicProcess P e := by
  let v (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have hv (t : ℤ) : Measurable (v t) := (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
  have hErg : ErgodicProcess P v := hM.ergodic
  have h := theorem_14_5 hv hErg (φ := fun z : ℕ → Fin m → ℝ => WithLp.toLp 2 (z 0))
    ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply 0))
  simpa only [Nat.cast_zero,sub_zero,v,WithLp.toLp_ofLp] using h

private theorem vectorVAR_causal_series_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    {θ : ℕ → Matrix (Fin m) (Fin m) ℝ} (hθ : Summable fun j => ‖θ j‖)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (he : MemLp (e 0) s P) (t : ℤ) :
    let E (k : ℤ) := ((strictlyStationary_identDistrib hM.measurable
      (vectorVAR_innovations_ergodic hM).toMeasurePreserving k).memLp_iff.mpr he).toLp (e k)
    (∑' j, (Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j)).compLp (E (t-j))) =ᵐ[P]
      vectorVARCausalProcess θ e t := by
  intro E
  let A (j : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j)
  have hE (k : ℤ) : E k =ᵐ[P] e k := MemLp.coeFn_toLp _
  have hNorm (k : ℤ) : ‖E k‖ = (eLpNorm (e 0) s P).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hE k)]
    exact congrArg ENNReal.toReal ((strictlyStationary_identDistrib hM.measurable
      (vectorVAR_innovations_ergodic hM).toMeasurePreserving k).eLpNorm_eq s)
  have hN : Summable (fun j : ℕ => ‖A j |>.compLp (E (t-j))‖) := by
    apply (hθ.mul_right (eLpNorm (e 0) s P).toReal).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    exact ((A j).norm_compLp_le (E (t-j))).trans_eq (by rw [hNorm]; rfl)
  have hTerm (j : ℕ) : (A j).compLp (E (t-j)) =ᵐ[P] fun ω => A j (e (t-j) ω) := by
    filter_upwards [(A j).coeFn_compLp (E (t-j)),hE (t-j)] with ω h1 h2
    simp only [h1,h2]
  have hEnorm := tsum_enorm_ne_top_iff_summable_norm.mpr hN
  filter_upwards [Lp.coeFn_tsum hEnorm,ae_all_iff.mpr hTerm] with ω h1 h2
  exact h1.trans (tsum_congr h2)

private theorem vectorVAR_causal_series_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {e : VectorSeries Ω m} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) :
    StronglyMeasurable[F t] (vectorVARCausalProcess θ e t) := by
  have h (j : ℕ) : Measurable[F t]
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j) (e (t-j) ω)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j)).continuous.measurable.comp
      ((hM.adapted (t-j)).mono (F.mono (show t-(j:ℤ) ≤ t by omega)) le_rfl)
  have hM' : Measurable[F t] (vectorVARCausalProcess θ e t) := by
    let _ : MeasurableSpace Ω := F t
    exact Measurable.tsum h
  exact hM'.stronglyMeasurable

/-- ECON Theorem 16.16. The stationary differences have causal versions.
The vector of lagged differences is jointly ergodic with the innovation,
inherits its fourth moment, and has a predictable version. -/
theorem vectorVAR_lag_moment_predictability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (he : MemLp (e 0) 4 P) :
    let Z (t : ℤ) (ω : Ω) := WithLp.toLp 2 (vectorDifferenceLag (p := p) Y t ω)
    ErgodicProcess P (fun t ω => (e t ω,Z t ω)) ∧
      ∀ t, MemLp (Z t) 4 P ∧ AEStronglyMeasurable[F (t-1)] (Z t) P := by
  intro Z
  obtain ⟨U,E,θ,hU,hE,_,hθ,hRep,_⟩ := vectorVAR_stationary_differences hM hAR hBound
  let v := vectorVARCausalProcess θ e
  have hV (t : ℤ) : U t =ᵐ[P] v t := by
    have hh := vectorVAR_causal_series_moments hM hθ (hM.square_integrable 0) t
    have heq (k : ℤ) : E k = ((strictlyStationary_identDistrib hM.measurable
        (vectorVAR_innovations_ergodic hM).toMeasurePreserving k).memLp_iff.mpr (hM.square_integrable 0)).toLp (e k) :=
      Lp.ext ((hE k).trans (MemLp.coeFn_toLp _).symm)
    have hS : (∑' j : ℕ, (Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j)).compLp
        (((strictlyStationary_identDistrib hM.measurable
          (vectorVAR_innovations_ergodic hM).toMeasurePreserving (t-j)).memLp_iff.mpr
          (hM.square_integrable 0)).toLp (e (t-j)))) = U t := by
      simpa only [← heq,woldApply] using (hRep t).tsum_eq
    have hh' : ((∑' j : ℕ, (Matrix.toEuclideanCLM (𝕜 := ℝ) (θ j)).compLp
        (((strictlyStationary_identDistrib hM.measurable
          (vectorVAR_innovations_ergodic hM).toMeasurePreserving (t-j)).memLp_iff.mpr
          (hM.square_integrable 0)).toLp (e (t-j)))) : TimeSeriesL2 P m) =ᵐ[P] v t := hh
    rwa [hS] at hh'
  have hV4 (t : ℤ) : MemLp (v t) 4 P := by
    let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    have h := vectorVAR_causal_series_moments hM hθ he t
    exact (Lp.memLp _).ae_eq h
  let Z' (t : ℤ) (ω : Ω) := WithLp.toLp 2 (fun j : Fin p × Fin m =>
    (v (t-j.1.val-1) ω).ofLp j.2)
  have hZZ (t : ℤ) : Z t =ᵐ[P] Z' t := by
    filter_upwards [ae_all_iff.mpr fun j : Fin p => (hU (t-j.val-1)).symm.trans (hV (t-j.val-1))]
      with ω hω
    apply PiLp.ext
    intro j
    change (Y (t-j.1.val-1) ω-Y (t-j.1.val-2) ω).ofLp j.2 =
      (v (t-j.1.val-1) ω).ofLp j.2
    rw [show t-(j.1.val:ℤ)-2 = t-j.1.val-1-1 by omega,hω]
  let φ (z : ℕ → EuclideanSpace ℝ (Fin m)) :=
    (z 0,WithLp.toLp 2 (fun j : Fin p × Fin m => (∑' k : ℕ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (θ k) (z (j.1.val+1+k))).ofLp j.2))
  have hφ : Measurable φ := (measurable_pi_apply (0 : ℕ)).prodMk
    ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j.2).continuous.measurable.comp (Measurable.tsum fun k =>
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (θ k)).continuous.measurable.comp (measurable_pi_apply _))))
  have hφZ (t : ℤ) (ω : Ω) : φ (fun j : ℕ => e (t-j) ω) = (e t ω,Z' t ω) := by
    apply Prod.ext
    · simp [φ]
    · apply PiLp.ext
      intro j
      change (∑' k : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) (θ k) (e (t-(j.1.val+1+k:ℕ)) ω)).ofLp j.2 =
        (∑' k : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) (θ k) (e ((t-j.1.val-1)-k) ω)).ofLp j.2
      apply congrArg (fun x : EuclideanSpace ℝ (Fin m) => x.ofLp j.2)
      refine tsum_congr fun k => ?_
      exact congrArg (fun s : ℤ => Matrix.toEuclideanCLM (𝕜 := ℝ) (θ k) (e s ω)) (by push_cast; omega)
  have hErg := theorem_14_5 hM.measurable (vectorVAR_innovations_ergodic hM) hφ
  have hErg' : ErgodicProcess P (fun t ω => (e t ω,Z' t ω)) := by simp_rw [hφZ] at hErg; exact hErg
  refine ⟨?_,fun t => ?_⟩
  · change Ergodic timeShift (processLaw P (fun t ω => (e t ω,Z t ω)))
    rw [show processLaw P (fun t ω => (e t ω,Z t ω)) = processLaw P (fun t ω => (e t ω,Z' t ω)) from
      Measure.map_congr ((ae_all_iff.mpr hZZ).mono fun ω hω =>
        funext fun t => Prod.ext rfl (hω t))]
    exact hErg'
  have hZ4 : MemLp (Z' t) 4 P := memLp_piLp_iff.mpr fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j.2).comp_memLp' (hV4 (t-j.1.val-1))
  have hC (j : Fin p × Fin m) : Measurable[F (t-1)] (fun ω => (v (t-j.1.val-1) ω).ofLp j.2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j.2).continuous.measurable.comp
      (((vectorVAR_causal_series_adapted hM θ (t-j.1.val-1)).mono
        (F.mono (show t-(j.1.val:ℤ)-1 ≤ t-1 by omega))).measurable)
  have hZA : Measurable[F (t-1)] (Z' t) := by
    let _ : MeasurableSpace Ω := F (t-1)
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hC)
  exact ⟨hZ4.ae_eq (hZZ t).symm,hZA.stronglyMeasurable.aestronglyMeasurable.congr (hZZ t).symm⟩



/-- ECON Theorem 16.16. Indices for the innovation and its products with the stationary lag regressors. -/
abbrev VectorVARScoreIndex (m p : ℕ) := Fin m ⊕ (Fin m × (Fin p × Fin m))

private def vectorVARScoreCoords {m p : ℕ} (z : EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin p × Fin m)) : Fin (Fintype.card (VectorVARScoreIndex m p)) → ℝ :=
  fun i => Sum.elim z.1.ofLp (fun j => z.2.ofLp j.2 * z.1.ofLp j.1)
    ((Fintype.equivFin (VectorVARScoreIndex m p)).symm i)

/-- ECON Theorem 16.16. Vector martingale score with the innovation coordinates followed by the lag products. -/
def vectorVARInnovationScore {Ω : Type*} {m : ℕ} (p : ℕ) (Y e : VectorSeries Ω m)
    (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin (Fintype.card (VectorVARScoreIndex m p))) :=
  WithLp.toLp 2 (vectorVARScoreCoords (e t ω,WithLp.toLp 2 (vectorDifferenceLag Y t ω)))

private theorem vectorVAR_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

/-- ECON Theorem 16.16. The vector short-run score and the innovations form
a single stationary ergodic martingale difference sequence up to versions. -/
theorem vectorVAR_joint_score_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (he : MemLp (e 0) 4 P) :
    ∃ W : VectorSeries Ω (Fintype.card (VectorVARScoreIndex m p)),
      StationaryErgodicMDS P W F ∧ ∀ t, W t =ᵐ[P] vectorVARInnovationScore p Y e t := by
  let η := (Fintype.equivFin (VectorVARScoreIndex m p)).symm
  let Z (t : ℤ) (ω : Ω) := WithLp.toLp 2 (vectorDifferenceLag (p := p) Y t ω)
  obtain ⟨hErg,hLag⟩ := vectorVAR_lag_moment_predictability hM hAR hBound he
  let Z' (t : ℤ) := (hLag t).2.mk (Z t)
  have hZ' (t : ℤ) : Z t =ᵐ[P] Z' t := (hLag t).2.ae_eq_mk
  have hPred (t : ℤ) : StronglyMeasurable[F (t-1)] (Z' t) := (hLag t).2.stronglyMeasurable_mk
  let W (t : ℤ) (ω : Ω) := WithLp.toLp 2 (vectorVARScoreCoords (e t ω,Z' t ω))
  let E (i : Fin m) := EuclideanSpace.proj (𝕜 := ℝ) i
  let L (i : Fin p × Fin m) := EuclideanSpace.proj (𝕜 := ℝ) i
  have hEq (t : ℤ) : W t =ᵐ[P] vectorVARInnovationScore p Y e t := by
    filter_upwards [hZ' t] with ω hω
    change WithLp.toLp 2 (vectorVARScoreCoords (e t ω,Z' t ω)) =
      WithLp.toLp 2 (vectorVARScoreCoords (e t ω,Z t ω))
    rw [← hω]
  have hE (t : ℤ) (i : Fin m) : Measurable[F t] (fun ω => E i (e t ω)) :=
    (E i).continuous.measurable.comp (hM.adapted t)
  have hL (t : ℤ) (j : Fin p × Fin m) : StronglyMeasurable[F (t-1)] (fun ω => L j (Z' t ω)) :=
    (L j).continuous.comp_stronglyMeasurable (hPred t)
  have hWm (t : ℤ) : Measurable[F t] (W t) := by
    let _ : MeasurableSpace Ω := F t
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    change Measurable (fun ω => Sum.elim (e t ω).ofLp (fun j => L j.2 (Z' t ω)*E j.1 (e t ω)) (η i))
    cases η i with
    | inl j => exact hE t j
    | inr j => exact ((hL t j.2).mono (F.mono (by omega))).measurable.mul (hE t j.1)
  have hE2 (t : ℤ) (i : Fin m) : MemLp (fun ω => E i (e t ω)) 2 P :=
    (E i).comp_memLp' (hM.square_integrable t)
  have hProd (t : ℤ) (j : Fin m × (Fin p × Fin m)) :
      MemLp (fun ω => L j.2 (Z' t ω)*E j.1 (e t ω)) 2 P := by
    have hE4 : MemLp (e t) 4 P :=
      (strictlyStationary_identDistrib hM.measurable
        (vectorVAR_innovations_ergodic hM).toMeasurePreserving t).memLp_iff.mpr he
    let _ := vectorVAR_four_four_two
    exact ((L j.2).comp_memLp' ((hLag t).1.ae_eq (hZ' t))).fun_mul ((E j.1).comp_memLp' hE4)
  have hW2 (t : ℤ) : MemLp (W t) 2 P := by
    apply memLp_piLp_iff.mpr
    intro i
    change MemLp (fun ω => Sum.elim (e t ω).ofLp (fun j => L j.2 (Z' t ω) * E j.1 (e t ω)) (η i)) 2 P
    cases η i with
    | inl j => exact hE2 t j
    | inr j => exact hProd t j
  have hE0 (t : ℤ) (i : Fin m) : P[(fun ω => E i (e t ω)) | F (t-1)] =ᵐ[P] 0 := by
    refine ((E i).comp_condExp_comm (m := F (t-1))
      ((hM.square_integrable t).integrable (by norm_num))).symm.trans ?_
    filter_upwards [hM.zero_conditional_mean t] with ω hω
    change E i ((P[e t | F (t-1)]) ω) = 0
    rw [hω,Pi.zero_apply,map_zero]
  have hW0 (t : ℤ) : P[W t | F (t-1)] =ᵐ[P] 0 := by
    let A (i : Fin (Fintype.card (VectorVARScoreIndex m p))) := EuclideanSpace.proj (𝕜 := ℝ) i
    have hC (i : Fin (Fintype.card (VectorVARScoreIndex m p))) :
        P[(fun ω => A i (W t ω)) | F (t-1)] =ᵐ[P] 0 := by
      change P[(fun ω => Sum.elim (e t ω).ofLp (fun j => L j.2 (Z' t ω) * E j.1 (e t ω))
        (η i)) | F (t-1)] =ᵐ[P] 0
      cases η i with
      | inl j => exact hE0 t j
      | inr j =>
        have h := condExp_mul_of_stronglyMeasurable_left (hL t j.2)
          ((hProd t j).integrable (by norm_num)) ((hE2 t j.1).integrable (by norm_num))
        refine h.trans ?_
        filter_upwards [hE0 t j.1] with ω hω
        change L j.2 (Z' t ω) * (P[(fun y => E j.1 (e t y)) | F (t-1)]) ω = 0
        rw [hω,Pi.zero_apply,mul_zero]
    have hCom (i : Fin (Fintype.card (VectorVARScoreIndex m p))) :
        (fun ω => A i ((P[W t | F (t-1)]) ω)) =ᵐ[P] 0 :=
      ((A i).comp_condExp_comm (m := F (t-1)) ((hW2 t).integrable (by norm_num))).trans (hC i)
    filter_upwards [ae_all_iff.mpr hCom] with ω hω
    exact PiLp.ext hω
  have hZm (t : ℤ) : Measurable (Z t) := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j.2).continuous.measurable.comp ((hY _).sub (hY _)))
  let φ (z : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p × Fin m)) :=
    vectorVARScoreCoords (z 0)
  have hφ : Measurable φ := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun z : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p × Fin m) =>
      Sum.elim (z 0).1.ofLp (fun j => L j.2 (z 0).2 * E j.1 (z 0).1) (η i))
    cases η i with
    | inl j => exact (E j).continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply 0))
    | inr j =>
      exact ((L j.2).continuous.measurable.comp (measurable_snd.comp (measurable_pi_apply 0))).mul
        ((E j.1).continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply 0)))
  have hErgRaw : ErgodicProcess P (fun t ω => (vectorVARInnovationScore p Y e t ω).ofLp) := by
    have h := theorem_14_5 (fun t => (hM.measurable t).prodMk (hZm t)) hErg hφ
    simpa only [φ,Nat.cast_zero,sub_zero,vectorVARInnovationScore,WithLp.ofLp_toLp,Z] using h
  have hLaw : timeSeriesLaw P W =
      processLaw P (fun t ω => (vectorVARInnovationScore p Y e t ω).ofLp) :=
    Measure.map_congr ((ae_all_iff.mpr hEq).mono fun ω hω => funext fun t => congrArg WithLp.ofLp (hω t))
  have hErgW : Ergodic seriesTimeShift (timeSeriesLaw P W) := by rw [hLaw]; exact hErgRaw
  exact ⟨W,⟨fun t => (hWm t).mono (F.le t) le_rfl,hWm,hW2,hW0,hErgW.toMeasurePreserving,hErgW⟩,hEq⟩

end Hansen_METRICS.Ch16
