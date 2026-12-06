import Hansen_METRICS.Ch16.ADFJointScoreLimit
import Hansen_METRICS.Ch16.ADFHomogeneityCovariance
import Hansen_METRICS.Ch16.ADFCrossGram
import Hansen_METRICS.Ch16.ADFStatistics
import Hansen_METRICS.Ch16.ADFNormalBlocks
import Hansen_METRICS.Ch16.DickeyFullerStepIntegral

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess Hansen_PSE.Common
open scoped Matrix Topology ENNReal NNReal

namespace Hansen_METRICS.Ch16

private abbrev ControlIdx (q : ℕ) := Fin 4 ⊕ (Fin q ⊕ (Fin q × Fin q))
private abbrev Controls (q : ℕ) := EuclideanSpace ℝ (ControlIdx q)
private abbrev Base (q : ℕ) := UnitPath 1 × EuclideanSpace ℝ (Fin q)
private abbrev Full (q : ℕ) := Base q × Controls q

private def adfControls {Ω : Type*} (q : ℕ) (β : Fin q → ℝ)
    (Y e : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : Controls q :=
  let a := 1 - ∑ j, β j
  let T := adfLevelCorrection β Y
  let x (i : Fin n) := differenceLags q Y ((i.val : ℤ)+q+1) ω
  WithLp.toLp 2 (Sum.elim
    ![(Real.sqrt n)⁻¹ * (a * Y q ω + T q ω),
      (Real.sqrt n)⁻¹ * T ((n : ℤ)+q) ω,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (e ((i.val : ℤ)+q+1) ω)^2,
      (n : ℝ)⁻¹ * ∑ i : Fin n, T ((i.val : ℤ)+q) ω * e ((i.val : ℤ)+q+1) ω]
    (Sum.elim
      (fun j => (n : ℝ)⁻¹ * ∑ i : Fin n,
        (Real.sqrt n)⁻¹ * (a * Y ((i.val : ℤ)+q) ω) * (x i j))
      (fun jk => (n : ℝ)⁻¹ * ∑ i : Fin n, x i jk.1 * x i jk.2)))

private def adfControlLimit {q : ℕ} (v : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) : Controls q :=
  WithLp.toLp 2 (Sum.elim ![0,0,v,0] (Sum.elim 0 (fun jk => Q jk.1 jk.2)))

private theorem adf_terminalCorrection_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℤ → Ω → ℝ)
    (hT : ∀ t, Measurable (T t) ∧ MemLp (T t) 2 P ∧ IdentDistrib (T t) (T 0) P P)
    (s : ℤ) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * T ((n : ℤ)+s) ω)
      atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h := (tendstoInMeasure_iff_measureReal_norm.mp (adf_correction_max_tendstoInMeasure T hT s)) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hsup : ‖T (s + (k : ℤ) + 1) ω‖₊ ≤
      (Finset.range (k+1)).sup (fun j : ℕ => ‖T (s+(j : ℤ)+1) ω‖₊) :=
    Finset.le_sup (f := fun j : ℕ => ‖T (s+(j : ℤ)+1) ω‖₊) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have he : ((k+1 : ℕ) : ℤ) + s = s+(k : ℤ)+1 := by omega
  let c := (Real.sqrt (k+1 : ℕ))⁻¹
  let M : ℝ≥0 := (Finset.range (k+1)).sup (fun j : ℕ => ‖T (s+(j : ℤ)+1) ω‖₊)
  change ε ≤ ‖c * T (((k+1 : ℕ) : ℤ)+s) ω - 0‖ at hω
  change ε ≤ ‖c * (M : ℝ) - 0‖
  have hc : 0 ≤ c := by positivity
  rw [he, sub_zero, norm_mul, Real.norm_of_nonneg hc] at hω
  rw [sub_zero, norm_mul, Real.norm_of_nonneg hc, Real.norm_of_nonneg M.coe_nonneg]
  exact hω.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hsup) hc)

private theorem adfControls_tendstoInMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ}
    {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P β Y e) (hCausal : StationaryCausalDifferenceAR P β Y e) :
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j =>
      ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
    TendstoInMeasure P (adfControls q β Y e) atTop
      (fun _ => adfControlLimit (∫ ω, (e 0 ω)^2 ∂P) Q) := by
  intro Q
  let T := adfLevelCorrection β Y
  let a := 1 - ∑ j, β j
  obtain ⟨hT,hC⟩ := adf_levelCorrection_moments hM hY hD hCausal
  obtain ⟨hE,hQ⟩ := adf_short_run_sample_moments hM hY hD hCausal ((q : ℤ)+1)
  have hG := adf_level_cross_gram_limit hM hVar hY hD hCausal q
  have h0 := adf_fixed_div_sqrt_tendstoInMeasure (P := P)
    ((measurable_const.mul (hY q)).add (hT q).1 :
      Measurable (fun ω => a * Y q ω + T q ω))
  rw [tendstoInMeasure_euclideanSpace_iff_coord]
  rintro (i | (j | ⟨j,k⟩))
  · fin_cases i
    · exact h0
    · exact adf_terminalCorrection_tendstoInMeasure T hT q
    · change TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n, (e ((i.val : ℤ)+q+1) ω)^2)
        atTop (fun _ => ∫ ω, (e 0 ω)^2 ∂P)
      simpa only [← add_assoc] using hE
    · have ht := hC ((q : ℤ)+1)
      change TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n,
          T ((i.val : ℤ)+q) ω * e ((i.val : ℤ)+q+1) ω) atTop (fun _ => 0)
      simpa only [← add_assoc, add_sub_cancel_right] using ht
  · have ht (i : ℤ) : i + 1 + (q : ℤ) = i + q + 1 := by omega
    simpa only [adfControls, adfControlLimit, PiLp.toLp_apply, Sum.elim_inr, Sum.elim_inl,
      Pi.zero_apply, ht] using hG j
  · simpa only [adfControls, adfControlLimit, PiLp.toLp_apply, Sum.elim_inr, ← add_assoc] using hQ j k

private def adfBaseSample {Ω : Type*} (q : ℕ) (σ : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ)
    (Y e : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : Base q :=
  (σ⁻¹ • normalizedPartialSumPath (scalarAsVector fun t => e (t+q)) n ω,
    WithLp.toLp 2 (Q⁻¹ *ᵥ fun j => (Real.sqrt n)⁻¹ * ∑ i : Fin n,
      differenceLags q Y ((i.val : ℤ)+1+q) ω j * e ((i.val : ℤ)+1+q) ω))

private def adfFullSample {Ω : Type*} (q : ℕ) (β : Fin q → ℝ) (σ : ℝ)
    (Q : Matrix (Fin q) (Fin q) ℝ) (Y e : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : Full q :=
  let a := 1 - ∑ j, β j
  ((normalizedLevelPath (scalarAsVector fun t ω => a * Y (t+q) ω) n ω,
    (adfBaseSample q σ Q Y e n ω).2), adfControls q β Y e n ω)

private def adfFullLimit {q : ℕ} (σ : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) (z : Base q) :
    Full q :=
  ((σ • z.1, z.2), adfControlLimit (σ ^ 2) Q)

private theorem adfFullLimit_continuous {q : ℕ} (σ : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (adfFullLimit σ Q) :=
  ((continuous_fst.const_smul σ).prodMk continuous_snd).prodMk continuous_const

private theorem adf_append_inMeasure {Ω A B : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure A} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → A} {Z : ℕ → Ω → B} {c : B}
    (hX : WeakConvergesOuter (fun _ => P) X ν) (hZ : TendstoInMeasure P Z atTop (fun _ => c)) :
    WeakConvergesOuter (fun _ => P) (fun n ω => (X n ω,Z n ω))
      (ν.map (fun a => (a,c))) := by
  let g (x : A) : A × B := (x,c)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  apply (hX.map g hg hg.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  have h := (tendstoInMeasure_iff_measureReal_norm.mp hZ) ε hε
  simpa only [g, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _),
    norm_sub_rev c] using h

private theorem adf_joint_sample_limits {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ} {ν : Measure (Base q)} [IsProbabilityMeasure ν]
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e)
    (hCausal : StationaryCausalDifferenceAR P β Y e)
    (h : WeakConvergesOuter (fun _ => P)
      (adfBaseSample q (Real.sqrt (∫ ω, (e 0 ω)^2 ∂P))
        (fun i j => ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P) Y e) ν) :
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j =>
      ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
    let σ := Real.sqrt (∫ ω, (e 0 ω)^2 ∂P)
    WeakConvergesOuter (fun _ => P) (adfFullSample q β σ Q Y e) (ν.map (adfFullLimit σ Q)) := by
  intro Q σ
  let g (z : Base q) : Base q := (σ • z.1,z.2)
  have hg : Continuous g := (continuous_fst.const_smul σ).prodMk continuous_snd
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  let X := adfBaseSample q σ Q Y e
  let L := normalizedLevelPath (scalarAsVector fun t ω => (1 - ∑ j, β j) * Y (t+q) ω)
  have hX : WeakConvergesOuter (fun _ => P) X ν := h
  have hXL : WeakConvergesOuter (fun _ => P) (fun n ω => (L n ω,(X n ω).2)) (ν.map g) := by
    apply (hX.map g hg hg.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist
    intro ε hε
    have hn : σ ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
    have hS (n : ℕ) (ω : Ω) : σ • (X n ω).1 =
        normalizedPartialSumPath (scalarAsVector fun t => e (t+q)) n ω := by
      change σ • (σ⁻¹ • _) = _
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hh := adf_normalized_level_paths_close hD hY
      (adf_levelCorrection_moments hM hY hD hCausal).1 q ε hε
    simpa only [g, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, hS, L] using hh
  let f (z : Base q) := (z,adfControlLimit (σ ^ 2) Q)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hC : TendstoInMeasure P (adfControls q β Y e) atTop (fun _ => adfControlLimit (σ ^ 2) Q) := by
    have hσ : σ ^ 2 = ∫ ω, (e 0 ω)^2 ∂P := Real.sq_sqrt hVar.le
    rw [hσ]
    exact adfControls_tendstoInMeasure hM hVar hY hD hCausal
  have hF := adf_append_inMeasure hXL hC
  change WeakConvergesOuter (fun _ => P) _ ((ν.map g).map f) at hF
  rwa [Measure.map_map hf.measurable hg.measurable] at hF


private def adfNormalFromFull {q : ℕ} (g : UnitPath 1 → ℝ) (a : ℝ)
    (Q : Matrix (Fin q) (Fin q) ℝ) (z : Full q) :
    ADFNormalInput q :=
  let start := z.2 (Sum.inl 0)
  let tail := z.2 (Sum.inl 1)
  let V := z.2 (Sum.inl 2)
  let C := z.2 (Sum.inl 3)
  let B := brownianTerminal 0 z.1.1
  let G := adfGramPack (g z.1.1 / a^2)
    (fun j => z.2 (Sum.inr (Sum.inl j)) / a)
    (fun i j => z.2 (Sum.inr (Sum.inr (i,j))))
  let s₀ := (((B + tail)^2 - start^2 - V) / 2 - C) / a
  (G, adfVecPack s₀ (Q *ᵥ z.1.2.ofLp))

private theorem adfNormalFromFull_continuous {q : ℕ} {g : UnitPath 1 → ℝ}
    (hg : Continuous g) (a : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (adfNormalFromFull g a Q) := by
  let T := lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (brownianEnd,0)
  have hT : Continuous (fun z : Full q => brownianTerminal 0 z.1.1) :=
    T.continuous.comp continuous_fst.fst
  have hC (k : ControlIdx q) : Continuous (fun z : Full q => z.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  exact (adfGramPack_continuous ((hg.comp continuous_fst.fst).div_const _)
      (continuous_pi fun j => (hC _).div_const _)
      (continuous_pi fun i => continuous_pi fun j => hC _)).prodMk
    (adfVecPack_continuous
      (((((hT.add (hC _)).pow 2).sub ((hC _).pow 2) |>.sub (hC _)).div_const 2
          |>.sub (hC _)).div_const a)
      (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_fst.snd)))

private theorem adfRateDesign_level {q n : ℕ} (Y : ℤ → ℝ) (i : Fin n) :
    adfRateDesign q n Y i 0 = (n : ℝ)⁻¹ * Y ((i.val : ℤ)+q) := by
  let z (j : ADFColumn q) := if j.val = 0 then (n : ℝ)⁻¹ else (Real.sqrt n)⁻¹
  change ((adfDesign q n .none Y : Matrix (Fin n) (ADFColumn q) ℝ) * Matrix.diagonal z) i 0 = _
  rw [Matrix.mul_diagonal]
  simp only [z, adfDesign, Fin.val_zero, ite_true, add_sub_cancel_right, mul_comm]

private theorem adfRateDesign_short {q n : ℕ} (Y : ℤ → ℝ) (i : Fin n) (j : Fin q) :
    adfRateDesign q n Y i (adfShortRunColumn q j) =
      (Real.sqrt n)⁻¹ * differenceLags q (fun t (_ : Unit) => Y t) ((i.val : ℤ)+q+1) () j := by
  let z (k : ADFColumn q) := if k.val = 0 then (n : ℝ)⁻¹ else (Real.sqrt n)⁻¹
  change ((adfDesign q n .none Y : Matrix (Fin n) (ADFColumn q) ℝ) * Matrix.diagonal z) i
    (adfShortRunColumn q j) = _
  rw [Matrix.mul_diagonal, adfDesign_short_run (fun t (_ : Unit) => Y t) ()]
  simp only [z, adfShortRunColumn, Nat.succ_ne_zero, ite_false, mul_comm]

private theorem adfNormalInputs_measurable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    {Y e : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (he : ∀ t, Measurable (e t)) (n : ℕ) :
    Measurable (adfNormalInputs q n Y e) := by
  have hA (i : Fin n) (j : ADFColumn q) :
      Measurable (fun ω => adfRateDesign q n (fun t => Y t ω) i j) := by
    apply adfColumn_cases (p := fun j =>
      Measurable (fun ω => adfRateDesign q n (fun t => Y t ω) i j)) _ _ j
    · simp only [adfRateDesign_level]
      exact (hY _).const_mul _
    · intro j
      simp only [adfRateDesign_short, differenceLags]
      exact ((hY _).sub (hY _)).const_mul _
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    change Measurable (fun ω => ∑ k : Fin n, adfRateDesign q n (fun t => Y t ω) k i *
      adfRateDesign q n (fun t => Y t ω) k j)
    exact Finset.measurable_fun_sum _ fun k _ => (hA k i).mul (hA k j)
  · apply measurable_pi_iff.mpr fun j => ?_
    change Measurable (fun ω => ∑ i : Fin n, adfRateDesign q n (fun t => Y t ω) i j *
      e ((i.val : ℤ)+q+1) ω)
    exact Finset.measurable_fun_sum _ fun i _ => (hA i j).mul (he _)

private theorem adfScalarPathSquareIntegral_smul (c : ℝ) (p : UnitPath 1) :
    scalarPathSquareIntegral (c • p) = c ^ 2 * scalarPathSquareIntegral p := by
  unfold scalarPathSquareIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ UnitTime
  · simp only [unitPathCoordinate, dite_eq_left ht, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp [unitPathCoordinate, ht]

private theorem adfPathSMul_timeMeasurable {p : UnitPath 1} (h : p ∈ measurableUnitPaths 1) (c : ℝ) :
    c • p ∈ measurableUnitPaths 1 := by
  intro j
  exact (h j).const_mul c

set_option maxHeartbeats 1200000 in
private theorem adfNormalFromFull_exact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e) {g : UnitPath 1 → ℝ}
    (hg : ∀ ⦃p⦄, p ∈ measurableUnitPaths 1 → g p = scalarPathSquareIntegral p)
    (σ : ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) (hQ : IsUnit Q.det)
    (ha : (1 - ∑ j, β j) ≠ 0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
      adfNormalFromFull g (1 - ∑ j, β j) Q (adfFullSample q β σ Q Y e n ω) =
        adfNormalInputs q n Y e ω := by
  let a := 1 - ∑ j, β j
  have ha₀ : a ≠ 0 := ha
  let T := adfLevelCorrection β Y
  let J (t : ℤ) (ω : Ω) := a * Y t ω + T t ω
  filter_upwards [adf_level_score_identity hD q] with ω hrs
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs' : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hs : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let x (i : Fin n) := differenceLags q Y ((i.val : ℤ)+q+1) ω
  let y (i : ℕ) := Y ((i : ℤ)+q) ω
  let Pn := normalizedLevelPath (scalarAsVector fun t ω => a * Y (t+q) ω) n ω
  let A := adfRateDesign q n (fun t => Y t ω)
  have hA0 (i : Fin n) : A i 0 = (n : ℝ)⁻¹ * y i.val := adfRateDesign_level _ _
  have hAq (i : Fin n) (j : Fin q) : A i (adfShortRunColumn q j) = (Real.sqrt n)⁻¹ * x i j :=
    adfRateDesign_short _ _ _
  have hP : g Pn = (n : ℝ)⁻¹ *
      ∑ i : Fin n, ((Real.sqrt n)⁻¹ * (a * y i.val))^2 := by
    let z (i : ℕ) := (Real.sqrt n)⁻¹ * (a * y i)
    change g (seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => z i))) = _
    rw [hg (seriesStepPath_mem_measurableUnitPaths _ _), scalarPathSquareIntegral_seriesStepPath n hn]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (z i)^2)]
  have hE : brownianTerminal 0 Pn = (Real.sqrt n)⁻¹ * (a * Y ((n : ℤ)+q) ω) := by
    have hindex : (seriesGridIndex n brownianEnd).val = n := by simp [seriesGridIndex,brownianEnd]
    change (Real.sqrt n)⁻¹ * (a * Y ((↑(seriesGridIndex n brownianEnd).val : ℤ)+q) ω) = _
    rw [hindex]
  apply Prod.ext
  · change adfGramPack (g Pn / a^2) (fun j => ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (Real.sqrt n)⁻¹ * (a * y i.val) * x i j) / a)
      (fun j k => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k) = Aᵀ * A
    apply Matrix.ext
    apply adfColumn_cases
    · apply adfColumn_cases
      · rw [adfGramPack_zero, adfVecPack_zero]
        change g Pn / a^2 = ∑ i : Fin n, A i 0 * A i 0
        simp_rw [hA0]
        rw [hP, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow, hs]
        field_simp [ha₀,hn']
      · intro j
        rw [adfGramPack_zero, adfVecPack_short]
        change ((n : ℝ)⁻¹ * ∑ i : Fin n, (Real.sqrt n)⁻¹ * (a * y i.val) * x i j) / a =
          ∑ i : Fin n, A i 0 * A i (adfShortRunColumn q j)
        simp_rw [hA0,hAq]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [ha₀,hn',hs']
    · intro j
      apply adfColumn_cases
      · rw [adfGramPack_short, adfVecPack_zero]
        change ((n : ℝ)⁻¹ * ∑ i : Fin n, (Real.sqrt n)⁻¹ * (a * y i.val) * x i j) / a =
          ∑ i : Fin n, A i (adfShortRunColumn q j) * A i 0
        simp_rw [hA0,hAq]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [ha₀,hn',hs']
      · intro k
        rw [adfGramPack_short, adfVecPack_short]
        change (n : ℝ)⁻¹ * (∑ i : Fin n, x i j * x i k) =
          ∑ i : Fin n, A i (adfShortRunColumn q j) * A i (adfShortRunColumn q k)
        simp_rw [hAq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ ^ 2 := by
          rw [inv_pow, hs]
        rw [hi]
        ring
  · apply funext
    apply adfColumn_cases
    · change adfVecPack _ _ 0 = _
      rw [adfVecPack_zero]
      let E (i : Fin n) := e ((i.val : ℤ)+q+1) ω
      let meanSq := ∑ i : Fin n, (E i)^2
      let meanCor := ∑ i : Fin n, T ((i.val : ℤ)+q) ω * E i
      let score := ∑ i : Fin n, y i.val * E i
      change (((brownianTerminal 0 Pn +
        (Real.sqrt n)⁻¹ * T ((n : ℤ)+q) ω)^2 - ((Real.sqrt n)⁻¹ * J q ω)^2 -
        (n : ℝ)⁻¹ * meanSq) / 2 - (n : ℝ)⁻¹ * meanCor) / a =
        ∑ i : Fin n, A i 0 * E i
      simp_rw [hA0,mul_assoc,← Finset.mul_sum]
      change _ = (n : ℝ)⁻¹ * score
      rw [hE, ← mul_add, mul_pow, mul_pow, inv_pow, hs]
      change (((n : ℝ)⁻¹ * (J ((n : ℤ)+q) ω)^2 - (n : ℝ)⁻¹ * (J q ω)^2 -
        (n : ℝ)⁻¹ * meanSq) / 2 - (n : ℝ)⁻¹ * meanCor) / a = _
      have hh : a * score = ((J ((n : ℤ)+q) ω)^2 - (J q ω)^2 - meanSq) / 2 - meanCor :=
        hrs n
      calc
        _ = (n : ℝ)⁻¹ * (((J ((n : ℤ)+q) ω)^2 - (J q ω)^2 - meanSq) / 2 - meanCor) / a := by ring
        _ = _ := by rw [← hh]; field_simp [ha₀]
    · intro j
      simp only [adfNormalFromFull, adfVecPack_short]
      let E (i : Fin n) := e ((i.val : ℤ)+q+1) ω
      have ht (i : Fin n) : (i.val : ℤ)+1+q = (i.val : ℤ)+q+1 := by omega
      change (Q *ᵥ (Q⁻¹ *ᵥ fun k => (Real.sqrt n)⁻¹ * ∑ i : Fin n,
        differenceLags q Y ((i.val : ℤ)+1+q) ω k * e ((i.val : ℤ)+1+q) ω)) j =
        ∑ i : Fin n, A i (adfShortRunColumn q j) * E i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]
      simp only [hAq, ht, x, E, mul_assoc, ← Finset.mul_sum]

private theorem adf_dfLimitNumerator_none (p : UnitPath 1) :
    dfLimitNumerator .none p = (brownianTerminal 0 p ^ 2 - 1) / 2 := by
  have h : (1 : ℝ) ∈ UnitTime := ⟨zero_le_one, le_rfl⟩
  simp only [dfLimitNumerator, unitPathCoordinate, dite_eq_left h]
  rfl

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.13. A unit-root autoregression has mixed scaling for
its level and stationary short-run coordinates, with independent limit
coordinates when the innovation and lag scores have zero cross covariance. -/
theorem theorem_16_13_with_independence_of_orthogonal {q : ℕ} (beta : Fin q → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P beta Y e) (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) :
    let a := 1 - ∑ j, beta j
    let V := ARShortRunCovariance P q Y e
    ∃ ν : Measure (UnitPath 1 × EuclideanSpace ℝ (Fin q)),
      IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧
      ν.map Prod.snd = multivariateGaussian 0 V ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
        let b := adfCoefficient q n .none (fun t => Y t ω)
        ((n : ℝ)*b 0, WithLp.toLp 2 (fun j : Fin q => Real.sqrt n *
          (b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j))))
        (ν.map (fun z => (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2))) ∧
      ((∀ j : Fin q, (∫ ω, differenceLags q Y 0 ω j * (e 0 ω)^2 ∂P) = 0) →
        IndepFun Prod.fst Prod.snd
          (ν.map (fun z => (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2)))) := by
  intro a V
  let σ := Real.sqrt (∫ ω, (e 0 ω)^2 ∂P)
  let Q : Matrix (Fin q) (Fin q) ℝ := fun i j =>
    ∫ ω, differenceLags q Y 0 ω i * differenceLags q Y 0 ω j ∂P
  have ha : a ≠ 0 := by
    intro hh
    apply hD.1 1 (by simp)
    simpa [a] using congrArg Complex.ofReal hh
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
  have hQ : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp
      ((adf_causal_difference_properties hM hY hD hCausal hVar).2.2.2.2 0).isUnit
  obtain ⟨ν, hν, hB, hV, hInd, hX⟩ :=
    adf_joint_innovation_path_limit_with_independence hM hVar hY hD hCausal hMom q
  let _ : IsProbabilityMeasure ν := hν
  have hFull := adf_joint_sample_limits hM hVar hY hD hCausal hX
  obtain ⟨g,hgc,hge⟩ := exists_scalarPathSquareIntegral_extension
  let R := adfNormalFromFull g a Q
  have hR := adfNormalFromFull_continuous hgc a Q
  let L := adfFullLimit σ Q
  let x := adfFullSample q beta σ Q Y e
  let K : Base q → _ := R ∘ L
  have hK : Continuous K := hR.comp (adfFullLimit_continuous σ Q)
  let _ : IsProbabilityMeasure (ν.map L) := (Measure.isProbabilityMeasure_map_iff
    (adfFullLimit_continuous σ Q).measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ν.map K) :=
    (Measure.isProbabilityMeasure_map_iff hK.measurable.aemeasurable).mpr inferInstance
  have hRaw := hFull.map R hR hR.measurable.aemeasurable
  change WeakConvergesOuter (fun _ => P) (fun n ω => R (x n ω)) ((ν.map L).map R) at hRaw
  rw [Measure.map_map hR.measurable (adfFullLimit_continuous σ Q).measurable] at hRaw
  change WeakConvergesOuter (fun _ => P) _ (ν.map K) at hRaw
  have hExact := adfNormalFromFull_exact hD hge σ Q hQ ha
  have hnEq : WeakConvergesOuter (fun _ => P) (fun n => adfNormalInputs q n Y e) (ν.map K) := by
    intro f
    refine (hRaw f).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hw := hExact.mono (fun ω hω => congrArg (fun x => ENNReal.ofReal (f x + ‖f‖)) (hω n hn))
    exact congrArg (fun c : ℝ≥0∞ => c.toReal - ‖f‖ * (P univ).toReal)
      (outerExpectation_congr_ae hw)
  let goalMap (z : Base q) := (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2)
  have hPath : ∀ᵐ z : Base q ∂ν, (∀ j : Fin 1, Continuous (fun s : UnitTime => z.1 (s,j))) ∧
      0 < scalarPathSquareIntegral z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hB.continuous_paths.and (scalarBrownian_squareIntegral_pos_ae hB))
  have hRead : ∀ᵐ z ∂ν, Matrix.det (K z).1 ≠ 0 ∧ adfReadNormalInputs (K z) = goalMap z := by
    filter_upwards [hPath] with z hz
    have hMeas : z.1 ∈ measurableUnitPaths 1 := fun j => (hz.1 j).measurable
    have hSq : g (σ • z.1) = σ ^ 2 * scalarPathSquareIntegral z.1 := by
      rw [hge (adfPathSMul_timeMeasurable hMeas _), adfScalarPathSquareIntegral_smul]
    let s := (((σ * brownianTerminal 0 z.1)^2 - σ^2) / 2) / a
    have hK' : K z = (adfGramPack ((g (σ • z.1)) / a^2) 0 Q,
        adfVecPack s (Q *ᵥ z.2.ofLp)) := by
      have he : brownianTerminal 0 (σ • z.1) = σ * brownianTerminal 0 z.1 := rfl
      change (adfGramPack (g (σ • z.1) / a^2) (fun _ => 0 / a) Q,
        adfVecPack ((((brownianTerminal 0 (σ • z.1) + 0)^2 - (0 : ℝ)^2 - σ^2) / 2 - 0) / a)
          (Q *ᵥ z.2.ofLp)) = _
      simp only [he, s, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      rfl
    have hnonzero : g (σ • z.1) / a^2 ≠ 0 := by
      rw [hSq]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hσ) hz.2.ne') (pow_ne_zero _ ha)
    rw [hK']
    have hFit := adf_block_diagonal_solution hnonzero hQ s (Q *ᵥ z.2.ofLp)
    refine ⟨hFit.1, hFit.2.trans ?_⟩
    apply Prod.ext
    · change s / (g (σ • z.1) / a^2) = _
      rw [hSq]
      simp only [s, goalMap, adf_dfLimitNumerator_none]
      field_simp [ha,hσ,hz.2.ne']
    · change WithLp.toLp 2 (Q⁻¹ *ᵥ Q *ᵥ z.2.ofLp) = z.2
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec]
  let D (z : ADFNormalInput q) := Matrix.det z.1
  have hDmeas : Measurable D :=
    (show Continuous (fun z : ADFNormalInput q =>
      (z.1 : Matrix (ADFColumn q) (ADFColumn q) ℝ)) from continuous_fst).matrix_det.measurable
  have hN : ∀ᵐ z ∂(ν.map K), Matrix.det z.1 ≠ 0 :=
    (ae_map_iff hK.measurable.aemeasurable (hDmeas (measurableSet_singleton 0)).compl).mpr
      (hRead.mono fun _ hz => hz.1)
  let E : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he (t : ℤ) : Measurable (e t) := E.continuous.measurable.comp (hM.measurable t)
  have hW := adf_mixed_limit_from_normalInputs hD hnEq (adfNormalInputs_measurable hY he) hN
  have hLaw : (ν.map K).map (adfReadNormalInputs (q := q)) = ν.map goalMap := by
    rw [Measure.map_map adfReadNormalInputs_measurable hK.measurable]
    exact Measure.map_congr (hRead.mono fun _ hz => hz.2)
  rw [hLaw] at hW
  refine ⟨ν, hB, hV, hW, fun hOrth => ?_⟩
  let read (w : UnitPath 1) := a * (((brownianTerminal 0 w)^2 - 1) / 2) / g w
  have hMeas : Measurable read :=
    ((((measurable_brownianTerminal 0).pow_const 2).sub_const 1).div_const 2).const_mul a |>.div
      hgc.measurable
  have hInd' := hInd hOrth
  have hProd := (hInd'.comp hMeas measurable_id).map_prod_eq_prod_map_map
    (hMeas.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
  let out (z : Base q) := (read z.1, z.2)
  have hOut : Measurable out := (hMeas.comp measurable_fst).prodMk measurable_snd
  have hOutEq : out =ᵐ[ν] goalMap := by
    filter_upwards [hPath] with z hz
    have hread : read z.1 = a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1 := by
      change a * (((brownianTerminal 0 z.1)^2 - 1) / 2) / g z.1 = _
      rw [adf_dfLimitNumerator_none, hge (fun j => (hz.1 j).measurable)]
    exact Prod.ext (show read z.1 = _ from hread) (show z.2 = z.2 from rfl)
  change IndepFun Prod.fst Prod.snd (ν.map goalMap)
  rw [← Measure.map_congr hOutEq]
  apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).2
  change (ν.map out).map id = _
  rw [Measure.map_id, Measure.map_map measurable_fst hOut, Measure.map_map measurable_snd hOut]
  exact hProd

/-- ECON Theorem 16.13. A unit-root autoregression has mixed scaling for
its level and stationary short-run coordinates, with independent limit
coordinates under conditional homoskedasticity. -/
theorem theorem_16_13_with_independence {q : ℕ} (beta : Fin q → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P beta Y e) (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) :
    let a := 1 - ∑ j, beta j
    let V := ARShortRunCovariance P q Y e
    ∃ ν : Measure (UnitPath 1 × EuclideanSpace ℝ (Fin q)),
      IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧
      ν.map Prod.snd = multivariateGaussian 0 V ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
        let b := adfCoefficient q n .none (fun t => Y t ω)
        ((n : ℝ)*b 0, WithLp.toLp 2 (fun j : Fin q => Real.sqrt n *
          (b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j))))
        (ν.map (fun z => (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2))) ∧
      ((∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) →
        IndepFun Prod.fst Prod.snd
          (ν.map (fun z => (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2)))) := by
  obtain ⟨ν, hB, hV, hW, hInd⟩ :=
    theorem_16_13_with_independence_of_orthogonal beta Y e F hM hVar hY hD hCausal hMom
  exact ⟨ν, hB, hV, hW, fun hHomo => hInd
    (adf_homoskedastic_innovation_score_covariance_zero hM hVar hY hD hCausal hHomo)⟩

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.13. A unit-root autoregression has mixed scaling for
its level and stationary short-run coordinates. -/
theorem theorem_16_13 {q : ℕ} (beta : Fin q → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P beta Y e) (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hMom : MemLp (e 0) 4 P ∨
      ∃ s : ℝ, ∀ t : ℤ, P[(fun w => e t w^2) | F (t-1)] =ᵐ[P] fun _ => s) :
    let a := 1 - ∑ j, beta j
    let V := ARShortRunCovariance P q Y e
    ∃ ν : Measure (UnitPath 1 × EuclideanSpace ℝ (Fin q)),
      IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧
      ν.map Prod.snd = multivariateGaussian 0 V ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
        let b := adfCoefficient q n .none (fun t => Y t ω)
        ((n : ℝ)*b 0, WithLp.toLp 2 (fun j : Fin q => Real.sqrt n *
          (b ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩ - beta j))))
        (ν.map (fun z => (a * dfLimitNumerator .none z.1 / scalarPathSquareIntegral z.1,z.2))) := by
  obtain ⟨ν, hB, hV, hW, -⟩ :=
    theorem_16_13_with_independence beta Y e F hM hVar hY hD hCausal hMom
  exact ⟨ν, hB, hV, hW⟩

end Hansen_METRICS.Ch16
