import Hansen_METRICS.Ch16.VARJointScoreVersion
import Hansen_METRICS.Ch16.ADFLevelCorrection
import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch14.RobustAutoregression
import Hansen_METRICS.Ch02.LinearProjectionAndCIA

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Hansen_METRICS.Ch14 Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.16. The stationary lag regressors as a Euclidean vector. -/
def vectorVARLag {Ω : Type*} {m : ℕ} (p : ℕ) (Y : VectorSeries Ω m) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p × Fin m) :=
  WithLp.toLp 2 (vectorDifferenceLag Y t ω)

/-- ECON Theorem 16.16. The population lag Gram of the VAR in differences. -/
def vectorVARLagGram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (p : ℕ) (Y : VectorSeries Ω m) : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ :=
  Ch02.gramMatrix P (vectorDifferenceLag Y 0)

/-- ECON Theorem 16.16. The normalized sample Gram of the stationary lag regressors. -/
def vectorVARSampleLagGram {Ω : Type*} {m : ℕ} (p n : ℕ) (Y : VectorSeries Ω m) (ω : Ω) :
    Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ :=
  fun i j => (n:ℝ)⁻¹ * ∑ k : Fin n, vectorDifferenceLag Y ((k.val:ℤ)+p+1) ω i *
    vectorDifferenceLag Y ((k.val:ℤ)+p+1) ω j

/-- ECON Theorem 16.16. A fixed lag vector is a measurable function of the levels. -/
theorem measurable_vectorVARLag {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {Y : VectorSeries Ω m} (hY : ∀ t, Measurable (Y t)) (p : ℕ) (t : ℤ) :
    Measurable (vectorVARLag p Y t) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j.2).continuous.measurable.comp ((hY _).sub (hY _)))

/-- ECON Theorem 16.16. The stationary lag vector inherits ergodicity. -/
theorem vectorVAR_lag_ergodic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (hFourth : MemLp (e 0) 4 P) :
    ErgodicProcess P (vectorVARLag p Y) := by
  obtain ⟨hE,_⟩ := vectorVAR_lag_moment_predictability hM hAR hBound hFourth
  have h := theorem_14_5 (fun s => (hM.measurable s).prodMk (measurable_vectorVARLag hY p s)) hE
    (φ := fun z : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p × Fin m) => (z 0).2)
    (measurable_snd.comp (measurable_pi_apply 0))
  change ErgodicProcess P (fun t => vectorVARLag p Y t)
  simpa only [Nat.cast_zero,sub_zero] using h

/-- ECON Theorem 16.16. The ergodic law gives convergence of the sample lag Gram. -/
theorem vectorVAR_sample_lag_gram_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (hFourth : MemLp (e 0) 4 P) :
    TendstoInMeasure P (vectorVARSampleLagGram p · Y) atTop
      (fun _ => vectorVARLagGram P p Y) := by
  let Z := vectorVARLag p Y
  let s : ℤ := p+1
  have hE := vectorVAR_lag_ergodic hM hY hAR hBound hFourth
  have hZ (t : ℤ) : Measurable (Z t) := measurable_vectorVARLag hY p t
  obtain ⟨_,hMom⟩ := vectorVAR_lag_moment_predictability hM hAR hBound hFourth
  let f (i j : Fin p × Fin m) (z : EuclideanSpace ℝ (Fin p × Fin m)) := z.ofLp i*z.ofLp j
  have hFm (i j : Fin p × Fin m) : Measurable (f i j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hInt (i j : Fin p × Fin m) : Integrable (f i j ∘ Z s) P := by
    let L (k : Fin p × Fin m) := EuclideanSpace.proj (𝕜 := ℝ) k
    have h2 : MemLp (Z s) 2 P := (hMom s).1.mono_exponent (by norm_num)
    exact ((L i).comp_memLp' h2).integrable_mul ((L j).comp_memLp' h2)
  have hErg (i j : Fin p × Fin m) : ErgodicProcess P (fun t => f i j ∘ Z (t+s)) := by
    have h := theorem_14_5 (fun t => hZ (t+s)) (ergodicProcess_shift hZ hE s)
      (φ := fun z : ℕ → EuclideanSpace ℝ (Fin p × Fin m) => f i j (z 0))
      ((hFm i j).comp (measurable_pi_apply 0))
    simpa only [Nat.cast_zero,sub_zero,Function.comp_def] using h
  have hAve (i j : Fin p × Fin m) : ∀ᵐ ω ∂P,
      Tendsto (fun n => vectorVARSampleLagGram p n Y ω i j) atTop
        (𝓝 (vectorVARLagGram P p Y i j)) := by
    have h := ergodicSampleMean_ae (fun t => (hFm i j).comp (hZ (t+s))) (hErg i j)
      (by simpa only [zero_add] using hInt i j)
    have hMean := ((strictlyStationary_identDistrib hZ hE.toMeasurePreserving s).comp (hFm i j)).integral_eq
    simp only [zero_add] at h
    rw [hMean] at h
    filter_upwards [h] with ω hω
    refine hω.congr fun n => ?_
    simp only [vectorVARSampleLagGram]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => vectorDifferenceLag Y ((k:ℤ)+p+1) ω i *
      vectorDifferenceLag Y ((k:ℤ)+p+1) ω j)]
    rfl
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (Finset.measurable_fun_sum _ (fun (k : Fin n) _ => (hFm i j).comp (hZ ((k.val:ℤ)+p+1)))).const_mul _
  · filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hAve i j] with ω hω
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j

private theorem vectorVAR_difference_aeAdapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m p : ℕ} {Y : VectorSeries Ω m} {F : Filtration ℤ mΩ}
    (hZ : ∀ t, AEStronglyMeasurable[F (t-1)] (vectorVARLag p Y t) P)
    (hp : 0 < p) (t : ℤ) :
    AEStronglyMeasurable[F t] (fun ω => Y t ω - Y (t-1) ω) P := by
  let j : Fin p := ⟨0,hp⟩
  have h := hZ (t+1)
  rw [add_sub_cancel_right] at h
  let L : EuclideanSpace ℝ (Fin p × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) (j,i))
  have hC := L.continuous.comp_aestronglyMeasurable h
  convert hC using 1
  funext ω
  apply PiLp.ext
  intro i
  change (Y t ω - Y (t-1) ω).ofLp i =
    (Y (t+1-(j.val:ℤ)-1) ω - Y (t+1-(j.val:ℤ)-2) ω).ofLp i
  have h1 : t+1-(j.val:ℤ)-1 = t := by simp [j]
  have h2 : t+1-(j.val:ℤ)-2 = t-1 := by simp [j]; omega
  rw [h1,h2]

private def euclideanDot {m : ℕ} (a : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  ∑ i, a i • EuclideanSpace.proj (𝕜 := ℝ) i

private theorem euclideanDot_apply {m : ℕ} (a : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    euclideanDot a v = v.ofLp ⬝ᵥ a := by
  simp only [euclideanDot,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem vectorVAR_innovation_dot_nonzero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hS : (seriesLagCovariance P e 0).PosDef) (a : Fin m → ℝ) (t : ℤ)
    (ha : (fun ω => euclideanDot a (e t ω)) =ᵐ[P] 0) : a = 0 := by
  by_contra hne
  have hQuad := (Ch02.gramMatrix_posSemidef
    (μ := P) (X := fun ω => (e t ω).ofLp)
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hM.square_integrable t))).2.1 a
  have hCov : Ch02.gramMatrix P (fun ω => (e t ω).ofLp) = seriesLagCovariance P e 0 := by
    unfold Ch02.gramMatrix
    rw [← adf_lagZeroCovariance_shift hM t]
    ext i j
    change (∫ ω, (e t ω).ofLp i * (e t ω).ofLp j ∂P) =
      ∫ ω, (e (0+t) ω).ofLp i * (e (-0+t) ω).ofLp j ∂P
    simp only [zero_add,neg_zero]
  rw [hCov] at hQuad
  have hz : (∫ ω, ((e t ω).ofLp ⬝ᵥ a)^2 ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with ω hw
    change euclideanDot a (e t ω) = 0 at hw
    simp only [← euclideanDot_apply,hw,zero_pow (by norm_num : (2 : ℕ) ≠ 0),Pi.zero_apply]
  have hpos := hS.dotProduct_mulVec_pos hne
  rw [star_trivial,hQuad,hz] at hpos
  exact (lt_irrefl (0:ℝ)) hpos

private theorem vectorVAR_aeStrongSum {Ω I E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {P : Measure Ω} {M : MeasurableSpace Ω} (s : Finset I) (f : I → Ω → E)
    (h : ∀ i ∈ s, AEStronglyMeasurable[M] (f i) P) :
    AEStronglyMeasurable[M] (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (aestronglyMeasurable_const (m := M) (b := (0:E)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- ECON Theorem 16.16. Positive definite innovations make the stationary VAR lag Gram
positive definite by successively conditioning on the history before each lag. -/
theorem vectorVAR_lag_gram_posDef {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (hFourth : MemLp (e 0) 4 P) (hS : (seriesLagCovariance P e 0).PosDef) :
    (vectorVARLagGram P p Y).PosDef := by
  classical
  obtain ⟨_,hLag⟩ := vectorVAR_lag_moment_predictability hM hAR hBound hFourth
  let d (t : ℤ) (ω : Ω) := Y t ω - Y (t-1) ω
  have hZ2 : ∀ j : Fin p × Fin m, MemLp (fun ω => vectorDifferenceLag Y 0 ω j) 2 P :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' ((hLag 0).1.mono_exponent (by norm_num))
  obtain ⟨_,hQuad,hPSD⟩ := Ch02.gramMatrix_posSemidef hZ2
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian
  intro c hc
  rw [star_trivial,hQuad]
  by_contra! hle
  let a (j : Fin p) (i : Fin m) := c (j,i)
  let s (j : Fin p) : ℤ := -(j.val:ℤ)-1
  let g (j : Fin p) (ω : Ω) := euclideanDot (a j) (d (s j) ω)
  have hf : ∀ ω, (vectorDifferenceLag Y 0 ω ⬝ᵥ c) = ∑ j : Fin p, g j ω := by
    intro ω
    rw [dotProduct,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    change _ = euclideanDot (a j) (d (s j) ω)
    rw [euclideanDot_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp [d,s,a,vectorDifferenceLag,show -(j.val:ℤ)-1-1 = -j.val-2 by omega]
  have hf2 : MemLp (fun ω => vectorDifferenceLag Y 0 ω ⬝ᵥ c) 2 P :=
    memLp_finsetSum _ fun i _ => (hZ2 i).mul_const _
  have hSq : (∫ ω, (vectorDifferenceLag Y 0 ω ⬝ᵥ c)^2 ∂P) = 0 :=
    le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hzero : ∀ᵐ ω ∂P, (∑ j, g j ω) = 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω => sq_nonneg
      (vectorDifferenceLag Y 0 ω ⬝ᵥ c)) hf2.integrable_sq).mp hSq
    filter_upwards [hh] with ω hw
    rw [hf] at hw
    exact (sq_eq_zero_iff.mp hw)
  have hcoeff (k : ℕ) : ∀ hk : k < p, a ⟨k,hk⟩ = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let j : Fin p := ⟨k,hk⟩
      let older := Finset.univ.filter (fun l : Fin p => j < l)
      have hRest (ω : Ω) :
          (∑ l ∈ Finset.univ.erase j, g l ω) = ∑ l ∈ older, g l ω := by
        symm
        apply Finset.sum_subset (by
          intro l hl
          exact Finset.mem_erase.mpr ⟨ne_of_gt ((Finset.mem_filter.mp hl).2),Finset.mem_univ _⟩)
        intro l hl hnot
        have hlt : l.val < k := by
          have hneq := (Finset.mem_erase.mp hl).1
          have hge : ¬ j < l := by simpa [older] using hnot
          change ¬ j.val < l.val at hge
          have hne : l.val ≠ j.val := fun h => hneq (Fin.ext h)
          have hjk : j.val = k := rfl
          omega
        have hz := ih l.val hlt l.isLt
        change a l = 0 at hz
        simp [g,hz,euclideanDot]
      let H (ω : Ω) := ∑ l ∈ older, g l ω
      have hDec : ∀ᵐ ω ∂P, g j ω + H ω = 0 := by
        filter_upwards [hzero] with ω hw
        have hh : (∑ l ∈ Finset.univ.erase j, g l ω) + g j ω = 0 :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans hw
        rw [hRest ω] at hh
        exact (add_comm _ _).trans hh
      have hDadapt (t : ℤ) := vectorVAR_difference_aeAdapted (fun t => (hLag t).2) (show 0 < p by omega) t
      have hH : AEStronglyMeasurable[F (s j-1)] H P := by
        refine vectorVAR_aeStrongSum older g ?_
        intro l hl
        have hlt : j.val < l.val := (Finset.mem_filter.mp hl).2
        exact (euclideanDot (a l)).continuous.comp_aestronglyMeasurable
          ((hDadapt (s l)).mono (F.mono (by dsimp [s]; omega)))
      let R (ω : Ω) := ∑ l : Fin p, Matrix.toEuclideanCLM (𝕜 := ℝ) (D l)
        (d (s j-l.val-1) ω)
      have hR : AEStronglyMeasurable[F (s j-1)] R P := by
        refine vectorVAR_aeStrongSum Finset.univ (fun l ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (D l)
          (d (s j-l.val-1) ω)) ?_
        intro l _
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (D l)).continuous.comp_aestronglyMeasurable
          ((hDadapt (s j-l.val-1)).mono (F.mono (by omega)))
      let u (ω : Ω) := euclideanDot (a j) (e (s j) ω)
      have he : u =ᵐ[P] fun ω => -(H ω + euclideanDot (a j) (R ω)) := by
        filter_upwards [hAR.2 (s j),hDec] with ω hw hsum
        have heq : d (s j) ω = e (s j) ω + R ω := by
          change _ = e (s j) ω + ∑ l : Fin p, WithLp.toLp 2 (D l *ᵥ (d (s j-l.val-1) ω).ofLp)
          simp only [d]
          simpa only [show ∀ l : Fin p, s j-(l.val:ℤ)-1-1 = s j-l.val-2 by intro l; omega] using hw
        change euclideanDot (a j) (d (s j) ω) + H ω = 0 at hsum
        rw [heq,map_add] at hsum
        exact (show u ω = _ by dsimp [u]; linarith only [hsum])
      have huA := (hH.add ((euclideanDot (a j)).continuous.comp_aestronglyMeasurable hR)).neg.congr he.symm
      have huI := ((euclideanDot (a j)).comp_memLp' (hM.square_integrable (s j))).integrable (by norm_num)
      have huCE : P[u | F (s j-1)] =ᵐ[P] 0 := by
        refine ((euclideanDot (a j)).comp_condExp_comm (m := F (s j-1))
          ((hM.square_integrable (s j)).integrable (by norm_num))).symm.trans ?_
        filter_upwards [hM.zero_conditional_mean (s j)] with ω hw
        change euclideanDot (a j) ((P[e (s j) | F (s j-1)]) ω) = 0
        rw [hw,Pi.zero_apply,map_zero]
      have h0 := (condExp_of_aestronglyMeasurable' (F.le (s j-1)) huA huI).symm.trans huCE
      exact vectorVAR_innovation_dot_nonzero hM hS (a j) (s j) h0
  apply hc
  funext ji
  exact congrFun (hcoeff ji.1.val ji.1.isLt) ji.2

end Hansen_METRICS.Ch16
