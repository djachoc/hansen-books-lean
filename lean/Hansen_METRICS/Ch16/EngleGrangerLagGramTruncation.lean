import Mathlib.Data.Int.Interval
import Hansen_METRICS.Ch16.EngleGrangerTruncatedCovariance
import Hansen_METRICS.Ch16.EngleGrangerPaddedToeplitz
import Hansen_METRICS.Ch16.EngleGrangerGramComparison
import Hansen_METRICS.Ch16.EngleGrangerFiniteToeplitzConcentration
import Hansen_METRICS.Ch16.EngleGrangerTailProducts
import Hansen_METRICS.Ch16.EngleGrangerCenteredTruncation
import Hansen_METRICS.Ch16.EngleGrangerTruncationRate

noncomputable section

open Filter MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A summable lag-weight bound and a uniform small
remainder give a small Toeplitz operator perturbation in probability. -/
theorem engleGranger_toeplitz_tendstoInMeasure_of_lag_weight {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (q : ℕ → ℕ) (A : ℕ → Finset ℤ) (g : ℕ → ℤ → Ω → ℝ)
    (c d : ℕ → ℝ) {M : ℤ → ℝ} (hM : Summable M) (hMn : ∀ t, 0 ≤ M t)
    (hA : ∀ n (i j : Fin (q n)), ((i.val : ℤ)-j.val) ∈ A n)
    (hg : ∀ᶠ n in atTop, ∀ t ∈ A n, Integrable (g n t) P)
    (hD : ∀ᶠ n in atTop, 0 ≤ d n ∧ ∀ t ∈ A n,
      (∫ ω, |g n t ω| ∂P) ≤ c n + d n * M t)
    (hc : Tendsto (fun n => ((A n).card : ℝ)*c n) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from
      fun i j => g n ((i.val : ℤ)-j.val) ω)‖) atTop (fun _ => 0) := by
  let E (n : ℕ) (ω : Ω) := ∑ t ∈ A n, |g n t ω|
  have hEn (n : ℕ) (ω : Ω) : 0 ≤ E n ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEint : ∀ᶠ n in atTop, Integrable (E n) P := by
    filter_upwards [hg] with n hn
    exact integrable_finsetSum _ (fun t ht => (hn t ht).abs)
  have hEbd : ∀ᶠ n in atTop,
      (∫ ω, |E n ω| ∂P) ≤ ((A n).card : ℝ)*c n + d n*(∑' t : ℤ, M t) := by
    filter_upwards [hg,hD] with n hgn hDn
    simp_rw [abs_of_nonneg (hEn n _)]
    unfold E
    rw [integral_finsetSum _ (fun t ht => (hgn t ht).abs)]
    calc
      _ ≤ ∑ t ∈ A n, (c n + d n * M t) := Finset.sum_le_sum hDn.2
      _ = ((A n).card : ℝ)*c n + d n*(∑ t ∈ A n, M t) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hM.sum_le_tsum (A n) (fun i _ => hMn i)) hDn.1) _
  have hElim : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (𝓝 0) := by
    have h := hc.add (hd.mul_const (∑' t : ℤ, M t))
    rw [zero_mul,add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (fun _ => integral_nonneg fun _ => abs_nonneg _)) hEbd
  apply adf_tendstoInMeasure_zero_of_abs_le (adf_tendstoInMeasure_zero_of_integral hEint hElim)
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hEn n ω)]
  exact engleGranger_toeplitz_norm_le_band (fun t => g n t ω) (q n) (A n) (hA n)

/-- ECON Theorem 16.20. The symmetric integer band contains all differences
of column indices and has cardinality twice the bandwidth plus one. -/
theorem engleGranger_lag_band_card (q : ℕ) :
    ((Finset.Icc (-(q:ℤ)) (q:ℤ)).card : ℝ) = 2*(q:ℝ)+1 := by
  rw [Int.card_Icc]
  exact_mod_cast (show (((q:ℤ) + 1 - -(q:ℤ)).toNat : ℤ) = 2*(q:ℤ)+1 by omega)

end Hansen_METRICS.Ch16



noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The sample covariance sum over a zero-padded
nonnegative lag, normalized by the entire sample length. -/
def engleGrangerLagAverage {Ω : Type*} (X Z : ℤ → Ω → ℝ) (n h : ℕ) (ω : Ω) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i ∈ Finset.range (n-h), X i ω * Z ((i:ℤ)+h) ω

theorem engleGranger_lag_average_integrable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (X Z : ℤ → Ω → ℝ) (n h : ℕ)
    (hX : ∀ i, MemLp (X i) 2 P) (hZ : ∀ i, MemLp (Z i) 2 P) :
    Integrable (engleGrangerLagAverage X Z n h) P :=
  (integrable_finsetSum _ (fun _ _ => (hX _).integrable_mul (hZ _))).const_mul _

/-- ECON Theorem 16.20. The absolute tail lag average retains the
summable lag correction, uniformly in the sample length. -/
theorem engleGranger_lag_average_abs_tail_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    {r a b K L : ℝ} (hr : 2 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hG : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hf1 : ∀ t, (∫ ω, |f (Y t ω)| ∂P) ≤ a) (hg1 : ∀ t, (∫ ω, |g (Y t ω)| ∂P) ≤ b)
    (hfR : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgR : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ L) (n h : ℕ) :
    (∫ ω, |engleGrangerLagAverage (fun t ω => f (Y t ω)) (fun t ω => g (Y t ω)) n h ω| ∂P)
       ≤ a*b + 8*K*L*(Ch14.alphaMix P Y h)^(1-2/r) := by
  let F (i : ℕ) (ω : Ω) := f (Y i ω) * g (Y ((i:ℤ)+h) ω)
  let C := a*b + 8*K*L*(Ch14.alphaMix P Y h)^(1-2/r)
  have hα : 0 ≤ (Ch14.alphaMix P Y h)^(1-2/r) :=
    Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hi (i : ℕ) : Integrable (F i) P := ((hF _).mono_exponent hr2).integrable_mul ((hG _).mono_exponent hr2)
  have hp (i : ℕ) : (∫ ω, |F i ω| ∂P) ≤ C := by
    have H := engleGranger_integral_abs_tail_product_le (Y := Y) hY
      (t := (i:ℤ)+h) (l := h)
      (show Measurable[Ch14.pastSigma Y ((i:ℤ)+h-h)] (fun ω => f (Y i ω)) from by
        rw [add_sub_cancel_right]
        exact hf.comp (Ch14.pastSigma_measurable (Y := Y) le_rfl))
      (hg.comp (Ch14.futureSigma_measurable (Y := Y) le_rfl)) hr (hF _) (hG ((i:ℤ)+h))
    simp only [Function.comp_apply] at H
    apply H.trans
    have hM := mul_le_mul (hf1 i) (hg1 ((i:ℤ)+h)) (integral_nonneg fun _ => abs_nonneg _) ha
    have hN := mul_le_mul (hfR i) (hgR ((i:ℤ)+h)) lpNorm_nonneg hK
    dsimp [C]
    apply add_le_add hM
    calc
      _ = 8 * (lpNorm (fun ω => f (Y i ω)) (ENNReal.ofReal r) P *
          lpNorm (fun ω => g (Y ((i:ℤ)+h) ω)) (ENNReal.ofReal r) P) *
          (Ch14.alphaMix P Y h)^(1-2/r) := by
            change 8 * lpNorm (fun ω => f (Y i ω)) (ENNReal.ofReal r) P *
              lpNorm (fun ω => g (Y ((i:ℤ)+h) ω)) (ENNReal.ofReal r) P * _ = _
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN (by norm_num)) hα
      _ = _ := by ring
  by_cases hn : n = 0
  · subst n
    simp [engleGrangerLagAverage, hC, C]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [engleGrangerLagAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn'.le), integral_const_mul]
  have hSum : (∫ ω, |∑ i ∈ Finset.range (n-h), F i ω| ∂P) ≤ (n-h : ℕ)*C := calc
    _ ≤ ∫ ω, ∑ i ∈ Finset.range (n-h), |F i ω| ∂P :=
      integral_mono (integrable_finsetSum _ fun i _ => hi i).abs
        (integrable_finsetSum _ fun i _ => (hi i).abs) (fun _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ Finset.range (n-h), ∫ ω, |F i ω| ∂P := integral_finsetSum _ fun i _ => (hi i).abs
    _ ≤ ∑ _i ∈ Finset.range (n-h), C := Finset.sum_le_sum (fun i _ => hp i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ)⁻¹ * ((n-h:ℕ)*C) := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hn'.le)
    _ ≤ (n:ℝ)⁻¹ * ((n:ℝ)*C) := by gcongr; exact Nat.sub_le _ _
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]

end Hansen_METRICS.Ch16



noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem measurable_engleGrangerTailMark (L : ℝ) : Measurable (engleGrangerTailMark L) :=
  measurable_id.piecewise (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const

private theorem engleGrangerTailMark_abs_le (L x : ℝ) : |engleGrangerTailMark L x| ≤ |x| := by
  unfold engleGrangerTailMark
  split_ifs <;> simp

private theorem engleGrangerTailMark_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {q : ℝ≥0∞} (hF : MemLp f q P) (L : ℝ) :
    MemLp (fun ω => engleGrangerTailMark L (f ω)) q P := by
  apply hF.of_le ((measurable_engleGrangerTailMark L).comp hf).aestronglyMeasurable
  simpa only [Real.norm_eq_abs,Function.comp_apply] using ae_of_all P fun ω => engleGrangerTailMark_abs_le L (f ω)

/-- ECON Theorem 16.20. Center a tail mark using the fixed stationary
marginal mean, so every adjusted observation remains a function of one date. -/
def engleGrangerStationaryTail {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℤ → Ω → E) (f : E → ℝ) (L : ℝ) (x : E) : ℝ :=
  engleGrangerTailMark L (f x) - ∫ ω, engleGrangerTailMark L (f (Y 0 ω)) ∂P

theorem engleGranger_stationary_tail_marks {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {f : E → ℝ} (hf : Measurable f) {r : ℝ} (hr : 1 < r)
    (hF : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (h0 : (∫ ω, f (Y 0 ω) ∂P) = 0) {L : ℝ} (hL : 0 ≤ L) :
    let T := engleGrangerStationaryTail P Y f L
    let B := fun x => f x - T x
    Measurable T ∧ Measurable B ∧
    ∀ t : ℤ, MemLp (T ∘ Y t) (ENNReal.ofReal r) P ∧ MemLp (B ∘ Y t) (ENNReal.ofReal r) P ∧
      (∫ ω, T (Y t ω) ∂P) = 0 ∧ (∫ ω, B (Y t ω) ∂P) = 0 ∧
      lpNorm (T ∘ Y t) (ENNReal.ofReal r) P = lpNorm (T ∘ Y 0) (ENNReal.ofReal r) P ∧
      lpNorm (B ∘ Y t) (ENNReal.ofReal r) P = lpNorm (B ∘ Y 0) (ENNReal.ofReal r) P ∧
      (∫ ω, |T (Y t ω)| ∂P) = (∫ ω, |T (Y 0 ω)| ∂P) ∧
      (∀ x, |B x| ≤ 2*L) := by
  intro T B
  let R (x : E) := engleGrangerTailMark L (f x)
  let D (x : E) := f x - R x
  have hR : Measurable R := (measurable_engleGrangerTailMark L).comp hf
  have hD : Measurable D := hf.sub hR
  have hT : Measurable T := hR.sub measurable_const
  have hB : Measurable B := hf.sub hT
  have hp1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hRp : MemLp (R ∘ Y 0) (ENNReal.ofReal r) P :=
    engleGrangerTailMark_memLp (hf.comp (hY 0)) hF L
  have hTp : MemLp (T ∘ Y 0) (ENNReal.ofReal r) P := hRp.sub (memLp_const _)
  have hBp : MemLp (B ∘ Y 0) (ENNReal.ofReal r) P := hF.sub hTp
  have hRi : Integrable (fun ω => R (Y 0 ω)) P := hRp.integrable hp1
  have hTi : Integrable (fun ω => T (Y 0 ω)) P := hTp.integrable hp1
  have hT0 : (∫ ω, T (Y 0 ω) ∂P) = 0 := by
    change (∫ ω, R (Y 0 ω) - ∫ v, R (Y 0 v) ∂P ∂P) = 0
    rw [integral_sub hRi (integrable_const _)]
    simp
  have hB0 : (∫ ω, B (Y 0 ω) ∂P) = 0 := by
    change (∫ ω, f (Y 0 ω) - T (Y 0 ω) ∂P) = 0
    rw [integral_sub (hF.integrable hp1) hTi,h0,hT0,sub_zero]
  have hDL (x : E) : |D x| ≤ L := by
    dsimp [D,R,engleGrangerTailMark]
    split_ifs with h
    · rwa [sub_self,abs_zero]
    · simpa only [sub_zero] using not_lt.mp h
  have hDI : Integrable (D ∘ Y 0) P := (hF.integrable hp1).sub (hRp.integrable hp1)
  have hDM : |∫ ω, D (Y 0 ω) ∂P| ≤ L := by
    have hfirst : |∫ ω, D (Y 0 ω) ∂P| ≤ ∫ ω, |D (Y 0 ω)| ∂P := by
      simpa only [Real.norm_eq_abs,Function.comp_apply] using norm_integral_le_integral_norm (μ := P) (D ∘ Y 0)
    apply hfirst.trans
    have h := integral_mono hDI.abs (integrable_const L) (fun ω => hDL (Y 0 ω))
    simpa only [Function.comp_apply,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h
  have hBD (x : E) : B x = D x - ∫ ω, D (Y 0 ω) ∂P := by
    change f x - (R x - ∫ ω, R (Y 0 ω) ∂P) = (f x - R x) -
      ∫ ω, f (Y 0 ω) - R (Y 0 ω) ∂P
    rw [integral_sub (hF.integrable hp1) hRi,h0,zero_sub]
    ring
  refine ⟨hT,hB,fun t => ?_⟩
  have his := Ch14.strictlyStationary_identDistrib hY hS t
  have hiT := his.comp hT
  have hiB := his.comp hB
  refine ⟨hiT.memLp_iff.mpr hTp, hiB.memLp_iff.mpr hBp,
    hiT.integral_eq.trans hT0,hiB.integral_eq.trans hB0, ?_, ?_,
    (hiT.comp continuous_abs.measurable).integral_eq,fun x => ?_⟩
  · simp only [← toReal_eLpNorm,hiT.eLpNorm_eq]
  · simp only [← toReal_eLpNorm,hiB.eLpNorm_eq]
  rw [hBD]
  linarith only [(abs_sub (D x) _).trans (add_le_add (hDL x) hDM)]

end Hansen_METRICS.Ch16



noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A scaled sum with variance linear in the number
of available pairs has a root-n first absolute moment around its tapered mean. -/
theorem engleGranger_lag_average_abs_sub_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Z : ℤ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (h : ℕ) (m C : ℝ) (hC : 0 ≤ C)
    (hmom : ∀ i, MemLp (fun ω => X i ω * Z ((i:ℤ)+h) ω) 2 P)
    (hvar : (∫ ω, (∑ i ∈ Finset.range (n-h), (X i ω * Z ((i:ℤ)+h) ω - m))^2 ∂P)
      ≤ (n-h:ℕ)*C) :
    (∫ ω, |engleGrangerLagAverage X Z n h ω - ((n:ℝ)⁻¹ * (n-h:ℕ))*m| ∂P)
      ≤ Real.sqrt C / Real.sqrt n := by
  let E (ω : Ω) := ∑ i ∈ Finset.range (n-h), (X i ω * Z ((i:ℤ)+h) ω - m)
  have hE : MemLp E 2 P := memLp_finsetSum _ (fun i _ => (hmom i).sub (memLp_const m))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have heq (ω : Ω) :
      engleGrangerLagAverage X Z n h ω - ((n:ℝ)⁻¹ * (n-h:ℕ))*m = (n:ℝ)⁻¹ * E ω := by
    simp only [engleGrangerLagAverage,E,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  simp_rw [heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hn'.le),integral_const_mul]
  have hBound : (∫ ω, |E ω| ∂P) ≤ Real.sqrt ((n:ℝ)*C) := calc
    _ ≤ Real.sqrt (∫ ω, (E ω)^2 ∂P) := engleGranger_integral_abs_le_sqrt_of_sq hE
    _ ≤ Real.sqrt ((n-h:ℕ)*C) := Real.sqrt_le_sqrt hvar
    _ ≤ Real.sqrt ((n:ℝ)*C) := Real.sqrt_le_sqrt (by gcongr; exact Nat.sub_le _ _)
  refine (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hn'.le)).trans_eq ?_
  rw [Real.sqrt_mul hn'.le]
  have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  apply (eq_div_iff hs).2
  calc
    _ = (n:ℝ)⁻¹ * (Real.sqrt (n:ℝ))^2 * Real.sqrt C := by ring
    _ = _ := by rw [Real.sq_sqrt hn'.le, inv_mul_cancel₀ hn'.ne', one_mul]

end Hansen_METRICS.Ch16



noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. With the cutoff admissible at every marginal
moment order r > 2, the positive Toeplitz Gram of the removed tail vanishes. -/
theorem engleGranger_centered_tail_toeplitz_tendstoInMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r : ℝ} (hr : 2 < r)
    (hMix : Summable (fun h : ℕ => (Ch14.alphaMix P Y h)^(1-2/r)))
    {f : E → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (h0 : (∫ ω, f (Y 0 ω) ∂P) = 0)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop) (L : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n) (hLlim : Tendsto L atTop atTop)
    (hRate : Tendsto (fun n => (q n:ℝ)*(L n)^(2-2*r)) atTop (𝓝 0)) :
    let T (n : ℕ) (t : ℤ) (ω : Ω) := engleGrangerStationaryTail P Y f (L n) (Y t ω)
    TendstoInMeasure P (fun n ω => ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from
      fun i j => engleGrangerLagAverage (T n) (T n) n ((i.val:ℤ)-j.val).natAbs ω)‖)
        atTop (fun _ => 0) := by
  intro T
  let A (n : ℕ) := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let p₀ := ENNReal.ofReal r
  let M (h : ℤ) := (Ch14.alphaMix P Y h.natAbs)^(1-2/r)
  let g (n : ℕ) (h : ℤ) := engleGrangerLagAverage (T n) (T n) n h.natAbs
  let a (n : ℕ) := 2*(L n)^(1-r) * (∫ ω, |f (Y 0 ω)|^r ∂P)
  let K (n : ℕ) := lpNorm (T n 0) p₀ P
  have hM0 (h : ℤ) : 0 ≤ M h := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hM : Summable M := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [M,Int.natAbs_natCast] using hMix
    · simpa only [M,Int.natAbs_neg,Int.natAbs_natCast] using hMix
  have hBand (n : ℕ) (i j : Fin (q n)) : ((i.val:ℤ)-j.val) ∈ A n := by
    simp only [A,Finset.mem_Icc]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hr1 : 1 < r := by linarith
  have hr2 : (2 : ℝ≥0∞) ≤ p₀ := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hMarks : ∀ᶠ n in atTop,
      ∀ t : ℤ, MemLp (T n t) p₀ P ∧ (∫ ω, |T n t ω| ∂P) ≤ a n ∧
        lpNorm (T n t) p₀ P ≤ K n := by
    filter_upwards [hL] with n hn t
    obtain ⟨_,_,h⟩ := engleGranger_stationary_tail_marks hY hS hf hr1 hF h0 hn.le
    obtain ⟨hP,_,_,_,hNorm,_,hAbs,_⟩ := h t
    refine ⟨hP, ?_, hNorm.le⟩
    rw [show (∫ ω, |T n t ω| ∂P) = (∫ ω, |T n 0 ω| ∂P) from hAbs]
    exact engleGranger_centered_tail_integral_abs_le (hf.comp (hY 0)) hr1 hF hn
  have hInt : ∀ᶠ n in atTop, ∀ h ∈ A n, Integrable (g n h) P := by
    filter_upwards [hMarks] with n hN h _
    exact engleGranger_lag_average_integrable _ _ _ _ (fun t => (hN t).1.mono_exponent hr2)
      (fun t => (hN t).1.mono_exponent hr2)
  have hAbs : ∀ᶠ n in atTop, 0 ≤ 8*K n*K n ∧ ∀ h ∈ A n,
      (∫ ω, |g n h ω| ∂P) ≤ a n*a n+(8*K n*K n)*M h := by
    filter_upwards [hL,hMarks] with n hn hN
    have hK : 0 ≤ K n := lpNorm_nonneg
    have hA : 0 ≤ a n := by
      dsimp [a]
      positivity
    have hT := (engleGranger_stationary_tail_marks hY hS hf hr1 hF h0 hn.le).1
    exact ⟨by positivity,fun h _ =>
      engleGranger_lag_average_abs_tail_le hY _ _ hT hT hr hA hA hK hK
        (fun t => (hN t).1) (fun t => (hN t).1)
        (fun t => (hN t).2.1) (fun t => (hN t).2.1)
        (fun t => (hN t).2.2) (fun t => (hN t).2.2) n h.natAbs⟩
  have hKlim : Tendsto K atTop (𝓝 0) :=
    (engleGranger_centered_tail_lpNorm_tendsto (hf.comp (hY 0)) hr1 hF).comp hLlim
  have hDlim : Tendsto (fun n => 8*K n*K n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hKlim.const_mul 8).mul hKlim
  let C := (2 * ∫ ω, |f (Y 0 ω)|^r ∂P)^2
  have hc : Tendsto (fun n => ((A n).card:ℝ)*(a n*a n)) atTop (𝓝 0) := by
    have hComp := hRate.const_mul (3*C)
    rw [mul_zero] at hComp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hComp ?_ ?_
    · filter_upwards [hL] with n hn
      have hAn : 0 ≤ a n := by dsimp [a]; positivity
      positivity
    filter_upwards [hL,hq.eventually_ge_atTop 1] with n hLn hqn
    have he : a n*a n = C*(L n)^(2-2*r) := by
      dsimp only [a,C]
      rw [show 2-2*r = (1-r)+(1-r) by ring, Real.rpow_add hLn]
      ring
    have hCard : ((A n).card:ℝ) ≤ 3*(q n:ℝ) := by
      rw [engleGranger_lag_band_card]
      have h := (show (1:ℝ) ≤ (q n:ℝ) by exact_mod_cast hqn)
      linarith
    rw [he]
    calc
      _ ≤ (3*(q n:ℝ)) * (C*(L n)^(2-2*r)) :=
        mul_le_mul_of_nonneg_right hCard (by dsimp [C]; positivity)
      _ = _ := by ring
  exact engleGranger_toeplitz_tendstoInMeasure_of_lag_weight q A g (fun n => a n*a n)
    (fun n => 8*K n*K n) hM hM0 hBand hInt hAbs hc hDlim

end Hansen_METRICS.Ch16



noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem memLp_mul_of_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} {f g : Ω → ℝ} (hf : Measurable f) (hg : MemLp g p P)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ ω, |f ω| ≤ B) :
    MemLp (f*g) p P ∧ lpNorm (f*g) p P ≤ B*lpNorm g p P := by
  have hDom : MemLp (B • |g|) p P := hg.abs.const_smul B
  have hMeas : AEStronglyMeasurable (f*g) P := hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hLe (ω : Ω) : ‖(f*g) ω‖ ≤ (B • |g|) ω := by
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Pi.smul_apply, Pi.abs_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h ω) (abs_nonneg _)
  refine ⟨hDom.of_le hMeas (ae_of_all _ fun ω => (hLe ω).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)), ?_⟩
  calc
    _ ≤ lpNorm (B • |g|) p P := lpNorm_mono_real hDom hLe
    _ = _ := by
      rw [lpNorm_const_smul]
      change ‖B‖ * lpNorm (fun ω => |g ω|) p P = B * lpNorm g p P
      rw [Real.norm_of_nonneg hB, lpNorm_fun_abs hg.aestronglyMeasurable]

/-- ECON Theorem 16.20. Uniform lag concentration for the clipped
stationary lag Gram around its tapered population autocovariances. -/
theorem engleGranger_truncated_toeplitz_centered_tendstoInMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K : ℝ} (hr : 2 < r) (hK : 0 ≤ K)
    (hMix : Summable (fun h : ℕ => (Ch14.alphaMix P Y h)^(1-2/r)))
    (f : ℕ → E → ℝ) (L : ℕ → ℝ)
    (hf : ∀ᶠ n in atTop, Measurable (f n) ∧ 1 ≤ L n ∧
      ∀ t : ℤ, (∫ ω, f n (Y t ω) ∂P) = 0 ∧ (∀ ω, |f n (Y t ω)| ≤ L n) ∧
        MemLp (fun ω => f n (Y t ω)) (ENNReal.ofReal r) P ∧
        lpNorm (fun ω => f n (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n => (q n:ℝ)*L n/Real.sqrt n) atTop (𝓝 0)) :
    let X (n : ℕ) (t : ℤ) (ω : Ω) := f n (Y t ω)
    let C (n h : ℕ) := (n:ℝ)⁻¹ * (n-h:ℕ) * (∫ ω, X n 0 ω * X n h ω ∂P)
    TendstoInMeasure P (fun n ω => ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from
      fun i j => let h := ((i.val:ℤ)-j.val).natAbs
        engleGrangerLagAverage (X n) (X n) n h ω - C n h)‖) atTop (fun _ => 0) := by
  intro X C
  let A (n : ℕ) := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let W := ∑' k : ℤ, (Ch14.alphaMix P Y k.natAbs)^(1-2/r)
  let D := (16*K^2 + 64*K^4)*W
  let g (n : ℕ) (h : ℤ) (ω : Ω) :=
    engleGrangerLagAverage (X n) (X n) n h.natAbs ω - C n h.natAbs
  have hW : 0 ≤ W := tsum_nonneg fun _ => Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hBand (n : ℕ) (i j : Fin (q n)) : ((i.val:ℤ)-j.val) ∈ A n := by
    simp only [A,Finset.mem_Icc]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hI : ∀ᶠ n in atTop, ∀ h ∈ A n, Integrable (g n h) P := by
    filter_upwards [hf] with n ⟨_,_,hs⟩ h _
    apply (engleGranger_lag_average_integrable _ _ _ _ _ _).sub (integrable_const _)
    all_goals exact fun t => (hs t).2.2.1.mono_exponent hp2
  let c (n : ℕ) := (L n * Real.sqrt D) / Real.sqrt n
  have hAbs : ∀ᶠ n in atTop, 0 ≤ (0:ℝ) ∧ ∀ h ∈ A n,
      (∫ ω, |g n h ω| ∂P) ≤ c n + 0 * (0:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ), hf] with n hn ⟨hmeas,hL,hs⟩
    refine ⟨le_rfl,fun h _ => ?_⟩
    have hL0 : 0 ≤ L n := by linarith
    have hProd (i : ℤ) : MemLp (fun ω => X n i ω * X n (i+(h.natAbs:ℤ)) ω) 2 P :=
      ((memLp_mul_of_uniform_bound (hmeas.comp (hY i)) (hs _).2.2.1 hL0 (hs i).2.1).1).mono_exponent hp2
    have hV := engleGranger_truncated_lagProduct_sum_sq_le hY hS hr hK hL0 hMix
      (f n) (f n) hmeas hmeas (fun t => (hs t).1) (fun t => (hs t).1)
      (fun t => (hs t).2.1) (fun t => (hs t).2.1)
      (fun t => (hs t).2.2.1) (fun t => (hs t).2.2.1)
      (fun t => (hs t).2.2.2) (fun t => (hs t).2.2.2)
      h.natAbs 0 (Finset.range (n-h.natAbs))
    let Dn := (16*(L n*K)^2 + 64*K^4)*W
    have hDn : 0 ≤ Dn := by dsimp [Dn]; positivity
    have hv : (∫ ω, (∑ i ∈ Finset.range (n-h.natAbs),
          (X n i ω * X n ((i:ℤ)+h.natAbs) ω - ∫ ω, X n 0 ω * X n h.natAbs ω ∂P))^2 ∂P)
          ≤ (n-h.natAbs:ℕ)*Dn := by
      simp only [add_zero,Finset.card_range] at hV
      with_unfolding_all exact hV
    have hb := engleGranger_lag_average_abs_sub_le (X n) (X n) hn h.natAbs _ Dn hDn hProd hv
    have hDL : Dn ≤ (L n)^2 * D := by
      dsimp only [D,Dn]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hW
      have hLL : 1 ≤ (L n)^2 := by nlinarith only [hL, sq_nonneg (L n-1)]
      calc
        _ = 16*(L n)^2*K^2 + 64*K^4 := by ring
        _ ≤ 16*(L n)^2*K^2 + (L n)^2 * (64*K^4) :=
          add_le_add_right (le_mul_of_one_le_left (show 0 ≤ 64*K^4 by positivity) hLL) _
        _ = _ := by ring
    rw [mul_zero,add_zero]
    exact hb.trans (by
      unfold c
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt hDL).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL0]))
  have hc : Tendsto (fun n => ((A n).card:ℝ)*c n) atTop (𝓝 0) := by
    have hComp := hRate.const_mul (3*Real.sqrt D)
    rw [mul_zero] at hComp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hComp ?_ ?_
    · filter_upwards [hf] with n ⟨_,hLn,_⟩
      have h0 : 0 ≤ L n := by linarith
      dsimp only [c]
      positivity
    filter_upwards [hf,hq.eventually_ge_atTop 1] with n ⟨_,hLn,_⟩ hqn
    have h0 : 0 ≤ L n := by linarith
    have hCard : ((A n).card:ℝ) ≤ 3*(q n:ℝ) := by
      rw [engleGranger_lag_band_card]
      have h := (show (1:ℝ) ≤ (q n:ℝ) by exact_mod_cast hqn)
      linarith
    calc
      _ ≤ (3*(q n:ℝ))*c n := mul_le_mul_of_nonneg_right hCard (by dsimp [c]; positivity)
      _ = _ := by dsimp only [c,div_eq_mul_inv]; ring
  exact engleGranger_toeplitz_tendstoInMeasure_of_lag_weight q A g c (fun _ => 0)
    summable_zero (fun _ => le_rfl) hBand hI hAbs hc tendsto_const_nhds

end Hansen_METRICS.Ch16



noncomputable section

open Matrix Set
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The finite sample extended by zero outside the set of observation dates. -/
def engleGrangerPadSample (x : ℤ → ℝ) (n : ℕ) (t : ℤ) : ℝ :=
  if 0 ≤ t ∧ t < (n:ℤ) then x t else 0

theorem engleGranger_padded_auto_sum (x : ℤ → ℝ) (n : ℕ) (h : ℤ) :
    (∑' t : ℤ, engleGrangerPadSample x n t * engleGrangerPadSample x n (t+h)) =
      ∑ i ∈ Finset.range (n-h.natAbs), x i * x ((i:ℤ)+h.natAbs) := by
  let u := engleGrangerPadSample x n
  have hpos (k : ℕ) : (∑' t : ℤ, u t*u (t+k)) = ∑ i ∈ Finset.range (n-k), x i*x ((i:ℤ)+k) := by
    let S := (Finset.range (n-k)).map (Nat.castEmbedding (R := ℤ))
    have hSupport (t : ℤ) (ht : t ∉ S) : u t*u (t+k) = 0 := by
      dsimp only [u,engleGrangerPadSample]
      split_ifs with h1 h2 <;> try simp
      exfalso
      apply ht
      have hNat := Int.toNat_of_nonneg h1.1
      exact Finset.mem_map.mpr ⟨t.toNat,Finset.mem_range.mpr (by omega),hNat⟩
    rw [tsum_eq_sum hSupport, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change u i * u ((i:ℤ)+k) = x i * x ((i:ℤ)+k)
    dsimp only [u,engleGrangerPadSample]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  by_cases hh : 0 ≤ h
  · change (∑' t : ℤ, u t*u (t+h)) = _
    simpa [Int.natAbs_of_nonneg hh] using hpos h.natAbs
  · have hcast : h = -(h.natAbs:ℤ) := by omega
    calc
      _ = ∑' t : ℤ, u t * u (t+h) := rfl
      _ = ∑' t : ℤ, u (t+(h.natAbs:ℤ)) * u (t+(h.natAbs:ℤ)+h) := by
        exact ((Equiv.addRight (h.natAbs:ℤ)).tsum_eq (fun t => u t*u (t+h))).symm
      _ = ∑' t : ℤ, u t * u (t+h.natAbs) := by
        apply tsum_congr
        intro t
        rw [show t+(h.natAbs:ℤ)+h = t by omega, mul_comm]
      _ = _ := hpos h.natAbs

/-- ECON Theorem 16.20. Read the normalized positive design Gram as the
symmetric Toeplitz matrix of actual, finite sample lag averages. -/
theorem engleGranger_padded_lag_gram_eq_lag_average {Ω : Type*} (u : ℤ → Ω → ℝ)
    (n q : ℕ) (ω : Ω) :
    let X := engleGrangerPaddedLagMatrix (engleGrangerPadSample (fun t => u t ω) n) n q
    (n:ℝ)⁻¹ • (Xᵀ * X) =
      fun i j => engleGrangerLagAverage u u n ((i.val:ℤ)-j.val).natAbs ω := by
  intro X
  have hzero (t : ℤ) (ht : t < 0 ∨ (n:ℤ) ≤ t) :
      engleGrangerPadSample (fun t => u t ω) n t = 0 := by
    rw [engleGrangerPadSample,ite_eq_right (by omega)]
  have h := engleGranger_padded_lag_gram_toeplitz _ n q hzero
  ext i j
  change (n:ℝ)⁻¹ * (Xᵀ * X) i j = _
  rw [h]
  change (n:ℝ)⁻¹ * (∑' t : ℤ, _) = _
  rw [engleGranger_padded_auto_sum]
  rfl

end Hansen_METRICS.Ch16



noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Summable dominant lag weights allow replacing
truncated tapered population covariances by the original population Gram. -/
theorem engleGranger_population_taper_tendsto {Γ : ℕ → ℝ}
    (ΓB : ℕ → ℕ → ℝ) (q : ℕ → ℕ) (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    {M : ℤ → ℝ} (hM : Summable M) (hMn : ∀ h, 0 ≤ M h)
    (hΓ : ∀ h : ℤ, |Γ h.natAbs| ≤ C * M h)
    (hΓB : ∀ᶠ n in atTop, 0 ≤ a n ∧ ∀ h : ℤ, |ΓB n h.natAbs - Γ h.natAbs| ≤ a n * M h)
    (ha : Tendsto a atTop (𝓝 0)) (hRate : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from
      fun i j => let h := ((i.val:ℤ)-j.val).natAbs
        (n:ℝ)⁻¹ * (n-h:ℕ) * ΓB n h - Γ h)‖) atTop (𝓝 0) := by
  let A (n : ℕ) := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let W := ∑' h : ℤ, M h
  let G (n : ℕ) (h : ℤ) := (n:ℝ)⁻¹ * (n-h.natAbs:ℕ) * ΓB n h.natAbs - Γ h.natAbs
  have hA (n : ℕ) (i j : Fin (q n)) : ((i.val:ℤ)-j.val) ∈ A n := by
    simp only [A,Finset.mem_Icc]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hq : ∀ᶠ n in atTop, q n ≤ n := by
    have h := hRate.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [eventually_gt_atTop (0:ℕ), h] with n hn hh
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h := (div_lt_iff₀ hn').1 hh
    exact_mod_cast (show (q n:ℝ) ≤ (n:ℝ) by linarith)
  have hSeq : Tendsto (fun n => (a n + C * ((q n:ℝ)/n)) * W) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,zero_mul] using (ha.add (hRate.const_mul C)).mul_const W
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSeq
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ), hq, hΓB] with n hn hqn ⟨han,hB⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine (engleGranger_toeplitz_norm_le_band (G n) (q n) (A n) (hA n)).trans ?_
  calc
    _ ≤ ∑ h ∈ A n, (a n + C * ((q n:ℝ)/n)) * M h := by
      apply Finset.sum_le_sum
      intro h hh
      have hh' : h.natAbs ≤ q n := by
        have hl := (Finset.mem_Icc.mp hh)
        omega
      have hhn : h.natAbs ≤ n := hh'.trans hqn
      let w := (n:ℝ)⁻¹ * (n-h.natAbs:ℕ)
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hw1 : w ≤ 1 := by
        unfold w
        rw [mul_comm,← div_eq_mul_inv]
        exact (div_le_one hn').2 (by exact_mod_cast Nat.sub_le n h.natAbs)
      have hwid : 1-w = (h.natAbs:ℝ)/n := by
        unfold w
        rw [Nat.cast_sub hhn]
        field_simp; ring
      calc
        |G n h| = |w*(ΓB n h.natAbs - Γ h.natAbs) + (w-1)*Γ h.natAbs| := by
          unfold G w
          congr 1
          ring
        _ ≤ |w*(ΓB n h.natAbs - Γ h.natAbs)| + |(w-1)*Γ h.natAbs| := abs_add_le _ _
        _ = w*|ΓB n h.natAbs - Γ h.natAbs| + ((h.natAbs:ℝ)/n)*|Γ h.natAbs| := by
          rw [abs_mul w _,abs_mul (w-1) _,abs_of_nonneg hw,← abs_neg (w-1),neg_sub,
            abs_of_nonneg (sub_nonneg.mpr hw1),hwid]
        _ ≤ a n * M h + ((q n:ℝ)/n) * (C * M h) := by
          apply add_le_add
          · exact (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)).trans (by simpa only [one_mul] using hB h)
          · exact mul_le_mul (div_le_div_of_nonneg_right (by exact_mod_cast hh') hn'.le)
              (hΓ h) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = (a n + C * ((q n:ℝ)/n)) * (∑ h ∈ A n, M h) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM.sum_le_tsum _ (fun h _ => hMn h)) (by positivity)

end Hansen_METRICS.Ch16



noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The population lag moment of two centered marks
obeys the summable Davydov lag bound at the original marginal moment order. -/
theorem engleGranger_abs_centered_lag_moment_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) {h : ℕ} {r : ℝ} (hr : 2 < r)
    (hF : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (hG : MemLp (fun ω => g (Y h ω)) (ENNReal.ofReal r) P)
    (h0 : (∫ ω, f (Y 0 ω) ∂P) = 0) :
    |∫ ω, f (Y 0 ω) * g (Y h ω) ∂P| ≤
      8*lpNorm (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P *
        lpNorm (fun ω => g (Y h ω)) (ENNReal.ofReal r) P *
          (Ch14.alphaMix P Y h)^(1-2/r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hh : r⁻¹ + r⁻¹ < 1 := by
    rw [show r⁻¹+r⁻¹ = 2/r by ring]
    exact (div_lt_one hr0).2 hr
  have hLeft : Measurable[Ch14.pastSigma Y ((h:ℤ)-(h:ℤ))] (fun ω => f (Y 0 ω)) := by
    rw [sub_self]
    exact hf.comp (Ch14.pastSigma_measurable (Y := Y) le_rfl)
  have hRight : Measurable[Ch14.futureSigma Y h] (fun ω => g (Y h ω)) :=
    hg.comp (Ch14.futureSigma_measurable (Y := Y) le_rfl)
  have H := Ch14.abs_covariance_le_alphaMix hY hLeft hRight hr1 hr1 hh hF hG
  rwa [covariance_eq_sub (hF.mono_exponent hp2) (hG.mono_exponent hp2), h0, zero_mul,
    sub_zero, show 1-r⁻¹-r⁻¹ = 1-2/r by ring] at H

/-- ECON Theorem 16.20. A growing lag order that satisfies q³/n → 0
also has a vanishing fraction of missing pairs. -/
theorem engleGranger_order_div_tendsto (q : ℕ → ℕ)
    (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hq.eventually_ge_atTop 1] with n hn
  have h1 : (1:ℝ) ≤ q n := by exact_mod_cast hn
  have h2 : 1 ≤ (q n:ℝ)^2 := by nlinarith only [h1,sq_nonneg ((q n:ℝ)-1)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (q n))]

end Hansen_METRICS.Ch16
