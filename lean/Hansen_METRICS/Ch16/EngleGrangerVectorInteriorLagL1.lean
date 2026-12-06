import Hansen_METRICS.Ch16.EngleGrangerVectorLagGram
import Hansen_METRICS.Ch16.EngleGrangerScalarLagL1
import Hansen_METRICS.Ch16.EngleGrangerLagBoundaryL1
import Hansen_METRICS.Ch16.EngleGrangerLagColumnNorm

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A finite quadratic family of lag errors remains
small in ℓ¹ when its direction is estimated and bounded in probability. -/
theorem engleGranger_quadratic_lag_band_l1_transfer {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} (A : ℕ → Finset ℤ)
    (Q : (ι → ℝ) → ℕ → Ω → ℤ → ℝ) (B : ℕ → Ω → ι → ι → ℤ → ℝ)
    (hQ : ∀ v n ω, Q v n ω = engleGrangerQuadraticGram (B n ω) v)
    (hFixed : ∀ v, TendstoInMeasure P (fun n ω => ∑ h ∈ A n, |Q v n ω h|) atTop (fun _ => 0))
    (c : ℕ → Ω → ι → ℝ) (hc : ∀ i, ADFBoundedInProb P (fun n ω => c n ω i)) :
    TendstoInMeasure P (fun n ω => ∑ h ∈ A n, |Q (c n ω) n ω h|) atTop (fun _ => 0) := by
  let e := @engleGrangerCoordinateDirection ι inferInstance
  let D (i j : ι) (n : ℕ) (ω : Ω) (h : ℤ) :=
    (2:ℝ)⁻¹*(Q (e i+e j) n ω h-Q (e i) n ω h-Q (e j) n ω h)
  let l (i j : ι) (n : ℕ) (ω : Ω) := ∑ h ∈ A n, |D i j n ω h|
  have hD (i j : ι) : TendstoInMeasure P (l i j) atTop (fun _ => 0) := by
    have hs := adf_tendstoInMeasure_zero_add
      (adf_tendstoInMeasure_zero_add (hFixed (e i+e j)) (hFixed (e i))) (hFixed (e j))
    refine adf_tendstoInMeasure_zero_of_abs_le hs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      abs_of_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun h _ => by
      dsimp [D]
      rw [abs_mul]
      have h1 := (abs_sub_le (Q (e i+e j) n ω h-Q (e i) n ω h) 0 (Q (e j) n ω h))
      simp only [sub_zero,zero_sub,abs_neg] at h1
      have h2 := abs_sub_le (Q (e i+e j) n ω h) 0 (Q (e i) n ω h)
      simp only [sub_zero,zero_sub,abs_neg] at h2
      have h3 := h1.trans (add_le_add_left h2 _)
      have h4 : 0 ≤ |Q (e i+e j) n ω h|+|Q (e i) n ω h|+|Q (e j) n ω h| := by positivity
      norm_num only [abs_of_nonneg (show (0:ℝ) ≤ 2⁻¹ by norm_num)]
      linarith
  have hAll : TendstoInMeasure P (fun n ω => ∑ i, ∑ j, |c n ω i*c n ω j| * l i j n ω)
      atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_sum
    intro i _
    apply adf_tendstoInMeasure_zero_sum
    intro j _
    apply adf_tendstoInMeasure_zero_mul _ (hD i j)
    exact ((hc i).mul (hc j)).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by simp only [abs_abs,le_rfl])
  refine adf_tendstoInMeasure_zero_of_abs_le hAll (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
  have hPol : Q (c n ω) n ω = ∑ i, ∑ j, (c n ω i*c n ω j) • D i j n ω := by
    have hp := engleGranger_quadratic_polarization (B n ω) (c n ω)
    simp only [D,hQ]
    exact hp
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
  calc
    _ ≤ ∑ h ∈ A n, ∑ i, ∑ j, |c n ω i*c n ω j| * |D i j n ω h| := by
      apply Finset.sum_le_sum
      intro h _
      rw [hPol]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => (c n ω i*c n ω j)*D i j n ω h) Finset.univ)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum,l]

end Hansen_METRICS.Ch16


noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Scalar autocovariance in a projection of the
original vector increment process. -/
def engleGrangerDirectionAutocovariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m : ℕ} (u : VectorSeries Ω m) (c : Fin m → ℝ) (h : ℕ) : ℝ :=
  ∫ ω, engleGrangerDirection c (u 0 ω)*engleGrangerDirection c (u (h:ℤ) ω) ∂P

/-- ECON Theorem 16.20. Sample lag error in one direction of the vector
increment process, before removal of any fitted deterministic term. -/
def engleGrangerDirectionLagError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) (c : Fin m → ℝ) (n : ℕ) (ω : Ω) (h : ℤ) : ℝ :=
  let X (t : ℤ) (ω' : Ω) := engleGrangerDirection c (u t ω')
  engleGrangerLagAverage X X n h.natAbs ω - engleGrangerDirectionAutocovariance P u c h.natAbs

private def egLagDirectionCLM {m : ℕ} (c : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := ∑ i, c i • EuclideanSpace.proj i

private theorem egLagDirectionCLM_apply {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    egLagDirectionCLM c x = engleGrangerDirection c x := by
  simp only [egLagDirectionCLM,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,engleGrangerDirection]
  rfl

private theorem egLagVectorMemLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : VectorSeries Ω m} {r : ℝ} (hM : StationaryMixingIncrements P u r) (t : ℤ) :
    MemLp (u t) (ENNReal.ofReal r) P := by
  have hr : 0 < r := by linarith [hM.order]
  apply (integrable_norm_rpow_iff (hM.measurable t).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hr.le] using hM.moments t

private theorem egMarkLag_expansion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) (hΩ : ∀ t (i : Fin m), MemLp (fun ω => (u t ω).ofLp i) 2 P)
    (v : Fin m → ℝ) (n : ℕ) (ω : Ω) (h : ℤ) :
    engleGrangerDirectionLagError P u v n ω h = ∑ i, ∑ j, (v i*v j)*(
      engleGrangerLagAverage (fun t ξ => (u t ξ).ofLp i) (fun t ξ => (u t ξ).ofLp j) n h.natAbs ω -
      ∫ ξ, (u 0 ξ).ofLp i*(u (h.natAbs:ℤ) ξ).ofLp j ∂P) := by
  let d := h.natAbs
  let H (s t : ℤ) (ξ : Ω) (i j : Fin m) := (v i*v j)*((u s ξ).ofLp i*(u t ξ).ofLp j)
  have he (s t : ℤ) (ξ : Ω) : engleGrangerDirection v (u s ξ)*engleGrangerDirection v (u t ξ) =
      ∑ i, ∑ j, H s t ξ i j := by
    unfold engleGrangerDirection
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    dsimp [H]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hI (i j : Fin m) : Integrable (fun ξ => H 0 d ξ i j) P :=
    ((hΩ 0 i).integrable_mul (hΩ d j)).const_mul _
  have hCov : engleGrangerDirectionAutocovariance P u v d =
      ∑ i, ∑ j, (v i*v j)*(∫ ξ, (u 0 ξ).ofLp i*(u (d:ℤ) ξ).ofLp j ∂P) := by
    unfold engleGrangerDirectionAutocovariance
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hI i j]
    simp only [H,integral_const_mul]
  have hAv : engleGrangerLagAverage (fun t ξ => engleGrangerDirection v (u t ξ))
      (fun t ξ => engleGrangerDirection v (u t ξ)) n d ω =
      ∑ i, ∑ j, (v i*v j) * engleGrangerLagAverage (fun t ξ => (u t ξ).ofLp i)
        (fun t ξ => (u t ξ).ofLp j) n d ω := by
    simp only [engleGrangerLagAverage,he]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    dsimp [H]
    ring
  change engleGrangerLagAverage _ _ n d ω-engleGrangerDirectionAutocovariance P u v d = _
  rw [hAv,hCov]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rfl

set_option maxHeartbeats 500000 in
/-- ECON Theorem 16.20. Whole-band ℓ¹ consistency of the sample
increment covariances in an estimated, bounded-in-probability direction. -/
theorem engleGranger_random_direction_lag_l1_consistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0))
    (c : ℕ → Ω → Fin m → ℝ) (hc : ∀ i, ADFBoundedInProb P (fun n ω => c n ω i)) :
    TendstoInMeasure P (fun n ω => ∑ h ∈ Finset.Icc (-(q n:ℤ)) (q n:ℤ),
      |engleGrangerDirectionLagError P u (c n ω) n ω h|) atTop (fun _ => 0) := by
  let S (n : ℕ) := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let Q (v : Fin m → ℝ) := engleGrangerDirectionLagError P u v
  let B (n : ℕ) (ω : Ω) (i j : Fin m) (h : ℤ) :=
    engleGrangerLagAverage (fun t ξ => (u t ξ).ofLp i) (fun t ξ => (u t ξ).ofLp j) n h.natAbs ω -
      ∫ ξ, (u 0 ξ).ofLp i*(u (h.natAbs:ℤ) ξ).ofLp j ∂P
  have hp1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hM.order])
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hM.order.le
  have hMix : Summable (fun h : ℕ => (Ch14.alphaMix P u h)^(1-2/r)) := by
    simpa only [stationaryMixingIncrements_alphaMix_eq hM] using hM.mixing
  have hMom (t : ℤ) (i : Fin m) : MemLp (fun ω => (u t ω).ofLp i) 2 P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (egLagVectorMemLp hM t)).mono_exponent hp2
  have hQ (v : Fin m → ℝ) (n : ℕ) (ω : Ω) : Q v n ω = engleGrangerQuadraticGram (B n ω) v := by
    funext h
    simpa only [Q,B,engleGrangerQuadraticGram,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      egMarkLag_expansion P u hMom v n ω h
  have hF (v : Fin m → ℝ) : TendstoInMeasure P (fun n ω => ∑ h ∈ S n, |Q v n ω h|) atTop (fun _ => 0) := by
    let L := egLagDirectionCLM v
    have hP : MemLp (fun ω => L (u 0 ω)) (ENNReal.ofReal r) P := L.comp_memLp' (egLagVectorMemLp hM 0)
    have h0 : (∫ ω, L (u 0 ω) ∂P) = 0 := by
      rw [L.integral_comp_comm ((egLagVectorMemLp hM 0).integrable hp1),hM.centered,map_zero]
    have H := engleGranger_scalar_lag_l1_consistent hM.measurable
      (stationaryMixingIncrements_strictlyStationary hM) hM.order hMix
      L.continuous.measurable hP h0 q hq hRate
    simpa only [L,egLagDirectionCLM_apply,Q,S,engleGrangerDirectionLagError,engleGrangerDirectionAutocovariance] using H
  exact engleGranger_quadratic_lag_band_l1_transfer S Q B hQ hF c hc

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem egLagColumnNorm_nonneg {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    0 ≤ engleGrangerLagColumnNorm A := by unfold engleGrangerLagColumnNorm; positivity

set_option maxHeartbeats 800000 in
/-- ECON Theorem 16.20. For an estimated direction, the exact (unpadded)
lag Gram of the recoded level series is consistent in induced ℓ¹ norm. -/
theorem engleGranger_random_direction_interior_lag_l1_consistent {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {Y u : VectorSeries Ω m} {r : ℝ} (hM : StationaryMixingIncrements P u r)
    (hΔ : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = u t ω)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0))
    (c : ℕ → Ω → Fin m → ℝ) (hc : ∀ i, ADFBoundedInProb P (fun n ω => c n ω i)) :
    TendstoInMeasure P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (fun t => engleGrangerDirection (c n ω) (Y t ω))
      engleGrangerLagColumnNorm ((n:ℝ)⁻¹ • (Aᵀ*A)-engleGrangerDirectionPopulationGram P u (q n) (c n ω)))
      atTop (fun _ => 0) := by
  let X₀ (a : Fin m) (n : ℕ) (ω : Ω) :=
    engleGrangerPaddedLagMatrix (engleGrangerPadSample (fun t => (u t ω).ofLp a) n) n (q n)
  let X (n : ℕ) (ω : Ω) := engleGrangerPaddedLagMatrix
    (engleGrangerPadSample (fun t => engleGrangerDirection (c n ω) (u t ω)) n) n (q n)
  let s (n : ℕ) := engleGrangerLagBoundary n (q n)
  let Z (n : ℕ) (ω : Ω) : Matrix (Fin (n+q n)) (Fin (q n)) ℝ :=
    fun i j => if i ∈ s n then 0 else X n ω i j
  let E (a : Fin m) (n : ℕ) (ω : Ω) := ((n:ℝ)⁻¹*(q n:ℝ)) *
    ∑ i ∈ s n, ∑ j, (X₀ a n ω i j)^2
  let K (n : ℕ) (ω : Ω) := ∑ a, (c n ω a)^2
  let Pop (n : ℕ) (ω : Ω) := engleGrangerDirectionPopulationGram P u (q n) (c n ω)
  have hK : ADFBoundedInProb P K := by
    apply adf_boundedInProb_sum
    intro i _
    simpa only [pow_two] using (hc i).mul (hc i)
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hM.order.le
  let C (a : Fin m) := ∫ ω, ((u 0 ω).ofLp a)^2 ∂P
  have hC (a : Fin m) : 0 ≤ C a := integral_nonneg fun _ => sq_nonneg _
  have hX₀ (a : Fin m) (t : ℤ) : MemLp (fun ω => (u t ω).ofLp a) 2 P ∧
      (∫ ω, ((u t ω).ofLp a)^2 ∂P) = C a := by
    have his := (Ch14.strictlyStationary_identDistrib hM.measurable
      (stationaryMixingIncrements_strictlyStationary hM) t).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable)
    refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (egLagVectorMemLp hM t)).mono_exponent hp2,?_⟩
    exact (his.comp (measurable_id.pow_const 2)).integral_eq
  have hXI (a : Fin m) (n : ℕ) (i : Fin (n+q n)) (j : Fin (q n)) :
      Integrable (fun ω => (X₀ a n ω i j)^2) P ∧ (∫ ω, (X₀ a n ω i j)^2 ∂P) ≤ C a := by
    let t : ℤ := (i.val:ℤ)-j.val
    by_cases ht : 0 ≤ t ∧ t < (n:ℤ)
    · have he (ω : Ω) : X₀ a n ω i j = (u t ω).ofLp a := ite_eq_left ht
      simp_rw [he]
      exact ⟨(hX₀ a t).1.integrable_sq,(hX₀ a t).2.le⟩
    · have he (ω : Ω) : X₀ a n ω i j = 0 := ite_eq_right ht
      simp_rw [he]
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),integral_zero] using
        ⟨integrable_const (μ := P) (0:ℝ),hC a⟩
  have hCard (n : ℕ) : ((s n).card:ℝ) ≤ 2*(q n:ℝ) := by
    exact_mod_cast engleGranger_lag_boundary_card_le n (q n)
  have hE (a : Fin m) : TendstoInMeasure P (E a) atTop (fun _ => 0) :=
    engleGranger_removed_row_energy_l1_tendsto (fun n => n+q n) q (X₀ a) s (hC a) hCard
      (fun n i j => (hXI a n i j).1) (fun n i j => (hXI a n i j).2) hRate
  have hErr := adf_tendstoInMeasure_zero_mul hK (adf_tendstoInMeasure_zero_sum Finset.univ E (fun a _ => hE a))
  have hFull := engleGranger_random_direction_lag_l1_consistent hM q hq hRate c hc
  let AErr (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((X n ω)ᵀ*X n ω)-Pop n ω
  let BErr (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((X n ω)ᵀ*X n ω-(Z n ω)ᵀ*Z n ω)
  have hPadded : TendstoInMeasure P (fun n ω => engleGrangerLagColumnNorm (AErr n ω)) atTop (fun _ => 0) := by
    refine adf_tendstoInMeasure_zero_of_abs_le hFull (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [abs_of_nonneg (egLagColumnNorm_nonneg _),abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    let U (t : ℤ) (ω' : Ω) := engleGrangerDirection (c n ω) (u t ω')
    have hA : AErr n ω = (fun i j => engleGrangerDirectionLagError P u (c n ω) n ω ((i.val:ℤ)-j.val)) := by
      dsimp only [AErr]
      rw [show (n:ℝ)⁻¹ • ((X n ω)ᵀ*X n ω) = _ from engleGranger_padded_lag_gram_eq_lag_average U n (q n) ω]
      rfl
    rw [hA]
    apply engleGranger_toeplitz_column_norm_le_band
    intro i j
    simp only [Finset.mem_Icc]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hBoundary : TendstoInMeasure P (fun n ω => engleGrangerLagColumnNorm (BErr n ω)) atTop (fun _ => 0) := by
    refine adf_tendstoInMeasure_zero_of_abs_le hErr (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    have hn : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hKn : 0 ≤ K n ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEn (a : Fin m) : 0 ≤ E a n ω := by
      unfold E
      exact mul_nonneg (mul_nonneg hn (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg (egLagColumnNorm_nonneg _),abs_of_nonneg (mul_nonneg hKn (Finset.sum_nonneg fun a _ => hEn a))]
    have hEntry (i : Fin (n+q n)) (j : Fin (q n)) : (X n ω i j)^2 ≤ K n ω*(∑ a, (X₀ a n ω i j)^2) := by
      let t : ℤ := (i.val:ℤ)-j.val
      by_cases ht : 0 ≤ t ∧ t < (n:ℤ)
      · have hX : X n ω i j = engleGrangerDirection (c n ω) (u t ω) := ite_eq_left ht
        have hXA (a : Fin m) : X₀ a n ω i j = (u t ω).ofLp a := ite_eq_left ht
        simp only [hX,hXA,engleGrangerDirection,K]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (c n ω) (u t ω).ofLp
      · have hX : X n ω i j = 0 := ite_eq_right ht
        rw [hX,zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact mul_nonneg hKn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let e := ∑ i ∈ s n, ∑ j, (X n ω i j)^2
    have hRaw : (∑ j, ∑ i, |((X n ω)ᵀ*X n ω-(Z n ω)ᵀ*Z n ω) i j|) ≤ (q n:ℝ)*e := by
      rw [Finset.sum_comm]
      exact engleGranger_gram_remove_rows_l1_bound (X n ω) (s n)
    have hBd : engleGrangerLagColumnNorm (BErr n ω) ≤ ((n:ℝ)⁻¹*(q n:ℝ))*e := calc
      _ ≤ ∑ j, ∑ i, |BErr n ω i j| := engleGranger_lag_column_norm_le_total _
      _ ≤ _ := by
        dsimp only [BErr]
        simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hn,← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hRaw hn).trans_eq (by simp only [mul_assoc])
    apply hBd.trans
    have hSum : e ≤ K n ω*(∑ a, ∑ i ∈ s n, ∑ j, (X₀ a n ω i j)^2) := calc
      _ ≤ ∑ i ∈ s n, ∑ j, K n ω*(∑ a, (X₀ a n ω i j)^2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEntry i j
      _ = _ := by
        simp only [← Finset.mul_sum]
        congr 1
        calc
          _ = ∑ i ∈ s n, ∑ a, ∑ j, (X₀ a n ω i j)^2 := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    exact (mul_le_mul_of_nonneg_left hSum (mul_nonneg hn (Nat.cast_nonneg _))).trans_eq (by
      simp only [E,← Finset.mul_sum]; ring)
  have hLimit := adf_tendstoInMeasure_zero_add hPadded hBoundary
  refine adf_tendstoInMeasure_zero_of_abs_le hLimit (Eventually.of_forall fun n => ?_)
  filter_upwards [ae_all_iff.mpr hΔ] with ω hω
  let A := adfLagMatrix (q n) (n-q n) (fun t => engleGrangerDirection (c n ω) (Y t ω))
  have hAr (t : ℤ) : engleGrangerDirection (c n ω) (Y t ω)-engleGrangerDirection (c n ω) (Y (t-1) ω) =
      engleGrangerDirection (c n ω) (u t ω) := by rw [← engleGranger_direction_sub,hω t]
  have hGram : (Z n ω)ᵀ*Z n ω = Aᵀ*A := engleGranger_interior_gram_eq_adf _ _ hAr
  have he : (n:ℝ)⁻¹ • (Aᵀ*A)-Pop n ω = AErr n ω + (-BErr n ω) := by
    dsimp only [AErr,BErr]
    rw [hGram,smul_sub]
    abel
  have hNeg : engleGrangerLagColumnNorm (-BErr n ω) = engleGrangerLagColumnNorm (BErr n ω) := by
    simp only [engleGrangerLagColumnNorm,Matrix.neg_apply,abs_neg]
  rw [abs_of_nonneg (egLagColumnNorm_nonneg _),abs_of_nonneg (add_nonneg (egLagColumnNorm_nonneg _)
    (egLagColumnNorm_nonneg _)),he]
  exact (engleGranger_lag_column_norm_add_le _ _).trans_eq (by rw [hNeg])

end Hansen_METRICS.Ch16
