import Hansen_METRICS.Ch16.EngleGrangerLagGramInterior
import Hansen_METRICS.Ch16.EngleGrangerDirectionTransfer
import Hansen_METRICS.Ch16.MixingCovariance
import Hansen_METRICS.Ch16.ADFLagMoments
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The scalar projection of a vector of increments
or levels onto a fixed finite coefficient vector. -/
def engleGrangerDirection {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, c i * x.ofLp i

theorem engleGranger_direction_sub {m : ℕ} (c : Fin m → ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    engleGrangerDirection c (x-y) = engleGrangerDirection c x - engleGrangerDirection c y := by
  simp only [engleGrangerDirection,WithLp.ofLp_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem engleGranger_direction_add {m : ℕ} (c : Fin m → ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    engleGrangerDirection c (x+y) = engleGrangerDirection c x + engleGrangerDirection c y := by
  simp only [engleGrangerDirection,WithLp.ofLp_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- ECON Theorem 16.20. The finite lag design acts linearly on the direction. -/
theorem engleGranger_direction_lag_design_eq {m q N : ℕ}
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (c : Fin m → ℝ) :
    adfLagMatrix q N (fun t => engleGrangerDirection c (Y t)) =
      ∑ j : Fin m, c j • adfLagMatrix q N (fun t => (Y t).ofLp j) := by
  ext i j
  simp only [adfLagMatrix,engleGrangerDirection,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    mul_sub,Finset.sum_sub_distrib]

/-- ECON Theorem 16.20. The population lag Gram in a direction is a
Toeplitz matrix with scalar autocovariances. -/
def engleGrangerDirectionPopulationGram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) (q : ℕ) (c : Fin m → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => ∫ ω, engleGrangerDirection c (u 0 ω) *
    engleGrangerDirection c (u (((i.val:ℤ)-j.val).natAbs:ℤ) ω) ∂P

/-- ECON Theorem 16.20. The signed sample-minus-population Gram in a
direction, before any fitted deterministic term is removed. -/
def engleGrangerDirectionGramError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (q n : ℕ) (c : Fin m → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  let A := adfLagMatrix q (n-q) (fun t => engleGrangerDirection c (Y t))
  (n:ℝ)⁻¹ • (Aᵀ * A) - engleGrangerDirectionPopulationGram P u q c

/-- ECON Theorem 16.20. The bilinear coefficient of the signed Gram
error for two component directions. Its symmetric part is identified by polarization. -/
def engleGrangerComponentGramError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (q n : ℕ) (a b : Fin m) : Matrix (Fin q) (Fin q) ℝ :=
  let A i := adfLagMatrix q (n-q) (fun t => (Y t).ofLp i)
  (n:ℝ)⁻¹ • ((A a)ᵀ * A b) -
    (show Matrix (Fin q) (Fin q) ℝ from fun i j => ∫ ω, (u 0 ω).ofLp a * (u (((i.val:ℤ)-j.val).natAbs:ℤ) ω).ofLp b ∂P)

theorem engleGranger_direction_gram_eq_component_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m : ℕ} (u : VectorSeries Ω m)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m))) (q n : ℕ) (c : Fin m → ℝ)
    (hMom : ∀ t i, MemLp (fun ω => (u t ω).ofLp i) 2 P) :
    engleGrangerDirectionGramError P u Y q n c =
      ∑ a, ∑ b, (c a*c b) • engleGrangerComponentGramError P u Y q n a b := by
  let A (a : Fin m) := adfLagMatrix q (n-q) (fun t => (Y t).ofLp a)
  let S (a b : Fin m) := (n:ℝ)⁻¹ • ((A a)ᵀ * A b)
  let G (a b : Fin m) : Matrix (Fin q) (Fin q) ℝ := fun i j =>
    ∫ ω, (u 0 ω).ofLp a * (u (((i.val:ℤ)-j.val).natAbs:ℤ) ω).ofLp b ∂P
  have hS : (n:ℝ)⁻¹ • ((∑ a, c a • A a)ᵀ * (∑ b, c b • A b)) =
      ∑ a, ∑ b, (c a*c b) • S a b := by
    simp only [S,Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
    nth_rw 1 [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show (n:ℝ)⁻¹*(c b*c a) = c a*c b*(n:ℝ)⁻¹ by ring]
  have hG : engleGrangerDirectionPopulationGram P u q c = ∑ a, ∑ b, (c a*c b) • G a b := by
    ext i j
    let h := (((i.val:ℤ)-j.val).natAbs:ℤ)
    let F (a b : Fin m) (ω : Ω) := (c a*c b) * ((u 0 ω).ofLp a * (u h ω).ofLp b)
    have hI (a b : Fin m) : Integrable (F a b) P := by
      have hMab : Integrable (fun ω => (u 0 ω).ofLp a * (u h ω).ofLp b) P :=
        (hMom 0 a).integrable_mul (hMom h b)
      exact hMab.const_mul _
    change (∫ ω, (∑ a, c a * (u 0 ω).ofLp a) * (∑ b, c b * (u h ω).ofLp b) ∂P) = _
    calc
      _ = ∫ ω, ∑ a, ∑ b, F a b ω ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => by
          change (∑ a, c a * (u 0 ω).ofLp a) * (∑ b, c b * (u h ω).ofLp b) = ∑ a, ∑ b, F a b ω
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          dsimp [F]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring)
      _ = ∑ a, ∑ b, ∫ ω, F a b ω ∂P := by
        rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hI a b))]
        exact Finset.sum_congr rfl (fun a _ => integral_finsetSum _ (fun b _ => hI a b))
      _ = _ := by
        simp only [Matrix.sum_apply,F,integral_const_mul]
        rfl
  unfold engleGrangerDirectionGramError
  dsimp only
  rw [engleGranger_direction_lag_design_eq]
  change (n:ℝ)⁻¹ • ((∑ a, c a • A a)ᵀ * (∑ b, c b • A b)) -
      engleGrangerDirectionPopulationGram P u q c = ∑ a, ∑ b, (c a*c b) • (S a b - G a b)
  rw [hS,hG]
  simp only [smul_sub,Finset.sum_sub_distrib]

end Hansen_METRICS.Ch16


noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

def engleGrangerCoordinateDirection {ι : Type*} [DecidableEq ι] (i : ι) (j : ι) : ℝ :=
  if j = i then 1 else 0

def engleGrangerQuadraticGram {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (B : ι → ι → V) (c : ι → ℝ) : V := ∑ i, ∑ j, (c i*c j) • B i j

private theorem engleGrangerQuadraticGram_basis {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (B : ι → ι → V) (i : ι) :
    engleGrangerQuadraticGram B (engleGrangerCoordinateDirection i) = B i i := by
  classical
  unfold engleGrangerQuadraticGram
  simp [engleGrangerCoordinateDirection,ite_smul]

private theorem engleGrangerQuadraticGram_basis_add {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (B : ι → ι → V) (i j : ι) :
    engleGrangerQuadraticGram B (engleGrangerCoordinateDirection i + engleGrangerCoordinateDirection j) = B i i+B i j+B j i+B j j := by
  classical
  unfold engleGrangerQuadraticGram
  simp [Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,engleGrangerCoordinateDirection,ite_smul]
  abel

/-- ECON Theorem 16.20. Recover a finite-dimensional quadratic readout
in an arbitrary direction from its values on basis vectors and their sums. -/
theorem engleGranger_quadratic_polarization {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (B : ι → ι → V) (c : ι → ℝ) :
    engleGrangerQuadraticGram B c = ∑ i, ∑ j, (c i*c j) •
      ((2:ℝ)⁻¹ • (engleGrangerQuadraticGram B (engleGrangerCoordinateDirection i + engleGrangerCoordinateDirection j) -
        engleGrangerQuadraticGram B (engleGrangerCoordinateDirection i) - engleGrangerQuadraticGram B (engleGrangerCoordinateDirection j))) := by
  simp_rw [engleGrangerQuadraticGram_basis,engleGrangerQuadraticGram_basis_add]
  have h (i j : ι) : B i i+B i j+B j i+B j j-B i i-B j j = B i j+B j i := by abel
  simp_rw [h]
  have hs : (∑ i, ∑ j, (c i*c j) • B j i) = engleGrangerQuadraticGram B c := by
    unfold engleGrangerQuadraticGram
    rw [Finset.sum_comm]
    simp only [mul_comm]
  calc
    _ = (2:ℝ)⁻¹ • (engleGrangerQuadraticGram B c + engleGrangerQuadraticGram B c) := by
      rw [← two_smul ℝ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
    _ = (2:ℝ)⁻¹ • (engleGrangerQuadraticGram B c + ∑ i, ∑ j, (c i*c j) • B j i) := by
      exact congrArg (fun x => (2:ℝ)⁻¹ • (engleGrangerQuadraticGram B c + x)) hs.symm
    _ = _ := by
      simp only [engleGrangerQuadraticGram,smul_add,Finset.smul_sum,Finset.sum_add_distrib,smul_smul,
        mul_comm (2:ℝ)⁻¹]
theorem engleGranger_quadratic_basis_values {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (B : ι → ι → V) (i j : ι) :
    (2:ℝ)⁻¹ • (engleGrangerQuadraticGram B (engleGrangerCoordinateDirection i + engleGrangerCoordinateDirection j) -
      engleGrangerQuadraticGram B (engleGrangerCoordinateDirection i) - engleGrangerQuadraticGram B (engleGrangerCoordinateDirection j)) = (2:ℝ)⁻¹ • (B i j+B j i) := by
  rw [engleGrangerQuadraticGram_basis,engleGrangerQuadraticGram_basis,engleGrangerQuadraticGram_basis_add]
  congr 1
  abel

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def egDirectionCLM {m : ℕ} (c : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := ∑ i, c i • EuclideanSpace.proj i

private theorem egDirectionCLM_apply {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    egDirectionCLM c x = engleGrangerDirection c x := by
  simp only [egDirectionCLM,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,engleGrangerDirection]
  rfl

private theorem egVectorMemLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (t : ℤ) :
    MemLp (u t) (ENNReal.ofReal r) P := by
  have hr : 0 < r := by linarith [hM.order]
  apply (integrable_norm_rpow_iff (hM.measurable t).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hr.le] using hM.moments t

/-- ECON Theorem 16.20. The fixed-direction ADF lag Gram comparison,
as a scalar readout of the original vector increment process. -/
theorem engleGranger_fixed_direction_gram_consistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {Y u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (hΔ : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = u t ω)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) (c : Fin m → ℝ) :
    TendstoInMeasure P (fun n ω => ‖engleGrangerDirectionGramError P u
      (fun t => Y t ω) (q n) n c‖) atTop (fun _ => 0) := by
  let L := egDirectionCLM c
  let Z (t : ℤ) (ω : Ω) := L (Y t ω)
  have hr1 : 1 < r := by linarith [hM.order]
  have hp1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr1.le
  have hMix : Summable (fun h : ℕ => (Ch14.alphaMix P u h)^(1-2/r)) := by
    simpa only [stationaryMixingIncrements_alphaMix_eq hM] using hM.mixing
  have hF : MemLp (fun ω => L (u 0 ω)) (ENNReal.ofReal r) P := L.comp_memLp' (egVectorMemLp hM 0)
  have h0 : (∫ ω, L (u 0 ω) ∂P) = 0 := by
    rw [L.integral_comp_comm ((egVectorMemLp hM 0).integrable hp1),hM.centered,map_zero]
  have hZ (t : ℤ) : ∀ᵐ ω ∂P, Z t ω-Z (t-1) ω = L (u t ω) := by
    filter_upwards [hΔ t] with ω hω
    exact (map_sub L _ _).symm.trans (congrArg L hω)
  have h := engleGranger_scalar_adf_lag_gram_consistent hM.measurable
    (stationaryMixingIncrements_strictlyStationary hM) hM.order hMix
    L.continuous.measurable hF h0 Z hZ q hq hRate
  simp only [Z,L,egDirectionCLM_apply] at h
  with_unfolding_all exact h

private theorem egPolarizedMatrix_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ → ℕ} (A B C : (n : ℕ) → Ω → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (hA : TendstoInMeasure P (fun n ω => ‖A n ω‖) atTop (fun _ => 0))
    (hB : TendstoInMeasure P (fun n ω => ‖B n ω‖) atTop (fun _ => 0))
    (hC : TendstoInMeasure P (fun n ω => ‖C n ω‖) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ‖(2:ℝ)⁻¹ • (A n ω - B n ω - C n ω)‖) atTop (fun _ => 0) := by
  have hSum := adf_tendstoInMeasure_zero_add (adf_tendstoInMeasure_zero_add hA hB) hC
  have h := adf_tendstoInMeasure_zero_mul (adf_boundedInProb_const (2:ℝ)⁻¹) hSum
  refine adf_tendstoInMeasure_zero_of_abs_le h (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
  let a := A n ω
  let b := B n ω
  let c := C n ω
  change |‖(2:ℝ)⁻¹ • (a-b-c)‖| ≤ |(2:ℝ)⁻¹ * (‖a‖+‖b‖+‖c‖)|
  rw [abs_of_nonneg (norm_nonneg _),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),
    abs_of_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg c)))]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le (a-b) c).trans (add_le_add (norm_sub_le a b) le_rfl)) (by norm_num)
set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.20. The lag Gram remains consistent when the
projection direction is estimated from the same observations. -/
theorem engleGranger_random_direction_gram_consistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {Y u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (hΔ : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = u t ω)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0))
    (c : ℕ → Ω → Fin m → ℝ) (hc : ∀ i, ADFBoundedInProb P (fun n ω => c n ω i)) :
    TendstoInMeasure P (fun n ω => ‖engleGrangerDirectionGramError P u
      (fun t => Y t ω) (q n) n (c n ω)‖) atTop (fun _ => 0) := by
  let D (v : Fin m → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin (q n)) (Fin (q n)) ℝ :=
    engleGrangerDirectionGramError P u (fun t => Y t ω) (q n) n v
  let e := @engleGrangerCoordinateDirection (Fin m) inferInstance
  let E (i j : Fin m) (n : ℕ) (ω : Ω) : Matrix (Fin (q n)) (Fin (q n)) ℝ :=
    (2:ℝ)⁻¹ • (D (e i+e j) n ω - D (e i) n ω - D (e j) n ω)
  have hD (v : Fin m → ℝ) : TendstoInMeasure P (fun n ω => ‖D v n ω‖) atTop (fun _ => 0) :=
    engleGranger_fixed_direction_gram_consistent hM hΔ q hq hRate v
  have hCoeff (i j : Fin m) : TendstoInMeasure P (fun n ω => ‖E i j n ω‖) atTop (fun _ => 0) :=
    egPolarizedMatrix_tendsto (D (e i+e j)) (D (e i)) (D (e j))
      (hD (e i+e j)) (hD (e i)) (hD (e j))
  have h := engleGranger_lag_gram_direction_transfer (P := P) (q := q) E (fun i n ω => c n ω i) hc hCoeff
  refine h.congr ?_ Filter.EventuallyEq.rfl
  intro n
  refine ae_of_all _ fun ω => ?_
  let B := engleGrangerComponentGramError P u (fun t => Y t ω) (q n) n
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hM.order.le
  have hMom (t : ℤ) (i : Fin m) : MemLp (fun ω => (u t ω).ofLp i) 2 P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (egVectorMemLp hM t)).mono_exponent hp2
  have hEq (v : Fin m → ℝ) : D v n ω = engleGrangerQuadraticGram B v :=
    engleGranger_direction_gram_eq_component_sum P u (fun t => Y t ω) (q n) n v hMom
  apply congrArg (fun (A : Matrix (Fin (q n)) (Fin (q n)) ℝ) => ‖A‖)
  change (∑ i, ∑ j, (c n ω i*c n ω j) • E i j n ω) = D (c n ω) n ω
  simp only [E,hEq]
  exact (engleGranger_quadratic_polarization B (c n ω)).symm

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem egDirection_pop_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : VectorSeries Ω m}
    (hMom : ∀ t i, MemLp (fun ω => (u t ω).ofLp i) 2 P) (c : Fin m → ℝ) (h : ℤ) :
    (∫ ω, engleGrangerDirection c (u 0 ω) * engleGrangerDirection c (u h ω) ∂P) =
      ∑ a, ∑ b, (c a*c b) * seriesLagCovariance P u (-h) a b := by
  let F (a b : Fin m) (ω : Ω) := (c a*c b) * ((u 0 ω).ofLp a * (u h ω).ofLp b)
  have hI (a b : Fin m) : Integrable (F a b) P := by
    have hMab : Integrable (fun ω => (u 0 ω).ofLp a * (u h ω).ofLp b) P :=
      (hMom 0 a).integrable_mul (hMom h b)
    exact hMab.const_mul _
  calc
    _ = ∫ ω, ∑ a, ∑ b, F a b ω ∂P := by
      apply integral_congr_ae
      refine ae_of_all _ (fun ω => ?_)
      change (∑ a, c a * (u 0 ω).ofLp a) * (∑ b, c b * (u h ω).ofLp b) = ∑ a, ∑ b, F a b ω
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      dsimp [F]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, ∫ ω, F a b ω ∂P := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hI a b))]
      exact Finset.sum_congr rfl (fun a _ => integral_finsetSum _ (fun b _ => hI a b))
    _ = _ := by simp only [F,integral_const_mul,seriesLagCovariance,neg_neg]

/-- ECON Theorem 16.20. The population lag Gram along a random
bounded-in-probability direction remains bounded in operator norm. -/
theorem engleGranger_direction_population_gram_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (q : ℕ → ℕ)
    (c : ℕ → Ω → Fin m → ℝ) (hc : ∀ i, ADFBoundedInProb P (fun n ω => c n ω i)) :
    ADFBoundedInProb P (fun n ω => ‖engleGrangerDirectionPopulationGram P u (q n) (c n ω)‖) := by
  let Γ (a b : Fin m) (h : ℤ) := |seriesLagCovariance P u (-(h.natAbs:ℤ)) a b|
  have hΓ (a b : Fin m) : Summable (Γ a b) := by
    have h := (stationaryMixingIncrements_endpoint hM).1 a b
    have h' : Summable (fun h : ℕ => |seriesLagCovariance P u (-(h:ℤ)) a b|) :=
      h.comp_injective (fun x y hn => by omega)
    apply Summable.of_nat_of_neg
    · simpa only [Γ,Int.natAbs_natCast] using h'
    · simpa only [Γ,Int.natAbs_neg,Int.natAbs_natCast] using h'
  let K (a b : Fin m) := ∑' h, Γ a b h
  have hK₀ (a b : Fin m) : 0 ≤ K a b := tsum_nonneg fun _ => abs_nonneg _
  let M (a b : Fin m) (n : ℕ) (ω : Ω) := |c n ω a| * |c n ω b| * K a b
  have hAbs (i : Fin m) : ADFBoundedInProb P (fun n ω => |c n ω i|) :=
    (hc i).mono (Eventually.of_forall fun _ => ae_of_all _ fun _ => (abs_abs _).le)
  have hBound (a b : Fin m) : ADFBoundedInProb P (M a b) :=
    ((hAbs a).mul (hAbs b)).mul (adf_boundedInProb_const (K a b))
  have hSum := adf_boundedInProb_sum (P:=P) Finset.univ
    (fun a n ω => ∑ b, M a b n ω)
    (fun a _ => adf_boundedInProb_sum Finset.univ (M a) (fun b _ => hBound a b))
  apply hSum.mono
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  let I := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let g (h : ℤ) := ∫ ω', engleGrangerDirection (c n ω) (u 0 ω') *
    engleGrangerDirection (c n ω) (u (h.natAbs:ℤ) ω') ∂P
  have hI (i j : Fin (q n)) : ((i.val:ℤ)-j.val) ∈ I := by
    simp only [I,Finset.mem_Icc]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hM.order.le
  have hMom (t : ℤ) (i : Fin m) : MemLp (fun ω => (u t ω).ofLp i) 2 P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (egVectorMemLp hM t)).mono_exponent hp2
  have h0 (a b : Fin m) : 0 ≤ M a b n ω :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hK₀ a b)
  rw [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h0 a b)]
  change ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from fun i j => g ((i.val:ℤ)-j.val))‖ ≤ _
  apply (engleGranger_toeplitz_norm_le_band g (q n) I hI).trans
  calc
    _ ≤ ∑ h ∈ I, ∑ a, ∑ b, |c n ω a| * |c n ω b| * Γ a b h := by
      apply Finset.sum_le_sum
      intro h _
      dsimp [g]
      rw [egDirection_pop_entry hMom]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      simpa only [abs_mul,Γ] using (Finset.abs_sum_le_sum_abs
        (fun b : Fin m => (c n ω a*c n ω b)*seriesLagCovariance P u (-(h.natAbs:ℤ)) a b) Finset.univ)
    _ = ∑ a, ∑ b, |c n ω a| * |c n ω b| * (∑ h ∈ I, Γ a b h) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left ((hΓ a b).sum_le_tsum I (fun _ _ => abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- ECON Theorem 16.20. The growing sample lag Gram in an estimated
bounded direction is itself bounded in probability. -/
theorem engleGranger_random_direction_sample_gram_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {Y u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (hΔ : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = u t ω)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0))
    (c : ℕ → Ω → Fin m → ℝ) (hc : ∀ i, ADFBoundedInProb P (fun n ω => c n ω i)) :
    ADFBoundedInProb P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (fun t => engleGrangerDirection (c n ω) (Y t ω))
      ‖(n:ℝ)⁻¹ • (Aᵀ * A)‖) := by
  have h := (adf_boundedInProb_of_zero (engleGranger_random_direction_gram_consistent
    hM hΔ q hq hRate c hc)).add (engleGranger_direction_population_gram_bounded hM q c hc)
  apply h.mono
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  let A := adfLagMatrix (q n) (n-q n) (fun t => engleGrangerDirection (c n ω) (Y t ω))
  let G := engleGrangerDirectionPopulationGram P u (q n) (c n ω)
  let Q := (n:ℝ)⁻¹ • (Aᵀ * A)
  change |‖Q‖| ≤ |‖Q-G‖+‖G‖|
  rw [abs_of_nonneg (norm_nonneg Q),abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hNorm := norm_add_le (Q-G) G
  rw [sub_add_cancel] at hNorm
  exact hNorm

end Hansen_METRICS.Ch16
