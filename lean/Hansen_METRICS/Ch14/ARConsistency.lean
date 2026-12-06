import Hansen_METRICS.Ch14.ErgodicAverages
import Hansen_METRICS.Ch14.ProjectionIdentification
import Hansen_METRICS.Ch07.ConsistencyAndCLT

/-! # ECON Chapter 14: Consistency of Autoregressive Least Squares -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open Hansen_PSE.Common
open scoped Matrix Matrix.Norms.Frobenius ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Hansen_METRICS.Ch14

set_option maxHeartbeats 800000 in
private lemma history_sample_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hErg : ErgodicProcess P Y) (φ : (ℕ → ℝ) → ℝ) (hφ : Measurable φ)
    (hInt : Integrable (fun ω => φ (fun j : ℕ => Y (0 - j) ω)) P) :
    let Z := fun t ω => φ (fun j : ℕ => Y (t - j) ω)
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z (i : ℤ) ω)
      atTop (fun _ => ∫ ω, Z 0 ω ∂P) := by
  intro Z
  have hZ (t : ℤ) : Measurable (Z t) :=
    hφ.comp (measurable_pi_iff.mpr fun j => hY (t - j))
  exact tendstoInMeasure_of_tendsto_ae (fun n =>
    ((Finset.measurable_sum (Finset.range n) fun (i : ℕ) _ => hZ (i : ℤ)).const_mul
      ((n : ℝ)⁻¹)).aestronglyMeasurable)
    (ergodicSampleMean_ae hZ (theorem_14_5 hY hErg hφ) hInt)

private def arHistoryVector (p : ℕ) (v : ℕ → ℝ) : EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => v ((j : ℕ) + 1))

private lemma measurable_arHistoryVector (p : ℕ) : Measurable (arHistoryVector p) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · exact measurable_const
  · exact measurable_pi_apply _

set_option maxHeartbeats 800000 in
/-- ECON Theorem 14.29.
For a stationary ergodic series with finite second moments and positive
linear innovation variance, the autoregressive least-squares coefficient
and mean squared residual converge in probability to their population values. -/
theorem theorem_14_29 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hErg : ErgodicProcess P Y) (hInnov : PositiveLinearInnovations P Y) (p : ℕ) :
    let X := fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p (i : ℤ) ω)
    let y := fun i : ℕ => Y (i : ℤ)
    TendstoInMeasure P (Ch07.sampleGram X) atTop (fun _ => Ch07.popGram P (X 0)) ∧
    TendstoInMeasure P (fun n ω => (Ch07.sampleGram X n ω)⁻¹) atTop
      (fun _ => (Ch07.popGram P (X 0))⁻¹) ∧
    TendstoInMeasure P (Ch07.olsEstimator y X) atTop (fun _ => Ch07.projCoef P (y 0) (X 0)) ∧
    TendstoInMeasure P (Ch07.sigmaHatSq y X) atTop (fun _ => Ch07.popErrorVar P (y 0) (X 0)) := by
  intro X y
  let d := p + 1
  let β := Ch07.projCoef P (y 0) (X 0)
  let φ := arHistoryVector p
  have hφ := measurable_arHistoryVector p
  have hX (i : ℕ) (ω : Ω) : X i ω = φ (fun j : ℕ => Y ((i : ℤ) - (j : ℤ)) ω) := by
    rfl
  have hxC (j : Fin d) : MemLp (fun ω => X 0 ω j) 2 P := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact memLp_const 1
    · exact hY.memLp _
  have hxL : MemLp (X 0) 2 P := (memLp_piLp_iff (p := 2)).mpr hxC
  have hyL : MemLp (y 0) 2 P := hY.memLp 0
  have hPos : (Ch07.popGram P (X 0)).PosDef := (theorem_14_27 hY hInnov p 0).1
  have hMean (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Measurable g)
      (hgi : Integrable (fun ω => g (y 0 ω, X 0 ω)) P) :
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, g (y i ω, X i ω)) atTop (fun _ => ∫ ω, g (y 0 ω, X 0 ω) ∂P) := by
    let ψ := fun v : ℕ → ℝ => g (v 0, φ v)
    have hψ : Measurable ψ := hg.comp ((measurable_pi_apply 0).prodMk hφ)
    simpa only [ψ, hX, y, Int.natCast_zero, sub_zero] using
      (history_sample_mean hY.measurable hErg ψ hψ
        (by simpa only [ψ, hX, y, Int.natCast_zero, sub_zero] using hgi))
  have hGram : TendstoInMeasure P (Ch07.sampleGram X) atTop (fun _ => Ch07.popGram P (X 0)) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => z.2 a * z.2 b
    have hg : Measurable g := ((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul
      ((PiLp.continuous_apply 2 _ b).comp continuous_snd).measurable
    simpa [g, Ch07.sampleGram, Ch07.popGram, Matrix.sum_apply] using
      hMean g hg ((hxC a).integrable_mul (hxC b))
  have hCross : TendstoInMeasure P (Ch07.sampleCross X y) atTop (fun _ => Ch07.popCross P (X 0) (y 0)) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => z.1 * z.2 a
    have hg : Measurable g := measurable_fst.mul ((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable
    simpa [g, Ch07.sampleCross, Ch07.popCross, PiLp.smul_apply, mul_comm] using
      hMean g hg (hyL.integrable_mul (hxC a))
  have hInv : TendstoInMeasure P (fun n ω => (Ch07.sampleGram X n ω)⁻¹) atTop
      (fun _ => (Ch07.popGram P (X 0))⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv) (c := Ch07.popGram P (X 0))
      (Ch07.continuousAt_inv_of_posDef hPos) hGram
  let mulMap := fun m : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) =>
    WithLp.toLp 2 (m.1 *ᵥ m.2.ofLp)
  have hMul : Continuous mulMap :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hβ : TendstoInMeasure P (Ch07.olsEstimator y X) atTop (fun _ => β) :=
    tendstoInMeasure_comp_continuousAt_const (h := mulMap)
      (Z := fun n ω => ((Ch07.sampleGram X n ω)⁻¹, Ch07.sampleCross X y n ω))
      (c := ((Ch07.popGram P (X 0))⁻¹, Ch07.popCross P (X 0) (y 0))) hMul.continuousAt
      (tendstoInMeasure_prodMk_const (X := fun n ω => (Ch07.sampleGram X n ω)⁻¹)
        (Y := Ch07.sampleCross X y) (c₁ := (Ch07.popGram P (X 0))⁻¹)
        (c₂ := Ch07.popCross P (X 0) (y 0)) hInv hCross)
  refine ⟨hGram, hInv, hβ, ?_⟩
  let e := fun (i : ℕ) ω => y i ω - ⟪X i ω, β⟫
  let q := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (e i ω) ^ 2
  let B := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((e i ω) ^ 2 + ‖X i ω‖ ^ 2)
  let Δ := fun n ω => ‖Ch07.olsEstimator y X n ω - β‖
  have heL : MemLp (e 0) 2 P := hyL.sub (hxL.inner_const β)
  have hq : TendstoInMeasure P q atTop (fun _ => Ch07.popErrorVar P (y 0) (X 0)) := by
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun v => (v.1 - ⟪v.2, β⟫) ^ 2
    have hg : Continuous g := (continuous_fst.sub (continuous_snd.inner continuous_const)).pow 2
    exact hMean g hg.measurable heL.integrable_sq
  have hB : TendstoInMeasure P B atTop (fun _ => ∫ ω, (e 0 ω) ^ 2 + ‖X 0 ω‖ ^ 2 ∂P) := by
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun v => (v.1 - ⟪v.2, β⟫) ^ 2 + ‖v.2‖ ^ 2
    have hg : Continuous g := ((continuous_fst.sub (continuous_snd.inner continuous_const)).pow 2).add
      (continuous_snd.norm.pow 2)
    exact hMean g hg.measurable (heL.integrable_sq.add hxL.norm.integrable_sq)
  have hΔ : TendstoInMeasure P Δ atTop (fun _ => 0) := by
    have hC : Continuous (fun b : EuclideanSpace ℝ (Fin d) => ‖b - β‖) :=
      (continuous_id.sub continuous_const).norm
    simpa using tendstoInMeasure_comp_continuousAt_const (Z := Ch07.olsEstimator y X)
      (c := β) hC.continuousAt hβ
  let bound := fun n ω => (Δ n ω + Δ n ω ^ 2) * B n ω
  have hBound : TendstoInMeasure P bound atTop (fun _ => 0) := by
    let f : ℝ × ℝ → ℝ := fun v => (v.1 + v.1 ^ 2) * v.2
    have hf : Continuous f := (continuous_fst.add (continuous_fst.pow 2)).mul continuous_snd
    simpa [f] using tendstoInMeasure_comp_continuousAt_const (h := f)
      (Z := fun n ω => (Δ n ω, B n ω))
      (c := (0, ∫ ω, (e 0 ω) ^ 2 + ‖X 0 ω‖ ^ 2 ∂P)) hf.continuousAt
      (tendstoInMeasure_prodMk_const (c₁ := 0) (c₂ := ∫ ω, (e 0 ω) ^ 2 + ‖X 0 ω‖ ^ 2 ∂P) hΔ hB)
  have hPoint (n : ℕ) (ω : Ω) :
      |Ch07.sigmaHatSq y X n ω - q n ω| ≤ bound n ω := by
    have hSingle (i : ℕ) :
        |(Ch07.olsResidual y X n i ω) ^ 2 - (e i ω) ^ 2| ≤
          (Δ n ω + Δ n ω ^ 2) * ((e i ω) ^ 2 + ‖X i ω‖ ^ 2) := by
      let D := ⟪X i ω, Ch07.olsEstimator y X n ω - β⟫
      have hD : |D| ≤ ‖X i ω‖ * Δ n ω := abs_real_inner_le_norm _ _
      have hEq : Ch07.olsResidual y X n i ω = e i ω - D := by
        simp [Ch07.olsResidual, e, D, inner_sub_right]
      rw [hEq, show (e i ω - D) ^ 2 - (e i ω) ^ 2 = D ^ 2 - 2 * (e i ω * D) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg D), abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      have hDSq : D ^ 2 ≤ ‖X i ω‖ ^ 2 * Δ n ω ^ 2 := by
        rw [← mul_pow, ← sq_abs D]
        exact pow_le_pow_left₀ (abs_nonneg _) hD _
      have hCrossBound : 2 * (|e i ω| * |D|) ≤ Δ n ω * ((e i ω) ^ 2 + ‖X i ω‖ ^ 2) := by
        have hE : 2 * |e i ω| * ‖X i ω‖ ≤ (e i ω) ^ 2 + ‖X i ω‖ ^ 2 := by
          nlinarith only [sq_nonneg (|e i ω| - ‖X i ω‖), sq_abs (e i ω)]
        calc 2 * (|e i ω| * |D|) ≤ 2 * (|e i ω| * (‖X i ω‖ * Δ n ω)) := by
              gcongr
          _ = (2 * |e i ω| * ‖X i ω‖) * Δ n ω := by ring
          _ ≤ _ := by rw [mul_comm (Δ n ω)]; exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)
      nlinarith only [hDSq, hCrossBound, mul_nonneg (sq_nonneg (Δ n ω)) (sq_nonneg (e i ω))]
    unfold Ch07.sigmaHatSq q bound B
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
      mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hSingle i))
      (by positivity)
  have hChange : TendstoInMeasure P (fun n ω => Ch07.sigmaHatSq y X n ω - q n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hBound ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hBound ε hε)
      (Eventually.of_forall fun _ => zero_le) ?_
    refine Eventually.of_forall fun n => measure_mono fun ω hω => ?_
    change ε ≤ ‖bound n ω - 0‖
    rw [sub_zero, Real.norm_eq_abs]
    exact le_trans (by simpa [Real.norm_eq_abs] using hω)
      ((hPoint n ω).trans (le_abs_self _))
  let g : ℝ × ℝ → ℝ := fun v => v.1 + v.2
  have hg : Continuous g := continuous_fst.add continuous_snd
  simpa [g] using tendstoInMeasure_comp_continuousAt_const (h := g)
    (Z := fun n ω => (Ch07.sigmaHatSq y X n ω - q n ω, q n ω))
    (c := (0, Ch07.popErrorVar P (y 0) (X 0))) hg.continuousAt
    (tendstoInMeasure_prodMk_const (c₁ := 0) (c₂ := Ch07.popErrorVar P (y 0) (X 0)) hChange hq)

end Hansen_METRICS.Ch14
