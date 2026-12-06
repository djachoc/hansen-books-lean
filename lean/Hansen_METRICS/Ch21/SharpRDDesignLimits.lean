import Hansen_METRICS.Ch21.SharpRDDesign

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch21

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). Normalized one-sided design moment, with an optional design multiplier. -/
def rdSampleMoment {Ω : Type*} (X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (right : Bool) (c : ℝ)
    (h : ℕ → ℝ) (q j : ℕ) (g : ℝ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Ch19.normalizedKernelSum X h (fun n v =>
    signedKernel K right (Ch19.kernelOffset c (h n) v) ^ q *
      Ch19.kernelOffset c (h n) v ^ j * g v) n ω

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). The deterministic limit of a one-sided design moment. -/
def rdMomentLimit (K : ℝ → ℝ) (right : Bool) (q j : ℕ) (f g : ℝ) : ℝ :=
  rdSign right ^ j * rdHalfMoment K q j * (f * g)

theorem rd_measurable_sampleMoment {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) {K : ℝ → ℝ} (right : Bool) {c : ℝ} {h : ℕ → ℝ}
    (hK : Measurable (signedKernel K right)) (q j : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (n : ℕ) : Measurable (rdSampleMoment X K right c h q j g n) := by
  unfold rdSampleMoment Ch19.normalizedKernelSum
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  have hu : Measurable (fun ω => Ch19.kernelOffset c (h n) (X i ω)) :=
    ((hX i).sub_const _).div_const _
  exact (((hK.comp hu).pow_const _).mul (hu.pow_const _)).mul (hg.comp (hX i))

theorem rd_sample_moment_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hInd : iIndepFun X P)
    (hID : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c δ : ℝ} (hδ : 0 < δ) (right : Bool) {f g K : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfc : ContinuousWithinAt f (rdClosedSide right c δ) c) (hf₀ : 0 < f c)
    (hgc : ContinuousWithinAt g (rdClosedSide right c δ) c)
    (hdensity : (P.map (X 0)).restrict (rdSide right c δ) =
      (volume.withDensity fun v => ENNReal.ofReal (f v)).restrict (rdSide right c δ))
    {a B : ℝ} (ha : 0 ≤ a) (hKm : Measurable K) (hKb : ∀ u, ‖K u‖ ≤ B)
    (hKs : ∀ u, a < |u| → K u = 0) {q : ℕ} (hq : 0 < q) (j : ℕ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h₀ : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun (n : ℕ) => (n : ℝ) * h n) atTop atTop) :
    TendstoInMeasure P (rdSampleMoment X K right c h q j g) atTop
      (fun _ => rdMomentLimit K right q j (f c) (g c)) := by
  obtain ⟨hK₁, hK₂, hK₃⟩ := rd_signed_kernel_bounds hKm hKb hKs right
  obtain ⟨hG₁, hG₂, hG₃⟩ := rd_weighted_moment_bounds hK₁ ha hK₃ hK₂ hq j
  have hLocal : ∀ᶠ n in atTop, ∀ u, (signedKernel K right u ^ q * u ^ j) ≠ 0 →
      c + u * h n ∈ rdSide right c δ ∩ rdClosedSide right c δ :=
    (rd_offset_side (K := K) ha hδ hh h₀ hKs right).mono fun n hn u hu =>
      hn u (fun hz => hu (by simp [hz, hq.ne']))
  unfold rdSampleMoment
  simpa only [rdMomentLimit, Ch19.kernelOffset, max_eq_left hf₀.le,
    rd_signed_moment hq j right] using rd_kernel_sum_limit hX hInd hID
      (rd_measurable_side right c δ) hf hg hG₁ hdensity ha hG₃ hG₂ hfc hgc hh h₀ hnh hLocal

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). Determinant of the normalized one-sided moment system. -/
def rdMomentDet (s₀ s₁ s₂ : ℝ) : ℝ := s₀ * s₂ - s₁ ^ 2

theorem rd_moment_det_limit (K : ℝ → ℝ) (right : Bool) (f : ℝ) :
    rdMomentDet (rdMomentLimit K right 1 0 f 1) (rdMomentLimit K right 1 1 f 1)
      (rdMomentLimit K right 1 2 f 1) = f ^ 2 * rdHalfDet K := by
  cases right <;> simp [rdMomentDet, rdMomentLimit, rdHalfDet, rdSign] <;> ring

theorem rd_localGram_moment_det {Ω : Type*} (X : ℕ → Ω → ℝ) (K : ℝ → ℝ)
    (right : Bool) (c : ℝ) (h : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    (localGram (fun i => X i ω) K c (h n) n right).det =
      rdMomentDet (rdSampleMoment X K right c h 1 0 (fun _ => 1) n ω)
        (rdSampleMoment X K right c h 1 1 (fun _ => 1) n ω)
        (rdSampleMoment X K right c h 1 2 (fun _ => 1) n ω) := by
  rw [rd_gram_det]
  simp [rdMomentDet, rdSampleMoment, Ch19.normalizedKernelSum, Ch19.sampleDesignMoment]

theorem rd_tendsto_gram_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Bool → ℕ → Ω → ℝ} (hDm : ∀ right n, Measurable (D right n))
    {d : Bool → ℝ} (hd : ∀ right, 0 < d right)
    (hD : ∀ right, TendstoInMeasure P (D right) atTop (fun _ => d right)) :
    Tendsto (fun n => P.real {ω | 0 < D true n ω ∧ 0 < D false n ω}) atTop (𝓝 1) := by
  have hb (right : Bool) : Tendsto (fun n => P {ω | D right n ω ≤ 0}) atTop (𝓝 0) := by
    have h := tendstoInMeasure_iff_norm.mp (hD right) (d right) (hd right)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    have he : D right n ω - d right ≤ 0 := by linarith [show D right n ω ≤ 0 from hω, hd right]
    change d right ≤ ‖D right n ω - d right‖
    rw [Real.norm_eq_abs, abs_of_nonpos he]
    linarith [show D right n ω ≤ 0 from hω]
  let G := fun n => {ω | 0 < D true n ω ∧ 0 < D false n ω}
  have hGm n : MeasurableSet (G n) :=
    (measurableSet_lt measurable_const (hDm true n)).inter (measurableSet_lt measurable_const (hDm false n))
  have hb' : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0) := by
    have h := (hb true).add (hb false)
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => ?_)
    have heq : (G n)ᶜ = {ω | D true n ω ≤ 0} ∪ {ω | D false n ω ≤ 0} := by
      ext ω
      change (¬(0 < D true n ω ∧ 0 < D false n ω)) ↔ D true n ω ≤ 0 ∨ D false n ω ≤ 0
      rw [not_and_or, not_lt, not_lt]
    rw [heq]
    exact measure_union_le _ _
  have hp : Tendsto (fun n => (P (G n)ᶜ).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ (fun n : ℕ => P (G n)ᶜ)) atTop (𝓝 0)
    have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hb'
    rwa [ENNReal.toReal_zero] at h
  have hcomp n : P.real (G n) = 1 - (P (G n)ᶜ).toReal := by
    change P.real (G n) = 1 - P.real (G n)ᶜ
    have hc := measureReal_add_measureReal_compl (μ := P) (hGm n)
    simp only [probReal_univ] at hc
    linarith
  simpa only [G, sub_zero] using (tendsto_const_nhds.sub hp).congr' (Eventually.of_forall fun n => (hcomp n).symm)

private theorem rd_scaled_bias_identity {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K m q : ℝ → ℝ) (c h d : ℝ) (hh : h ≠ 0) (X : Fin n → ℝ)
    (hrep : ∀ v, m v - m c = d * (v-c) + (v-c)^2 * q v) :
    let S := fun j => a⁻¹ * Ch19.sampleDesignMoment K c h X j
    let T := fun j => a⁻¹ * ∑ i, K (Ch19.kernelOffset c h (X i)) *
      Ch19.kernelOffset c h (X i) ^ j * q (X i)
    S 0 * S 2 - S 1 ^ 2 ≠ 0 →
    (Ch19.designWeightedMean (Ch19.llWeight K c h X) X m - m c) / h ^ 2 =
      (S 2 * T 2 - S 1 * T 3) / (S 0 * S 2 - S 1 ^ 2) := by
  intro S T hD
  let r := fun i => Ch19.kernelOffset c h (X i)
  let U := fun (j : ℕ) => a⁻¹ * ∑ i, K (r i) * r i ^ j * m (X i)
  have hU (j : ℕ) : U j = m c * S j + d * h * S (j + 1) + h ^ 2 * T (j + 2) := by
    dsimp only [U, S, T, Ch19.sampleDesignMoment]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : X i - c = r i * h := by
      dsimp [r, Ch19.kernelOffset]
      rw [div_mul_cancel₀ _ hh]
    have hm : m (X i) = m c + d * (r i * h) + (r i * h)^2 * q (X i) := by
      have heq := hrep (X i)
      rw [hr] at heq
      linarith
    rw [hm]
    simp only [pow_add]
    ring
  have hfit : Ch19.designWeightedMean (Ch19.llWeight K c h X) X m =
      (S 2 * U 0 - S 1 * U 1) / (S 0 * S 2 - S 1 ^ 2) :=
    Ch19.ll_normalized_identity a ha K c h X (m ∘ X)
  rw [hfit, hU 0, hU 1]
  norm_num only [Nat.reduceAdd]
  have hnum : S 2 * (m c * S 0 + d * h * S 1 + h ^ 2 * T 2) -
      S 1 * (m c * S 1 + d * h * S 2 + h ^ 2 * T 3) =
      m c * (S 0 * S 2 - S 1 ^ 2) + h ^ 2 * (S 2 * T 2 - S 1 * T 3) := by ring
  rw [hnum, add_div, mul_div_cancel_right₀ _ hD, add_sub_cancel_left, mul_div_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hh)]

set_option maxHeartbeats 1000000 in
theorem rd_bias_from_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {K m q : ℝ → ℝ} {c d f : ℝ}
    (right : Bool) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hrep : ∀ v, m v - m c = d * (v-c) + (v-c)^2 * q v)
    (hs : ∀ j, TendstoInMeasure P (rdSampleMoment X K right c h 1 j (fun _ => 1)) atTop
      (fun _ => rdMomentLimit K right 1 j f 1))
    (ht : ∀ j, TendstoInMeasure P (rdSampleMoment X K right c h 1 j q) atTop
      (fun _ => rdMomentLimit K right 1 j f (q c)))
    (hf : 0 < f) (hd : 0 < rdHalfDet K)
    (hcurv : curvatureConstant K =
      (rdHalfMoment K 1 2 ^ 2 - rdHalfMoment K 1 1 * rdHalfMoment K 1 3) / rdHalfDet K) :
    TendstoInMeasure P (fun n ω =>
      (Ch19.designWeightedMean (Ch19.llWeight (signedKernel K right) c (h n)
        (fun i : Fin n => X i ω)) (fun i => X i ω) m - m c -
          h n ^ 2 * curvatureConstant K * q c) / h n ^ 2) atTop (fun _ => 0) := by
  let s := fun j => rdMomentLimit K right 1 j f 1
  let t := fun j => rdMomentLimit K right 1 j f (q c)
  have hden : s 0 * s 2 - s 1 ^ 2 = f ^ 2 * rdHalfDet K :=
    rd_moment_det_limit K right f
  have hden' : s 0 * s 2 - s 1 ^ 2 ≠ 0 := by rw [hden]; positivity
  have hco : (s 2 * t 2 - s 1 * t 3) / (s 0 * s 2 - s 1 ^ 2) =
      curvatureConstant K * q c := by
    rw [hden, hcurv]
    have hnum : s 2 * t 2 - s 1 * t 3 = f ^ 2 *
        (rdHalfMoment K 1 2 ^ 2 - rdHalfMoment K 1 1 * rdHalfMoment K 1 3) * q c := by
      cases right <;> simp [s, t, rdMomentLimit, rdSign] <;> ring
    rw [hnum]
    field_simp
  let b := curvatureConstant K * q c
  let U := fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    (z.2.2.1 * z.2.2.2.1 - z.2.1 * z.2.2.2.2) / (z.1 * z.2.2.1 - z.2.1 ^ 2) - b
  have hU : ContinuousAt U (s 0, s 1, s 2, t 2, t 3) := by
    dsimp [U]
    exact ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      z.2.2.1 * z.2.2.2.1 - z.2.1 * z.2.2.2.2) (s 0, s 1, s 2, t 2, t 3)).div
      (by fun_prop) hden').sub continuousAt_const
  have hP1 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ) (ht 2) (ht 3)
  have hP2 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) (hs 2) hP1
  have hP3 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ) (hs 1) hP2
  have hP4 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ) (hs 0) hP3
  have hlim := Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ × ℝ × ℝ) (F := ℝ) hP4 hU
  have hU₀ : U (s 0, s 1, s 2, t 2, t 3) = 0 := by dsimp only [U, b]; rw [hco, sub_self]
  rw [hU₀] at hlim
  let D := fun z : ℝ × ℝ × ℝ => z.1 * z.2.2 - z.2.1 ^ 2
  have hD : ContinuousAt D (s 0, s 1, s 2) := by dsimp [D]; fun_prop
  have hP := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) (hs 0)
    (Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ) (hs 1) (hs 2))
  have hDlim := Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) hP hD
  let S := fun j => rdSampleMoment X K right c h 1 j (fun _ => 1)
  let T := fun j => rdSampleMoment X K right c h 1 j q
  let d₀ := s 0 * s 2 - s 1 ^ 2
  let bad := fun n => {ω | D (S 0 n ω, S 1 n ω, S 2 n ω) = 0}
  have hRare : Tendsto (fun n => P (bad n)) atTop (𝓝 0) := by
    have h := tendstoInMeasure_iff_norm.mp hDlim |d₀| (abs_pos.mpr hden')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    have hz : D (S 0 n ω, S 1 n ω, S 2 n ω) = 0 := hω
    change |d₀| ≤ ‖D (S 0 n ω, S 1 n ω, S 2 n ω) - d₀‖
    simp [hz]
  refine Ch19.adopt_on_large_event hlim hRare ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine Eventually.of_forall fun ω hω => ?_
  have ha : ((n : ℝ) * h n) ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hh n)).ne'
  let X₀ := fun i : Fin n => X i ω
  have hSD : S 0 n ω * S 2 n ω - S 1 n ω ^ 2 ≠ 0 := hω
  have hAlgebra := rd_scaled_bias_identity _ ha (signedKernel K right) m q c (h n) d (hh n).ne' X₀ hrep
  have hAlgebra' :
      (Ch19.designWeightedMean (Ch19.llWeight (signedKernel K right) c (h n) X₀) X₀ m - m c) /
        h n ^ 2 = (S 2 n ω * T 2 n ω - S 1 n ω * T 3 n ω) /
          (S 0 n ω * S 2 n ω - S 1 n ω ^ 2) := by
    simpa only [X₀, S, T, rdSampleMoment, Ch19.normalizedKernelSum, Ch19.sampleDesignMoment,
      pow_one, mul_one] using hAlgebra (by
        simpa only [X₀, S, rdSampleMoment, Ch19.normalizedKernelSum, Ch19.sampleDesignMoment,
          pow_one, mul_one] using hSD)
  change U (S 0 n ω, S 1 n ω, S 2 n ω, T 2 n ω, T 3 n ω) = _
  dsimp only [U, Prod.fst, Prod.snd, b]
  rw [← hAlgebra']
  field_simp [(hh n).ne']
  rfl

set_option maxHeartbeats 1000000 in
theorem rd_variance_from_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {K variance : ℝ → ℝ} {c f : ℝ}
    (right : Bool) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hs : ∀ j, TendstoInMeasure P (rdSampleMoment X K right c h 1 j (fun _ => 1)) atTop
      (fun _ => rdMomentLimit K right 1 j f 1))
    (ht : ∀ j, TendstoInMeasure P (rdSampleMoment X K right c h 2 j variance) atTop
      (fun _ => rdMomentLimit K right 2 j f (variance c)))
    (hf : 0 < f) (hd : 0 < rdHalfDet K)
    (hvar : let ν := rdHalfMoment K 1
      let V := rdHalfMoment K 2
      varianceConstant K =
        (ν 2 ^ 2 * V 0 - 2 * ν 2 * ν 1 * V 1 + ν 1 ^ 2 * V 2) / rdHalfDet K ^ 2) :
    TendstoInMeasure P (fun (n : ℕ) ω => ((n : ℝ) * h n) *
      Ch19.designWeightedVariance (Ch19.llWeight (signedKernel K right) c (h n)
        (fun i : Fin n => X i ω)) (fun i => X i ω) variance) atTop
      (fun _ => varianceConstant K * (variance c / f)) := by
  let s := fun j => rdMomentLimit K right 1 j f 1
  let t := fun j => rdMomentLimit K right 2 j f (variance c)
  have hden : s 0 * s 2 - s 1 ^ 2 = f ^ 2 * rdHalfDet K :=
    rd_moment_det_limit K right f
  have hden' : s 0 * s 2 - s 1 ^ 2 ≠ 0 := by rw [hden]; positivity
  let N := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    z.2.2.1 ^ 2 * z.2.2.2.1 - 2 * z.2.2.1 * z.2.1 * z.2.2.2.2.1 +
      z.2.1 ^ 2 * z.2.2.2.2.2
  let D := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (z.1 * z.2.2.1 - z.2.1 ^ 2) ^ 2
  let U := fun z => N z / D z
  have hU : ContinuousAt U (s 0, s 1, s 2, t 0, t 1, t 2) := by
    have hN : Continuous N := by dsimp only [N]; fun_prop
    have hD : Continuous D := by dsimp only [D]; fun_prop
    exact hN.continuousAt.div hD.continuousAt (pow_ne_zero _ hden')
  have hP1 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ) (ht 1) (ht 2)
  have hP2 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) (ht 0) hP1
  have hP3 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ) (hs 2) hP2
  have hP4 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ) (hs 1) hP3
  have hP5 := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ × ℝ) (hs 0) hP4
  have hlim := Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (F := ℝ) hP5 hU
  have hval : U (s 0, s 1, s 2, t 0, t 1, t 2) =
      varianceConstant K * (variance c / f) := by
    dsimp only [U, N, D, Prod.fst, Prod.snd]
    rw [hden, hvar]
    let ν := rdHalfMoment K 1
    let V := rdHalfMoment K 2
    have hnum : s 2 ^ 2 * t 0 - 2 * s 2 * s 1 * t 1 + s 1 ^ 2 * t 2 =
        f^3 * (ν 2^2 * V 0 - 2 * ν 2 * ν 1 * V 1 + ν 1^2 * V 2) * variance c := by
      cases right <;> simp [s, t, ν, V, rdMomentLimit, rdSign] <;> ring
    rw [hnum]
    field_simp
    ring
  rw [hval] at hlim
  refine Ch19.adopt_on_large_event hlim (bad := fun _ => ∅) (by simp) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine Eventually.of_forall fun ω _ => ?_
  have ha : (n : ℝ) * h n ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hh n)).ne'
  simpa only [U, N, D, rdSampleMoment, Ch19.normalizedKernelSum, Ch19.sampleDesignMoment,
    pow_one, mul_one] using
    (Ch19.ll_normalized_variance _ ha (signedKernel K right) c (h n)
      (fun i : Fin n => X i ω) variance).symm

end Hansen_METRICS.Ch21
