import Hansen_METRICS.Ch19.KernelWeakLaw

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Hansen_METRICS.Ch19

/-- ECON Theorem 19.1. Symmetry cancels the first kernel moment. -/
theorem kernel_first_moment {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    (∫ u, K u * u) = 0 := by
  have h := Measure.integral_comp_mul_left (fun u => K u * u) (-1)
  have hneg : (fun u => K ((-1) * u) * ((-1) * u)) = fun u => -(K u * u) := by
    funext u
    simp [hK.even u]
  change (∫ u, K ((-1) * u) * ((-1) * u)) = _ at h
  rw [hneg, integral_neg] at h
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  linarith

/-- ECON Theorem 19.8. Positive kernel powers times polynomials are measurable,
bounded and supported on the original kernel interval. -/
theorem kernel_bounds {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    {q : ℕ} (hq : 0 < q) (j : ℕ) :
    Measurable (fun u => K u ^ q * u ^ j) ∧
    (∀ u, r < |u| → K u ^ q * u ^ j = 0) ∧
    (∀ u, ‖K u ^ q * u ^ j‖ ≤ B ^ q * r ^ j) := by
  refine ⟨(hK.measurable.pow_const q).mul (measurable_id.pow_const j), ?_, ?_⟩
  · intro u hu
    simp [hK.support u hu, hq.ne']
  · intro u
    have hB : 0 ≤ B := (hK.nonnegative 0).trans (hK.bounded 0)
    by_cases hu : r < |u|
    · simp [hK.support u hu, hq.ne', mul_nonneg (pow_nonneg hB _) (pow_nonneg hK.radius_positive.le _)]
    · rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs (K u), abs_of_nonneg (hK.nonnegative u),
        Real.norm_eq_abs u]
      exact mul_le_mul (pow_le_pow_left₀ (hK.nonnegative u) (hK.bounded u) _)
        (pow_le_pow_left₀ (abs_nonneg u) (le_of_not_gt hu) _)
        (pow_nonneg (abs_nonneg u) _) (pow_nonneg hB _)

/-- ECON Theorem 19.1. The interior kernel moments of orders zero, one and two. -/
theorem kernel_normalized_moments {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    (∫ u, K u ^ 1 * u ^ 0) = 1 ∧
    (∫ u, K u ^ 1 * u ^ 1) = 0 ∧
    (∫ u, K u ^ 1 * u ^ 2) = 1 := by
  exact ⟨by simpa using hK.mass, by simpa using kernel_first_moment hK,
    by simpa only [pow_one, mul_comm] using hK.second_moment⟩

/-- ECON Theorem 19.8. Normalizing both kernel sums by the same nonzero factor
preserves the Nadaraya-Watson fit. -/
theorem nw_normalized_identity {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K : ℝ → ℝ) (x b : ℝ) (X Y : Fin n → ℝ) :
    nwFit K x b X Y =
      (a⁻¹ * ∑ i, K (kernelOffset x b (X i)) * Y i) /
        (a⁻¹ * ∑ i, K (kernelOffset x b (X i))) := by
  calc
    _ = (∑ i, K (kernelOffset x b (X i)) * Y i) / (∑ i, K (kernelOffset x b (X i))) := by
      simp_rw [nwFit, nwWeight, div_eq_mul_inv, mul_right_comm (K _), ← Finset.sum_mul]
    _ = _ := by
      simpa only [div_eq_mul_inv, mul_comm] using (div_div_div_cancel_right₀ ha
        (∑ i, K (kernelOffset x b (X i)) * Y i) (∑ i, K (kernelOffset x b (X i)))).symm

/-- ECON Theorem 19.8. The local linear fit expressed using normalized design
and response moments. -/
theorem ll_normalized_identity {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K : ℝ → ℝ) (x b : ℝ) (X Y : Fin n → ℝ) :
    let S : ℕ → ℝ := fun j => a⁻¹ * sampleDesignMoment K x b X j
    let T : ℕ → ℝ := fun j => a⁻¹ * ∑ i, K (kernelOffset x b (X i)) *
      kernelOffset x b (X i) ^ j * Y i
    llFit K x b X Y = (S 2 * T 0 - S 1 * T 1) / (S 0 * S 2 - S 1 ^ 2) := by
  dsimp
  let r := fun i => kernelOffset x b (X i)
  let F := fun i => K (r i)
  let S := sampleDesignMoment K x b X
  let T := fun (j : ℕ) => ∑ i, F i * r i ^ j * Y i
  have hD : (a⁻¹ * S 0) * (a⁻¹ * S 2) - (a⁻¹ * S 1) ^ 2 =
      (S 0 * S 2 - S 1 ^ 2) / a ^ 2 := by
    field_simp
  have hN : (a⁻¹ * S 2) * (a⁻¹ * T 0) - (a⁻¹ * S 1) * (a⁻¹ * T 1) =
      (S 2 * T 0 - S 1 * T 1) / a ^ 2 := by
    field_simp
  change llFit K x b X Y = ((a⁻¹ * S 2) * (a⁻¹ * T 0) - (a⁻¹ * S 1) * (a⁻¹ * T 1)) /
    ((a⁻¹ * S 0) * (a⁻¹ * S 2) - (a⁻¹ * S 1) ^ 2)
  rw [hN, hD, div_div_div_cancel_right₀ (pow_ne_zero _ ha)]
  change (∑ i, (F i * (S 2 - r i * S 1) / (S 0 * S 2 - S 1 ^ 2)) * Y i) = _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_zero, mul_one, pow_one]
  ring

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 19.8. Both Nadaraya-Watson and local linear regression are
consistent at an interior point with positive design density. -/
theorem theorem_19_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Zs : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {x r B : ℝ} {N : Set ℝ} {h : ℕ → ℝ}
    (hS : RegressionSample19 P Zs f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hK : Kernel19 K r B) :
    (TendstoInMeasure P (fun n ω => nwFit K x (h n) (fun i : Fin n => (Zs i ω).1)
      (fun i => (Zs i ω).2)) atTop (fun _ => m x)) ∧
    (TendstoInMeasure P (fun n ω => llFit K x (h n) (fun i : Fin n => (Zs i ω).1)
      (fun i => (Zs i ω).2)) atTop (fun _ => m x)) := by
  let S := fun j => normalizedKernelSum Zs h (fun n z => K ((z.1 - x) / h n) * ((z.1 - x) / h n) ^ j)
  let T := fun j => normalizedKernelSum Zs h (fun n z => K ((z.1 - x) / h n) *
    ((z.1 - x) / h n) ^ j * z.2)
  have hSm (j : ℕ) : TendstoInMeasure P (S j) atTop (fun _ => (∫ u, K u ^ 1 * u ^ j) * f x) := by
    obtain ⟨hm, hs, hb⟩ := kernel_bounds hK (by decide : 0 < 1) j
    simpa only [S, pow_one, mul_one] using designKernelSum_tendsto hS hA hm hK.radius_positive.le
      hs hb (measurable_const (a := (1 : ℝ))) continuousAt_const
  have hTm (j : ℕ) : TendstoInMeasure P (T j) atTop
      (fun _ => (∫ u, K u ^ 1 * u ^ j) * (f x * m x)) := by
    obtain ⟨hm, hs, hb⟩ := kernel_bounds hK (by decide : 0 < 1) j
    simpa only [T, pow_one] using responseKernelSum_tendsto hS hA hm hK.radius_positive.le hs hb
  obtain ⟨hi₀, hi₁, hi₂⟩ := kernel_normalized_moments hK
  have hs₀ := hSm 0
  have hs₁ := hSm 1
  have hs₂ := hSm 2
  have ht₀ := hTm 0
  have ht₁ := hTm 1
  rw [hi₀, one_mul] at hs₀ ht₀
  rw [hi₁, zero_mul] at hs₁ ht₁
  rw [hi₂, one_mul] at hs₂
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  constructor
  · have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (f x * m x, f x) :=
      continuousAt_fst.div continuousAt_snd hA.density_positive.ne'
    have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) (U := T 0) (V := S 0) ht₀ hs₀
    have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
    have hv : f x * m x / f x = m x := by field_simp [hA.density_positive.ne']
    refine hlim.congr' ?_ (Eventually.of_forall fun _ => hv)
    filter_upwards [hn] with n hn'
    refine Eventually.of_forall fun ω => ?_
    have ha := (mul_pos (Nat.cast_pos.mpr hn') (hA.bandwidth_positive n)).ne'
    simpa only [S, T, normalizedKernelSum, pow_zero, mul_one, kernelOffset] using
      (nw_normalized_identity ((n : ℝ) * h n) ha K x (h n)
        (fun i : Fin n => (Zs i ω).1) (fun i => (Zs i ω).2)).symm
  · let A := fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      (z.2.2.1 * z.2.2.2.1 - z.2.1 * z.2.2.2.2) / (z.1 * z.2.2.1 - z.2.1 ^ 2)
    have hden : f x * f x - (0 : ℝ) ^ 2 ≠ 0 := by
      simpa using mul_ne_zero hA.density_positive.ne' hA.density_positive.ne'
    have hc : ContinuousAt A (f x, 0, f x, f x * m x, 0) := by
      dsimp [A]
      exact (by fun_prop : ContinuousAt
        (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.2.2.1 * z.2.2.2.1 - z.2.1 * z.2.2.2.2)
        (f x, 0, f x, f x * m x, 0)).div (by fun_prop) hden
    have hp₁ := tendstoInMeasure_pair (E := ℝ) (F := ℝ) ht₀ ht₁
    have hp₂ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) hs₂ hp₁
    have hp₃ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ) hs₁ hp₂
    have hp₄ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ) hs₀ hp₃
    have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ × ℝ × ℝ) (F := ℝ) hp₄ hc
    have hv : A (f x, 0, f x, f x * m x, 0) = m x := by
      dsimp [A]
      simp only [zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      field_simp [hA.density_positive.ne']
    refine hlim.congr' ?_ (Eventually.of_forall fun _ => hv)
    filter_upwards [hn] with n hn'
    refine Eventually.of_forall fun ω => ?_
    have ha := (mul_pos (Nat.cast_pos.mpr hn') (hA.bandwidth_positive n)).ne'
    simpa only [A, S, T, normalizedKernelSum, sampleDesignMoment, kernelOffset] using
      (ll_normalized_identity ((n : ℝ) * h n) ha K x (h n)
        (fun i : Fin n => (Zs i ω).1) (fun i => (Zs i ω).2)).symm

private theorem nw_normalized_variance {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K : ℝ → ℝ) (x b : ℝ) (X : Fin n → ℝ) (v : ℝ → ℝ) :
    a * designWeightedVariance (nwWeight K x b X) X v =
      (a⁻¹ * ∑ i, (K (kernelOffset x b (X i))) ^ 2 * v (X i)) /
        (a⁻¹ * ∑ i, K (kernelOffset x b (X i))) ^ 2 := by
  let k := fun i => K (kernelOffset x b (X i))
  let s := ∑ i, k i
  let t := ∑ i, k i ^ 2 * v (X i)
  change a * (∑ i, (k i / s) ^ 2 * v (X i)) = (a⁻¹ * t) / (a⁻¹ * s) ^ 2
  have heq : (∑ i, (k i / s) ^ 2 * v (X i)) = t / s ^ 2 := by
    simp only [div_eq_mul_inv, t, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_pow, ← inv_pow]
    ring
  rw [heq]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp [hs, ha]

/-- ECON Theorem 19.2. The local linear conditional variance in terms of
normalized design moments and squared-kernel moments. -/
theorem ll_normalized_variance {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K : ℝ → ℝ) (x b : ℝ) (X : Fin n → ℝ) (v : ℝ → ℝ) :
    let S : ℕ → ℝ := fun j => a⁻¹ * sampleDesignMoment K x b X j
    let T : ℕ → ℝ := fun j => a⁻¹ * ∑ i, K (kernelOffset x b (X i)) ^ 2 *
      kernelOffset x b (X i) ^ j * v (X i)
    a * designWeightedVariance (llWeight K x b X) X v =
      (S 2 ^ 2 * T 0 - 2 * S 2 * S 1 * T 1 + S 1 ^ 2 * T 2) / (S 0 * S 2 - S 1 ^ 2) ^ 2 := by
  dsimp
  let r := fun i => kernelOffset x b (X i)
  let k := fun i => K (r i)
  let S := sampleDesignMoment K x b X
  let T := fun (j : ℕ) => ∑ i, k i ^ 2 * r i ^ j * v (X i)
  let D := S 0 * S 2 - S 1 ^ 2
  let A := S 2 ^ 2 * T 0 - 2 * S 2 * S 1 * T 1 + S 1 ^ 2 * T 2
  have hD : (a⁻¹ * S 0) * (a⁻¹ * S 2) - (a⁻¹ * S 1) ^ 2 = D / a ^ 2 := by
    dsimp [D]
    field_simp
  have hA : (a⁻¹ * S 2) ^ 2 * (a⁻¹ * T 0) - 2 * (a⁻¹ * S 2) * (a⁻¹ * S 1) * (a⁻¹ * T 1) +
      (a⁻¹ * S 1) ^ 2 * (a⁻¹ * T 2) = A / a ^ 3 := by
    dsimp only [A]
    field_simp
  change a * (∑ i, (k i * (S 2 - r i * S 1) / D) ^ 2 * v (X i)) =
    ((a⁻¹ * S 2) ^ 2 * (a⁻¹ * T 0) - 2 * (a⁻¹ * S 2) * (a⁻¹ * S 1) * (a⁻¹ * T 1) +
      (a⁻¹ * S 1) ^ 2 * (a⁻¹ * T 2)) / ((a⁻¹ * S 0) * (a⁻¹ * S 2) - (a⁻¹ * S 1) ^ 2) ^ 2
  rw [hA, hD]
  have heq : (∑ i, (k i * (S 2 - r i * S 1) / D) ^ 2 * v (X i)) = A / D ^ 2 := by
    dsimp only [A, T]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_pow, ← inv_pow]
    ring
  rw [heq]
  by_cases h : D = 0
  · simp [h]
  · field_simp [h, ha]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 19.2. The normalized conditional variances of the
Nadaraya-Watson and local linear fits have the same interior limit. -/
theorem theorem_19_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Zs : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {x r B : ℝ} {N : Set ℝ} {h : ℕ → ℝ}
    (hS : RegressionSample19 P Zs f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hK : Kernel19 K r B) :
    (TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * h n * designWeightedVariance
      (nwWeight K x (h n) (fun i : Fin n => (Zs i ω).1)) (fun i => (Zs i ω).1) σ₂)
      atTop (fun _ => kernelRoughness K * σ₂ x / f x)) ∧
    (TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * h n * designWeightedVariance
      (llWeight K x (h n) (fun i : Fin n => (Zs i ω).1)) (fun i => (Zs i ω).1) σ₂)
      atTop (fun _ => kernelRoughness K * σ₂ x / f x)) := by
  let S := fun j => normalizedKernelSum Zs h (fun n z => K ((z.1 - x) / h n) * ((z.1 - x) / h n) ^ j)
  let T := fun j => normalizedKernelSum Zs h (fun n z => K ((z.1 - x) / h n) ^ 2 *
    ((z.1 - x) / h n) ^ j * σ₂ z.1)
  have hSm (j : ℕ) : TendstoInMeasure P (S j) atTop (fun _ => (∫ u, K u ^ 1 * u ^ j) * f x) := by
    obtain ⟨hm, hs, hb⟩ := kernel_bounds hK (by decide : 0 < 1) j
    simpa only [S, pow_one, mul_one] using designKernelSum_tendsto hS hA hm hK.radius_positive.le
      hs hb (measurable_const (a := (1 : ℝ))) continuousAt_const
  let I := fun j : ℕ => (∫ u, K u ^ 2 * u ^ j) * (f x * σ₂ x)
  have hTm (j : ℕ) : TendstoInMeasure P (T j) atTop (fun _ => I j) := by
    obtain ⟨hm, hs, hb⟩ := kernel_bounds hK (by decide : 0 < 2) j
    exact designKernelSum_tendsto (G := fun u => K u ^ 2 * u ^ j) (g := σ₂)
      hS hA hm hK.radius_positive.le hs hb hS.variance_measurable
      (hA.variance_continuous.continuousAt (hA.neighborhood_open.mem_nhds hA.evaluation_mem))
  have hI : I 0 = kernelRoughness K * (f x * σ₂ x) := by simp [I, kernelRoughness]
  obtain ⟨hi₀, hi₁, hi₂⟩ := kernel_normalized_moments hK
  have hs₀ := hSm 0
  have hs₁ := hSm 1
  have hs₂ := hSm 2
  rw [hi₀, one_mul] at hs₀
  rw [hi₁, zero_mul] at hs₁
  rw [hi₂, one_mul] at hs₂
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  constructor
  · have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2 ^ 2) (I 0, f x) :=
      continuousAt_fst.div (continuousAt_snd.pow 2) (pow_ne_zero _ hA.density_positive.ne')
    have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) (hTm 0) hs₀
    have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
    have hv : I 0 / f x ^ 2 = kernelRoughness K * σ₂ x / f x := by
      rw [hI]
      field_simp [hA.density_positive.ne']
    refine hlim.congr' ?_ (Eventually.of_forall fun _ => hv)
    filter_upwards [hn] with n hn'
    refine Eventually.of_forall fun ω => ?_
    have ha := (mul_pos (Nat.cast_pos.mpr hn') (hA.bandwidth_positive n)).ne'
    simpa only [S, T, normalizedKernelSum, pow_zero, mul_one, kernelOffset] using
      (nw_normalized_variance ((n : ℝ) * h n) ha K x (h n)
        (fun i : Fin n => (Zs i ω).1) σ₂).symm
  · let A := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      (z.2.2.1 ^ 2 * z.2.2.2.1 - 2 * z.2.2.1 * z.2.1 * z.2.2.2.2.1 +
        z.2.1 ^ 2 * z.2.2.2.2.2) / (z.1 * z.2.2.1 - z.2.1 ^ 2) ^ 2
    have hden : (f x * f x - (0 : ℝ) ^ 2) ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 (mul_ne_zero hA.density_positive.ne' hA.density_positive.ne')
    have hc : ContinuousAt A (f x, 0, f x, I 0, I 1, I 2) := by
      dsimp [A]
      exact (by fun_prop : ContinuousAt
        (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
          z.2.2.1 ^ 2 * z.2.2.2.1 - 2 * z.2.2.1 * z.2.1 * z.2.2.2.2.1 +
            z.2.1 ^ 2 * z.2.2.2.2.2)
        (f x, 0, f x, I 0, I 1, I 2)).div (by fun_prop) hden
    have hp₁ := tendstoInMeasure_pair (E := ℝ) (F := ℝ) (hTm 1) (hTm 2)
    have hp₂ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) (hTm 0) hp₁
    have hp₃ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ) hs₂ hp₂
    have hp₄ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ) hs₁ hp₃
    have hp₅ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ × ℝ) hs₀ hp₄
    have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (F := ℝ) hp₅ hc
    have hv : A (f x, 0, f x, I 0, I 1, I 2) = kernelRoughness K * σ₂ x / f x := by
      dsimp only [A]
      simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [hI]
      field_simp [hA.density_positive.ne']
    refine hlim.congr' ?_ (Eventually.of_forall fun _ => hv)
    filter_upwards [hn] with n hn'
    refine Eventually.of_forall fun ω => ?_
    have ha := (mul_pos (Nat.cast_pos.mpr hn') (hA.bandwidth_positive n)).ne'
    simpa only [A, S, T, normalizedKernelSum, sampleDesignMoment, kernelOffset] using
      (ll_normalized_variance ((n : ℝ) * h n) ha K x (h n)
        (fun i : Fin n => (Zs i ω).1) σ₂).symm

end Hansen_METRICS.Ch19
