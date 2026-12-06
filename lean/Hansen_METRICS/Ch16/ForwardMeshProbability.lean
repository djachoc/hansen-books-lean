import Hansen_METRICS.Ch16.ForwardMesh
import Hansen_METRICS.Ch16.PredictableForwardBounds
import Hansen_METRICS.Ch16.ContinuousLimitModulus

/-! Approximation of predictable forward sums by finite meshes. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 2500000 in
/-- The coordinatewise error of a coarse predictable forward sum is bounded
by the integrand modulus and the truncated martingale probability bound. -/
theorem forwardMesh_coordinate_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℕ}
    (F : Filtration ℤ mΩ) (e : VectorSeries Ω b)
    (hAd : Adapted F e) (hMom : ∀ t, MemLp (e t) 2 P)
    (hZero : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0)
    {C : ℝ} (hCov : ∀ t, (∫ ω, ‖e t ω‖^2 ∂P) ≤ C)
    (X : VectorSeries Ω a) (hX : Adapted F X)
    (u : Fin a) (v : Fin b) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {ε A δ : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hWidth : 1/(k:ℝ)+1/(n:ℝ) < δ) :
    P {ω | ε ≤ |unitForwardSum n (seriesStepPath n (fun t => X t ω))
        (normalizedPartialSumPath e n ω) u v -
      unitForwardSum k (seriesStepPath n (fun t => X t ω))
        (normalizedPartialSumPath e n ω) u v|} ≤
      P {ω | ∃ s t : UnitTime, dist s t < δ ∧ ∃ i : Fin a,
        A < |seriesStepPath n (fun r => X r ω) (s,i) -
          seriesStepPath n (fun r => X r ω) (t,i)|} + ENNReal.ofReal (C*A^2/ε^2) := by
  let G : Filtration ℕ mΩ := ⟨fun i => F (i : ℤ),
    fun _ _ h => F.mono (Int.ofNat_le.mpr h), fun i => F.le (i : ℤ)⟩
  let x (i : ℕ) (ω : Ω) := (e ((i : ℤ)+1) ω).ofLp v
  let c (i : ℕ) (ω : Ω) := (X i ω).ofLp u - (X (forwardMeshLeft n k i) ω).ofLp u
  let B := EuclideanSpace.proj (𝕜 := ℝ) v
  have hxAd (i : ℕ) : StronglyMeasurable[G (i+1)] (x i) := by
    have h := hAd ((i : ℤ)+1)
    change Measurable[G (i+1)] (e ((i : ℤ)+1)) at h
    let _ : MeasurableSpace Ω := G (i+1)
    exact (B.continuous.measurable.comp h).stronglyMeasurable
  have hxMom (i : ℕ) : MemLp (x i) 2 P := B.comp_memLp' (hMom ((i : ℤ)+1))
  have hxZero (i : ℕ) : P[x i | G i] =ᵐ[P] 0 := by
    have hEq : P[e ((i : ℤ)+1) | G i] =ᵐ[P] 0 := by
      simpa only [G, add_sub_cancel_right] using hZero ((i : ℤ)+1)
    have h := (B.comp_condExp_comm (m := G i)
      ((hMom ((i : ℤ)+1)).integrable (by norm_num))).symm
    refine h.trans ?_
    filter_upwards [hEq] with ω hω
    change B ((P[e ((i : ℤ)+1) | G i]) ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  have hxCov (i : ℕ) : (∫ ω, (x i ω)^2 ∂P) ≤ C := by
    apply (integral_mono_ae (hxMom i).integrable_sq (hMom ((i:ℤ)+1)).integrable_norm_pow'
      (Eventually.of_forall fun ω => ?_)).trans (hCov ((i:ℤ)+1))
    change (x i ω)^2 ≤ ‖e ((i:ℤ)+1) ω‖^2
    rw [← sq_abs (x i ω)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [Real.norm_eq_abs, x] using PiLp.norm_apply_le (e ((i:ℤ)+1) ω) v
  have hcAd (i : ℕ) : StronglyMeasurable[G i] (c i) := by
    have h₁ : Measurable[G i] (X (i : ℤ)) := hX (i : ℤ)
    have h₂ : Measurable[G i] (X (forwardMeshLeft n k i : ℤ)) :=
      (hX (forwardMeshLeft n k i : ℤ)).mono
        (F.mono (Int.ofNat_le.mpr (forwardMeshLeft_le n k i))) le_rfl
    let _ : MeasurableSpace Ω := G i
    let L := EuclideanSpace.proj (𝕜 := ℝ) u
    exact ((L.continuous.measurable.comp h₁).sub (L.continuous.measurable.comp h₂)).stronglyMeasurable
  have hEq (ω : Ω) : unitForwardSum n (seriesStepPath n (fun t => X t ω))
        (normalizedPartialSumPath e n ω) u v -
      unitForwardSum k (seriesStepPath n (fun t => X t ω))
        (normalizedPartialSumPath e n ω) u v =
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, c i ω * x i ω := by
    rw [unitForwardSum_sample, unitForwardSum_coarse_sample X e n hk]
    change (Real.sqrt n)⁻¹ * (∑ i : Fin n, (X i.val ω).ofLp u * x i.val ω) -
      (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, (X (forwardMeshLeft n k i) ω).ofLp u * x i ω) = _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (X i ω).ofLp u * x i ω), ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [c, sub_mul]
  simp_rw [hEq]
  apply (predictable_forward_remainder_probability hxAd hxMom hxZero hcAd hA hxCov hε hn).trans
  refine add_le_add (measure_mono ?_) le_rfl
  rintro ω ⟨i, hi, hbad⟩
  let s : Fin (n+1) := ⟨i, hi.trans (Nat.lt_succ_self n)⟩
  let t : Fin (n+1) := ⟨forwardMeshLeft n k i, (forwardMeshLeft_le n k i).trans_lt s.isLt⟩
  refine ⟨unitTimeGrid n s, unitTimeGrid n t, ?_, u, ?_⟩
  · change dist ((i : ℝ)/n) ((forwardMeshLeft n k i : ℝ)/n) < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (forwardMeshLeft_le n k i)) (Nat.cast_nonneg n)))]
    exact (forwardMeshLeft_time_gap hk hi).trans hWidth
  · simpa only [seriesStepPath, seriesGridIndex_unitTimeGrid, s, t, c] using hbad

end Hansen_METRICS.Ch16
