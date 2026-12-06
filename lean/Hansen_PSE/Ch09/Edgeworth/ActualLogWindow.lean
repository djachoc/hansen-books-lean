import Hansen_PSE.Ch09.Edgeworth.ActualSignedEvents
import Hansen_PSE.Ch09.Edgeworth.SmoothedLocalization

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory StatLean.HypothesisTesting
open scoped Topology InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The polynomial-Gaussian signed comparator has o(n⁻¹) absolute
mass outside the logarithmic boundary window, uniformly along the
sample-size normalization. -/
theorem edgeworth_hermite_comparator_log_tail
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ z in {z : EuclideanSpace ℝ ι | R n ≤ ‖z‖},
        |edgeworthHermiteComparator μ (Real.sqrt (n : ℝ))⁻¹ z|) atTop (𝓝 0) := by
  intro R
  obtain ⟨C,hC,p,hB⟩ := edgeworth_hermite_comparator_uniform_envelope μ
  have hP := edgeworth_integrable_polynomial_gaussian_radial
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (by norm_num : 0 < (1/2 : ℝ)) p
  have hTail := edgeworth_polynomial_gaussian_tail_rate
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (by norm_num : 0 < (1/2 : ℝ)) p
  have hT : Tendsto (fun n : ℕ => C*((n : ℝ) *
      ∫ z in {z : EuclideanSpace ℝ ι | R n ≤ ‖z‖},
        (1+‖z‖)^p*Real.exp (-(1/2 : ℝ)*‖z‖^2))) atTop (𝓝 0) := by
    dsimp only at hTail
    rw [show (4 : ℝ)/(1/2) = 8 by norm_num] at hTail
    simpa only [R,mul_zero] using hTail.const_mul C
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hT
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₁ : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hN
  have hh : |(Real.sqrt (n : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hs₁
  have hG : Integrable (fun z => |edgeworthHermiteComparator μ (Real.sqrt (n : ℝ))⁻¹ z|) := by
    simpa only [Real.norm_eq_abs] using (edgeworth_hermite_comparator_integrable μ _).norm
  have hMSet : MeasurableSet {z : EuclideanSpace ℝ ι | R n ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have hBound := setIntegral_mono_on hG.integrableOn (hP.const_mul C).integrableOn hMSet
    (fun z _ => hB _ hh z)
  rw [integral_const_mul] at hBound
  exact (mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg n)).trans_eq (by ring)

/-- PSE Theorem 9.11. A uniform signed-measure approximation implies the actual smoothed
normalized sum lies inside the same logarithmic window, up to o(n⁻¹)
probability. -/
theorem edgeworth_smoothed_sum_log_window
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hInd : iIndepFun X P) (hId : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hMom : ∀ j ≤ 4, Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖^j) (P.map (X 0)))
    (hLp₃ : MemLp id 3 (P.map (X 0)))
    (hI₁ : ∀ t : EuclideanSpace ℝ ι, Integrable (fun x => ⟪t,x⟫_ℝ) (P.map (X 0)))
    (hMean : ∀ t : EuclideanSpace ℝ ι, (∫ x, ⟪t,x⟫_ℝ ∂(P.map (X 0))) = 0)
    (hI₂ : ∀ t v : EuclideanSpace ℝ ι,
      Integrable (fun x => ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ) (P.map (X 0)))
    (hIso : ∀ t v : EuclideanSpace ℝ ι,
      (∫ x, ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ ∂(P.map (X 0))) = ⟪t,v⟫_ℝ)
    (hCramer : VecCramerCondition (P.map (X 0))) :
    let T := fun n : ℕ => P.map (fun x => ∑ i ∈ Finset.range n,
      edgeworthClippedNormalizedRow n (X i x))
    let b := fun n : ℕ => (edgeworthSmoothingBandwidth n)^2/2
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    Tendsto (fun n : ℕ => (n : ℝ)*(T n ∗ edgeworthGaussianSmoothingLaw (b n)).real
      {z : EuclideanSpace ℝ ι | R n ≤ ‖z‖}) atTop (𝓝 0) := by
  intro T b R
  let μ := P.map (X 0)
  let S := fun n : ℕ => {z : EuclideanSpace ℝ ι | R n ≤ ‖z‖}
  let g := fun n => edgeworthHermiteComparator μ (Real.sqrt (n : ℝ))⁻¹
  obtain ⟨e,he,hEvent⟩ := edgeworth_smoothed_sum_uniform_signed_events hInd hId
    hMom hLp₃ hI₁ hMean hI₂ hIso hCramer
  have hTail := edgeworth_hermite_comparator_log_tail μ
  apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) _
    (by simpa only [add_zero] using he.add hTail)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hS : MeasurableSet (S n) := measurableSet_le measurable_const measurable_norm
  have h := hEvent n hn (S n) hS
  have hUp : (T n ∗ edgeworthGaussianSmoothingLaw (b n)).real (S n) ≤ e n+
      ∫ z in S n, |g n z| := by
    have hG := (edgeworth_hermite_comparator_integrable μ (Real.sqrt (n : ℝ))⁻¹).integrableOn (s := S n)
    have habs : (∫ z in S n, g n z) ≤ ∫ z in S n, |g n z| := by
      apply integral_mono_ae hG
      · simpa only [Real.norm_eq_abs] using hG.norm
      · exact Eventually.of_forall fun _ => le_abs_self _
    change |(T n ∗ edgeworthGaussianSmoothingLaw (b n)).real (S n) - (∫ z in S n, g n z)| ≤ e n at h
    linarith [(abs_le.mp h).2]
  exact (mul_le_mul_of_nonneg_left hUp (Nat.cast_nonneg n)).trans_eq (by ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
