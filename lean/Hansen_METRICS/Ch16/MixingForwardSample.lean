import Hansen_METRICS.Ch16.MixingMartingaleApproximation
import Hansen_METRICS.Ch16.StochasticForwardLimit
import Hansen_METRICS.Ch16.MixingFunctionalLimit

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.7. The discrete left-endpoint forward product. -/
def mixingForwardProduct {Ω : Type*} {m : ℕ} (z : VectorSeries Ω m) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (n : ℝ)⁻¹ * ∑ t : Fin n,
    (vectorPartialSum z t.val ω).ofLp i * (z ((t.val : ℤ)+1) ω).ofLp j

private theorem mixingForward_partialSum_coord {Ω : Type*} {m : ℕ} (z : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) (i : Fin m) :
    (vectorPartialSum z n ω).ofLp i =
      ∑ t ∈ Finset.range n, mixingCoordinate z i ((t:ℤ)+1) ω := by
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ t : Fin n, z ((t.val:ℤ)+1) ω) = _
  rw [map_sum]
  exact Fin.sum_univ_eq_sum_range (fun t : ℕ => mixingCoordinate z i ((t:ℤ)+1) ω) n

/-- ECON Theorem 16.7. Martingale and original partial sums differ by the
endpoint values of the transfer, even with a transfer in L¹ only. -/
theorem mixingMartingale_partialSum_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (z : VectorSeries Ω m) (n : ℕ) (ω : Ω) (i : Fin m) :
    (vectorPartialSum (mixingMartingaleIncrement P z) n ω).ofLp i =
      (vectorPartialSum z n ω).ofLp i +
        (mixingTransferCoord P z i (n : ℤ) ω - mixingTransferCoord P z i 0 ω) := by
  rw [mixingForward_partialSum_coord,mixingForward_partialSum_coord]
  let F (t : ℕ) := mixingTransferCoord P z i (t:ℤ) ω
  have he (t : ℕ) : mixingCoordinate (mixingMartingaleIncrement P z) i ((t:ℤ)+1) ω =
      mixingCoordinate z i ((t:ℤ)+1) ω + (F (t+1)-F t) := by
    dsimp [mixingCoordinate,mixingMartingaleIncrement,mixingTransfer,F]
    rw [add_sub_cancel_right]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub F]
  rfl

private theorem mixingForward_integrator_sample {Ω : Type*} {m : ℕ}
    (z d : VectorSeries Ω m) (n : ℕ) (ω : Ω) (i j : Fin m) :
    unitForwardSum n (normalizedPartialSumPath z n ω) (normalizedPartialSumPath d n ω) i j =
      (n : ℝ)⁻¹ * ∑ t : Fin n,
       (vectorPartialSum z t.val ω).ofLp i * (d ((t.val:ℤ)+1) ω).ofLp j := by
  let x (t : ℤ) (ω : Ω) := (Real.sqrt n)⁻¹ • vectorPartialSum z t.toNat ω
  have hPath : normalizedPartialSumPath z n ω =
      seriesStepPath n (fun t => x (t:ℤ) ω) := rfl
  rw [hPath,unitForwardSum_sample x d n ω]
  change (Real.sqrt n)⁻¹ * (∑ t : Fin n, ((Real.sqrt n)⁻¹ *
       (vectorPartialSum z t.val ω).ofLp i) * (d ((t.val:ℤ)+1) ω).ofLp j) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- ECON Theorem 16.7. Replacing only the integrator by its martingale
part introduces the contemporary transfer average and one terminal product. -/
theorem mixingForwardProduct_coboundary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (z : VectorSeries Ω m) (n : ℕ) (ω : Ω) :
    let fine := unitForwardSum n (normalizedPartialSumPath z n ω)
      (normalizedPartialSumPath (mixingMartingaleIncrement P z) n ω)
    let middle : Matrix (Fin m) (Fin m) ℝ := fun i j => (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, mixingCoordinate z i ((t:ℤ)+1) ω *
        mixingTransferCoord P z j ((t:ℤ)+1) ω
    let bound : Matrix (Fin m) (Fin m) ℝ := fun i j => ((Real.sqrt n)⁻¹ *
      (vectorPartialSum z n ω).ofLp i) * ((Real.sqrt n)⁻¹ * mixingTransferCoord P z j (n:ℤ) ω)
    mixingForwardProduct z n ω = fine + middle - bound := by
  intro fine middle bound
  ext i j
  change mixingForwardProduct z n ω i j = fine i j+middle i j-bound i j
  unfold fine mixingForwardProduct
  rw [mixingForward_integrator_sample z (mixingMartingaleIncrement P z) n ω i j]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
      (vectorPartialSum z t ω).ofLp i * (z ((t:ℤ)+1) ω).ofLp j),
    Fin.sum_univ_eq_sum_range (fun t : ℕ => (vectorPartialSum z t ω).ofLp i *
      (mixingMartingaleIncrement P z ((t:ℤ)+1) ω).ofLp j)]
  let W (t : ℕ) := mixingTransferCoord P z j (t:ℤ) ω
  let S (t : ℕ) := (vectorPartialSum z t ω).ofLp i
  let U (k : Fin m) (t : ℕ) := mixingCoordinate z k ((t:ℤ)+1) ω
  have hS (t : ℕ) : S (t+1) = S t + U i t := by
    simp only [S,U,mixingForward_partialSum_coord,Finset.sum_range_succ]
  have hStep (t : ℕ) : S t * (mixingMartingaleIncrement P z ((t:ℤ)+1) ω).ofLp j =
      S t * U j t + ((S (t+1)*W (t+1) - S t*W t) - U i t*W (t+1)) := by
    rw [hS]
    change S t * (U j t + mixingTransferCoord P z j ((t:ℤ)+1) ω -
      mixingTransferCoord P z j (((t:ℤ)+1)-1) ω) = _
    rw [add_sub_cancel_right]
    dsimp [W]
    ring
  have hSum : (∑ t ∈ Finset.range n, S t * (mixingMartingaleIncrement P z ((t:ℤ)+1) ω).ofLp j) =
      (∑ t ∈ Finset.range n, S t * U j t) +
      (S n*W n - S 0*W 0 - ∑ t ∈ Finset.range n, U i t*W (t+1)) := by
    simp_rw [hStep]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_range_sub (fun t => S t*W t)]
  have h0 : S 0 = 0 := by simp [S,vectorPartialSum]
  have hN : bound i j = (n : ℝ)⁻¹ * (S n*W n) := by
    change ((Real.sqrt n)⁻¹ * S n) * ((Real.sqrt n)⁻¹ * W n) = _
    calc
      _ = ((Real.sqrt n)⁻¹)^2 * (S n * W n) := by ring
      _ = _ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  change (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, S t * U j t =
    (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, S t * (mixingMartingaleIncrement P z ((t:ℤ)+1) ω).ofLp j) +
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, U i t * W (t+1)) - bound i j
  rw [hSum,h0,hN]
  change (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, S t * U j t =
    (n : ℝ)⁻¹ * ((∑ t ∈ Finset.range n, S t * U j t) +
      (S n*W n - 0*W 0 - ∑ t ∈ Finset.range n, U i t*W (t+1))) +
      (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, U i t*W (t+1)) -
      (n : ℝ)⁻¹ * (S n*W n)
  ring

/-- ECON Theorem 16.7. The martingale-integrator fine mesh is uniformly
approximable by its own coarse predictable sums. -/
theorem mixingMartingale_forwardApprox {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P z r) {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw (seriesLongRunCovariance P z) ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath z) ν) :
    let X := normalizedPartialSumPath z
    let W := normalizedPartialSumPath (mixingMartingaleIncrement P z)
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ᶠ n in atTop,
      P {ω | ε ≤ dist (unitForwardSum n (X n ω) (W n ω))
        (unitForwardSum k (X n ω) (W n ω))} ≤ ENNReal.ofReal η := by
  intro X W
  let F := mixingHistory z h.measurable
  let e := mixingMartingaleIncrement P z
  let C (n : ℕ) (t : ℤ) (ω : Ω) := (Real.sqrt n)⁻¹ • vectorPartialSum z t.toNat ω
  have hC (n : ℕ) : Adapted F (C n) := by
    intro t
    change Measurable[Ch14.pastSigma z t] (C n t)
    by_cases ht : 0 ≤ t
    · let _ : MeasurableSpace Ω := Ch14.pastSigma z t
      have hMeas (i : Fin t.toNat) :
          Measurable (z ((i.val:ℤ)+1)) := by
        apply Ch14.pastSigma_measurable (Y := z)
        have h₁ := i.isLt
        have h₂ := Int.toNat_of_nonneg ht
        omega
      exact (Finset.measurable_sum Finset.univ fun i _ => hMeas i).const_smul ((Real.sqrt n)⁻¹ : ℝ)
    · have hZ : t.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge ht)
      have he : C n t = (fun _ => 0) := funext fun _ => by simp [C,hZ,vectorPartialSum]
      rw [he]
      exact measurable_const
  obtain ⟨hAd,hM,hZ⟩ := mixingMartingaleIncrement_properties h
  obtain ⟨B,hB₀,hB₁⟩ := mixingMartingaleIncrement_secondMoment h
  let _ : IsProbabilityMeasure ν := hB.probability
  have hO (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :=
    outer_path_limit_equicontinuous hF hB.continuous_paths hε hη
  exact forward_mesh_approximation F e hAd hM hZ hB₀ hB₁ C hC hO

end Hansen_METRICS.Ch16
