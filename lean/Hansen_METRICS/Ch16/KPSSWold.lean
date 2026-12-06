import Hansen_METRICS.Ch16.IntegratedWoldLimit
import Hansen_METRICS.Ch16.ARMALongRunCovariance
import Hansen_METRICS.Ch16.DickeyFuller

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def kpssBilateralSum {Ω : Type*} {m : ℕ} (e : VectorSeries Ω m) : VectorSeries Ω m
  | .ofNat n => fun ω => vectorPartialSum e n ω
  | .negSucc n => fun ω => -(∑ i ∈ Finset.range (n+1), e (-(i : ℤ)) ω)

private theorem kpssBilateralSum_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {e : VectorSeries Ω m} (he : ∀ t, Measurable (e t)) (t : ℤ) :
    Measurable (kpssBilateralSum e t) := by
  cases t with
  | ofNat n =>
    change Measurable (fun ω => ∑ i : Fin n, e ((i : ℕ)+1) ω)
    exact Finset.measurable_fun_sum Finset.univ (fun i _ => he ((i : ℕ)+1))
  | negSucc n =>
    exact (Finset.measurable_fun_sum (Finset.range (n+1)) (fun i _ => he (-(i : ℤ)))).neg

private theorem kpssBilateralSum_difference {Ω : Type*} {m : ℕ} (e : VectorSeries Ω m)
    (t : ℤ) (ω : Ω) : kpssBilateralSum e t ω - kpssBilateralSum e (t-1) ω = e t ω := by
  cases t with
  | ofNat n =>
    cases n with
    | zero =>
      rw [show Int.ofNat 0 - 1 = Int.negSucc 0 by rfl]
      simp [kpssBilateralSum, vectorPartialSum]
    | succ n =>
      have ht : Int.ofNat (n+1)-1 = (n : ℤ) := by
        change (((n+1 : ℕ) : ℤ)-1) = (n : ℤ)
        push_cast
        abel
      rw [ht]
      change vectorPartialSum e (n+1) ω - vectorPartialSum e n ω = _
      unfold vectorPartialSum
      rw [Fin.sum_univ_castSucc]
      change ((∑ i : Fin n, e ((i : ℕ)+1) ω) + e (Int.ofNat (n+1)) ω) -
        (∑ i : Fin n, e ((i : ℕ)+1) ω) = e (Int.ofNat (n+1)) ω
      abel
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    change -(∑ i ∈ Finset.range (n+1), e (-(i : ℤ)) ω) -
      -(∑ i ∈ Finset.range (n+1+1), e (-(i : ℤ)) ω) = e (Int.negSucc n) ω
    rw [Finset.sum_range_succ (fun i : ℕ => e (-(i : ℤ)) ω) (n+1),
      show -((n+1 : ℕ) : ℤ) = Int.negSucc n by rfl]
    abel

private theorem kpss_wold_coefficients_norm_summable {m : ℕ}
    {θ : ℕ → Matrix (Fin m) (Fin m) ℝ} (hθ : Summable θ)
    (hTail : Summable (fun j => ‖woldTail θ j‖)) : Summable (fun j => ‖θ j‖) := by
  let C := beveridgeNelsonCoefficient θ
  have hC : Summable (fun j => ‖C j‖) := beveridgeNelson_coefficient_summable hTail
  have hNext : Summable (fun j => ‖C (j+1)‖) := (summable_nat_add_iff (k := 1)).2 hC
  have hSum := hNext.add hC
  have hCoef := (beveridgeNelson_coefficient_identity hθ).2
  apply (summable_nat_add_iff (k := 1)).1
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
    rw [hCoef j]
    exact norm_sub_le _ _) hSum

/-- ECON Theorem 16.15. The summable Wold branch of the KPSS null gives
the partial-sum Brownian limit with the stationary long-run covariance. -/
theorem kpss_wold_partialSum_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (hMeas : ∀ t, Measurable (e t))
    (D E : ℤ → TimeSeriesL2 P 1) (theta : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (hA : Assumption16_1 D E theta) (hD : ∀ t, D t =ᵐ[P] scalarAsVector e t)
    (u : VectorSeries Ω 1) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P u F) (hE : ∀ t, E t =ᵐ[P] u t) :
    ∃ ν : Measure (UnitPath 1),
      IsVectorBrownianPathLaw (seriesLongRunCovariance P (scalarAsVector e)) ν ∧
      WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath (scalarAsVector e)) ν := by
  let Y := kpssBilateralSum (scalarAsVector e)
  have he (t : ℤ) : Measurable (scalarAsVector e t) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ => hMeas t)
  have hY (t : ℤ) : Measurable (Y t) := kpssBilateralSum_measurable he t
  have hDiff (t : ℤ) : D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω :=
    (hD t).mono fun ω hω => hω.trans (kpssBilateralSum_difference _ t ω).symm
  obtain ⟨ν,hB,hWeak⟩ := theorem_16_3 Y u D E theta F hM hA hE hY hDiff
  have hCov := (movingAverage_longRunCovariance (scalarAsVector e) D E theta hD hA.white_noise
    (kpss_wold_coefficients_norm_summable hA.coefficient_series hA.tail_norm_series) hA.wold_representation).2
  exact ⟨ν, by rw [hCov]; exact hB, hWeak⟩

end Hansen_METRICS.Ch16
