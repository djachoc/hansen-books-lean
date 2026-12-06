import Hansen_METRICS.Ch16.TimeSeriesModels
import Hansen_METRICS.Ch14.Stationarity

/-! Linear response and innovation recoding for the Johansen limit. -/

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem johansen_ofLp_matrix_action {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (((Matrix.toEuclideanLin A).toContinuousLinearMap) x).ofLp = A *ᵥ x.ofLp := rfl

/-- ECON Theorem 16.22. A fixed linear map of stationary ergodic martingale differences preserves
these properties in the same filtration. -/
theorem johansen_linear_stationary_mds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F) (A : Matrix (Fin d) (Fin m) ℝ) :
    StationaryErgodicMDS P
      (fun t ω => (Matrix.toEuclideanLin A).toContinuousLinearMap (e t ω)) F := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let x (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have hx (t : ℤ) : Measurable (x t) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
  have hErg : Hansen_METRICS.Ch14.ErgodicProcess P x := hM.ergodic
  let phi (z : ℕ → Fin m → ℝ) := A *ᵥ z 0
  have hphi : Measurable phi := by
    refine Measurable.of_eval fun i => ?_
    simp only [phi, Matrix.mulVec, dotProduct]
    fun_prop
  have hOut : Ergodic seriesTimeShift (timeSeriesLaw P (fun t ω => L (e t ω))) := by
    change Hansen_METRICS.Ch14.ErgodicProcess P (fun t ω => (L (e t ω)).ofLp)
    have h := Hansen_METRICS.Ch14.theorem_14_5 hx hErg hphi
    simpa only [phi, x, Nat.cast_zero, sub_zero, L, johansen_ofLp_matrix_action] using h
  refine ⟨fun t => L.continuous.measurable.comp (hM.measurable t),
    fun t => L.continuous.measurable.comp (hM.adapted t),
    fun t => L.comp_memLp' (hM.square_integrable t), ?_, hOut.toMeasurePreserving,hOut⟩
  intro t
  have he := (L.comp_condExp_comm (m := F (t-1))
    ((hM.square_integrable t).integrable (by norm_num))).symm
  refine he.trans ?_
  filter_upwards [hM.zero_conditional_mean t] with ω hw
  change L (P[e t | F (t-1)] ω) = 0
  rw [hw, Pi.zero_apply, map_zero]

/-- ECON Theorem 16.22. The time-zero innovation covariance transforms by the corresponding
matrix congruence. -/
theorem johansen_linear_lag_zero_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F) (A : Matrix (Fin d) (Fin m) ℝ) :
    seriesLagCovariance P (fun t ω => (Matrix.toEuclideanLin A).toContinuousLinearMap (e t ω)) 0 =
      A * seriesLagCovariance P e 0 * Aᵀ := by
  ext i j
  let x (k : Fin m) (ω : Ω) := (e 0 ω).ofLp k
  have hx (k : Fin m) : MemLp (x k) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (hM.square_integrable 0)
  have hI (k l : Fin m) : Integrable (fun ω => x k ω * x l ω) P := (hx k).integrable_mul (hx l)
  simp only [seriesLagCovariance,neg_zero,johansen_ofLp_matrix_action,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,Matrix.transpose_apply]
  change (∫ ω, (∑ k, A i k * x k ω) * (∑ l, A j l * x l ω) ∂P) =
    ∑ l, (∑ k, A i k * (∫ ω, x k ω * x l ω ∂P))*A j l
  calc
    _ = ∫ ω, ∑ l, ∑ k, (A i k * A j l) * (x k ω * x l ω) ∂P := by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      change (∑ k, A i k * x k ω) * (∑ l, A j l * x l ω) =
        ∑ l, ∑ k, (A i k * A j l) * (x k ω * x l ω)
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ l, ∑ k, (A i k * A j l) * (∫ ω, x k ω * x l ω ∂P) := by
      rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun k _ =>
        (hI k l).const_mul (A i k * A j l))]
      refine sum_congr rfl fun l _ => ?_
      rw [integral_finsetSum _ (fun k _ => (hI k l).const_mul (A i k * A j l))]
      exact sum_congr rfl fun k _ => integral_const_mul _ _
    _ = _ := by
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact sum_congr rfl fun k _ => by ring

end Hansen_METRICS.Ch16
