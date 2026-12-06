import Hansen_METRICS.Ch16.JohansenBrownianScore
import Hansen_METRICS.Ch16.StochasticForwardLimit

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- The martingale-difference partial-sum FCLT determines the matrix
forward integral from left grids under the limiting Brownian law. -/
theorem mds_self_forward_mesh_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (e : VectorSeries Ω d)
    (F : Filtration ℤ mΩ) (hAdapt : Adapted F e) (hL2 : ∀ t, MemLp (e t) 2 P)
    (hMDS : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ t, (∫ ω, ‖e t ω‖ ^ 2 ∂P) ≤ C)
    {S : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (UnitPath d)}
    (hB : IsVectorBrownianPathLaw S ν)
    (hFCLT : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν) :
    ∃ J : UnitPath d → Matrix (Fin d) (Fin d) ℝ,
      AEMeasurable J ν ∧ TendstoInMeasure ν (fun k p => unitForwardSum k p p) atTop J := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let X (n : ℕ) : VectorSeries Ω d :=
    fun t ω => (Real.sqrt n)⁻¹ • vectorPartialSum e t.toNat ω
  have hX (n : ℕ) : Adapted F (X n) := by
    intro t
    change @Measurable Ω (EuclideanSpace ℝ (Fin d)) (F t) _
      (fun ω => (Real.sqrt n)⁻¹ • vectorPartialSum e t.toNat ω)
    by_cases ht : 0 ≤ t
    · have hsum : @Measurable Ω (EuclideanSpace ℝ (Fin d)) (F t) _ (vectorPartialSum e t.toNat) := by
        refine Finset.measurable_fun_sum _ fun (i : Fin t.toNat) _ => ?_
        have hle : (i.val : ℤ) + 1 ≤ t := by
          have hi : (i.val : ℤ) < t.toNat := by exact_mod_cast i.isLt
          rw [Int.toNat_of_nonneg ht] at hi
          omega
        exact (hAdapt ((i.val : ℤ)+1)).mono (F.mono hle) le_rfl
      exact hsum.const_smul ((Real.sqrt n)⁻¹ : ℝ)
    · rw [Int.toNat_of_nonpos (le_of_not_ge ht)]
      have hz (ω : Ω) : vectorPartialSum e 0 ω = 0 := by simp [vectorPartialSum]
      simp only [hz, smul_zero]
      exact measurable_const
  have hRead (n : ℕ) (ω : Ω) :
      seriesStepPath n (fun i => X n (i : ℤ) ω) = normalizedPartialSumPath e n ω := by
    change seriesStepPath n (fun i : ℕ => (Real.sqrt n)⁻¹ • vectorPartialSum e (Int.ofNat i).toNat ω) =
      seriesStepPath n (fun i => (Real.sqrt n)⁻¹ • vectorPartialSum e i ω)
    rfl
  have hMe (t : ℤ) : Measurable (e t) := (hAdapt t).mono (F.le t) le_rfl
  have hMeX (n : ℕ) (t : ℤ) : Measurable (X n t) := (hX n t).mono (F.le t) le_rfl
  let G (k : ℕ) (p : UnitPath d) := unitForwardSum k p p
  have hGc (k : ℕ) : Continuous (G k) :=
    (continuous_unitForwardSum k).comp (continuous_id.prodMk continuous_id)
  have hGm (k : ℕ) : Measurable (G k) :=
    (measurable_unitForwardSum k).comp (measurable_id.prodMk measurable_id)
  have hSample (k n : ℕ) : Measurable (fun ω => G k (normalizedPartialSumPath e n ω)) := by
    simpa only [G, hRead] using measurable_coarse_forward_sample (X n) e (hMeX n) hMe n k
  have hOsc : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {w | ∃ s t : UnitTime, dist s t < δ ∧ ∃ i : Fin d,
        ε < |seriesStepPath n (fun r => X n r w) (s,i) -
          seriesStepPath n (fun r => X n r w) (t,i)|} ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    simpa only [hRead] using outer_path_limit_equicontinuous hFCLT hB.continuous_paths hε hη
  have hApprox := forward_mesh_approximation F e hAdapt hL2 hMDS hC hBound X hX hOsc
  let _ : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨J, hJ, hLim⟩ := forward_limit_in_measure hFCLT hGc hGm hSample (fine :=
    fun n ω => G n (normalizedPartialSumPath e n ω)) (by simpa only [G, hRead] using hApprox)
  exact ⟨J, hJ.aemeasurable, hLim⟩

/-- The Brownian score appearing in the Johansen trace statistic exists
under the whitened partial-sum FCLT and martingale moment conditions. -/
theorem johansen_brownian_score_of_mds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (e : VectorSeries Ω d)
    (F : Filtration ℤ mΩ) (hAdapt : Adapted F e) (hL2 : ∀ t, MemLp (e t) 2 P)
    (hMDS : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ t, (∫ ω, ‖e t ω‖ ^ 2 ∂P) ≤ C)
    {ν : Measure (UnitPath d)} (hB : IsVectorBrownianPathLaw 1 ν)
    (hFCLT : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    (model : JohansenDeterministic) (drift : Bool) :
    ∃ J : UnitPath d → Matrix (Fin (d + model.longColumns)) (Fin d) ℝ,
      AEMeasurable J ν ∧
      TendstoInMeasure ν (fun n p => unitForwardSum n (johansenLimitRegressor model drift p) p)
        atTop J := by
  obtain ⟨J, hJ, hLim⟩ := mds_self_forward_mesh_limit e F hAdapt hL2 hMDS hC hBound hB hFCLT
  exact johansen_brownian_forward_limit hB model drift hJ hLim

end Hansen_METRICS.Ch16
