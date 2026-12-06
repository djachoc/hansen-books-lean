import Hansen_METRICS.Ch16.JohansenBrownianForward
import Hansen_METRICS.Ch16.ForwardMeshJointLimit

noncomputable section

open Function Filter Set MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem vectorVAR_partialSum_mesh_approximation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    {ν : Measure (UnitPath m)} {S : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsVectorBrownianPathLaw S ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ t, (∫ ω, ‖e t ω‖^2 ∂P) ≤ C) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ᶠ n in atTop,
      P {w | ε ≤ dist
        (unitForwardSum n (normalizedPartialSumPath e n w) (normalizedPartialSumPath e n w))
        (unitForwardSum k (normalizedPartialSumPath e n w) (normalizedPartialSumPath e n w))} ≤
        ENNReal.ofReal η := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let X (n : ℕ) : VectorSeries Ω m := fun t ω =>
    (Real.sqrt n)⁻¹ • vectorPartialSum e t.toNat ω
  have hX (n : ℕ) : Adapted F (X n) := by
    intro t
    change @Measurable Ω (EuclideanSpace ℝ (Fin m)) (F t) _
      (fun ω => (Real.sqrt n)⁻¹ • vectorPartialSum e t.toNat ω)
    by_cases ht : 0 ≤ t
    · have hsum : @Measurable Ω (EuclideanSpace ℝ (Fin m)) (F t) _ (vectorPartialSum e t.toNat) := by
        refine Finset.measurable_fun_sum _ fun (i : Fin t.toNat) _ => ?_
        have hle : (i.val : ℤ)+1 ≤ t := by
          have hi : (i.val : ℤ) < t.toNat := by exact_mod_cast i.isLt
          rw [Int.toNat_of_nonneg ht] at hi
          omega
        exact (hM.adapted _).mono (F.mono hle) le_rfl
      exact hsum.const_smul ((Real.sqrt n)⁻¹ : ℝ)
    · rw [Int.toNat_of_nonpos (le_of_not_ge ht)]
      have hz (ω : Ω) : vectorPartialSum e 0 ω = 0 := by simp [vectorPartialSum]
      simp only [hz,smul_zero]
      exact measurable_const
  have hRead (n : ℕ) (ω : Ω) :
      seriesStepPath n (fun i => X n (i:ℤ) ω) = normalizedPartialSumPath e n ω := rfl
  have hOsc : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {w | ∃ s t : UnitTime, dist s t < δ ∧ ∃ i : Fin m,
        ε < |seriesStepPath n (fun r => X n r w) (s,i) -
          seriesStepPath n (fun r => X n r w) (t,i)|} ≤ ENNReal.ofReal η := by
    intro ε η he hh
    simpa only [hRead] using outer_path_limit_equicontinuous hF hB.continuous_paths he hh
  simpa only [hRead] using forward_mesh_approximation F e hM.adapted hM.square_integrable
    hM.zero_conditional_mean hC hBound X hX hOsc

/-- ECON Theorem 16.16. Joint convergence of a partial-sum path and a
finite-dimensional statistic is preserved when the martingale forward sum
is appended. The limiting integral is a measurable function of the path. -/
theorem vectorVAR_mds_joint_forward_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {R : ℕ → Ω → T} {ν : Measure (UnitPath m × T)} [IsProbabilityMeasure ν]
    {S : Matrix (Fin m) (Fin m) ℝ} (hB : IsVectorBrownianPathLaw S (ν.map Prod.fst))
    (hF : WeakConvergesOuter (fun _ => P) (fun n ω => (normalizedPartialSumPath e n ω,R n ω)) ν)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ t, (∫ ω, ‖e t ω‖^2 ∂P) ≤ C) :
    ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ,
      Measurable J ∧ TendstoInMeasure (ν.map Prod.fst) (fun k p => unitForwardSum k p p) atTop J ∧
      WeakConvergesOuter (fun _ => P) (fun n ω =>
        let p := normalizedPartialSumPath e n ω
        ((p,R n ω),unitForwardSum n p p)) (ν.map (fun z => (z,J z.1))) := by
  let _ : IsProbabilityMeasure (ν.map Prod.fst) := hB.probability
  let _ : BorelSpace (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (BorelSpace (Fin m → Fin m → ℝ))
  have hMarg : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) (ν.map Prod.fst) := by
    let f : UnitPath m × T → UnitPath m := Prod.fst
    exact hF.map f continuous_fst measurable_fst.aemeasurable
  obtain ⟨J,hJ,hL⟩ := mds_self_forward_mesh_limit e F hM.adapted hM.square_integrable
    hM.zero_conditional_mean hC hBound hB hMarg
  let J' := hJ.mk J
  have hMe : Measurable J' := hJ.measurable_mk
  have hL' : TendstoInMeasure (ν.map Prod.fst) (fun k p => unitForwardSum k p p) atTop J' :=
    hL.congr_right hJ.ae_eq_mk
  refine ⟨J',hMe,hL',?_⟩
  let G (k : ℕ) (z : UnitPath m × T) := (z,unitForwardSum k z.1 z.1)
  let L (z : UnitPath m × T) := (z,J' z.1)
  have hGc (k : ℕ) : Continuous (G k) :=
    continuous_id.prodMk ((continuous_unitForwardSum k).comp (continuous_fst.prodMk continuous_fst))
  have hG (k : ℕ) : AEMeasurable (G k) ν := (hGc k).measurable.aemeasurable
  have hLm : AEMeasurable L ν := measurable_id.aemeasurable.prodMk
    ((hMe.comp measurable_fst).aemeasurable)
  have hPL : TendstoInMeasure ν G atTop L := by
    rw [tendstoInMeasure_iff_dist] at hL' ⊢
    intro ε hε
    have h := hL' ε hε
    refine h.congr fun k => ?_
    let A : Set (UnitPath m) := {p | ε ≤ dist (unitForwardSum k p p) (J' p)}
    have hA : MeasurableSet A := measurableSet_le measurable_const
      (((measurable_unitForwardSum k).comp (measurable_id.prodMk measurable_id)).dist hMe)
    rw [show {z | ε ≤ dist (G k z) (L z)} = Prod.fst ⁻¹' A by
      ext z; simp [G,L,A,Prod.dist_eq]]
    exact Measure.map_apply measurable_fst hA
  apply forward_mesh_converges_outer_borel hG hLm hPL (fun k => hF.continuous_comp (hGc k))
  simpa only [G,Function.comp_apply,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using
    vectorVAR_partialSum_mesh_approximation hM hB hMarg hC hBound

end Hansen_METRICS.Ch16
