import Hansen_METRICS.Ch16.JohansenObservedMeans
import Hansen_METRICS.Ch16.JohansenRawPerturbations
import Hansen_METRICS.Ch16.ADFJointLimit

/-! The permanent walk's fixed initial level in the primitive sample law. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The right-endpoint innovations have a vanishing sample mean. -/
theorem johansen_innovation_sample_mean_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F) (j : Fin m) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (e ((t.val:ℤ)+1) ω).ofLp j)
      atTop (fun _ => 0) := by
  let e₀ (t : ℤ) := e (t+1)
  let F₀ := adfShiftedFiltration F 1
  have h₀ : StationaryErgodicMDS P e₀ F₀ := adf_stationaryMDS_shift hM 1
  let phi (x : ℕ → EuclideanSpace ℝ (Fin m)) := x 0
  have hphi : Measurable phi := measurable_pi_apply 0
  have hInt : Integrable (e₀ 0) P := (h₀.square_integrable 0).integrable (by norm_num)
  have hI : Integrable (fun ω => phi (fun k : ℕ => e₀ (-(k:ℤ)) ω)) P := by
    simpa only [phi,Nat.cast_zero,neg_zero] using hInt
  have hCenter : (∫ ω, e₀ 0 ω ∂P) = 0 := by
    rw [← integral_condExp (F₀.le (0-1)),integral_congr_ae (h₀.zero_conditional_mean 0)]
    simp
  have hCent : (∫ ω, (e₀ 0 ω).ofLp j ∂P) = 0 := by
    change (∫ ω, (EuclideanSpace.proj (𝕜:=ℝ) j) (e₀ 0 ω) ∂P) = 0
    rw [(EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm hInt,hCenter,map_zero]
  have h := johansen_causal_sample_mean_tendsto e₀ h₀.measurable h₀.ergodic phi hphi hI j
  simpa only [phi,Nat.cast_zero,sub_zero,hCent,e₀] using h

/-- ECON Theorem 16.22. Adding the fixed permanent initial level preserves the whole primitive
joint law for centered stationary columns and stationary ergodic innovations. -/
theorem johansen_add_walk_initial_level_moment_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m s d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (L : Matrix (Fin d) (Fin m) ℝ) (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (u : Ω → Fin d → ℝ) (hu : ∀ i, AEMeasurable (fun ω => u ω i) P)
    (hS : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, S n ω t j)
      atTop (fun _ => 0))
    {μ : Measure (JohansenRawMomentBlocks s d m)} [IsProbabilityMeasure μ] :
    let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun i j => (e ((i.val:ℤ)+1) ω).ofLp j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ :=
      fun i j => (L *ᵥ (vectorPartialSum e i.val ω).ofLp) j
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun i j => X n ω i j+u ω j
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments (E n ω) (S n ω) (X n ω)) μ →
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments (E n ω) (S n ω) (X' n ω)) μ := by
  intro E X X' h
  obtain ⟨ν,hν,hF⟩ := theorem_16_1 e F hM
  let _ : IsProbabilityMeasure ν := hν.probability
  exact johansen_transfer_initial_level_raw E S X u hu (johansen_innovation_sample_mean_zero hM) hS
    (johansen_projected_walk_gram_mean_negligible e hF L) h

end Hansen_METRICS.Ch16
