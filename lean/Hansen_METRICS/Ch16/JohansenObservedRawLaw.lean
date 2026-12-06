import Hansen_METRICS.Ch16.JohansenRawStationaryWalk
import Hansen_METRICS.Ch16.JohansenRawPerturbations
import Hansen_METRICS.Ch16.JohansenProjectRawMoments
import Hansen_METRICS.Ch16.GrangerStationary

/-! The primitive walk-and-stationary moment law with observable transients. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

theorem johansen_path_crossMoment_aemeasurable {m : ℕ} {ν : Measure (UnitPath m)}
    {V : Matrix (Fin m) (Fin m) ℝ} (hLaw : IsVectorBrownianPathLaw V ν) :
    AEMeasurable (fun w => unitPathCrossMoment w w) ν :=
  (aestronglyMeasurable_of_tendsto_ae _
    (fun n => (show Continuous (vectorVARLeftGridGram (m:=m) n) from by
      apply continuous_matrix
      intro i j
      apply continuous_const.mul
      exact continuous_finsetSum _ fun t _ =>
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous.mul
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous
    ).measurable.aestronglyMeasurable)
    (hLaw.continuous_paths.mono fun w hw =>
      vectorVAR_left_grid_gram_tendsto tendsto_id tendsto_const_nhds hw)).aemeasurable

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 16.22. The joint primitive moment law holds for observed stationary columns
that differ from a causal stationary Beveridge-Nelson state by a forward
summable L² error. The integrated columns are any fixed projection of
the innovation walk. -/
theorem johansen_observed_stationary_walk_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m s d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (V S : ℕ → TimeSeriesL2 P s) (E : ℤ → TimeSeriesL2 P m)
    (hE : ∀ t, E t =ᵐ[P] e t) (hES : StrictStationaryL2 E)
    {a : ℝ} (ha : 0 ≤ a) (hS : ∀ t, ‖S t‖ ≤ a)
    (hR : Summable (fun n => ‖V n-S n‖))
    (phi psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin s))
    (hm : Measurable phi) (hpsi : Measurable psi)
    (hPhi : ∀ t : ℕ, S t =ᵐ[P] fun ω => phi (fun k : ℕ => e ((t:ℤ)-k) ω))
    (hPhi₂ : MemLp (fun ω => phi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P)
    (hPsi₂ : MemLp (fun ω => psi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P)
    (K : Matrix (Fin s) (Fin m) ℝ) (L : Matrix (Fin d) (Fin m) ℝ)
    (hBN : ∀ t : ℤ, ∀ᵐ ω ∂P,
      (phi (fun k : ℕ => e (t-k) ω)).ofLp =
        K *ᵥ (e t ω).ofLp + (psi (fun k : ℕ => e (t-k) ω)).ofLp -
          (psi (fun k : ℕ => e (t-1-k) ω)).ofLp) :
    let Sigma := seriesLagCovariance P e 0
    let S₀ (ω : Ω) := phi (fun k : ℕ => e (-(k:ℤ)) ω)
    let C : Matrix (Fin s) (Fin s) ℝ := fun i j => ∫ ω, (S₀ ω).ofLp i * (S₀ ω).ofLp j ∂P
    let W₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin s) ℝ := fun t i => (V t.val ω).ofLp i
    let E₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
    let X₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (vectorPartialSum e t.val ω).ofLp j
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments
          (E₀ n ω) (W₀ n ω) (X₀ n ω * Lᵀ))
          (ν.map (fun w => ((((C,L*unitPathCrossMoment w w*Lᵀ),(0,L*J w)),Sigma),
            L*((J w+Sigma)*Kᵀ)))) := by
  intro Sigma S₀ C W₀ E₀ X₀
  obtain ⟨ν,hν,J,hJ,hForward,hI⟩ :=
    johansen_projected_random_walk_stationary_moments hM phi psi hm hpsi hPhi₂ hPsi₂ K
      (1 : Matrix (Fin m) (Fin m) ℝ) hBN
  let _ : IsProbabilityMeasure ν := hν.probability
  let seed (w : UnitPath m) : JohansenRawMomentBlocks s m m :=
    ((((C,unitPathCrossMoment w w),(0,J w)),Sigma),(J w+Sigma)*Kᵀ)
  have hSeed : AEMeasurable seed ν := by
    have hC := johansen_path_crossMoment_aemeasurable hν
    have hBase := ((aemeasurable_const (b:=C)).prodMk hC).prodMk
      ((aemeasurable_const (b:=(0 : Matrix (Fin s) (Fin m) ℝ))).prodMk hJ.aemeasurable)
    exact (hBase.prodMk (aemeasurable_const (b:=Sigma))).prodMk
      (((continuous_id.matrix_mul (continuous_const (y:=Kᵀ))).measurable).comp_aemeasurable
        (hJ.aemeasurable.add aemeasurable_const))
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin s) ℝ := fun t i => (S t.val ω).ofLp i
  have hRaw : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E₀ n ω) (W n ω) (X₀ n ω)) (ν.map seed) := by
    let Wa (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin s) ℝ := fun t i =>
      (phi (fun k : ℕ => e ((t.val:ℤ)-k) ω)).ofLp i
    let C' : Matrix (Fin s) (Fin s) ℝ := fun i j => ∫ ω,
      (phi (fun k : ℕ => e (0-(k:ℤ)) ω)).ofLp i * (phi (fun k : ℕ => e (0-(k:ℤ)) ω)).ofLp j ∂P
    let I : Matrix (Fin m) (Fin m) ℝ := 1
    let seed' (w : UnitPath m) : JohansenRawMomentBlocks s m m :=
      ((((C',I*unitPathCrossMoment w w*Iᵀ),(0,I*J w)),Sigma),I*((J w+Sigma)*Kᵀ))
    have hSource : WeakConvergesOuter (fun _ => P)
        (fun n ω => johansenRawSampleMoments (E₀ n ω) (Wa n ω) (X₀ n ω*Iᵀ))
        (ν.map seed') := hI
    have hEq : seed' = seed := by
      funext w
      simp only [seed',seed,I,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,C',C,S₀,zero_sub]
    rw [hEq] at hSource
    intro test
    refine (hSource test).congr' (Eventually.of_forall fun n => ?_)
    apply congrArg (fun c : ℝ≥0∞ => c.toReal - ‖test‖ * (P Set.univ).toReal)
    apply outerExpectation_congr_ae
    filter_upwards [ae_all_iff.mpr hPhi] with ω hω
    have hW : Wa n ω = W n ω := by
      funext t i
      simp only [Wa,W,hω]
    simp only [hW,I,Matrix.transpose_one,Matrix.mul_one]
  obtain ⟨ρ,hρ,hF⟩ := theorem_16_1 e F hM
  let _ : IsProbabilityMeasure ρ := hρ.probability
  let R (t : ℕ) := V t-S t
  have hR₀ : Summable (fun n => ‖R n‖) := hR
  have hE₀ (t : ℕ) : ‖E ((t:ℤ)+1)‖ ≤ ‖E 0‖ :=
    (granger_stationary_norm E hES _).le
  have hTrans := johansen_transfer_stationary_transient_raw (P:=P) e
    (fun t => E ((t:ℤ)+1)) (fun t => hE _) S R hR₀ ha (norm_nonneg (E 0))
      hS hE₀ hF hRaw
  let W' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin s) ℝ := fun t i => ((S t.val+R t.val) ω).ofLp i
  have hW' : W' = W₀ := by
    funext n ω
    ext t i
    have he : S t.val + (V t.val-S t.val) = V t.val := by abel_nf
    simp only [W',W₀,R,he]
  change WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments
    (E₀ n ω) (W' n ω) (X₀ n ω)) (ν.map seed) at hTrans
  rw [hW'] at hTrans
  have hProjection := johansen_project_raw_moment_limit E₀ W₀ X₀ L hTrans
  have hMap : AEMeasurable (johansenProjectRawMoments (s:=s) (m:=m) L) (ν.map seed) :=
    (continuous_johansenProjectRawMoments L).measurable.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable hMap hSeed] at hProjection
  exact ⟨ν,hν,J,hJ,hForward,hProjection⟩

end Hansen_METRICS.Ch16
