import Hansen_METRICS.Ch16.JohansenAugmentedStackLaw
import Hansen_METRICS.Ch16.JohansenInterceptGridDesign
import Hansen_METRICS.Ch16.JohansenInterceptMixedGrid
import Hansen_METRICS.Ch16.JohansenStationaryReadout
import Hansen_METRICS.Ch16.JohansenLinearInnovations
import Hansen_METRICS.Ch16.JohansenWalkInitialLimit

/-! Primitive moments with the actual stationary stack and an unrestricted intercept. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_intercept_inMeasure_pair_components {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {a : E} {b : F}
    (h : TendstoInMeasure P (fun n ω => (X n ω,Y n ω)) atTop (fun _ => (a,b))) :
    TendstoInMeasure P X atTop (fun _ => a) ∧ TendstoInMeasure P Y atTop (fun _ => b) := by
  rw [tendstoInMeasure_iff_dist] at h
  constructor <;> rw [tendstoInMeasure_iff_dist]
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun n => measure_mono ?_
    intro ω hω
    change ε ≤ dist (X n ω,Y n ω) (a,b)
    rw [Prod.dist_eq]
    exact hω.trans (le_max_left _ _)
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun n => measure_mono ?_
    intro ω hω
    change ε ≤ dist (X n ω,Y n ω) (a,b)
    rw [Prod.dist_eq]
    exact hω.trans (le_max_right _ _)

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 16.22. A centered innovation walk and centered clock can be combined with
the observed stationary stack and its intercept. The joint Gram and
score have the deterministic Brownian law, with tight mixed moments. -/
theorem johansen_unrestricted_intercept_primitive_law {Ω D : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν₀ : Measure D} [IsProbabilityMeasure ν₀]
    {m r s : ℕ} (hr : r ≤ m) {e : VectorSeries Ω m} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (B : Matrix (Fin (m-r)) (Fin m) ℝ)
    (V : Matrix (Fin (m-r)) (Fin (m-r)) ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (hH : H.submatrix (johansenTrailingIndex hr 0) id = V*B)
    (C : Matrix (Fin s) (Fin s) ℝ)
    (seed : D → JohansenRawMomentBlocks s (m-r) m) (hSeed : AEMeasurable seed ν₀)
    (hC : ∀ᵐ z ∂ν₀, ((seed z).1.1.1.1,(seed z).1.1.2.1) = (C,0))
    (hRaw : WeakConvergesOuter (fun _ => P) (fun n ω =>
      let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
      let X : Matrix (Fin n) (Fin (m-r)) ℝ := fun t j => (B *ᵥ (vectorPartialSum e t.val ω).ofLp) j
      johansenRawSampleMoments E (W n ω) X) (ν₀.map seed))
    (hMean : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹*∑ t : Fin n,W n ω t j)
      atTop (fun _ => 0))
    (hAff : ∀ (a b : ℝ) j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*∑ t : Fin n,(a+b*((t.val:ℝ)/(n:ℝ)))*W n ω t j))
    (model : JohansenDeterministic) (hModel : model.shortColumns = 1) (drift : Bool) :
    let d := m-r
    let f := johansenTrailingIndex hr 0
    let g := johansenTrailingIndex hr model.longColumns
    let e' (t : ℤ) (ω : Ω) := (Matrix.toEuclideanLin H).toContinuousLinearMap (e t ω)
    let Sigma := seriesLagCovariance P e' 0
    let E' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e' ((t.val:ℤ)+1) ω).ofLp j
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+model.longColumns)) ℝ := fun t j =>
      let p := selectPathCoordinates f (normalizedPartialSumPath e' n ω)
      Real.sqrt (n:ℝ)*johansenLimitRegressor model drift p (unitTimeGrid n t.castSucc,j)
    let W' (n : ℕ) (ω : Ω) := johansenStationaryStackWithIntercept (W n ω)
    let C' := johansenInterceptAugmentedGram C
    (∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X' n ω)ᵀ*W' n ω)) i j)) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((W' n ω)ᵀ*W' n ω)) atTop (fun _ => C') ∧
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ (Q : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ)
        (J : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin m) ℝ),
        Continuous Q ∧ Measurable J ∧
        (∀ w ∈ measurableUnitPaths m,
          Q w = unitPathCrossMoment (johansenLimitRegressor model drift w)
            (johansenLimitRegressor model drift w)) ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun n ω => (johansenRawSampleMoments (E' n ω) (W' n ω) (X' n ω)).1)
          (ν.map (fun w => (((C',(Q w).submatrix g g),
            ((0 : Matrix (Fin (s+1)) (Fin m) ℝ),(J w).submatrix g id)),Sigma))) := by
  intro d f g e' Sigma E' X' W' C'
  let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
  let X₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => (B *ᵥ (vectorPartialSum e t.val ω).ofLp) j
  let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => ((V*B) *ᵥ (vectorPartialSum e t.val ω).ofLp) j
  let x (n : ℕ) (ω : Ω) : JohansenRawMomentBlocks s d m :=
    johansenRawSampleMoments (E n ω) (W n ω) (X₀ n ω)
  let _ : IsProbabilityMeasure (ν₀.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  have hK := johansen_raw_mixed_block_bounded (ν:=ν₀.map seed) E W X₀ hRaw
  have hG₀ := johansen_raw_stationary_blocks_inMeasure x seed hSeed C (0 : Matrix (Fin s) (Fin m) ℝ) hC hRaw
  have hX (n : ℕ) (ω : Ω) : X n ω = X₀ n ω*Vᵀ := by
    funext i j
    change ((V*B) *ᵥ (vectorPartialSum e i.val ω).ofLp) j =
      ∑ k, (B *ᵥ (vectorPartialSum e i.val ω).ofLp) k*V j k
    rw [← Matrix.mulVec_mulVec]
    change (∑ k : Fin d,V j k*X₀ n ω i k) = ∑ k : Fin d,X₀ n ω i k*V j k
    exact sum_congr rfl fun k _ => mul_comm (V j k) (X₀ n ω i k)
  have hK₁ (i : Fin d) (j : Fin s) :
      ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j) := by
    let z (k : Fin d) (n : ℕ) (ω : Ω) := V i k*((n:ℝ)⁻¹ • ((X₀ n ω)ᵀ*W n ω)) k j
    have hz (k : Fin d) (_hk : k ∈ univ) : ADFBoundedInProb P (z k) := (hK k j).const_mul (V i k)
    apply (adf_boundedInProb_sum univ z hz).mono
    exact .of_forall fun n => ae_of_all P fun ω => by
      apply le_of_eq
      apply congrArg abs
      rw [hX,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,← Matrix.mul_smul]
      rfl
  obtain ⟨ρ,hρ,hFCLT⟩ := theorem_16_1 e F hM
  let _ : IsProbabilityMeasure ρ := hρ.probability
  have hPathBound (i : Fin d) : ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ *
      ((n:ℝ)⁻¹*∑ t : Fin n, X n ω t i)) :=
    johansen_projected_walk_mean_bounded e hFCLT (V*B) i
  have hY (j : Fin (d+model.longColumns)) : (∃ i : Fin d, ∀ (n : ℕ), 0 < n → ∀ (ω : Ω) (t : Fin n),
      X' n ω t j = X n ω t i-(n:ℝ)⁻¹*∑ a : Fin n,X n ω a i) ∨
      (∀ (n : ℕ), 0 < n → ∀ (ω : Ω) (t : Fin n),
        X' n ω t j = Real.sqrt (n:ℝ)*((t.val:ℝ)/(n:ℝ)-1/2)) := by
    by_cases hj : j.val < m-r
    · by_cases h : model.shortColumns = model.longColumns ∨ (drift && decide (j.val+1=m-r)) = false
      · exact Or.inl ⟨⟨j.val,hj⟩,fun n hn ω t => by
          simpa only [hj,dite_true,h,ite_true] using
            johansen_intercept_grid_design hr hn e ω H (V*B) hH model hModel drift t j⟩
      · exact Or.inr fun n hn ω t => by
          simpa only [hj,dite_true,h,ite_false] using
            johansen_intercept_grid_design hr hn e ω H (V*B) hH model hModel drift t j
    · exact Or.inr fun n hn ω t => by
        simpa only [hj,dite_false] using
          johansen_intercept_grid_design hr hn e ω H (V*B) hH model hModel drift t j
  have hW (j : Fin s) : ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ t : Fin n,W n ω t j) := by
    simpa only [zero_mul,add_zero,one_mul] using hAff 1 0 j
  refine ⟨johansen_intercept_mixed_grid_bounded W X X' hK₁ hW hPathBound (hAff (-1/2) 1) hY,?_⟩
  have hE (n : ℕ) (ω : Ω) : E' n ω = E n ω*Hᵀ := by
    funext i j
    change (H *ᵥ (e ((i.val:ℤ)+1) ω).ofLp) j =
      ∑ k, (e ((i.val:ℤ)+1) ω).ofLp k*H j k
    change (∑ k, H j k*(e ((i.val:ℤ)+1) ω).ofLp k) = _
    exact sum_congr rfl fun k _ => mul_comm (H j k) ((e ((i.val:ℤ)+1) ω).ofLp k)
  let G (n : ℕ) (ω : Ω) : Matrix (Fin s) (Fin s) ℝ := (n:ℝ)⁻¹ • ((W n ω)ᵀ*W n ω)
  let F₁ (n : ℕ) (ω : Ω) : Matrix (Fin s) (Fin m) ℝ := (n:ℝ)⁻¹ • ((W n ω)ᵀ*E n ω)
  have hPair : TendstoInMeasure P (fun n ω => (G n ω,F₁ n ω)) atTop (fun _ => (C,0)) := hG₀
  obtain ⟨hGr,hSc⟩ := johansen_intercept_inMeasure_pair_components (X:=G) (Y:=F₁) hPair
  have hG (i j : Fin s) : TendstoInMeasure P (fun n ω => G n ω i j) atTop (fun _ => C i j) := by
    let get (a : Matrix (Fin s) (Fin s) ℝ) := a i j
    have hg : Continuous get := (continuous_apply j).comp (continuous_apply i)
    exact tendstoInMeasure_comp_continuousAt_const (μ:=P) (l:=atTop) (Z:=G) (c:=C) (h:=get) hg.continuousAt hGr
  have hF (i : Fin s) (j : Fin m) : TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((W n ω)ᵀ*E' n ω)) i j) atTop (fun _ => 0) := by
    let get (a : Matrix (Fin s) (Fin m) ℝ) := (a*Hᵀ) i j
    have hg : Continuous get := (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_id.matrix_mul continuous_const))
    have ht : TendstoInMeasure P (fun n ω => get (F₁ n ω)) atTop
        (fun _ => get (0 : Matrix (Fin s) (Fin m) ℝ)) :=
      tendstoInMeasure_comp_continuousAt_const (μ:=P) (l:=atTop) (Z:=F₁) (c:=0) (h:=get) hg.continuousAt hSc
    simpa only [get,F₁,hE,Matrix.mul_assoc,Matrix.smul_mul,Matrix.zero_mul,Matrix.zero_apply] using ht
  have hM' : StationaryErgodicMDS P e' F := johansen_linear_stationary_mds hM H
  let Gw (n : ℕ) (ω : Ω) : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := (n:ℝ)⁻¹ • ((W' n ω)ᵀ*W' n ω)
  let Fw (n : ℕ) (ω : Ω) : Matrix (Fin (s+1)) (Fin m) ℝ := (n:ℝ)⁻¹ • ((W' n ω)ᵀ*E' n ω)
  have hGF : TendstoInMeasure P (fun n ω => (Gw n ω,Fw n ω)) atTop (fun _ => (C',0)) :=
    johansen_augmented_stationary_blocks_inMeasure W E' C hG hF hMean
      (johansen_innovation_sample_mean_zero hM')
  refine ⟨(johansen_intercept_inMeasure_pair_components (X:=Gw) (Y:=Fw) hGF).1,?_⟩
  obtain ⟨ν,hB,Q,J,hQ,hJ,hQA,hJL,hL⟩ := johansen_mds_joint_trailing_design_moments hr hM' model drift
  let _ : IsProbabilityMeasure ν := hB.probability
  let Q' (w : UnitPath m) := (Q w).submatrix g g
  let J' (w : UnitPath m) := (J w).submatrix g id
  have hQ' : Measurable Q' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => Q w (g i) (g j))
    exact ((measurable_pi_apply (g j)).comp (measurable_pi_apply (g i))).comp hQ.measurable
  have hJ' : Measurable J' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => J w (g i) j)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply (g i))).comp hJ
  let a (n : ℕ) (ω : Ω) := (johansenRawSampleMoments (E' n ω) (W' n ω) (X' n ω)).1
  exact ⟨ν,hB,Q,J,hQ,hJ,hQA,hJL,
    johansen_join_stationary_and_integrated_core a C' (0 : Matrix (Fin (s+1)) (Fin m) ℝ)
      Q' J' Sigma hQ'.aemeasurable hJ'.aemeasurable hL hGF⟩

end Hansen_METRICS.Ch16
