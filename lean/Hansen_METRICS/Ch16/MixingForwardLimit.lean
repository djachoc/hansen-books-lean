import Hansen_METRICS.Ch16.MixingForwardCorrection
import Hansen_METRICS.Ch16.ForwardMeshJointLimit

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem forward_measure_dist_eventually_le {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {P : Measure Ω} {U : ℕ → Ω → E} {V : Ω → E}
    (h : TendstoInMeasure P U atTop V) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, P {ω | ε ≤ dist (U n ω) (V ω)} ≤ ENNReal.ofReal η := by
  have ht := (tendstoInMeasure_iff_dist.mp h) ε hε
  exact (ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))).mono fun _ hn => hn.le

private theorem forward_pair_dist {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]
    (p : D) (u v : E) : dist (p,u) (p,v) = dist u v := by
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

private theorem forward_shifted_error {Ω D E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace D] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → D) (fine mid endTerm : ℕ → Ω → E) (A : E)
    (hm : TendstoInMeasure P mid atTop (fun _ => A))
    (he : TendstoInMeasure P endTerm atTop (fun _ => 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ε ≤ dist (X n ω,fine n ω+A)
      (X n ω,fine n ω+mid n ω-endTerm n ω)}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [forward_measure_dist_eventually_le hm (half_pos hε) (by positivity : 0 < η/4),
    forward_measure_dist_eventually_le he (half_pos hε) (by positivity : 0 < η/4)]
    with n hn hn'
  let C := {ω | ε ≤ dist (X n ω,fine n ω+A) (X n ω,fine n ω+mid n ω-endTerm n ω)}
  let M := {ω | ε/2 ≤ dist (mid n ω) A}
  let E₀ := {ω | ε/2 ≤ dist (endTerm n ω) (0 : E)}
  have hSub : C ⊆ M ∪ E₀ := by
    intro ω hw
    by_contra hbad
    have hm' : dist (mid n ω) A < ε/2 := lt_of_not_ge fun h => hbad (Or.inl h)
    have he' : dist (endTerm n ω) 0 < ε/2 := lt_of_not_ge fun h => hbad (Or.inr h)
    change ε ≤ dist (X n ω,fine n ω+A) (X n ω,fine n ω+mid n ω-endTerm n ω) at hw
    rw [forward_pair_dist] at hw
    have hg : (fine n ω+A) - (fine n ω+mid n ω-endTerm n ω) =
        -(mid n ω-A)+endTerm n ω := by abel
    rw [dist_eq_norm, hg] at hw
    rw [dist_eq_norm] at hm'
    rw [dist_zero_right] at he'
    have hs := norm_add_le (-(mid n ω-A)) (endTerm n ω)
    rw [norm_neg] at hs
    linarith only [hw,hm',he',hs]
  have hbd : P C ≤ ENNReal.ofReal (η/2) := by
    refine (measure_mono hSub).trans ((measure_union_le M E₀).trans ?_)
    refine (add_le_add hn hn').trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show η/4+η/4=η/2 by ring]
  change dist (P.real C) 0 < η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal (hbd.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))

private theorem mixingForward_shifted_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P z r) {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath z) ν) :
    let X := normalizedPartialSumPath z
    let W := normalizedPartialSumPath (mixingMartingaleIncrement P z)
    let A : Matrix (Fin m) (Fin m) ℝ := ∑' l : ℕ, seriesLagCovariance P z (-(l:ℤ)-1)
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {ω | ε ≤ dist
      (X n ω,unitForwardSum n (X n ω) (W n ω)+A) (X n ω,mixingForwardProduct z n ω)})
        atTop (𝓝 0) := by
  intro X W A ε hε
  let fine (n : ℕ) (ω : Ω) := unitForwardSum n (X n ω) (W n ω)
  let mid (n : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ := fun i j => (n : ℝ)⁻¹ *
    ∑ t ∈ Finset.range n, mixingCoordinate z i ((t:ℤ)+1) ω * mixingTransferCoord P z j ((t:ℤ)+1) ω
  let endTerm (n : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ := fun i j => ((Real.sqrt n)⁻¹ *
    (vectorPartialSum z n ω).ofLp i) * ((Real.sqrt n)⁻¹ * mixingTransferCoord P z j (n:ℤ) ω)
  have hm : TendstoInMeasure P mid atTop (fun _ => A) := mixingForward_correction_tendstoInMeasure h
  have he : TendstoInMeasure P endTerm atTop (fun _ => 0) := mixingForward_terminal_transfer_small h hF
  have hl := forward_shifted_error X fine mid endTerm A hm he hε
  refine hl.congr fun n => ?_
  congr 1
  ext ω
  have hN : mixingForwardProduct z n ω = fine n ω+mid n ω-endTerm n ω :=
    mixingForwardProduct_coboundary P z n ω
  change (ε ≤ dist (X n ω,fine n ω+A) (X n ω,fine n ω+mid n ω-endTerm n ω)) ↔
    (ε ≤ dist (X n ω,fine n ω+A) (X n ω,mixingForwardProduct z n ω))
  rw [hN]

set_option maxHeartbeats 2200000 in
/-- ECON Theorem 16.7. The stationary strongly mixing partial-sum path
and discrete forward product converge jointly to Brownian motion and its
forward integral plus the one-sided covariance. -/
theorem stationaryMixingIncrements_joint_forward_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (z : VectorSeries Ω m) {r : ℝ} (h : StationaryMixingIncrements P z r) :
    let A := ∑' l : ℕ, seriesLagCovariance P z (-(l:ℤ)-1)
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw (seriesLongRunCovariance P z) ν ∧
    ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ,
      AEMeasurable J ν ∧ TendstoInMeasure ν (fun n p => unitForwardSum n p p) atTop J ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => (normalizedPartialSumPath z n ω,mixingForwardProduct z n ω))
        (ν.map (fun p => (p,J p+A))) := by
  intro A
  obtain ⟨ν,hB,hF⟩ := stationaryMixingIncrements_partialSums_FCLT h
  let _ : IsProbabilityMeasure ν := hB.probability
  let X := normalizedPartialSumPath z
  let W := normalizedPartialSumPath (mixingMartingaleIncrement P z)
  let G (k : ℕ) (p : UnitPath m) := unitForwardSum k p p
  let fine (n : ℕ) (ω : Ω) := unitForwardSum n (X n ω) (W n ω)
  have hG (k : ℕ) : Continuous (G k) := (continuous_unitForwardSum k).comp
    (continuous_id.prodMk continuous_id)
  have hGM (k : ℕ) : Measurable (G k) := (measurable_unitForwardSum k).comp
    (measurable_id.prodMk measurable_id)
  let x (n : ℕ) (t : ℤ) (ω : Ω) := (Real.sqrt n)⁻¹ • vectorPartialSum z t.toNat ω
  have hx (n : ℕ) (t : ℤ) : Measurable (x n t) := by
    exact (Finset.measurable_sum Finset.univ (fun (i : Fin t.toNat) _ => h.measurable ((i.val:ℤ)+1))).const_smul ((Real.sqrt n)⁻¹ : ℝ)
  have hM (k n : ℕ) : Measurable (fun ω => G k (X n ω)) :=
    measurable_coarse_forward_sample (x n) z (hx n) h.measurable n k
  have hApprox : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ᶠ n in atTop,
      P {ω | ε ≤ dist (fine n ω) (G k (X n ω))} ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨N,hN⟩ := mixingMartingale_forwardApprox h hB hF (ε/2) (η/2) (half_pos hε) (half_pos hη)
    refine ⟨N,fun k hk => ?_⟩
    have he := mixingForward_coarse_transfer_small h hF k
    have hp := forward_measure_dist_eventually_le he (half_pos hε) (half_pos hη)
    filter_upwards [hN k hk, hp] with n hA hE
    let T (ω : Ω) := unitForwardSum k (X n ω) (W n ω)
    let C := {ω | ε/2 ≤ dist (fine n ω) (T ω)}
    let D := {ω | ε/2 ≤ dist (T ω-G k (X n ω)) 0}
    have hSub : {ω | ε ≤ dist (fine n ω) (G k (X n ω))} ⊆ C ∪ D := by
      intro ω hw
      by_contra hbad
      have h₁ : dist (fine n ω) (T ω) < ε/2 := lt_of_not_ge fun hb => hbad (Or.inl hb)
      have h₂ : dist (T ω-G k (X n ω)) 0 < ε/2 := lt_of_not_ge fun hb => hbad (Or.inr hb)
      rw [dist_zero_right, ← dist_eq_norm] at h₂
      have ht := dist_triangle (fine n ω) (T ω) (G k (X n ω))
      exact (not_lt_of_ge (show ε ≤ _ from hw)) (by linarith only [h₁,h₂,ht])
    refine (measure_mono hSub).trans ((measure_union_le C D).trans ((add_le_add hA hE).trans ?_))
    rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, show η/2+η/2=η by ring]
  obtain ⟨J,hJ₀,hLim⟩ := forward_limit_in_measure (Y := X) (G := G) hF hG hGM hM hApprox
  have hJ := hJ₀.aemeasurable
  refine ⟨ν,hB,J,hJ,hLim,?_⟩
  let GP (k : ℕ) (p : UnitPath m) := (p,G k p)
  let JP (p : UnitPath m) := (p,J p)
  have hGP (k : ℕ) : Continuous (GP k) := continuous_id.prodMk (hG k)
  have hGPM (k : ℕ) : AEMeasurable (GP k) ν := (hGP k).measurable.aemeasurable
  have hJP : AEMeasurable JP ν := measurable_id.aemeasurable.prodMk hJ
  have hPLim : TendstoInMeasure ν GP atTop JP := by
    rw [tendstoInMeasure_iff_dist] at hLim ⊢
    intro ε hε
    simpa only [GP,JP,forward_pair_dist] using hLim ε hε
  let FF (n : ℕ) (ω : Ω) := (X n ω,fine n ω)
  have hPF : WeakConvergesOuter (fun _ => P) FF (ν.map JP) := by
    apply forward_mesh_converges_outer_borel hGPM hJP hPLim
      (fun k => hF.continuous_comp (hGP k))
    simpa only [FF,GP,Function.comp_apply,forward_pair_dist,X] using hApprox
  let addA (p : UnitPath m × Matrix (Fin m) (Fin m) ℝ) := (p.1,p.2+A)
  have hAdd : Continuous addA := continuous_fst.prodMk (continuous_snd.add continuous_const)
  let _ : IsProbabilityMeasure (ν.map JP) :=
    (Measure.isProbabilityMeasure_map_iff hJP).mpr inferInstance
  have hPA := hPF.continuous_comp hAdd
  have hLaw : (ν.map JP).map addA = ν.map (fun p => (p,J p+A)) :=
    AEMeasurable.map_map_of_aemeasurable hAdd.measurable.aemeasurable hJP
  rw [hLaw] at hPA
  let _ : IsProbabilityMeasure (ν.map (fun p => (p,J p+A))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.aemeasurable.prodMk (hJ.add aemeasurable_const))).mpr inferInstance
  exact hPA.slutsky_of_tendstoInOuterProbability_dist (mixingForward_shifted_error h hF)

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.7. The normalized mixed partial-sum product
converges to the Brownian forward integral plus its one-sided covariance. -/
theorem theorem_16_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (z : VectorSeries Ω m) {r : ℝ}
    (hM : StationaryMixingIncrements P z r) :
    let A := ∑' j : ℕ, seriesLagCovariance P z (-(j : ℤ)-1)
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw (seriesLongRunCovariance P z) ν ∧
    ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ, AEMeasurable J ν ∧
      TendstoInMeasure ν (fun n p => unitForwardSum n p p) atTop J ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => fun i j => (n : ℝ)⁻¹ * ∑ t : Fin n,
          (vectorPartialSum z t.val ω).ofLp i * (z ((t.val : ℤ)+1) ω).ofLp j)
        (ν.map (fun p => J p + A)) := by
  intro A
  obtain ⟨ν,hB,J,hJ,hLim,hF⟩ := stationaryMixingIncrements_joint_forward_limit z hM
  let _ : IsProbabilityMeasure ν := hB.probability
  let F (p : UnitPath m) := (p,J p+A)
  have hFM : AEMeasurable F ν := measurable_id.aemeasurable.prodMk (hJ.add aemeasurable_const)
  let _ : IsProbabilityMeasure (ν.map F) := (Measure.isProbabilityMeasure_map_iff hFM).mpr inferInstance
  have hP := hF.continuous_comp continuous_snd
  have hLaw : (ν.map F).map Prod.snd = ν.map (fun p => J p+A) :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hFM
  rw [hLaw] at hP
  exact ⟨ν,hB,J,hJ,hLim,hP⟩

end Hansen_METRICS.Ch16
