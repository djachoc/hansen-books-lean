import Hansen_METRICS.Ch16.JohansenSampleMomentBridge
import Hansen_METRICS.Ch16.JohansenGramNonsingularProbability
import Hansen_METRICS.Ch16.JohansenTightStructuralTransfer
import Hansen_METRICS.Ch16.JohansenShortTightTransfer
import Hansen_METRICS.Ch16.JohansenShortMixedTightness
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Joint short and stationary FWL for deterministic observed design limits. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_inMeasure_pair_components {Ω E F : Type*} [MeasurableSpace Ω]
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

private theorem johansen_core_stationary_inMeasure {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν] {r d m : ℕ}
    (x : ℕ → Ω → JohansenMomentBlocks r d m)
    (C : Matrix (Fin r) (Fin r) ℝ)
    (Q : D → Matrix (Fin d) (Fin d) ℝ) (J : D → Matrix (Fin d) (Fin m) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (hQ : AEMeasurable Q ν) (hJ : AEMeasurable J ν)
    (h : WeakConvergesOuter (fun _ => P) x
      (ν.map (fun w => (((C,Q w),((0 : Matrix (Fin r) (Fin m) ℝ),J w)),Sigma)))) :
    TendstoInMeasure P (fun n ω => ((x n ω).1.1.1,(x n ω).1.2.1))
      atTop (fun _ => (C,0)) := by
  let B := JohansenMomentBlocks r d m
  let seed (w : D) : B := (((C,Q w),(0,J w)),Sigma)
  let get (z : B) : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin m) ℝ := (z.1.1.1,z.1.2.1)
  have hSeed : AEMeasurable seed ν :=
    ((aemeasurable_const.prodMk hQ).prodMk (aemeasurable_const.prodMk hJ)).prodMk aemeasurable_const
  have hGet : Continuous get := continuous_fst.fst.fst.prodMk continuous_fst.snd.fst
  have hs := h.map get hGet hGet.measurable.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable hGet.measurable.aemeasurable hSeed] at hs
  have hMap : ν.map (get ∘ seed) = Measure.dirac (C,0) := by
    rw [show get ∘ seed = fun _ : D => (C,(0 : Matrix (Fin r) (Fin m) ℝ)) from rfl,
      Measure.map_const,measure_univ,one_smul]
  rw [hMap] at hs
  exact forward_tendstoInMeasure_of_outer_dirac hs

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.22. The observed sample normalization follows from the joint stationary
and integrated core moments plus tightness of their mixed block. The
same statement handles deterministic integrated regressors. -/
theorem johansen_joint_normalized_core_from_tight_mixed_of_nonsingular_limit {Ω D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure D} [IsProbabilityMeasure ν] {s q r d m : ℕ}
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin s) (Fin q) ℝ) (L : Matrix (Fin s) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin r) ℝ) (C : Matrix (Fin s) (Fin s) ℝ)
    (hR : IsUnit (Rᵀ*C*R))
    (hCL : IsUnit (Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)))
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (Q : D → Matrix (Fin d) (Fin d) ℝ) (J : D → Matrix (Fin d) (Fin m) ℝ)
    (hQ : Measurable Q) (hJ : Measurable J)
    (hM : ∀ n, Measurable (fun ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1))
    (hCore : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1)
      (ν.map (fun w => (((C,Q w),((0 : Matrix (Fin s) (Fin m) ℝ),J w)),Sigma))))
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j)) :
    let U (n : ℕ) (ω : Ω) := W n ω*L*Aᵀ+E n ω
    let C' := Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
    WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenResidualizedSampleMoments (W n ω*R) (U n ω) (W n ω*L) (X n ω))
      (ν.map (fun w => (((C',Q w),(C'*Aᵀ,J w)),Sigma+A*C'*Aᵀ))) := by
  intro U C'
  let x (n : ℕ) (ω : Ω) := (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1
  let G (n : ℕ) (ω : Ω) : Matrix (Fin s) (Fin s) ℝ := (n:ℝ)⁻¹ • ((W n ω)ᵀ*W n ω)
  let F (n : ℕ) (ω : Ω) : Matrix (Fin s) (Fin m) ℝ := (n:ℝ)⁻¹ • ((W n ω)ᵀ*E n ω)
  let K (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin s) ℝ := (n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)
  have hGF : TendstoInMeasure P (fun n ω => (G n ω,F n ω)) atTop (fun _ => (C,0)) :=
    johansen_core_stationary_inMeasure x C Q J Sigma hQ.aemeasurable hJ.aemeasurable hCore
  obtain ⟨hG,hF⟩ := johansen_inMeasure_pair_components (X:=G) (Y:=F) hGF
  have hGr (i j : Fin q) : TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((W n ω*R)ᵀ*(W n ω*R))) i j) atTop (fun _ => (Rᵀ*C*R) i j) := by
    let g (z : Matrix (Fin s) (Fin s) ℝ) : ℝ := (Rᵀ*z*R) i j
    have hg : Continuous g :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (((continuous_const (y:=Rᵀ)).matrix_mul continuous_id).matrix_mul continuous_const))
    simpa only [g,G,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using
      tendstoInMeasure_comp_continuousAt_const (h:=g) hg.continuousAt hG
  have hFr (i : Fin q) (j : Fin m) : TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((W n ω*R)ᵀ*E n ω)) i j) atTop (fun _ => 0) := by
    let g (z : Matrix (Fin s) (Fin m) ℝ) : ℝ := (Rᵀ*z) i j
    have hg : Continuous g :=
      (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_const (y:=Rᵀ)).matrix_mul continuous_id))
    simpa only [g,F,Matrix.transpose_mul,Matrix.mul_smul,Matrix.mul_assoc,Matrix.mul_zero,Matrix.zero_apply] using
      tendstoInMeasure_comp_continuousAt_const (h:=g) hg.continuousAt hF
  have hKr (i : Fin d) (j : Fin q) : ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((X n ω)ᵀ*(W n ω*R))) i j) := by
    apply (adf_boundedInProb_sum univ (fun k n ω => R k j*K n ω i k)
      (fun k _ => (hK i k).const_mul (R k j))).mono
    exact .of_forall fun n => ae_of_all P fun ω => by
      apply le_of_eq
      apply congrArg abs
      rw [← Matrix.mul_assoc,← Matrix.smul_mul]
      change (∑ k : Fin s, K n ω i k*R k j) = ∑ k : Fin s, R k j*K n ω i k
      exact Finset.sum_congr rfl fun k _ => mul_comm (K n ω i k) (R k j)
  let M (n : ℕ) (ω : Ω) := johansenResidualizer (W n ω*R)
  let E₀ (n : ℕ) (ω : Ω) := M n ω*E n ω
  let S₀ (n : ℕ) (ω : Ω) := M n ω*(W n ω*L)
  let X₀ (n : ℕ) (ω : Ω) := M n ω*X n ω
  have hShort := johansen_short_fwl_from_tight_mixed (ν:=ν) (s:=s) (q:=q) (r:=r) (d:=d) (m:=m)
    E W X R L C hR Sigma Q J hQ.aemeasurable hJ.aemeasurable hM hCore hGr hKr hFr
  let x₀ (n : ℕ) (ω : Ω) := (johansenRawSampleMoments (E₀ n ω) (S₀ n ω) (X₀ n ω)).1
  let GS (n : ℕ) (ω : Ω) : Matrix (Fin r) (Fin r) ℝ := (n:ℝ)⁻¹ • ((S₀ n ω)ᵀ*S₀ n ω)
  let FS (n : ℕ) (ω : Ω) : Matrix (Fin r) (Fin m) ℝ := (n:ℝ)⁻¹ • ((S₀ n ω)ᵀ*E₀ n ω)
  have hGF₀ : TendstoInMeasure P (fun n ω => (GS n ω,FS n ω)) atTop (fun _ => (C',0)) :=
    johansen_core_stationary_inMeasure x₀ C' Q J Sigma hQ.aemeasurable hJ.aemeasurable hShort
  obtain ⟨hGs,hFs⟩ := johansen_inMeasure_pair_components (X:=GS) (Y:=FS) hGF₀
  have hGa (i j : Fin r) : TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((S₀ n ω)ᵀ*S₀ n ω)) i j)
      atTop (fun _ => C' i j) := by
    let f (z : Matrix (Fin r) (Fin r) ℝ) := z i j
    have hf : Continuous f := (continuous_apply j).comp (continuous_apply i)
    exact tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt hGs
  have hFa (i : Fin r) (j : Fin m) : TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((S₀ n ω)ᵀ*E₀ n ω)) i j)
      atTop (fun _ => 0) := by
    let f (z : Matrix (Fin r) (Fin m) ℝ) := z i j
    have hf : Continuous f := (continuous_apply j).comp (continuous_apply i)
    have ht : TendstoInMeasure P (fun n ω => f (FS n ω)) atTop
        (fun _ => f (0 : Matrix (Fin r) (Fin m) ℝ)) :=
      tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt hFs
    simpa only [f,FS,Matrix.zero_apply] using ht
  have hKb := johansen_short_mixed_block_bounded W X R L C hR hG hK
  have hBad := johansen_gram_singular_prob_zero_of_inMeasure S₀ C' hCL hGs
  have hLimit := johansen_structural_fwl_from_tight_mixed_of_vanishing_events
    (ν:=ν) (r:=r) (d:=d) (m:=m)
    A E₀ S₀ X₀ C' hCL Sigma Q J hQ hJ hBad hGa hFa hKb hShort
  have hU (n : ℕ) (ω : Ω) : M n ω*U n ω = S₀ n ω*Aᵀ+E₀ n ω := by
    simp only [U,S₀,E₀,Matrix.mul_add,Matrix.mul_assoc]
  have hEq : (fun n ω => johansenResidualizedSampleMoments (W n ω*R) (U n ω) (W n ω*L) (X n ω)) =
      (fun (n : ℕ) ω => let c := (n:ℝ)⁻¹
        let u := S₀ n ω*Aᵀ+E₀ n ω
        let x := johansenResidualizer (S₀ n ω)*(X₀ n ω)
        (((c • ((S₀ n ω)ᵀ*(S₀ n ω)),c^2 • (xᵀ*x)),(c • ((S₀ n ω)ᵀ*u),c • (xᵀ*u))),c • (uᵀ*u))) := by
    funext n ω
    dsimp only [johansenResidualizedSampleMoments]
    rw [← show M n ω = johansenResidualizer (W n ω*R) from rfl,hU]
  rw [hEq]
  exact hLimit

end Hansen_METRICS.Ch16
