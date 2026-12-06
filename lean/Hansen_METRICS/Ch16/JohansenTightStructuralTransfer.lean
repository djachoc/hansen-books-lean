import Hansen_METRICS.Ch16.JohansenVanishingEvents
import Hansen_METRICS.Ch16.JohansenStructuralMoments
import Hansen_METRICS.Ch16.JohansenFWLTightness
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Structural FWL transfer using only tightness of the mixed moment. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private def johansenCoreStructural {r d m : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (z : JohansenMomentBlocks r d m) : JohansenMomentBlocks r d m :=
  let S := z.1.1.1
  let E := z.1.2.1
  ((z.1.1,(S*Aᵀ+E,z.1.2.2)),z.2+A*S*Aᵀ+A*E+Eᵀ*Aᵀ)

private theorem continuous_johansenCoreStructural {r d m : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    Continuous (johansenCoreStructural (d:=d) A) := by
  let T := JohansenMomentBlocks r d m
  have hS : Continuous (fun z : T => z.1.1.1) := continuous_fst.fst.fst
  have hE : Continuous (fun z : T => z.1.2.1) := continuous_fst.snd.fst
  have hC : Continuous (fun z : T => z.2) := continuous_snd
  have hX := ((continuous_const (y:=A)).matrix_mul hS).matrix_mul (continuous_const (y:=Aᵀ))
  have hY := (continuous_const (y:=A)).matrix_mul hE
  have hZ := hE.matrix_transpose.matrix_mul (continuous_const (y:=Aᵀ))
  exact (continuous_fst.fst.prodMk
    (((hS.matrix_mul (continuous_const (y:=Aᵀ))).add hE).prodMk continuous_fst.snd.snd)).prodMk
    (((hC.add hX).add hY).add hZ)

/-- ECON Theorem 16.22. A correction to the integrated Gram and innovation score. -/
abbrev JohansenScoreCorrection (d m : ℕ) := Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin m) ℝ

/-- ECON Theorem 16.22. Subtract the mixed-moment corrections from the integrated blocks. -/
def johansenSubtractCorrection {r d m : ℕ}
    (x : JohansenMomentBlocks r d m × JohansenScoreCorrection d m) : JohansenMomentBlocks r d m :=
  (((x.1.1.1.1,x.1.1.1.2-x.2.1),(x.1.1.2.1,x.1.1.2.2-x.2.2)),x.1.2)

private theorem continuous_johansenSubtractCorrection {r d m : ℕ} :
    Continuous (johansenSubtractCorrection (r:=r) (d:=d) (m:=m)) :=
  ((continuous_fst.fst.fst.fst.prodMk (continuous_fst.fst.fst.snd.sub continuous_snd.fst)).prodMk
    (continuous_fst.fst.snd.fst.prodMk (continuous_fst.fst.snd.snd.sub continuous_snd.snd))).prodMk
    continuous_fst.snd

/-- ECON Theorem 16.22. Coordinatewise vanishing corrections also vanish in the matrix norm. -/
theorem johansen_correction_inMeasure {Ω : Type*} [u : MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} {A : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ}
    (h : ∀ i j, TendstoInMeasure P (fun n ω => A n ω i j) atTop (fun _ => 0)) :
    TendstoInMeasure P A atTop (fun _ => 0) := by
  let X (n : ℕ) (ω : Ω) : Fin d → Fin m → ℝ := fun i j => A n ω i j
  let f (x : Fin d → Fin m → ℝ) : Matrix (Fin d) (Fin m) ℝ := Matrix.of x
  have hc : Continuous f := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i)
  have hX : TendstoInMeasure P X atTop (fun _ => 0) :=
    adf_tendstoInMeasure_pi fun i => adf_tendstoInMeasure_pi fun j => h i j
  exact @tendstoInMeasure_comp_continuousAt_const Ω ℕ (Fin d → Fin m → ℝ)
    (Matrix (Fin d) (Fin m) ℝ) u P inferInstance Matrix.instL2OpMetricSpace.toPseudoMetricSpace
    atTop X 0 f hc.continuousAt hX

private theorem johansen_structural_correction_identity {n m r d : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin r) ℝ) (E : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (hS : IsUnit (Sᵀ*S)) :
    let c := (n:ℝ)⁻¹
    let G := c • (Sᵀ*S)
    let K := c • (Xᵀ*S)
    let J := c • (Sᵀ*E)
    let δ := (c • (K*G⁻¹*Kᵀ),K*G⁻¹*J)
    let U := S*Aᵀ+E
    let R := johansenResidualizer S*X
    johansenSubtractCorrection (johansenCoreStructural A (johansenRawSampleMoments E S X).1,δ) =
      (((G,c^2 • (Rᵀ*R)),(c • (Sᵀ*U),c • (Rᵀ*U))),c • (Uᵀ*U)) := by
  intro c G K J δ U R
  have hU : U = S*Aᵀ+E := rfl
  have hX := (johansen_stationary_fwl_normalized_cross hn S X A E U hS hU).2
  have hGram := johansen_stationary_fwl_normalized_gram hn S X hS
  have hKt : Kᵀ = c • (Sᵀ*X) := by
    simp only [K,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]
  change (((G,c^2 • (Xᵀ*X)-c • (K*G⁻¹*Kᵀ)),
    (G*Aᵀ+J,c • (Xᵀ*E)-K*G⁻¹*J)),c • (Eᵀ*E)+A*G*Aᵀ+A*J+Jᵀ*Aᵀ) = _
  rw [hKt,← hGram,← hX]
  have e : c • (Sᵀ*U) = G*Aᵀ+J := by simp only [U,G,J,Matrix.mul_add,Matrix.smul_mul,smul_add,Matrix.mul_assoc]
  have h := johansen_structural_sample_moments A E S X
  have e' := congrArg (fun z : JohansenRawMomentBlocks r d m => z.1.2) h
  rw [e]
  congr 1
  exact e'.symm

/-- ECON Theorem 16.22. Subtracting vanishing Gram and score corrections preserves the joint weak law. -/
theorem johansen_weak_subtract_correction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r d m : ℕ}
    {ν : Measure (JohansenMomentBlocks r d m)} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → JohansenMomentBlocks r d m} {Δ : ℕ → Ω → JohansenScoreCorrection d m}
    (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hΔ : TendstoInMeasure P Δ atTop (fun _ => 0)) :
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenSubtractCorrection (X n ω,Δ n ω)) ν := by
  let B := JohansenMomentBlocks r d m
  let f := johansenSubtractCorrection (r:=r) (d:=d) (m:=m)
  let g (z : B) : B × JohansenScoreCorrection d m := (z,0)
  have hf : Continuous f := continuous_johansenSubtractCorrection
  have hg : Measurable g := measurable_id.prodMk measurable_const
  have hid : f ∘ g = id := by funext z; simp [f,g,johansenSubtractCorrection]
  have hMf : Measurable f :=
    ((measurable_fst.fst.fst.fst.prodMk (measurable_fst.fst.fst.snd.sub measurable_snd.fst)).prodMk
      (measurable_fst.fst.snd.fst.prodMk (measurable_fst.fst.snd.snd.sub measurable_snd.snd))).prodMk
      measurable_fst.snd
  have h := (forward_append_inMeasure hX hΔ).map f hf hMf.aemeasurable
  change WeakConvergesOuter (fun _ => P) (fun n ω => f (X n ω,Δ n ω)) ((ν.map g).map f) at h
  rw [Measure.map_map hMf hg,hid,Measure.map_id] at h
  exact h

set_option maxHeartbeats 400000 in
/-- ECON Theorem 16.22. For a structural response, a full limiting law for the mixed block
is unnecessary. The actual residualized moments have the limit obtained
from the five core innovation moments and tightness of the mixed block. -/
theorem johansen_structural_fwl_from_tight_mixed_of_vanishing_events {Ω E₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {r d m : ℕ} {ν : Measure E₀} [IsProbabilityMeasure ν]
    (A : Matrix (Fin m) (Fin r) ℝ)
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : IsUnit C)
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (Q : E₀ → Matrix (Fin d) (Fin d) ℝ) (J : E₀ → Matrix (Fin d) (Fin m) ℝ)
    (hQ : Measurable Q) (hJ : Measurable J)
    (hBad : Tendsto (fun n => P.real {ω | ¬ IsUnit ((S n ω)ᵀ*(S n ω))}) atTop (𝓝 0))
    (hG : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((S n ω)ᵀ*(S n ω))) i j)
      atTop (fun _ => C i j))
    (hE : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((S n ω)ᵀ*(E n ω))) i j)
      atTop (fun _ => 0))
    (hMix : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*(S n ω))) i j))
    (hCore : WeakConvergesOuter (fun _ => P) (fun n ω => (johansenRawSampleMoments (E n ω) (S n ω)
      (X n ω)).1) (ν.map (fun z => (((C,Q z),(0,J z)),Sigma)))) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let c := (n:ℝ)⁻¹
      let U := (S n ω)*Aᵀ+E n ω
      let R := johansenResidualizer (S n ω)*(X n ω)
      (((c • ((S n ω)ᵀ*(S n ω)), c^2 • (Rᵀ*R)), (c • ((S n ω)ᵀ*U), c • (Rᵀ*U))), c • (Uᵀ*U)))
      (ν.map (fun z => (((C,Q z),(C*Aᵀ,J z)),Sigma+A*C*Aᵀ))) := by
  let seed (x : E₀) : JohansenMomentBlocks r d m := (((C,Q x),(0,J x)),Sigma)
  let T := johansenCoreStructural (d:=d) A
  have hSeed : Measurable seed := ((measurable_const.prodMk hQ).prodMk
    (measurable_const.prodMk hJ)).prodMk measurable_const
  have hT : Continuous T := continuous_johansenCoreStructural A
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed.aemeasurable).mpr inferInstance
  let L (n : ℕ) (ω : Ω) := T (johansenRawSampleMoments (E n ω) (S n ω) (X n ω)).1
  have hTM : Measurable T := hT.measurable
  let x (n : ℕ) (ω : Ω) : JohansenMomentBlocks r d m :=
    (johansenRawSampleMoments (E n ω) (S n ω) (X n ω)).1
  have hx : WeakConvergesOuter (fun _ => P) x (ν.map seed) := hCore
  have hL := hx.map T hT hTM.aemeasurable
  let G (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((S n ω)ᵀ*(S n ω))
  let K (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((X n ω)ᵀ*(S n ω))
  let J₀ (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((S n ω)ᵀ*(E n ω))
  let Δ (n : ℕ) (ω : Ω) : JohansenScoreCorrection d m :=
    ((n:ℝ)⁻¹ • (K n ω*(G n ω)⁻¹*(K n ω)ᵀ),K n ω*(G n ω)⁻¹*J₀ n ω)
  have hPert := johansen_fwl_perturbation_tendsto (P:=P) (r:=r) (d:=d) (m:=m) (C:=C) (G:=G) (K:=K) (E:=J₀) hC hG hMix hE
  have hΔ : TendstoInMeasure P Δ atTop (fun _ => 0) := by
    have ha := johansen_correction_inMeasure hPert.1
    have hb := johansen_correction_inMeasure hPert.2
    exact tendstoInMeasure_prodMk_const ha hb
  let _ : IsProbabilityMeasure ((ν.map seed).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).mpr inferInstance
  let P' := johansenSubtractCorrection (r:=r) (d:=d) (m:=m)
  have hP' : Continuous P' := continuous_johansenSubtractCorrection
  have hLP := johansen_weak_subtract_correction (P:=P) (r:=r) (d:=d) (m:=m) (X:=L) (Δ:=Δ) hL hΔ
  rw [Measure.map_map hT.measurable hSeed] at hLP
  have hMap : T ∘ seed = fun z => (((C,Q z),(C*Aᵀ,J z)),Sigma+A*C*Aᵀ) := by
    funext z
    simp [T,seed,johansenCoreStructural]
  rw [hMap] at hLP
  apply johansen_weak_agree_outside_vanishing_events hLP
    (fun n => {ω | ¬ IsUnit ((S n ω)ᵀ*(S n ω))}) hBad
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ae_of_all P fun ω hω => johansen_structural_correction_identity hn A (E n ω) (S n ω) (X n ω) (not_not.mp hω)

set_option maxHeartbeats 400000 in
/-- ECON Theorem 16.22. For a structural response, a full limiting law for the mixed block
is unnecessary. The actual residualized moments have the limit obtained
from the five core innovation moments and tightness of the mixed block. -/
theorem johansen_structural_fwl_from_tight_mixed {Ω E₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {r d m : ℕ} {ν : Measure E₀} [IsProbabilityMeasure ν]
    (A : Matrix (Fin m) (Fin r) ℝ)
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : IsUnit C)
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (Q : E₀ → Matrix (Fin d) (Fin d) ℝ) (J : E₀ → Matrix (Fin d) (Fin m) ℝ)
    (hQ : Measurable Q) (hJ : Measurable J)
    (hUnit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUnit ((S n ω)ᵀ*(S n ω)))
    (hG : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((S n ω)ᵀ*(S n ω))) i j)
      atTop (fun _ => C i j))
    (hE : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((S n ω)ᵀ*(E n ω))) i j)
      atTop (fun _ => 0))
    (hMix : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*(S n ω))) i j))
    (hCore : WeakConvergesOuter (fun _ => P) (fun n ω => (johansenRawSampleMoments (E n ω) (S n ω)
      (X n ω)).1) (ν.map (fun z => (((C,Q z),(0,J z)),Sigma)))) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let c := (n:ℝ)⁻¹
      let U := (S n ω)*Aᵀ+E n ω
      let R := johansenResidualizer (S n ω)*(X n ω)
      (((c • ((S n ω)ᵀ*(S n ω)), c^2 • (Rᵀ*R)), (c • ((S n ω)ᵀ*U), c • (Rᵀ*U))), c • (Uᵀ*U)))
      (ν.map (fun z => (((C,Q z),(C*Aᵀ,J z)),Sigma+A*C*Aᵀ))) := by
  have hBad : Tendsto (fun n => P.real {ω | ¬ IsUnit ((S n ω)ᵀ*(S n ω))}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hUnit] with n hn
    rw [measureReal_def,measure_eq_zero_iff_ae_notMem.mpr]
    · rfl
    · filter_upwards [hn] with ω hω
      exact not_not.mpr hω
  exact johansen_structural_fwl_from_tight_mixed_of_vanishing_events
    A E S X C hC Sigma Q J hQ hJ hBad hG hE hMix hCore

end Hansen_METRICS.Ch16
