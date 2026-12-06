import Hansen_METRICS.Ch16.JohansenShortMomentAlgebra
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.OuterContinuousReadout

/-! The joint weak limit after removing observed lag controls. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_short_readout_inverse_measurable {q : ℕ} :
    Measurable (Inv.inv : Matrix (Fin q) (Fin q) ℝ → Matrix (Fin q) (Fin q) ℝ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact continuous_id.matrix_det.measurable.inv.mul
    (((continuous_apply j).comp (continuous_apply i)).comp continuous_id.matrix_adjugate).measurable

private theorem continuous_johansenRemoveShortMoments {s q r d m : ℕ}
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ) :
    Continuous (fun z : (JohansenRawMomentBlocks s d m × ℝ) × Matrix (Fin q) (Fin q) ℝ =>
      johansenRemoveShortMoments Z S z.1.2 z.1.1 z.2) := by
  let U := (JohansenRawMomentBlocks s d m × ℝ) × Matrix (Fin q) (Fin q) ℝ
  have hW : Continuous (fun z : U => z.1.1.1.1.1.1) := continuous_fst.fst.fst.fst.fst.fst
  have hQ : Continuous (fun z : U => z.1.1.1.1.1.2) := continuous_fst.fst.fst.fst.fst.snd
  have hF : Continuous (fun z : U => z.1.1.1.1.2.1) := continuous_fst.fst.fst.fst.snd.fst
  have hJ : Continuous (fun z : U => z.1.1.1.1.2.2) := continuous_fst.fst.fst.fst.snd.snd
  have hV : Continuous (fun z : U => z.1.1.1.2) := continuous_fst.fst.fst.snd
  have hK : Continuous (fun z : U => z.1.1.2) := continuous_fst.fst.snd
  have hc : Continuous (fun z : U => z.1.2) := continuous_fst.snd
  have hD : Continuous (fun z : U => z.2) := continuous_snd
  have hsW := (continuous_const (y:=Sᵀ)).matrix_mul hW
  have hzW := (continuous_const (y:=Zᵀ)).matrix_mul hW
  have hsz := hsW.matrix_mul (continuous_const (y:=Z))
  have hzs := hzW.matrix_mul (continuous_const (y:=S))
  have hxz := hK.matrix_mul (continuous_const (y:=Z))
  have hze := (continuous_const (y:=Zᵀ)).matrix_mul hF
  have hsInv := hsz.matrix_mul hD
  have hxInv := hxz.matrix_mul hD
  have hS := (hsW.matrix_mul (continuous_const (y:=S))).sub (hsInv.matrix_mul hzs)
  have hX := hQ.sub (hc.smul (hxInv.matrix_mul hxz.matrix_transpose))
  have hY := ((continuous_const (y:=Sᵀ)).matrix_mul hF).sub (hsInv.matrix_mul hze)
  have hI := hJ.sub (hxInv.matrix_mul hze)
  have hE := hV.sub ((hze.matrix_transpose.matrix_mul hD).matrix_mul hze)
  have hR := (hK.matrix_mul (continuous_const (y:=S))).sub (hxInv.matrix_mul hzs)
  exact (((hS.prodMk hX).prodMk (hY.prodMk hI)).prodMk hE).prodMk hR

private theorem johansen_short_measurable_mul {T i j k : Type*} [MeasurableSpace T]
    [Fintype i] [Fintype j] [Fintype k]
    {A : T → Matrix i j ℝ} {B : T → Matrix j k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA).mul
      (((measurable_pi_apply k).comp (measurable_pi_apply j)).comp hB)

theorem johansen_short_readout_measurable {s q r d m : ℕ}
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ) :
    Measurable (fun z : JohansenRawMomentBlocks s d m × ℝ =>
      johansenRemoveShortReadout Z S z.2 z.1) := by
  let T := JohansenRawMomentBlocks s d m × ℝ
  have hW : Measurable (fun z : T => z.1.1.1.1.1) := measurable_fst.fst.fst.fst.fst
  have hQ : Measurable (fun z : T => z.1.1.1.1.2) := measurable_fst.fst.fst.fst.snd
  have hF : Measurable (fun z : T => z.1.1.1.2.1) := measurable_fst.fst.fst.snd.fst
  have hJ : Measurable (fun z : T => z.1.1.1.2.2) := measurable_fst.fst.fst.snd.snd
  have hV : Measurable (fun z : T => z.1.1.2) := measurable_fst.fst.snd
  have hK : Measurable (fun z : T => z.1.2) := measurable_fst.snd
  have hD := johansen_short_readout_inverse_measurable.comp
    (johansen_short_measurable_mul (johansen_short_measurable_mul (measurable_const (a:=Zᵀ)) hW)
      (measurable_const (a:=Z)))
  have hsz := johansen_short_measurable_mul
    (johansen_short_measurable_mul (measurable_const (a:=Sᵀ)) hW) (measurable_const (a:=Z))
  have hzs := johansen_short_measurable_mul
    (johansen_short_measurable_mul (measurable_const (a:=Zᵀ)) hW) (measurable_const (a:=S))
  have hxz := johansen_short_measurable_mul hK (measurable_const (a:=Z))
  have hze := johansen_short_measurable_mul (measurable_const (a:=Zᵀ)) hF
  have hxt := continuous_id.matrix_transpose.measurable.comp hxz
  have hzt := continuous_id.matrix_transpose.measurable.comp hze
  have hsi := johansen_short_measurable_mul hsz hD
  have hxi := johansen_short_measurable_mul hxz hD
  have hS := (johansen_short_measurable_mul
    (johansen_short_measurable_mul (measurable_const (a:=Sᵀ)) hW) (measurable_const (a:=S))).sub
    (johansen_short_measurable_mul hsi hzs)
  have hX := hQ.sub (measurable_snd.smul (johansen_short_measurable_mul hxi hxt))
  have hY := (johansen_short_measurable_mul (measurable_const (a:=Sᵀ)) hF).sub
    (johansen_short_measurable_mul hsi hze)
  have hI := hJ.sub (johansen_short_measurable_mul hxi hze)
  have hE := hV.sub (johansen_short_measurable_mul (johansen_short_measurable_mul hzt hD) hze)
  have hR := (johansen_short_measurable_mul hK (measurable_const (a:=S))).sub
    (johansen_short_measurable_mul hxi hzs)
  exact (((hS.prodMk hX).prodMk (hY.prodMk hI)).prodMk hE).prodMk hR
set_option maxHeartbeats 1800000 in
/-- ECON Theorem 16.22. The joint short-run readout is continuous in distribution at a
probability limit with an almost surely nonsingular short-run Gram. -/
theorem johansen_joint_short_readout_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s q r d m : ℕ}
    {ν : Measure (JohansenRawMomentBlocks s d m)} [IsProbabilityMeasure ν]
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ)
    (x : ℕ → Ω → JohansenRawMomentBlocks s d m)
    (hM : ∀ n, Measurable (x n))
    (h : WeakConvergesOuter (fun _ => P) x ν)
    (hZ : ∀ᵐ z ∂ν, IsUnit (Zᵀ*z.1.1.1.1*Z)) :
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRemoveShortReadout Z S (n:ℝ)⁻¹ (x n ω))
      (ν.map (johansenRemoveShortReadout Z S 0)) := by
  let T := JohansenRawMomentBlocks s d m
  let U := T × ℝ
  let embed (z : T) : U := (z,0)
  let f (z : U) := johansenRemoveShortReadout Z S z.2 z.1
  let g (z : U) := Zᵀ*z.1.1.1.1.1*Z
  have hg : Continuous g := ((continuous_const (y:=Zᵀ)).matrix_mul
    continuous_fst.fst.fst.fst.fst).matrix_mul continuous_const
  have hf' : Continuous (fun v : U × Matrix (Fin q) (Fin q) ℝ =>
      johansenRemoveShortMoments Z S v.1.2 v.1.1 v.2) :=
    continuous_johansenRemoveShortMoments Z S
  have hf : Measurable f := johansen_short_readout_measurable Z S
  have he : Measurable embed := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map embed) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n:ℝ)⁻¹) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hOk : ∀ᵐ v ∂ν.map embed, IsUnit (g v) := by
    have hSet : MeasurableSet {v : U | IsUnit (g v)} := by
      simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun hg.matrix_det.measurable measurable_const).compl
    apply (ae_map_iff he.aemeasurable hSet).mpr
    exact hZ
  have hfAt : ∀ᵐ v ∂ν.map embed, ContinuousAt f v := by
    filter_upwards [hOk] with v hv
    have hi : ContinuousAt (Inv.inv : Matrix (Fin q) (Fin q) ℝ → _) (g v) :=
      continuousAt_matrix_inv _ (by
        rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hv).ne_zero)
    have hiG : ContinuousAt (fun z : U => (g z)⁻¹) v := hi.comp hg.continuousAt
    have hPair : ContinuousAt (fun z : U => (z,(g z)⁻¹)) v :=
      continuous_id.continuousAt.prodMk hiG
    let read (z : U × Matrix (Fin q) (Fin q) ℝ) :=
      johansenRemoveShortMoments Z S z.1.2 z.1.1 z.2
    have hfAt' : ContinuousAt read (v,(g v)⁻¹) := hf'.continuousAt
    change ContinuousAt (read ∘ fun z : U => (z,(g z)⁻¹)) v
    exact ContinuousAt.comp (f:=fun z : U => (z,(g z)⁻¹)) hfAt' hPair
  have hApp : WeakConvergesOuter (fun _ => P) (fun n ω => (x n ω,(n:ℝ)⁻¹)) (ν.map embed) :=
    forward_append_inMeasure h hc
  have hOut : WeakConvergesOuter (fun _ => P) (fun n ω => f (x n ω,(n:ℝ)⁻¹))
      ((ν.map embed).map f) :=
    outer_weakConverges_ae_continuous_readout (g:=f) hApp hf
      (fun n => hf.comp ((hM n).prodMk measurable_const)) hfAt
  have hComp : f ∘ embed = johansenRemoveShortReadout Z S 0 := by
    funext z
    rfl
  rw [Measure.map_map hf he,hComp] at hOut
  exact hOut

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 16.22. The primitive joint weak law passes through the short-run projection
when the limiting stationary lag Gram is invertible. -/
theorem johansen_joint_remove_short_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s q r d m : ℕ}
    {ν : Measure (JohansenRawMomentBlocks s d m)} [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ)
    (hM : ∀ n, Measurable (fun ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)))
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)) ν)
    (hZ : ∀ᵐ z ∂ν, IsUnit (Zᵀ*z.1.1.1.1*Z)) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let M := johansenResidualizer (W n ω*Z)
      johansenRawSampleMoments (M*E n ω) (M*(W n ω*S)) (M*X n ω))
      (ν.map (johansenRemoveShortReadout Z S 0)) := by
  let x (n : ℕ) (ω : Ω) : JohansenRawMomentBlocks s d m :=
    johansenRawSampleMoments (E n ω) (W n ω) (X n ω)
  have hOut := johansen_joint_short_readout_of_moments Z S x hM h hZ
  intro test
  refine (hOut test).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply congrArg (fun c : ℝ≥0∞ => c.toReal - ‖test‖*(P Set.univ).toReal)
  apply outerExpectation_congr_ae
  exact ae_of_all P fun ω => congrArg (fun z => ENNReal.ofReal (test z + ‖test‖))
    (johansen_sample_remove_short_moments hn (E n ω) (W n ω) (X n ω) Z S).symm

end Hansen_METRICS.Ch16
