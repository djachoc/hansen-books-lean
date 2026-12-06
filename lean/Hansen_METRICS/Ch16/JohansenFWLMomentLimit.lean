import Hansen_METRICS.Ch16.JohansenMomentReciprocal
import Hansen_METRICS.Ch16.JohansenFWLGram
import Hansen_METRICS.Ch16.CointegratingVaryingReadout

/-! Joint moment transfer for the stationary Johansen projection. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The normalized design moments plus the mixed integrated-stationary block
before the final stationary projection. -/
abbrev JohansenRawMomentBlocks (r d m : ℕ) :=
  JohansenMomentBlocks r d m × Matrix (Fin d) (Fin r) ℝ

/-- ECON Theorem 16.22. The ordinary FWL update in the scales of the Johansen sample moments. -/
def johansenMomentFWL {r d m : ℕ} (c : ℝ) (z : JohansenRawMomentBlocks r d m) :
    JohansenMomentBlocks r d m :=
  let G := z.1.1.1.1
  let H := z.1.1.1.2
  let A := z.1.1.2.1
  let B := z.1.1.2.2
  let K := z.2 * G⁻¹
  (((G, H-c • (K*z.2ᵀ)), (A, B-K*A)), z.1.2)

/-- ECON Theorem 16.22. The normalized sample moments prior to the stationary projection. -/
def johansenRawSampleMoments {n m r d : ℕ} (U : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    JohansenRawMomentBlocks r d m :=
  let c := (n:ℝ)⁻¹
  ((((c • (Sᵀ*S), c^2 • (Xᵀ*X)),(c • (Sᵀ*U), c • (Xᵀ*U))), c • (Uᵀ*U)), c • (Xᵀ*S))

/-- ECON Theorem 16.22. The normalized residualized Gram and score are exact moment updates. -/
theorem johansen_sample_moment_fwl {n m r d : ℕ} (hn : 0 < n)
    (U : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (hS : IsUnit (Sᵀ*S)) :
    let c := (n:ℝ)⁻¹
    let R := johansenResidualizer S*X
    johansenMomentFWL c (johansenRawSampleMoments U S X) =
      (((c • (Sᵀ*S), c^2 • (Rᵀ*R)), (c • (Sᵀ*U), c • (Rᵀ*U))), c • (Uᵀ*U)) := by
  intro c R
  have hGt : (c • (Xᵀ*S))ᵀ = c • (Sᵀ*X) := by
    rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]
  let A : Matrix (Fin m) (Fin r) ℝ := 0
  have hResponse : U = S*Aᵀ + U := by simp [A]
  have hB := (johansen_stationary_fwl_normalized_cross hn S X A U U hS hResponse).2
  have hG := johansen_stationary_fwl_normalized_gram hn S X hS
  dsimp only [johansenMomentFWL,johansenRawSampleMoments]
  rw [hGt,← hG,← hB]

private theorem measurable_matrix_mul {T i j k : Type*} [MeasurableSpace T]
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

/-- ECON Theorem 16.22. The FWL moment map is measurable, including singular finite-sample Grams. -/
theorem measurable_johansenMomentFWL {r d m : ℕ} :
    Measurable (fun z : JohansenRawMomentBlocks r d m × ℝ => johansenMomentFWL z.2 z.1) := by
  let T := JohansenRawMomentBlocks r d m × ℝ
  have hG : Measurable (fun z : T => z.1.1.1.1.1) := measurable_fst.fst.fst.fst.fst
  have hI : Measurable (fun z : T => z.1.1.1.1.1⁻¹) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (continuous_id.matrix_det.measurable.comp hG).inv.mul
      ((((continuous_apply j).comp (continuous_apply i) :
        Continuous (fun M : Matrix (Fin r) (Fin r) ℝ => M i j)).comp
        continuous_id.matrix_adjugate).measurable.comp hG)
  have hX : Measurable (fun z : T => z.1.2) := measurable_fst.snd
  have hK := measurable_matrix_mul hX hI
  have hXt : Measurable (fun z : T => (z.1.2)ᵀ) :=
    continuous_id.matrix_transpose.measurable.comp hX
  have hA : Measurable (fun z : T => z.1.1.1.2.1) := measurable_fst.fst.fst.snd.fst
  exact ((hG.prodMk
      (measurable_fst.fst.fst.fst.snd.sub (measurable_snd.smul (measurable_matrix_mul hK hXt)))).prodMk
      (hA.prodMk (measurable_fst.fst.fst.snd.snd.sub (measurable_matrix_mul hK hA)))).prodMk
      measurable_fst.fst.snd

/-- ECON Theorem 16.22. Joint convergence survives the FWL update at every invertible limit
stationary Gram. The integrated Gram correction disappears at the smaller
scale, and the integrated response correction remains in the limiting map. -/
theorem johansen_joint_fwl_moment_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r d m : ℕ}
    {ν : Measure (JohansenRawMomentBlocks r d m)} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → JohansenRawMomentBlocks r d m}
    (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hM : ∀ n, Measurable (X n))
    (hPos : ∀ᵐ z ∂ν, IsUnit z.1.1.1.1) :
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenMomentFWL (n:ℝ)⁻¹ (X n ω))
      (ν.map (johansenMomentFWL 0)) := by
  let T := JohansenRawMomentBlocks r d m
  let g := johansenMomentFWL (r:=r) (d:=d) (m:=m) 0
  let G (n : ℕ) := johansenMomentFWL (r:=r) (d:=d) (m:=m) (n:ℝ)⁻¹
  let hMeas := measurable_johansenMomentFWL (r:=r) (d:=d) (m:=m)
  have hmg : Measurable g := hMeas.comp (measurable_id.prodMk measurable_const)
  refine outer_weakConverges_varying_readout (G:=G) hX hmg.aemeasurable
    (fun n => hMeas.comp ((hM n).prodMk measurable_const))
    (Eventually.of_forall fun n => ae_of_all P fun _ => rfl) ?_
  filter_upwards [hPos] with z hz n q hn hq
  have hN : Tendsto (fun k => ((n k:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hG := (continuous_fst.fst.fst.fst : Continuous (fun z : T => z.1.1.1.1)).continuousAt.tendsto.comp hq
  have hI : Tendsto (fun k => ((q k).1.1.1.1)⁻¹) atTop (𝓝 (z.1.1.1.1⁻¹)) := by
    have hInv : ContinuousAt (Inv.inv : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ)
        z.1.1.1.1 :=
      continuousAt_matrix_inv _ (by
        rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hz).ne_zero)
    exact hInv.tendsto.comp hG
  have mulLimit {i j k : ℕ} {R : ℕ → Matrix (Fin i) (Fin j) ℝ} {S : ℕ → Matrix (Fin j) (Fin k) ℝ}
      {r₀ : Matrix (Fin i) (Fin j) ℝ} {s₀ : Matrix (Fin j) (Fin k) ℝ}
      (hR : Tendsto R atTop (𝓝 r₀)) (hS : Tendsto S atTop (𝓝 s₀)) :
      Tendsto (fun k => R k * S k) atTop (𝓝 (r₀*s₀)) :=
    ((continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto).comp (hR.prodMk_nhds hS)
  have hD := (continuous_snd : Continuous (fun z : T => z.2)).continuousAt.tendsto.comp hq
  have hK := mulLimit hD hI
  have hDt := continuous_id.matrix_transpose.continuousAt.tendsto.comp hD
  have hQ := (continuous_fst.fst.fst.snd : Continuous (fun z : T => z.1.1.1.2)).continuousAt.tendsto.comp hq
  have hGram := hQ.sub (hN.smul (mulLimit hK hDt))
  have hA := (continuous_fst.fst.snd.fst : Continuous (fun z : T => z.1.1.2.1)).continuousAt.tendsto.comp hq
  have hL := (continuous_fst.fst.snd.snd : Continuous (fun z : T => z.1.1.2.2)).continuousAt.tendsto.comp hq
  have hB := hL.sub (mulLimit hK hA)
  have hR := (continuous_fst.snd : Continuous (fun z : T => z.1.2)).continuousAt.tendsto.comp hq
  exact ((hG.prodMk_nhds hGram).prodMk_nhds (hA.prodMk_nhds hB)).prodMk_nhds hR

end Hansen_METRICS.Ch16
