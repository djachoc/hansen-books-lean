import Hansen_METRICS.Ch16.JohansenFitInProbability
import Hansen_METRICS.Ch16.JohansenFWLMomentLimit

/-! Joint sample-moment assembly under the structural Johansen response identity. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Read out response moments when the response is the stationary component
times its structural loading plus innovations. -/
def johansenStructuralMoments {r d m : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (z : JohansenRawMomentBlocks r d m) : JohansenRawMomentBlocks r d m :=
  let G := z.1.1.1.1
  let E := z.1.1.2.1
  let K := z.2
  (((z.1.1.1, (G*Aᵀ + E, K*Aᵀ + z.1.1.2.2)), z.1.2 + A*G*Aᵀ + A*E + Eᵀ*Aᵀ), K)

private theorem continuous_johansenStructuralMoments {r d m : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) :
    Continuous (johansenStructuralMoments (d:=d) A) := by
  let T := JohansenRawMomentBlocks r d m
  have hG : Continuous (fun z : T => z.1.1.1.1) := continuous_fst.fst.fst.fst
  have hE : Continuous (fun z : T => z.1.1.2.1) := continuous_fst.fst.snd.fst
  have hQ := (continuous_const (y:=A)).matrix_mul hG
  have hR := ((continuous_const (y:=A)).matrix_mul hE)
  have hV := hE.matrix_transpose.matrix_mul (continuous_const (y:=Aᵀ))
  have hS := (hG.matrix_mul (continuous_const (y:=Aᵀ))).add hE
  have hK := ((continuous_snd : Continuous (fun z : T => z.2)).matrix_mul
    (continuous_const (y:=Aᵀ))).add continuous_fst.fst.snd.snd
  exact ((continuous_fst.fst.fst.prodMk (hS.prodMk hK)).prodMk
    (((continuous_fst.snd.add (hQ.matrix_mul continuous_const)).add hR).add hV)).prodMk
    continuous_snd

/-- ECON Theorem 16.22. The structural sample response identity gives all its cross products
at the required normalizations. -/
theorem johansen_structural_sample_moments {n m r d : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (E : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    johansenRawSampleMoments (S*Aᵀ+E) S X =
      johansenStructuralMoments A (johansenRawSampleMoments E S X) := by
  dsimp only [johansenRawSampleMoments,johansenStructuralMoments]
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add,Matrix.transpose_smul,
    Matrix.mul_assoc]
  congr 2
  abel

/-- ECON Theorem 16.22. Once the primitive moments converge jointly, the structural response
identity and FWL yield the residualized moment law. The mixed moment can
have a random limit and disappears from the final response score. -/
theorem johansen_joint_structural_fwl_moment_limit {Ω D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {r d m : ℕ}
    {ν : Measure D} [IsProbabilityMeasure ν]
    (A : Matrix (Fin m) (Fin r) ℝ)
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : IsUnit C)
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (Q : D → Matrix (Fin d) (Fin d) ℝ)
    (J : D → Matrix (Fin d) (Fin m) ℝ)
    (D₀ : D → Matrix (Fin d) (Fin r) ℝ)
    (hQ : Measurable Q) (hJ : Measurable J) (hD : Measurable D₀)
    (hM : ∀ n, Measurable (fun ω => johansenRawSampleMoments (E n ω) (S n ω) (X n ω)))
    (hG : JohansenFitInProbability P (fun n ω => IsUnit ((S n ω)ᵀ*(S n ω))))
    (hLim : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (S n ω) (X n ω))
      (ν.map (fun x => ((((C,Q x),(0,J x)),Sigma),D₀ x)))) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let c := (n:ℝ)⁻¹
      let U := (S n ω)*Aᵀ+E n ω
      let R := johansenResidualizer (S n ω)*(X n ω)
      (((c • ((S n ω)ᵀ*(S n ω)), c^2 • (Rᵀ*R)), (c • ((S n ω)ᵀ*U), c • (Rᵀ*U))), c • (Uᵀ*U)))
      (ν.map (fun x => (((C,Q x),(C*Aᵀ,J x)), Sigma+A*C*Aᵀ))) := by
  let seed (x : D) : JohansenRawMomentBlocks r d m := ((((C,Q x),(0,J x)),Sigma),D₀ x)
  let f := johansenStructuralMoments (d:=d) A
  have hs : Measurable seed :=
    (((measurable_const.prodMk hQ).prodMk (measurable_const.prodMk hJ)).prodMk
      measurable_const).prodMk hD
  have hf : Continuous f := continuous_johansenStructuralMoments A
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((ν.map seed).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hPos : ∀ᵐ z ∂(ν.map seed).map f, IsUnit z.1.1.1.1 := by
    rw [Measure.map_map hf.measurable hs]
    have hm : MeasurableSet {z : JohansenRawMomentBlocks r d m | IsUnit z.1.1.1.1} := by
      simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp measurable_fst.fst.fst.fst) measurable_const).compl
    exact (ae_map_iff (hf.measurable.comp hs).aemeasurable hm).2 (ae_of_all ν fun _ => hC)
  have h₀ := hLim.map f hf hf.measurable.aemeasurable
  have h₁ := johansen_joint_fwl_moment_limit h₀ (fun n => hf.measurable.comp (hM n)) hPos
  have he : JohansenFitInProbability P (fun n ω => johansenMomentFWL (n:ℝ)⁻¹
      (f (johansenRawSampleMoments (E n ω) (S n ω) (X n ω))) =
        (let c := (n:ℝ)⁻¹
         let U := (S n ω)*Aᵀ+E n ω
         let R := johansenResidualizer (S n ω)*(X n ω)
         (((c • ((S n ω)ᵀ*(S n ω)), c^2 • (Rᵀ*R)),
           (c • ((S n ω)ᵀ*U), c • (Rᵀ*U))), c • (Uᵀ*U)))) := by
    apply hG.mono
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ae_of_all _ fun ω hGw => by
      dsimp only [f]
      rw [← johansen_structural_sample_moments]
      exact johansen_sample_moment_fwl hn _ _ _ hGw
  have hmoment := he.transfer h₁
  have hMap : Measurable (johansenMomentFWL (r:=r) (d:=d) (m:=m) 0) :=
    measurable_johansenMomentFWL.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_map hf.measurable hs, Measure.map_map hMap (hf.measurable.comp hs)] at hmoment
  convert hmoment using 1
  congr 1
  funext x
  change (((C,Q x),(C*Aᵀ,J x)),Sigma+A*C*Aᵀ) =
    johansenMomentFWL 0 (f (seed x))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hC
  simp only [johansenMomentFWL,johansenStructuralMoments,f,seed,zero_smul,sub_zero,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,Matrix.transpose_zero]
  have hz : D₀ x*C⁻¹*(C*Aᵀ) = D₀ x*Aᵀ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc C⁻¹ C Aᵀ,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul]
  rw [hz,add_sub_cancel_left]

end Hansen_METRICS.Ch16
