import Hansen_METRICS.Ch12.WeakIVOLS
import Hansen_METRICS.Ch12.WeakIVGaussianRank
import Hansen_PSE.Common.StochasticOrder

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12
open Hansen_PSE.Common

/-- ECON Theorem 12.18. Rectangular matrix products preserve measurability. -/
theorem matrixMeasurable_mul {E : Type*} [MeasurableSpace E] {m n p : ℕ}
    {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x => A x * B x) := by
  change Measurable (fun (x : E) (i : Fin m) (j : Fin p) => (A x * B x) i j)
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    Finset.measurable_fun_sum Finset.univ (fun r _ =>
      ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp hB)))

/-- ECON Theorem 12.18. Matrix-vector products preserve measurability. -/
theorem matrixMeasurable_mulVec {E : Type*} [MeasurableSpace E] {m n : ℕ}
    {A : E → Matrix (Fin m) (Fin n) ℝ} {v : E → Fin n → ℝ}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x => A x *ᵥ v x) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Finset.measurable_fun_sum Finset.univ (fun r _ =>
    ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply r).comp hv))

/-- ECON Theorem 12.18. Totalized inversion is continuous at an invertible matrix. -/
theorem continuousAt_nonsingInv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) : ContinuousAt (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) A := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).1 hA))

/-- ECON Theorem 12.18. Totalized matrix inversion is Borel measurable. -/
theorem measurable_nonsingInv {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) := by
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) =
      fun M => M.det⁻¹ • M.adjugate := by
    funext M
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- ECON Theorem 12.18. Arrange the reduced-form score coordinates as a matrix. -/
def weakIVXi {k ℓ : ℕ} (x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)) :
    Matrix (Fin ℓ) (Fin (1+k)) ℝ := Matrix.of fun a j => x (j, a)

/-- ECON Theorem 12.18. The score rearrangement is continuous. -/
theorem continuous_weakIVXi {k ℓ : ℕ} :
    Continuous (weakIVXi (k := k) (ℓ := ℓ)) :=
  continuous_matrix fun a j => PiLp.continuous_apply 2 _ (j, a)

private theorem ae_weakIVGram_posDef {k ℓ : ℕ} (horder : k ≤ ℓ)
    {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hQ : Q.PosDef)
    {S : Matrix (Fin (1+k) × Fin ℓ) (Fin (1+k) × Fin ℓ) ℝ} (hS : S.PosDef)
    (C : Matrix (Fin ℓ) (Fin k) ℝ) :
    ∀ᵐ x ∂multivariateGaussian 0 S,
      let A := Q * C + (weakIVXi x).submatrix id (Fin.natAdd 1)
      (Aᵀ * Q⁻¹ * A).PosDef := by
  have hD := ae_linearIndependent_weakIVGaussian_tail horder hS
    (Fin.cons (0 : Fin ℓ → ℝ) ((Q * C).col))
  filter_upwards [hD] with x hx
  let A := Q * C + (weakIVXi x).submatrix id (Fin.natAdd 1)
  have heq : Fin.tail (Fin.cons (0 : Fin ℓ → ℝ) (Q * C).col + weakIVColumnsEquiv k ℓ x) =
      A.col := by
    funext j i
    change (Q * C) i j + x.ofLp (finCongr (Nat.add_comm k 1) j.succ, i) =
      (Q * C) i j + x.ofLp (Fin.natAdd 1 j, i)
    have hIdx : finCongr (Nat.add_comm k 1) j.succ = Fin.natAdd 1 j := by
      apply Fin.ext
      simp [Fin.natAdd, Nat.add_comm]
    rw [hIdx]
  have hA : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr (heq ▸ hx)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.inv.conjTranspose_mul_mul_same hA

/-- ECON Theorem 12.18. Continuous mapping for weak-IV 2SLS in scaled moment form. -/
theorem weakIV_2sls_moment_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} (horder : k ≤ ℓ)
    {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hQ : Q.PosDef)
    {S : Matrix (Fin (1+k) × Fin ℓ) (Fin (1+k) × Fin ℓ) ℝ} (hS : S.PosDef)
    {ξ : Ω' → EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)}
    (hξ : HasLaw ξ (multivariateGaussian 0 S) P')
    (C : Matrix (Fin ℓ) (Fin k) ℝ) (γ : Fin (1+k) → ℝ) (β : EuclideanSpace ℝ (Fin k))
    {Qn : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hQn : TendstoInMeasure P Qn atTop (fun _ => Q))
    (hQMeas : ∀ n, AEMeasurable (Qn n) P)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)}
    (hW : TendstoInDistribution W atTop ξ (fun _ => P) P') :
    TendstoInDistribution
      (fun n ω =>
        let X := Qn n ω * C + (weakIVXi (W n ω)).submatrix id (Fin.natAdd 1)
        let e := weakIVXi (W n ω) *ᵥ γ
        (WithLp.toLp 2 ((Xᵀ * (Qn n ω)⁻¹ * X)⁻¹ *ᵥ
          ((Xᵀ * (Qn n ω)⁻¹) *ᵥ (X *ᵥ β.ofLp + e))) : EuclideanSpace ℝ (Fin k)) - β)
      atTop (fun ω' =>
        let X := Q * C + (weakIVXi (ξ ω')).submatrix id (Fin.natAdd 1)
        let e := weakIVXi (ξ ω') *ᵥ γ
        WithLp.toLp 2 ((Xᵀ * Q⁻¹ * X)⁻¹ *ᵥ ((Xᵀ * Q⁻¹) *ᵥ e))) (fun _ => P) P' := by
  let V := EuclideanSpace ℝ (Fin ℓ × Fin ℓ)
  let vec (M : Matrix (Fin ℓ) (Fin ℓ) ℝ) : V := WithLp.toLp 2 (fun p => M p.1 p.2)
  let mat (v : V) : Matrix (Fin ℓ) (Fin ℓ) ℝ := Matrix.of fun a b => v (a,b)
  have hVecMap : Continuous vec := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)
  have hMat : Continuous mat := continuous_matrix fun a b => PiLp.continuous_apply 2 _ (a,b)
  have hVecMeas : Measurable vec := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  let E := EuclideanSpace ℝ (Fin (1+k) × Fin ℓ) × V
  let X (q : E) := mat q.2 * C + (weakIVXi q.1).submatrix id (Fin.natAdd 1)
  let e (q : E) := weakIVXi q.1 *ᵥ γ
  let Ut (q : E) := (X q)ᵀ * (mat q.2)⁻¹
  let G (q : E) := Ut q * X q
  let Y (q : E) := X q *ᵥ β.ofLp + e q
  let F (q : E) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 ((G q)⁻¹ *ᵥ (Ut q *ᵥ Y q)) - β
  have hX : Continuous X := ((hMat.comp continuous_snd).matrix_mul continuous_const).add
    ((continuous_weakIVXi.comp continuous_fst).matrix_submatrix _ _)
  have he : Continuous e := (continuous_weakIVXi.comp continuous_fst).matrix_mulVec continuous_const
  have hY : Continuous Y := (hX.matrix_mulVec continuous_const).add he
  have hMult {m n p : ℕ} :
      Continuous (fun y : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ => y.1 * y.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hVec {m n : ℕ} :
      Continuous (fun y : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) => y.1 *ᵥ y.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hUtMeas : Measurable Ut := matrixMeasurable_mul hX.matrix_transpose.measurable
    (measurable_nonsingInv.comp (hMat.comp continuous_snd).measurable)
  have hGMeas : Measurable G := matrixMeasurable_mul hUtMeas hX.measurable
  have hF : Measurable F := ((PiLp.continuous_toLp 2 _).measurable.comp
    (matrixMeasurable_mulVec (measurable_nonsingInv.comp hGMeas)
      (matrixMeasurable_mulVec hUtMeas hY.measurable))).sub measurable_const
  have hGramGauss := ae_weakIVGram_posDef horder hQ hS C
  have hGramSet : MeasurableSet {x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ) |
      IsUnit (G (x,vec Q))} := by
    have hEq : {x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ) | IsUnit (G (x,vec Q))} =
        {x | (G (x,vec Q)).det ≠ 0} := by
      ext x
      exact (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
    rw [hEq]
    have hDet : Measurable (fun x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ) => (G (x,vec Q)).det) :=
      (continuous_id.matrix_det.measurable).comp (hGMeas.comp (measurable_id.prodMk measurable_const))
    exact (measurableSet_eq_fun hDet measurable_const).compl
  have hGramLaw : ∀ᵐ ω' ∂P', IsUnit (G (ξ ω',vec Q)) := by
    apply (ae_map_iff hξ.aemeasurable hGramSet).1
    rw [hξ.map_eq]
    filter_upwards [hGramGauss] with x hx
    exact hx.isUnit
  have hFcont : ∀ᵐ ω' ∂P', ContinuousAt F (ξ ω', vec Q) := by
    filter_upwards [hGramLaw] with ω' hGram
    have hUt : ContinuousAt Ut (ξ ω', vec Q) :=
      hMult.continuousAt.comp (hX.matrix_transpose.continuousAt.prodMk
        ((continuousAt_nonsingInv Q hQ.isUnit).comp (hMat.continuousAt.comp continuousAt_snd)))
    have hG : ContinuousAt G (ξ ω', vec Q) :=
      hMult.continuousAt.comp (hUt.prodMk hX.continuousAt)
    exact ((PiLp.continuous_toLp 2 _).continuousAt.comp
      (hVec.continuousAt.comp (((continuousAt_nonsingInv _ hGram).comp hG).prodMk
        (hVec.continuousAt.comp (hUt.prodMk hY.continuousAt))))).sub continuousAt_const
  have hQv := tendstoInMeasure_comp_continuousAt_const hVecMap.continuousAt hQn
  have hMapped := tendstoInDistribution_comp_of_ae_continuousAt
    (hW.prodMk_of_tendstoInMeasure_const W _ ξ hQv
      (fun n => hVecMeas.comp_aemeasurable (hQMeas n))) hF hFcont
  refine hMapped.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
  filter_upwards [hGramLaw] with ω hGram
  change F (ξ ω,vec Q) = WithLp.toLp 2 ((G (ξ ω,vec Q))⁻¹ *ᵥ (Ut (ξ ω,vec Q) *ᵥ e (ξ ω,vec Q)))
  let q : E := (ξ ω,vec Q)
  change F q = WithLp.toLp 2 ((G q)⁻¹ *ᵥ (Ut q *ᵥ e q))
  have hUnit := (Matrix.isUnit_iff_isUnit_det _).1 hGram
  dsimp only [F, Y]
  rw [Matrix.mulVec_add, Matrix.mulVec_add]
  rw [Matrix.mulVec_mulVec β.ofLp (Ut q) (X q)]
  change WithLp.toLp 2 ((G q)⁻¹ *ᵥ (G q *ᵥ β.ofLp) + _) - β = _
  rw [Matrix.mulVec_mulVec β.ofLp (G q)⁻¹ (G q),
    Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec]
  apply PiLp.ext
  intro j
  change β j + _ - β j = _
  exact add_sub_cancel_left _ _

private theorem weakIV_sum_apply {ι J : Type*} [Fintype J] (s : Finset ι)
    (f : ι → EuclideanSpace ℝ J) (j : J) :
    (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by simp

private theorem weakIV_scaled_formula {Ω : Type*} {k ℓ : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k))) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (C : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    let X (i : ℕ) (w : Ω) : EuclideanSpace ℝ (Fin k) :=
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i w).ofLp) +
        WithLp.toLp 2 (fun j => u i w (Fin.natAdd 1 j))
    let Y (i : ℕ) (w : Ω) : ℝ :=
      ⟪X i w, β⟫ + (u i w (Fin.castAdd k (0 : Fin 1)) -
        ⟪(WithLp.toLp 2 (fun j => u i w (Fin.natAdd 1 j)) : EuclideanSpace ℝ (Fin k)), β⟫)
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    let Q := sampleCrossMat Z Z n ω
    let Ξ := weakIVXi ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, weakIVScore (u i ω,Z i ω))
    let A := Q * C + Ξ.submatrix id (Fin.natAdd 1)
    let e := Ξ *ᵥ γ
    WithLp.toLp 2 ((Aᵀ * Q⁻¹ * A)⁻¹ *ᵥ ((Aᵀ * Q⁻¹) *ᵥ (A *ᵥ β.ofLp + e))) =
      twoSLSEstimator Y X Z n ω := by
  intro X Y γ Q Ξ A e
  by_cases hn : n = 0
  · subst n
    simp [A, Q, Ξ, e, weakIVXi, sampleCrossMat, Ch07.sampleCross, twoSLSEstimator]
  let s := Real.sqrt (n : ℝ)
  have hsn : s ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
  have hs2 : s * s = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hsnorm : s * (n : ℝ)⁻¹ = s⁻¹ := by
    rw [← hs2, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hsn, one_mul]
  have hXi (a : Fin ℓ) (j : Fin (1+k)) : Ξ a j =
      s⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * u i ω j := by
    dsimp only [Ξ, weakIVXi, Matrix.of_apply]
    rw [PiLp.smul_apply, weakIV_sum_apply]
    simp [s, weakIVScore, mul_comm]
  have hSignal (a : Fin ℓ) (j : Fin k) : (Q * C) a j =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * (Cᵀ *ᵥ (Z i ω).ofLp) j := by
    simp only [Q, sampleCrossMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hZX : s • sampleCrossMat Z X n ω = A := by
    ext a j
    rw [show A a j = (Q * C) a j + Ξ a (Fin.natAdd 1 j) from rfl, hSignal, hXi]
    simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
      ← mul_assoc, hsnorm]
    simp only [X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change s⁻¹ * ((Z i ω).ofLp a * (s⁻¹ * (Cᵀ *ᵥ (Z i ω).ofLp) j)) + _ = _
    rw [← hs2, _root_.mul_inv_rev]
    ring
  have hUγ (i : ℕ) : ((fun j => u i ω j) ⬝ᵥ γ) =
      u i ω (Fin.castAdd k (0 : Fin 1)) -
        ⟪(WithLp.toLp 2 (fun j => u i ω (Fin.natAdd 1 j)) : EuclideanSpace ℝ (Fin k)), β⟫ := by
    simp [dotProduct, γ, Fin.sum_univ_add, PiLp.inner_apply, Finset.sum_neg_distrib,
      sub_eq_add_neg, mul_comm]
  have hZY : s • (Ch07.sampleCross Z Y n ω).ofLp = A *ᵥ β.ofLp + e := by
    rw [← hZX]
    funext a
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Ch07.sampleCross, PiLp.smul_apply,
      weakIV_sum_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      sampleCrossMat, Matrix.sum_apply, Matrix.of_apply, ← mul_assoc, hsnorm, e, hXi]
    have hY (i : ℕ) : Y i ω = ∑ j : Fin k, X i ω j * β j + ∑ j, u i ω j * γ j := by
      rw [show (∑ j, u i ω j * γ j) = ((fun j => u i ω j) ⬝ᵥ γ) from rfl, hUγ]
      simp [Y, PiLp.inner_apply, mul_comm]
    simp_rw [hY, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  have hTranspose : (sampleCrossMat Z X n ω)ᵀ = sampleCrossMat X Z n ω := by
    ext a j
    simp [sampleCrossMat, Matrix.sum_apply, mul_comm]
  rw [← hZY, ← hZX, Matrix.transpose_smul, hTranspose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [Ch07.matrix_smul_inv (mul_ne_zero hsn hsn)]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec]
  rw [Matrix.smul_mul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (mul_ne_zero hsn hsn),
    one_smul, ← Matrix.mul_assoc]
  rfl

/-- ECON Theorem 12.18. The 2SLS weak-instrument limit under the order condition. -/
theorem weakIV_2sls_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} (horder : k ≤ ℓ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k))} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (u i ω, Z i ω)) (fun ω => (u 0 ω, Z 0 ω)) P P)
    (hZ2 : MemLp (Z 0) 2 P)
    (hZu : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖u 0 ω‖ ^ 2) P)
    (hexog : popCrossMat P (Z 0) (u 0) = 0)
    (hQZ : (popCrossMat P (Z 0) (Z 0)).PosDef)
    (hΩξ : (weakIVScoreCovariance P (u 0) (Z 0)).PosDef)
    (C : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k))
    {ξ : Ω' → EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)}
    (hξ : HasLaw ξ (multivariateGaussian 0 (weakIVScoreCovariance P (u 0) (Z 0))) P') :
    let X (n i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i ω).ofLp) +
        WithLp.toLp 2 (fun j => u i ω (Fin.natAdd 1 j))
    let Y (n i : ℕ) (ω : Ω) : ℝ := ⟪X n i ω, β⟫ + (u i ω (Fin.castAdd k (0 : Fin 1)) -
      ⟪(WithLp.toLp 2 (fun j => u i ω (Fin.natAdd 1 j)) : EuclideanSpace ℝ (Fin k)), β⟫)
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    let Q := popCrossMat P (Z 0) (Z 0)
    TendstoInDistribution (fun n ω => twoSLSEstimator (Y n) (X n) Z n ω - β) atTop
      (fun ω' =>
        let A := Q * C + (weakIVXi (ξ ω')).submatrix id (Fin.natAdd 1)
        let e := weakIVXi (ξ ω') *ᵥ γ
        WithLp.toLp 2 ((Aᵀ * Q⁻¹ * A)⁻¹ *ᵥ ((Aᵀ * Q⁻¹) *ᵥ e))) (fun _ => P) P' := by
  intro X Y γ Q
  have hW := weakIVScore_clt hindep hident hZu hexog hΩξ.posSemidef hξ
  have hQ := iid_sampleCrossMat_wlln hindep hident Prod.snd Prod.snd measurable_snd measurable_snd hZ2 hZ2
  have hQMeas (n : ℕ) : AEMeasurable (sampleCrossMat Z Z n) P := by
    change AEMeasurable (fun ω (a b : Fin ℓ) => sampleCrossMat Z Z n ω a b) P
    apply AEMeasurable.of_eval
    intro a
    apply AEMeasurable.of_eval
    intro b
    simp only [sampleCrossMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum _ (fun i _ =>
      ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hident i).aemeasurable_fst.snd).mul
      ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hident i).aemeasurable_fst.snd))).const_mul _
  have hLimit := weakIV_2sls_moment_limit horder hQZ hΩξ hξ C γ β hQ hQMeas hW
  exact hLimit.congr (fun n => ae_of_all _ fun ω =>
      congrArg (fun z : EuclideanSpace ℝ (Fin k) => z - β) (weakIV_scaled_formula u Z C β n ω))
    (ae_of_all _ fun _ => rfl)

end Hansen_METRICS.Ch12

