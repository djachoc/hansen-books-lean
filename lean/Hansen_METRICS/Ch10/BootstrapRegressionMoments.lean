import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_METRICS.Ch10.BootstrapTestsAndRegression

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch10

/-- ECON Theorem 10.18. The design matrix for the first `n` observations. -/
def ch10b2_Xmat {Ω : Type*} {k : ℕ} (X : ℕ → Ω → Fin k → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X i ω a

/-- ECON Theorem 10.18. The design matrix for the Efron pairs resample. -/
def ch10b2_bootXmat {Ω : Type*} {k : ℕ} (X : ℕ → Ω → Fin k → ℝ) (n : ℕ) (ω : Ω)
    (ι : Fin n → Fin n) : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X (ι i) ω a

private def regMomEquiv (k : ℕ) : ((Fin k × Fin k) ⊕ Fin k) ≃ Fin (k * k + k) :=
  Fintype.equivOfCardEq (by simp)

private abbrev RegressionMoments (k : ℕ) := EuclideanSpace ℝ (Fin (k * k + k))

private def regMomPack {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (s : Fin k → ℝ) :
    RegressionMoments k :=
  WithLp.toLp 2 (fun j => Sum.elim (fun ab : Fin k × Fin k => A ab.1 ab.2) s
    ((regMomEquiv k).symm j))

private def regGram {k : ℕ} (u : RegressionMoments k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => u (regMomEquiv k (Sum.inl (a,b)))

private def regScore {k : ℕ} (u : RegressionMoments k) : Fin k → ℝ :=
  fun a => u (regMomEquiv k (Sum.inr a))

@[simp] private theorem regGram_pack {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (s : Fin k → ℝ) :
    regGram (regMomPack A s) = A := by
  ext a b
  simp [regGram, regMomPack]

@[simp] private theorem regScore_pack {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (s : Fin k → ℝ) :
    regScore (regMomPack A s) = s := by
  ext a
  simp [regScore, regMomPack]

private def regObservation {k : ℕ} (β : Fin k → ℝ) (xy : (Fin k → ℝ) × ℝ) :
    RegressionMoments k :=
  regMomPack (Matrix.vecMulVec xy.1 xy.1) (fun a => xy.1 a * (xy.2 - xy.1 ⬝ᵥ β))

private def regCoef {k : ℕ} (β : Fin k → ℝ) (u : RegressionMoments k) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((regGram u)⁻¹ *ᵥ (regScore u + regGram u *ᵥ β))

private theorem basis_smooth {m : ℕ} (i : Fin m) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin m) => u i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem matrix_det_cd {k m : ℕ} {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 fun u => A u i j) :
    ContDiff ℝ 1 fun u => (A u).det := by
  classical
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ =>
    contDiff_const.mul (contDiff_prod fun i _ => hA _ _)

private theorem regGram_inv_coord_cd {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.det ≠ 0) (a b : Fin k) :
    ContDiffAt ℝ 1 (fun u : RegressionMoments k => (regGram u)⁻¹ a b) (regMomPack Q 0) := by
  classical
  have hD := matrix_det_cd (A := regGram (k := k)) (fun i j => basis_smooth _)
  have hAdj : ContDiff ℝ 1 (fun u : RegressionMoments k => (regGram u).adjugate a b) := by
    simp_rw [Matrix.adjugate_apply]
    apply matrix_det_cd
    intro i j
    by_cases hi : i = b
    · subst i
      have hrow : (fun u : RegressionMoments k => (regGram u).updateRow b (Pi.single a 1) b j) =
          (fun _ : RegressionMoments k => (Pi.single a (1 : ℝ) : Fin k → ℝ) j) := by
        funext u
        simp
      rw [hrow]
      exact contDiff_const
    · rw [show (fun u : RegressionMoments k => (regGram u).updateRow b (Pi.single a 1) i j)
          = fun u => regGram u i j by ext u; simp [hi]]
      exact basis_smooth _
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact (hD.contDiffAt.inv (by simpa using hQ)).mul hAdj.contDiffAt

private theorem regCoef_germ {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.det ≠ 0) (β : Fin k → ℝ) :
    regCoef β =ᶠ[𝓝 (regMomPack Q 0)] fun u =>
      WithLp.toLp 2 β + WithLp.toLp 2 ((regGram u)⁻¹ *ᵥ regScore u) := by
  have hd : ContinuousAt (fun u : RegressionMoments k => (regGram u).det) (regMomPack Q 0) :=
    (matrix_det_cd (A := regGram) (fun i j => basis_smooth _)).continuous.continuousAt
  filter_upwards [hd.eventually (IsOpen.mem_nhds isOpen_ne (by simpa using hQ))] with u hu
  have hUnit : IsUnit (regGram u).det := isUnit_iff_ne_zero.mpr hu
  ext a
  simp [regCoef, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, add_comm]

private def regCoefDerivative {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    RegressionMoments k →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun a => ∑ b : Fin k, Q⁻¹ a b •
      EuclideanSpace.proj (𝕜 := ℝ) (regMomEquiv k (Sum.inr b)))

private theorem regCoefDerivative_apply {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (u : RegressionMoments k) (a : Fin k) : regCoefDerivative Q u a =
      ∑ b : Fin k, Q⁻¹ a b * regScore u b := by
  simp [regCoefDerivative, regScore, smul_eq_mul]

private theorem hasFDerivAt_regCoef {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.det ≠ 0) (β : Fin k → ℝ) :
    HasFDerivAt (regCoef β) (regCoefDerivative Q) (regMomPack Q 0) := by
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (regCoef_germ hQ β)
  apply HasFDerivAt.const_add
  let u := regMomPack Q (0 : Fin k → ℝ)
  have hprod (a b : Fin k) : HasFDerivAt
      (fun z : RegressionMoments k => (regGram z)⁻¹ a b * regScore z b)
      (Q⁻¹ a b • EuclideanSpace.proj (𝕜 := ℝ) (regMomEquiv k (Sum.inr b))) u := by
    have ha := (regGram_inv_coord_cd hQ a b).differentiableAt (by simp)
    have hb := (EuclideanSpace.proj (𝕜 := ℝ) (regMomEquiv k (Sum.inr b))).hasFDerivAt
      (x := u)
    let L := EuclideanSpace.proj (𝕜 := ℝ) (regMomEquiv k (Sum.inr b))
    have hZero : L u = 0 := by
      change u (regMomEquiv k (Sum.inr b)) = 0
      simp [u, regMomPack]
    have hGram : regGram u = Q := regGram_pack Q 0
    have hDer := ha.hasFDerivAt.mul hb
    change HasFDerivAt _ ((regGram u)⁻¹ a b • L + L u • _) u at hDer
    rwa [hGram, hZero, zero_smul, add_zero] at hDer
  have hs (a : Fin k) := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun b (_ : b ∈ Finset.univ) => hprod a b)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.hasFDerivAt.comp u
    (hasFDerivAt_pi.mpr hs)

private theorem contDiffAt_regCoef {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.det ≠ 0) (β : Fin k → ℝ) :
    ContDiffAt ℝ 1 (regCoef β) (regMomPack Q 0) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (regCoef_germ hQ β)
  apply contDiffAt_const.add
  apply contDiffAt_piLp'
  intro a
  change ContDiffAt ℝ 1 (fun u => ∑ b : Fin k, (regGram u)⁻¹ a b * regScore u b) _
  exact ContDiffAt.sum fun b _ => (regGram_inv_coord_cd hQ a b).mul (basis_smooth _).contDiffAt

private theorem regObservation_measurable {k : ℕ} (β : Fin k → ℝ) :
    Measurable (regObservation β) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  rcases h : (regMomEquiv k).symm i with p | a
  · simp only [Sum.elim_inl, Matrix.vecMulVec_apply]
    fun_prop
  · simp only [Sum.elim_inr, dotProduct]
    fun_prop

private theorem regCoef_measurable {k : ℕ} (β : Fin k → ℝ) : Measurable (regCoef β) := by
  have hG : Continuous (regGram (k := k)) := continuous_matrix fun _ _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun a => ?_)
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_sum
  intro b _
  apply Measurable.mul
  · simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    exact (hG.matrix_det.measurable.inv).mul (hG.matrix_adjugate.matrix_elem _ _).measurable
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (regMomEquiv k (Sum.inr b))).continuous.measurable.add
      (Finset.measurable_sum _ fun c _ => ((hG.matrix_elem b c).measurable.mul measurable_const))

private theorem regError_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ} (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    (β : Fin k → ℝ) : MemLp (fun ω => Y ω - X ω ⬝ᵥ β) 4 P := by
  have hx (a : Fin k) : MemLp (fun ω => X ω a) 4 P := (memLp_pi_iff.mp hX) a
  exact hY.sub (memLp_finsetSum _ fun a _ => (hx a).mul_const (β a))

private theorem regObservation_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ} (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    (β : Fin k → ℝ) : MemLp (fun ω => regObservation β (X ω, Y ω)) 2 P := by
  have hx (a : Fin k) : MemLp (fun ω => X ω a) 4 P := (memLp_pi_iff.mp hX) a
  have he := regError_memLp hY hX β
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  rw [memLp_piLp_iff]
  intro i
  rcases h : (regMomEquiv k).symm i with p | a
  · simp only [regObservation, regMomPack, WithLp.ofLp_toLp, h, Sum.elim_inl, Matrix.vecMulVec_apply]
    exact (hx p.1).mul (hx p.2) (r := 2)
  · simp only [regObservation, regMomPack, WithLp.ofLp_toLp, h, Sum.elim_inr]
    exact (hx a).mul he (r := 2)

private theorem regScore_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ}
    (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X ω a * X ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X ω a * Y ω ∂P)
    (a : Fin k) : (∫ ω, X ω a * (Y ω - X ω ⬝ᵥ β) ∂P) = 0 := by
  let Xe : Ω → EuclideanSpace ℝ (Fin k) := fun ω => WithLp.toLp 2 (X ω)
  have hXe : MemLp Xe 2 P := memLp_piLp_iff.mpr fun i => ((memLp_pi_iff.mp hX) i).mono_exponent (by norm_num)
  have hQeq : Ch07.popGram P Xe = Q := by ext a b; exact (hQ a b).symm
  have hProj : Ch07.projCoef P Y Xe = WithLp.toLp 2 β := by
    change WithLp.toLp 2 ((Ch07.popGram P Xe)⁻¹ *ᵥ _) = _
    rw [hQeq, hβ]
    rfl
  have hOrt := congrArg (fun (v : EuclideanSpace ℝ (Fin k)) => v a)
    (Ch07.popCross_obsError_eq_zero (Y := fun _ => Y) (X := fun _ => Xe)
      (hY.mono_exponent (by norm_num)) hXe (hQeq.symm ▸ hQpd))
  simpa only [Ch07.popCross, Ch07.obsError, WithLp.ofLp_toLp, hProj, Xe,
    ch10c_real_inner_euclidean, dotProduct, PiLp.zero_apply] using hOrt

private theorem regObservation_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ}
    (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X ω a * X ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X ω a * Y ω ∂P) :
    regMomPack Q 0 = ∫ ω, regObservation β (X ω, Y ω) ∂P := by
  have hL2 := regObservation_memLp hY hX β
  ext i
  rw [eval_integral_piLp (fun j => ((memLp_piLp_iff.mp hL2) j).integrable one_le_two)]
  rcases h : (regMomEquiv k).symm i with p | a
  · simpa only [regObservation, regMomPack, WithLp.ofLp_toLp, h, Sum.elim_inl,
      Matrix.vecMulVec_apply] using hQ p.1 p.2
  · simpa [regObservation, regMomPack, h] using (regScore_mean_zero hY hX hQ hQpd hβ a).symm

/-- ECON Theorem 10.18. Scaling a design cross-product scales its totalized
inverse in the opposite direction, including for singular resamples. -/
theorem inverse_smul_regression {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · simpa only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] using
      Matrix.inv_smul' (A := A) (Units.mk0 c hc) hA
  · have hdet : A.det = 0 := by simpa only [isUnit_iff_ne_zero, not_ne_iff] using hA
    have hcA : ¬ IsUnit (c • A).det := by
      simp [hdet]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem normalized_regression_coef {k n : ℕ} (hn : 0 < n) (β : Fin k → ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) :
    regCoef β (ch10_sampleMean (fun i => regObservation β (X i, Y i))) =
      WithLp.toLp 2 (Ch03.olsCoef X Y) := by
  let q := ch10_sampleMean (fun i => regObservation β (X i, Y i))
  let A := Xᵀ * X
  let b := Xᵀ *ᵥ Y
  let c := (n : ℝ)⁻¹
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : c ≠ 0 := inv_ne_zero hnR
  have hA : regGram q = c • A := by
    ext a b
    simp [q, c, A, regGram, regObservation, regMomPack, ch10_sampleMean, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Finset.sum_apply]
  have hB : regScore q + regGram q *ᵥ β = c • b := by
    ext a
    have hS : regScore q a = c * ∑ i : Fin n, X i a * (Y i - X i ⬝ᵥ β) := by
      simp [q, c, regScore, regObservation, regMomPack, ch10_sampleMean, Finset.sum_apply]
    have hcross : (∑ i : Fin n, X i a * (X i ⬝ᵥ β)) = (A *ᵥ β) a := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hb : (∑ i : Fin n, X i a * Y i) = b a := rfl
    rw [hA, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hS, mul_sub, Finset.sum_sub_distrib, hcross, hb]
    ring
  change WithLp.toLp 2 ((regGram q)⁻¹ *ᵥ (regScore q + regGram q *ᵥ β)) =
    WithLp.toLp 2 (A⁻¹ *ᵥ b)
  rw [hA] at hB ⊢
  rw [hB]
  rw [inverse_smul_regression A hc, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem covMatrix_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} (L : Matrix (Fin k) (Fin m) ℝ)
    {W : Ω → EuclideanSpace ℝ (Fin m)} (hW : MemLp W 2 P) :
    Hansen_PSE.Common.covMatrix (fun ω => WithLp.toLp 2 (L *ᵥ (W ω).ofLp)) P =
      L * Hansen_PSE.Common.covMatrix W P * Lᵀ := by
  ext i j
  have hLi (a : Fin m) : MemLp (fun ω => L i a * W ω a) 2 P :=
    (hW.eval_piLp a).const_mul _
  have hLj (a : Fin m) : MemLp (fun ω => L j a * W ω a) 2 P :=
    (hW.eval_piLp a).const_mul _
  simp only [Hansen_PSE.Common.covMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  change cov[fun ω => ∑ a, L i a * W ω a, fun ω => ∑ b, L j b * W ω b; P] = _
  rw [covariance_fun_sum_fun_sum hLi hLj]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

private theorem regScore_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ}
    (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X ω a * X ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X ω a * Y ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩm : ∀ a b, Ωm a b = ∫ ω, X ω a * X ω b * (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P) :
    Hansen_PSE.Common.covMatrix (fun ω => WithLp.toLp 2 (regScore (regObservation β (X ω, Y ω)))) P = Ωm := by
  let S := fun (a : Fin k) (ω : Ω) => X ω a * (Y ω - X ω ⬝ᵥ β)
  have hE := regError_memLp hY hX β
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hS (a : Fin k) : MemLp (S a) 2 P := ((memLp_pi_iff.mp hX) a).mul hE (r := 2)
  ext a b
  simp only [Hansen_PSE.Common.covMatrix, Matrix.of_apply, regObservation, regScore_pack]
  change cov[S a, S b; P] = _
  rw [covariance_eq_sub (hS a) (hS b),
    regScore_mean_zero hY hX hQ hQpd hβ a, zero_mul, sub_zero, hΩm a b]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simp only [S, Pi.mul_apply]; ring

private theorem regCoef_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ}
    (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X ω a * X ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X ω a * Y ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩm : ∀ a b, Ωm a b = ∫ ω, X ω a * X ω b * (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P) :
    (ch10c_jacobian (regCoef β) (regMomPack Q 0)).transpose *
      Hansen_PSE.Common.covMatrix (fun ω => regObservation β (X ω, Y ω)) P *
      ch10c_jacobian (regCoef β) (regMomPack Q 0) = Q⁻¹ * Ωm * Q⁻¹ := by
  let W := fun ω => regObservation β (X ω, Y ω)
  let S := fun ω => WithLp.toLp 2 (regScore (W ω))
  let L := ch10c_jacobian (regCoef β) (regMomPack Q 0)
  have hW : MemLp W 2 P := regObservation_memLp hY hX β
  have hS : MemLp S 2 P := memLp_piLp_iff.mpr fun a => hW.eval_piLp (regMomEquiv k (Sum.inr a))
  have hdet : Q.det ≠ 0 := isUnit_iff_ne_zero.mp (hQpd.isUnit.map Matrix.detMonoidHom)
  have hSymm : Qᵀ = Q := by
    ext a b
    simp only [Matrix.transpose_apply, hQ]
    congr 1
    ext ω
    ring
  have hInvSymm : Q⁻¹ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSymm]
  have hD : (fun ω => WithLp.toLp 2 (Lᵀ *ᵥ (W ω).ofLp)) =
      fun ω => WithLp.toLp 2 (Q⁻¹ *ᵥ (S ω).ofLp) := by
    funext ω
    rw [← ch10c_fderiv_eq_jacobian_mulVec (regCoef β) (regMomPack Q 0) (W ω),
      (hasFDerivAt_regCoef hdet β).fderiv]
    ext a
    exact regCoefDerivative_apply Q (W ω) a
  change Lᵀ * Hansen_PSE.Common.covMatrix W P * L = _
  have hCov := covMatrix_mulVec Lᵀ hW
  rw [Matrix.transpose_transpose] at hCov
  rw [← hCov, hD, covMatrix_mulVec _ hS, regScore_covariance hY hX hQ hQpd hβ hΩm, hInvSymm]
  
private theorem jacobian_comp_at {m k q : ℕ}
    {t : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {x : EuclideanSpace ℝ (Fin m)}
    (ht : DifferentiableAt ℝ t x) (hr : DifferentiableAt ℝ r (t x)) :
    ch10c_jacobian (r ∘ t) x = ch10c_jacobian t x * ch10c_jacobian r (t x) := by
  ext i j
  change fderiv ℝ (r ∘ t) x (EuclideanSpace.single i 1) j = _
  rw [fderiv_comp x hr ht]
  simp only [ContinuousLinearMap.comp_apply]
  rw [ch10c_fderiv_eq_jacobian_mulVec r]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ch10c_jacobian, mul_comm]

/-- ECON Theorems 10.18 and 10.19. The OLS transformation is a smooth
function of empirical Gram and population-score moments. At the population
mean its Jacobian sandwich is the transformed OLS covariance. -/
theorem regression_moment_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k q : ℕ} {X : Ω → (Fin k → ℝ)} {Y : Ω → ℝ}
    (hY : MemLp Y 4 P) (hX : MemLp X 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X ω a * X ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X ω a * Y ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩm : ∀ a b, Ωm a b = ∫ ω, X ω a * X ω b * (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : Measurable r) (hrC : ContDiffAt ℝ 1 r (WithLp.toLp 2 β)) :
    ∃ (h : ((Fin k → ℝ) × ℝ) → EuclideanSpace ℝ (Fin (k * k + k)))
      (g : EuclideanSpace ℝ (Fin (k * k + k)) → EuclideanSpace ℝ (Fin q))
      (μ : EuclideanSpace ℝ (Fin (k * k + k))),
      Measurable h ∧ MemLp (fun ω => h (X ω, Y ω)) 2 P ∧
      μ = ∫ ω, h (X ω, Y ω) ∂P ∧ Measurable g ∧ ContDiffAt ℝ 1 g μ ∧
      g μ = r (WithLp.toLp 2 β) ∧
      ((ch10c_jacobian g μ).transpose * Hansen_PSE.Common.covMatrix (fun ω => h (X ω, Y ω)) P *
        ch10c_jacobian g μ = (ch10c_jacobian r (WithLp.toLp 2 β)).transpose *
          (Q⁻¹ * Ωm * Q⁻¹) * ch10c_jacobian r (WithLp.toLp 2 β)) ∧
      ∀ {n : ℕ} (x : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ),
        g (ch10_sampleMean (fun i => h (x i, y i))) = r (WithLp.toLp 2 (Ch03.olsCoef x y)) := by
  have hd : IsUnit Q.det := hQpd.isUnit.map Matrix.detMonoidHom
  have hdet : Q.det ≠ 0 := isUnit_iff_ne_zero.mp hd
  let μ := regMomPack Q (0 : Fin k → ℝ)
  let h := regObservation β
  let t := regCoef β
  have htμ : t μ = WithLp.toLp 2 β := by
    simp [t, μ, regCoef, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd]
  have hCt : ContDiffAt ℝ 1 t μ := contDiffAt_regCoef hdet β
  have hCr : ContDiffAt ℝ 1 r (t μ) := by rwa [htμ]
  refine ⟨h, r ∘ t, μ, regObservation_measurable β, regObservation_memLp hY hX β,
    regObservation_mean hY hX hQ hQpd hβ, hr.comp (regCoef_measurable β),
    hCr.comp μ hCt, congrArg r htμ, ?_, ?_⟩
  · rw [jacobian_comp_at (t := t) (x := μ) (hCt.differentiableAt (by simp)) (hCr.differentiableAt (by simp)),
      htμ]
    let A := ch10c_jacobian t μ
    let B := ch10c_jacobian r (WithLp.toLp 2 β)
    let V := Hansen_PSE.Common.covMatrix (fun ω => h (X ω, Y ω)) P
    change (A * B).transpose * V * (A * B) = _
    calc
      _ = B.transpose * (A.transpose * V * A) * B := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [regCoef_sandwich hY hX hQ hQpd hβ hΩm]
  · intro n x y
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hG0 : regGram (0 : RegressionMoments k) = 0 := by ext a b; simp [regGram]
      have hS0 : regScore (0 : RegressionMoments k) = 0 := by ext a; simp [regScore]
      simp [t, regCoef, ch10_sampleMean, hG0, hS0, Ch03.olsCoef]
    · exact congrArg r (normalized_regression_coef hn β x y)

/-- ECON Theorems 10.18 and 10.19. The centered transformed pairs-bootstrap
root agrees exactly with the smooth-function root for its packed moments. -/
theorem regression_boot_root_eq {Ω : Type*} {k q d : ℕ}
    (X : ℕ → Ω → Fin k → ℝ) (Y : ℕ → Ω → ℝ)
    (h : ((Fin k → ℝ) × ℝ) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (hRepr : ∀ {n : ℕ} (x : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ),
      g (ch10_sampleMean (fun i => h (x i, y i))) = r (WithLp.toLp 2 (Ch03.olsCoef x y))) :
    (fun (n : ℕ) ω ι => Real.sqrt n •
      (g (ch10c_bootMean (fun i ω' => h (X i ω', Y i ω')) n ω ι) -
        g (ch10c_sampleMean (fun i ω' => h (X i ω', Y i ω')) n ω))) =
      fun (n : ℕ) ω ι => Real.sqrt n •
        (r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))) -
          r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))) := by
  funext n ω ι
  change Real.sqrt n •
    (g (ch10_sampleMean (fun i : Fin n => h (X (ι i) ω, Y (ι i) ω))) -
      g (ch10_sampleMean (fun i : Fin n => h (X i ω, Y i ω)))) = _
  rw [← hRepr (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω),
    ← hRepr (ch10b2_Xmat X n ω) (fun i => Y i ω)]
  rfl

/-- ECON Theorem 10.18. The centered pairs bootstrap consistently estimates
the limiting Gaussian law of a smooth transformation of the OLS coefficient,
and the bootstrap transformed estimate converges to its population value. -/
theorem pairs_boot_ols_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {X : ℕ → Ω → Fin k → ℝ} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable fun ω => (X i ω, Y i ω))
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X 0 ω a * X 0 ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X 0 ω a * Y 0 ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩm : ∀ a b, Ωm a b = ∫ ω, X 0 ω a * X 0 ω b * (Y 0 ω - X 0 ω ⬝ᵥ β) ^ 2 ∂P)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : Measurable r) (hrC : ContDiffAt ℝ 1 r (WithLp.toLp 2 β)) :
    TendstoInDistStarBC P (ch10c_efronKernel Ω)
      (fun n ω ι => Real.sqrt n •
        (r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))) -
          r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))))
      (multivariateGaussian 0 ((ch10c_jacobian r (WithLp.toLp 2 β)).transpose *
        (Q⁻¹ * Ωm * Q⁻¹) * ch10c_jacobian r (WithLp.toLp 2 β))) ∧
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))))
      (fun _ => r (WithLp.toLp 2 β)) ∧
    ((ch10c_jacobian r (WithLp.toLp 2 β)).transpose * (Q⁻¹ * Ωm * Q⁻¹) *
      ch10c_jacobian r (WithLp.toLp 2 β)).PosSemidef := by
  obtain ⟨h, g, μ, hh, hL2, hμ, hg, hgC, hgμ, hS, hRepr⟩ :=
    regression_moment_model hY4 hX4 hQ hQpd hβ hΩm hr hrC
  let W := fun i ω => h (X i ω, Y i ω)
  let V := Hansen_PSE.Common.covMatrix (W 0) P
  have hV (a b : Fin (k * k + k)) :
      V a b = cov[fun ω => W 0 ω a, fun ω => W 0 ω b; P] := rfl
  have hCLT := theorem_10_7 hmeas hindep hident hh hL2 hμ hV hg hgC
  rw [show (ch10c_jacobian g μ).transpose * V * ch10c_jacobian g μ = _ from hS,
    regression_boot_root_eq X Y h g r hRepr] at hCLT
  refine ⟨hCLT, ?_, ?_⟩
  swap
  · rw [← hS]
    have hPSD := ch10c_posSemidef_cov (W := W 0) hL2 hV
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPSD.conjTranspose_mul_mul_same (ch10c_jacobian g μ)
  have hWd (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp hh
  have hWi : iIndepFun W P := hindep.comp (fun _ => h) (fun _ => hh)
  have hUI : UniformIntegrable W 1 P := MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top
    (hL2.mono_exponent one_le_two) hWd
  have hWMean (i : ℕ) : (∫ ω, W i ω ∂P) = μ := (hWd i).integral_eq.trans hμ.symm
  have hConv := (theorem_10_2 (fun i j hij => hWi.indepFun hij) hUI hWMean).2
  have hGConv := theorem_10_3 hConv hgC.continuousAt
  have hG : (fun n ω ι => g (ch10_bootstrapMean (fun j : Fin n => W j ω) ι)) =
      fun n ω ι => r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))) := by
    funext n ω ι
    exact hRepr _ _
  rwa [hgμ, hG] at hGConv

/-- ECON Theorem 10.18. The normalized pairs-bootstrap Gram inverse converges
in bootstrap probability to the inverse population Gram matrix, entrywise. -/
theorem pairs_boot_gram_inverse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → Fin k → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X 0 ω a * X 0 ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X 0 ω a * Y 0 ω ∂P)
    (a b : Fin k) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => (((n : ℝ)⁻¹ •
        ((ch10b2_bootXmat X n ω ι)ᵀ * ch10b2_bootXmat X n ω ι))⁻¹) a b)
      (fun _ => Q⁻¹ a b) := by
  let h := regObservation β
  let W := fun i ω => h (X i ω, Y i ω)
  let μ := regMomPack Q (0 : Fin k → ℝ)
  have hh : Measurable h := regObservation_measurable β
  have hL2 : MemLp (W 0) 2 P := regObservation_memLp hY4 hX4 β
  have hWd (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp hh
  have hWi : iIndepFun W P := hindep.comp (fun _ => h) (fun _ => hh)
  have hUI : UniformIntegrable W 1 P := MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top
    (hL2.mono_exponent one_le_two) hWd
  have hμ : μ = ∫ ω, W 0 ω ∂P := regObservation_mean hY4 hX4 hQ hQpd hβ
  have hMean (i : ℕ) : (∫ ω, W i ω ∂P) = μ := (hWd i).integral_eq.trans hμ.symm
  have hConv := (theorem_10_2 (fun i j hij => hWi.indepFun hij) hUI hMean).2
  have hQdet : Q.det ≠ 0 := isUnit_iff_ne_zero.mp (hQpd.isUnit.map Matrix.detMonoidHom)
  have hINV := theorem_10_3 hConv (regGram_inv_coord_cd hQdet a b).continuousAt
  have hG n ω ι : regGram (ch10_bootstrapMean (fun j : Fin n => W j ω) ι) =
      (n : ℝ)⁻¹ • ((ch10b2_bootXmat X n ω ι)ᵀ * ch10b2_bootXmat X n ω ι) := by
    ext a' b'
    simp [W, h, regGram, regObservation, regMomPack, ch10_bootstrapMean, ch10_sampleMean, ch10_resample,
      ch10b2_bootXmat, Matrix.vecMulVec_apply, Matrix.mul_apply, Finset.sum_apply]
  have hGeq : (fun (n : ℕ) ω ι => (regGram (ch10_bootstrapMean (fun j : Fin n => W j ω) ι))⁻¹ a b) =
    (fun (n : ℕ) ω ι => (((n : ℝ)⁻¹ • ((ch10b2_bootXmat X n ω ι)ᵀ * ch10b2_bootXmat X n ω ι))⁻¹) a b) := by
    funext n ω ι
    rw [hG n ω ι]
  rwa [hGeq, regGram_pack] at hINV

end Hansen_METRICS.Ch10

