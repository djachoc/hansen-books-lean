import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

/-! ### Shared Asymptotic Slutsky, WLLN, and CLT Helpers for Part B -/

private lemma euclideanSpace_sum_apply_b {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  simp

private lemma continuous_inner_const_b {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, β⟫) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, β⟫) =
      fun x => ∑ a : Fin d, β a * x a := by
    ext x; simp [PiLp.inner_apply]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun a _ =>
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) a)

private lemma popCrossMat_transpose_b {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m p : ℕ}
    (U₀ : Ω → EuclideanSpace ℝ (Fin m)) (V₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    (popCrossMat P U₀ V₀)ᵀ = popCrossMat P V₀ U₀ := by
  ext a b
  simp only [popCrossMat, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)

private lemma sampleCrossMat_transpose_b {Ω : Type*} {m p : ℕ}
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (V : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) :
    (sampleCrossMat U V n ω)ᵀ = sampleCrossMat V U n ω := by
  ext a b
  simp [sampleCrossMat, Matrix.sum_apply, mul_comm]

private lemma continuous_matMul_b {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun m _ => ?_
  fun_prop

private lemma tendstoInMeasure_matMul_const_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {B : ℕ → Ω → Matrix (Fin b) (Fin c) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  have hm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2)
    continuous_matMul_b.continuousAt (tendstoInMeasure_prodMk_const hA hB)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma tendstoInMeasure_matTranspose_const_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {A₀ : Matrix (Fin a) (Fin b) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀)) :
    TendstoInMeasure P (fun n ω => (A n ω)ᵀ) atTop (fun _ => A₀ᵀ) := by
  rw [Ch07.tendstoInMeasure_matrix_iff_entry]
  intro r c
  exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hA) c r

private lemma tendstoInMeasure_matVec_const_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {v : ℕ → Ω → EuclideanSpace ℝ (Fin b)}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {v₀ : EuclideanSpace ℝ (Fin b)}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hv : TendstoInMeasure P v atTop (fun _ => v₀)) :
    TendstoInMeasure P (fun n ω => WithLp.toLp 2 (A n ω *ᵥ (v n ω).ofLp)) atTop
      (fun _ => WithLp.toLp 2 (A₀ *ᵥ v₀.ofLp)) := by
  let mv : Matrix (Fin a) (Fin b) ℝ × EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a) :=
    fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
  have hmv_cont : Continuous mv := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    have h1 : Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × EuclideanSpace ℝ (Fin b) => p.1 i j) := by
      fun_prop
    exact h1.mul ((PiLp.continuous_apply 2 (fun _ : Fin b => ℝ) j).comp continuous_snd)
  have hm := tendstoInMeasure_comp_continuousAt_const (h := mv) hmv_cont.continuousAt
    (tendstoInMeasure_prodMk_const hA hv)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma aemeasurable_matrix_inv_entry_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {M : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ r s : Fin m, AEMeasurable (fun ω => M ω r s) P) (r s : Fin m) :
    AEMeasurable (fun ω => (M ω)⁻¹ r s) P := by
  let vecToMat : EuclideanSpace ℝ (Fin m × Fin m) → Matrix (Fin m) (Fin m) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b =>
      PiLp.continuous_apply 2 (fun _ : Fin m × Fin m => ℝ) (a, b)
  have hinv_meas : Measurable (fun v : EuclideanSpace ℝ (Fin m × Fin m) => (vecToMat v)⁻¹ r s) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin m × Fin m) => (vecToMat v)⁻¹ r s) =
        fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate r s := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvm_cont.matrix_det.measurable.inv.mul
      (((continuous_apply s).comp ((continuous_apply r).comp hvm_cont.matrix_adjugate)).measurable)
  let M_vec : Ω → EuclideanSpace ℝ (Fin m × Fin m) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec_aem : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hM p.1 p.2)
  have hcomp_eq : (fun ω => (M ω)⁻¹ r s) = (fun v => (vecToMat v)⁻¹ r s) ∘ M_vec := by
    ext ω
    dsimp only [Function.comp_apply]
    have hvm : vecToMat (M_vec ω) = M ω := by ext a b; rfl
    rw [hvm]
  rw [hcomp_eq]
  exact hinv_meas.comp_aemeasurable hM_vec_aem

private lemma aemeasurable_sampleCrossMat_entry_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {U : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {V : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (n : ℕ) (a : Fin m) (b : Fin p) :
    AEMeasurable (fun ω => sampleCrossMat U V n ω a b) P := by
  simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).measurable.comp_aemeasurable (hU i)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) b).measurable.comp_aemeasurable (hV i))).const_mul _

private lemma integrable_norm_pow_four_b {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω => ‖f ω‖ ^ 4) P := by
  have hr := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using hr

private lemma memLp_two_smul_of_memLp_four_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : Ω → ℝ} {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω => f ω • g ω) 2 P := by
  have hf4 : Integrable (fun ω => ‖f ω‖ ^ 4) P := integrable_norm_pow_four_b hf
  have hg4 : Integrable (fun ω => ‖g ω‖ ^ 4) P := integrable_norm_pow_four_b hg
  refine (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)).mpr ?_
  refine (hf4.add hg4).mono'
    ((hf.aestronglyMeasurable.smul hg.aestronglyMeasurable).norm.pow 2)
    (ae_of_all P fun ω => ?_)
  dsimp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply]
  set a := ‖f ω‖
  set b := ‖g ω‖
  have hsq : ‖f ω • g ω‖ ^ 2 = a ^ 2 * b ^ 2 := by
    rw [norm_smul, mul_pow]
  change ‖‖f ω • g ω‖ ^ 2‖ ≤ a ^ 4 + b ^ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsq]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

private lemma tendsto_probReal_Iic_of_tendstoInDistribution_b
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → ℝ} {W₀ : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop W₀ (fun _ => P) P')
    {c : ℝ} (hnull : (P'.map W₀) {c} = 0) :
    Tendsto (fun n => P.real {ω | W n ω ≤ c}) atTop (𝓝 ((P'.map W₀).real (Iic c))) := by
  have h1 : ∀ n, IsProbabilityMeasure (P.map (W n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW.forall_aemeasurable n)
  have h0 : IsProbabilityMeasure (P'.map W₀) :=
    isProbabilityMeasure_map_of_aemeasurable hW.aemeasurable_limit
  have hfr : (((⟨P'.map W₀, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (frontier (Iic c)) = 0 := by
    change (P'.map W₀) (frontier (Iic c)) = 0
    rwa [frontier_Iic]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hfr
  have hreal : Tendsto
      (fun n => ((((⟨P.map (W n), h1 n⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Iic c)).toReal)
      atTop (𝓝 ((P'.map W₀).real (Iic c))) := by
    have hfin : (((⟨P'.map W₀, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Iic c) ≠ ⊤ :=
      measure_ne_top _ _
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal hfin).comp hport
  refine hreal.congr fun n => ?_
  change ((P.map (W n)) (Iic c)).toReal = P.real {ω | W n ω ≤ c}
  rw [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Iic,
    ← measureReal_def]
  rfl

private lemma clt_linear_slutsky {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d m : ℕ}
    {Ω_mat : Matrix (Fin d) (Fin d) ℝ} (hΩ_psd : Ω_mat.PosSemidef)
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : TendstoInDistribution S atTop (id : EuclideanSpace ℝ (Fin d) → _)
      (fun _ => P) (multivariateGaussian 0 Ω_mat))
    {G_hat : ℕ → Ω → Matrix (Fin m) (Fin d) ℝ} {G : Matrix (Fin m) (Fin d) ℝ}
    (hG_inm : TendstoInMeasure P G_hat atTop (fun _ => G))
    (hG_aem : ∀ n r s, AEMeasurable (fun ω => G_hat n ω r s) P)
    {T : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hT_aem : ∀ n, AEMeasurable (T n) P)
    (hR_inm : TendstoInMeasure P
      (fun n ω => T n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S n ω).ofLp)) atTop (fun _ => 0))
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : G * Ω_mat * Gᵀ = V)
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 V) P') :
    TendstoInDistribution T atTop Ξ (fun _ => P) P' := by
  let P_sc : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 Ω_mat
  let matToVec : Matrix (Fin m) (Fin d) ℝ → EuclideanSpace ℝ (Fin m × Fin d) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (G_hat n ω)) atTop
      (fun _ => matToVec G) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hG_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (G_hat n ω)) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hG_aem n p.1 p.2)
  let action : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m × Fin d) →
      EuclideanSpace ℝ (Fin m) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin m × Fin d => ℝ) (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) b).comp continuous_fst)
  have hprod_clt := hS.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hB_inm hB_aem
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => T n ω - action (S n ω, matToVec (G_hat n ω))
  have hR_eq : R_rem = fun n ω => T n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S n ω).ofLp) := by
    ext n ω a
    simp [R_rem, action, matToVec, Matrix.mulVec, dotProduct]
  have hR_inm' : TendstoInMeasure P R_rem atTop (fun _ => 0) := by rwa [hR_eq]
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P :=
    fun n => (hT_aem n).sub (hprod_clt.forall_aemeasurable n)
  have hsum_clt := hprod_clt.add_of_tendstoInMeasure_const hR_inm' hR_aem
  have hlhs_eq : (fun n => (fun ω => action (S n ω, matToVec (G_hat n ω))) + R_rem n) = T := by
    ext n ω a; simp [R_rem]
  rw [hlhs_eq] at hsum_clt
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ProbabilityTheory.matrixToEuclideanCLMRect G
  have hlim_eq : (fun w : EuclideanSpace ℝ (Fin d) => action (id w, matToVec G) + 0) = L := by
    ext w a
    simp only [action, matToVec, L, id_eq, add_zero, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_eq] at hsum_clt
  have hmap_law : P_sc.map L = P'.map Ξ := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L 0 hΩ_psd, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hV, hΞ.map_eq]
  have : IsProbabilityMeasure (P_sc.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Ξ) :=
    isProbabilityMeasure_map_of_aemeasurable hΞ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hΞ.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) =
      ⟨P'.map Ξ, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

private lemma wald_chiSq_slutsky_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {q : ℕ} (hq : 0 < q)
    {V₀ : Matrix (Fin q) (Fin q) ℝ} (hV₀ : V₀.PosDef)
    {Z_n : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hZ_clt : TendstoInDistribution Z_n atTop (id : EuclideanSpace ℝ (Fin q) → _)
      (fun _ => P) (multivariateGaussian 0 V₀))
    {V_hat : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ}
    (hV_inm : TendstoInMeasure P V_hat atTop (fun _ => V₀))
    (hV_aem : ∀ n r s, AEMeasurable (fun ω => V_hat n ω r s) P)
    {W_n : ℕ → Ω → ℝ} (hW_aem : ∀ n, AEMeasurable (W_n n) P)
    (hW_rem : TendstoInMeasure P
      (fun n ω => W_n n ω - (Z_n n ω).ofLp ⬝ᵥ ((V_hat n ω)⁻¹ *ᵥ (Z_n n ω).ofLp))
      atTop (fun _ => 0))
    {Q_lim : Ω' → ℝ}
    (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution W_n atTop Q_lim (fun _ => P) P' := by
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 V₀
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → _) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVinv_inm : TendstoInMeasure P (fun n ω => (V_hat n ω)⁻¹) atTop (fun _ => V₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hV₀) hV_inm
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (V_hat n ω)⁻¹) atTop
      (fun _ => matToVec V₀⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVinv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (V_hat n ω)⁻¹) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_inv_entry_b (hV_aem n) p.1 p.2)
  let qform : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q × Fin q) → ℝ :=
    fun p => p.1.ofLp ⬝ᵥ ((vecToMat p.2) *ᵥ p.1.ofLp)
  have hqf_cont : Continuous qform := by
    simp only [qform, vecToMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) i).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin q × Fin q => ℝ) (i, j)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) j).comp continuous_fst))
  have hqf_clt := hZ_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hB_inm hB_aem
  let R_w : ℕ → Ω → ℝ := fun n ω => W_n n ω - qform (Z_n n ω, matToVec (V_hat n ω)⁻¹)
  have hRw_eq : R_w = fun n ω => W_n n ω - (Z_n n ω).ofLp ⬝ᵥ ((V_hat n ω)⁻¹ *ᵥ (Z_n n ω).ofLp) := by
    ext n ω; simp [R_w, qform, matToVec, vecToMat, Matrix.mulVec, dotProduct]
  have hRw_inm : TendstoInMeasure P R_w atTop (fun _ => 0) := by rwa [hRw_eq]
  have hRw_aem : ∀ n, AEMeasurable (R_w n) P :=
    fun n => (hW_aem n).sub (hqf_clt.forall_aemeasurable n)
  have hsum_clt := hqf_clt.add_of_tendstoInMeasure_const hRw_inm hRw_aem
  have hlhs : (fun n => (fun ω => qform (Z_n n ω, matToVec (V_hat n ω)⁻¹)) + R_w n) = W_n := by
    ext n ω; simp [R_w]
  rw [hlhs] at hsum_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (id z, matToVec V₀⁻¹) + 0) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM, add_zero]
    dsimp only [qform, matToVec, vecToMat, id_eq]; rfl
  rw [hlim_fn] at hsum_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq hV₀ hZ_law
  dsimp only [id] at hchi_law
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫) =
      P'.map Q_lim := by
    have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ :=
    Subtype.ext hmap_eq
  rw [← hpt]
  exact hsum_clt.tendsto

private lemma wald_chiSq_slutsky {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (hq : 0 < q)
    {V₀ : Matrix (Fin q) (Fin q) ℝ} (hV₀ : V₀.PosDef)
    {Z_n : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hZ_clt : TendstoInDistribution Z_n atTop (id : EuclideanSpace ℝ (Fin q) → _)
      (fun _ => P) (multivariateGaussian 0 V₀))
    {V_hat : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ}
    (hV_inm : TendstoInMeasure P V_hat atTop (fun _ => V₀))
    (hV_aem : ∀ n r s, AEMeasurable (fun ω => V_hat n ω r s) P)
    {W_n : ℕ → Ω → ℝ} (hW_aem : ∀ n, AEMeasurable (W_n n) P)
    (hW_rem : TendstoInMeasure P
      (fun n ω => W_n n ω - (Z_n n ω).ofLp ⬝ᵥ ((V_hat n ω)⁻¹ *ᵥ (Z_n n ω).ofLp))
      atTop (fun _ => 0)) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution W_n atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
      Tendsto (fun n => P.real {ω | c < W_n n ω}) atTop (𝓝 α)) := by
  refine ⟨fun hQ => wald_chiSq_slutsky_clt hq hV₀ hZ_clt hV_inm hV_aem hW_aem hW_rem hQ,
    fun {c α} hα => ?_⟩
  have : NeZero q := ⟨hq.ne'⟩
  set χ : Measure ℝ := StatLean.MultipleTesting.chiSquared q
  have hQ_law : HasLaw (id : ℝ → ℝ) χ χ := ⟨aemeasurable_id, Measure.map_id⟩
  have hW_clt := wald_chiSq_slutsky_clt hq hV₀ hZ_clt hV_inm hV_aem hW_aem hW_rem hQ_law
  have hnull_c : (χ.map (id : ℝ → ℝ)) {c} = 0 := by
    rw [Measure.map_id]
    change (ProbabilityTheory.gammaMeasure ((q : ℝ) / 2) (1 / 2)) {c} = 0
    rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_eq_zero.mpr (measure_singleton c)]
    simp
  have ht_le := tendsto_probReal_Iic_of_tendstoInDistribution_b hW_clt hnull_c
  rw [Measure.map_id, ← ProbabilityTheory.cdf_eq_real χ c] at ht_le
  have ht_gt : Tendsto (fun n => 1 - P.real {ω | W_n n ω ≤ c})
      atTop (𝓝 (1 - ProbabilityTheory.cdf χ c)) :=
    tendsto_const_nhds.sub ht_le
  rw [← hα] at ht_gt
  refine ht_gt.congr fun n => ?_
  have hnm : NullMeasurableSet {ω | W_n n ω ≤ c} P :=
    (hW_clt.forall_aemeasurable n).nullMeasurable measurableSet_Iic
  have hcompl : {ω | c < W_n n ω} = {ω | W_n n ω ≤ c}ᶜ := by ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnm]

/-! ### Public Definitions for Generated Regressors (Section 12.26) -/

/-- ECON Definition (12.26 generated regressors model and two-step OLS estimator).
Two-step OLS estimator `β̂ = (n⁻¹ ∑_{i<n} Ŵ_i Ŵ_i')⁻¹ (n⁻¹ ∑_{i<n} Ŵ_i Y_i)` (12.49) for
generated regressors `Ŵ_i = Â_n' Z_i`, written in equivalent cross-moment form
`(Â_n' Q̂_{ZZ} Â_n)⁻¹ Â_n' Q̂_{ZY}`. -/
def genRegEstimator {Ω : Type*} {ℓ k : ℕ}
    (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  let M_hat := (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω
  WithLp.toLp 2 (M_hat⁻¹ *ᵥ ((A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z Y n ω).ofLp))

/-- ECON Definition (12.26 generated regressors model and two-step OLS estimator).
Generated-regressor OLS residual `v̂_i = Y_i - ⟪Ŵ_i, β̂⟫` where `Ŵ_i = Â_n' Z_i`. -/
def genRegResidual {Ω : Type*} {ℓ k : ℕ}
    (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  Y i ω - ⟪WithLp.toLp 2 ((A_hat n ω)ᵀ *ᵥ (Z i ω).ofLp), genRegEstimator Y Z A_hat n ω⟫

/-- ECON Theorem 12.9.
Population score second-moment matrix `E[Z Z' v²]` for `v = Y - ⟪A' Z, β⟫` in model (12.48). -/
def scoreCovGenReg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ℓ k : ℕ}
    (Y₀ : Ω → ℝ) (Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ))
    (A : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun a b =>
    ∫ ω, Z₀ ω a * Z₀ ω b * (Y₀ ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z₀ ω).ofLp), β⟫) ^ 2 ∂P

/-- ECON Theorem 12.9.
Population null asymptotic covariance matrix
`V_β = (A' E[Z Z'] A)⁻¹ (A' E[Z Z' v²] A) (A' E[Z Z'] A)⁻¹` (12.51). -/
def asympVarGenReg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ℓ k : ℕ}
    (Y₀ : Ω → ℝ) (Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ))
    (A : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  let M := (Aᵀ * popCrossMat P Z₀ Z₀ * A)⁻¹
  M * (Aᵀ * scoreCovGenReg P Y₀ Z₀ A β * A) * M

/-- ECON Theorem 12.9.
Conventional generated-regressor covariance matrix estimator
`V̂_β = (n⁻¹ ∑ Ŵ_i Ŵ_i')⁻¹ (n⁻¹ ∑ Ŵ_i Ŵ_i' v̂_i²) (n⁻¹ ∑ Ŵ_i Ŵ_i')⁻¹` (12.52). -/
def varHatGenReg {Ω : Type*} {ℓ k : ℕ}
    (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  let M_hat := (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω
  let Ω_hat_Z : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.of fun a b => Z i ω a * Z i ω b * (genRegResidual Y Z A_hat n i ω) ^ 2
  M_hat⁻¹ * ((A_hat n ω)ᵀ * Ω_hat_Z * A_hat n ω) * M_hat⁻¹

/-- ECON Theorem 12.9.
Subvector Wald statistic `W = n β̂₂' ([V̂_β]_{22})⁻¹ β̂₂` testing `H₀ : β₂ = 0` in a partitioned
generated-regressor model `k = k₁ + q`. -/
def waldStatisticGenReg {Ω : Type*} {ℓ : ℕ} (k₁ q : ℕ)
    (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin (k₁ + q)) ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let β_hat₂ : Fin q → ℝ := fun m => genRegEstimator Y Z A_hat n ω (Fin.natAdd k₁ m)
  let V_hat₂₂ : Matrix (Fin q) (Fin q) ℝ :=
    (varHatGenReg Y Z A_hat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
  (n : ℝ) * (β_hat₂ ⬝ᵥ (V_hat₂₂⁻¹ *ᵥ β_hat₂))

/-! ### Theorem 12.9 (Generated-Regressor Inference Under H₀ : β₂ = 0) -/

/-- ECON Theorem 12.9.
Asymptotic Normality, Covariance Consistency, and Chi-Square Wald Test for Generated Regressors
under `H₀ : β₂ = 0`: take i.i.d. observations `(Y_i, Z_i)` satisfying model (12.48)
(`W_i = A' Z_i`, `v_i = Y_i - ⟪W_i, β⟫`, `E[Z v] = 0`) with `MemLp (Y 0) 4 P`, `MemLp (Z 0) 4 P`,
`(Aᵀ * E[Z Z'] * A).PosDef`, `A_hat →p A`, `Ŵ_{1,i} = W_{1,i}` (the first `k₁` columns of `A_hat`
equal those of `A`), `H₀ : β₂ = 0`, and non-degenerate sub-block `[V_β]_{22}.PosDef` (`0 < q`):
1. `V_β = asympVarGenReg P (Y 0) (Z 0) A β` is positive semidefinite.
2. `√n (genRegEstimator Y Z A_hat n ω - β) →d N(0, V_β)`.
3. `varHatGenReg Y Z A_hat →p V_β` (12.52).
4. `waldStatisticGenReg k₁ q Y Z A_hat →d χ²_q`.
5. For any `c, α : ℝ` with `α = 1 - cdf (chiSquared q) c`,
   `P.real {ω | c < waldStatisticGenReg k₁ q Y Z A_hat n ω} → α`. -/
theorem theorem_12_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ k₁ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, Z i ω)) (fun ω => (Y 0 ω, Z 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hZ4 : MemLp (Z 0) 4 P)
    {A : Matrix (Fin ℓ) (Fin (k₁ + q)) ℝ}
    (hAQA : (Aᵀ * popCrossMat P (Z 0) (Z 0) * A).PosDef)
    {A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin (k₁ + q)) ℝ}
    (hAhat_aem : ∀ n r s, AEMeasurable (fun ω => A_hat n ω r s) P)
    (hAhat_inm : TendstoInMeasure P A_hat atTop (fun _ => A))
    (hAhat_col1 : ∀ n ω r (j : Fin k₁), A_hat n ω r (Fin.castAdd q j) = A r (Fin.castAdd q j))
    {β : EuclideanSpace ℝ (Fin (k₁ + q))}
    (hexog : ∀ a : Fin ℓ,
      ∫ ω, Z 0 ω a * (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) ∂P = 0)
    (hH₀ : ∀ m : Fin q, β (Fin.natAdd k₁ m) = 0)
    (hV₂₂ : ((asympVarGenReg P (Y 0) (Z 0) A β).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)).PosDef) :
    let V_β := asympVarGenReg P (Y 0) (Z 0) A β
    V_β.PosSemidef ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Ξ : Ω' → EuclideanSpace ℝ (Fin (k₁ + q))},
        HasLaw Ξ (multivariateGaussian 0 V_β) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (genRegEstimator Y Z A_hat n ω - β))
          atTop Ξ (fun _ => P) P') ∧
      TendstoInMeasure P (varHatGenReg Y Z A_hat) atTop (fun _ => V_β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
        TendstoInDistribution (waldStatisticGenReg k₁ q Y Z A_hat) atTop Q_lim (fun _ => P) P') ∧
      (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
        Tendsto (fun n => P.real {ω | c < waldStatisticGenReg k₁ q Y Z A_hat n ω}) atTop (𝓝 α)) := by
  intro V_β
  let lam_A : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 (A *ᵥ β.ofLp)
  have hadj_A : ∀ (M : Matrix (Fin ℓ) (Fin (k₁ + q)) ℝ) (z : EuclideanSpace ℝ (Fin ℓ))
      (b : EuclideanSpace ℝ (Fin (k₁ + q))),
      ⟪WithLp.toLp 2 (Mᵀ *ᵥ z.ofLp), b⟫ = ⟪z, WithLp.toLp 2 (M *ᵥ b.ofLp)⟫ := by
    intro M z b
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  let v : ℕ → Ω → ℝ := fun i ω => Y i ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z i ω).ofLp), β⟫
  have hv_eq_lam : ∀ i ω, v i ω = Y i ω - ⟪Z i ω, lam_A⟫ := fun i ω => by
    dsimp [v, lam_A]; rw [hadj_A]
  -- Under H₀ : β₂ = 0 and A_hat col1 = A col1, A_hat *ᵥ β = A *ᵥ β!
  have hAhat_β : ∀ n ω, A_hat n ω *ᵥ β.ofLp = A *ᵥ β.ofLp := by
    intro n ω; ext r
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [hAhat_col1 n ω r j]
    · have h1 : (∑ m : Fin q, A_hat n ω r (Fin.natAdd k₁ m) * β (Fin.natAdd k₁ m)) = 0 :=
        Finset.sum_eq_zero fun m _ => by rw [hH₀ m, mul_zero]
      have h2 : (∑ m : Fin q, A r (Fin.natAdd k₁ m) * β (Fin.natAdd k₁ m)) = 0 :=
        Finset.sum_eq_zero fun m _ => by rw [hH₀ m, mul_zero]
      rw [h1, h2]
  -- 1. Fourth-moment bounds on v and Z v
  have hY2 : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hZ2 : MemLp (Z 0) 2 P := hZ4.mono_exponent (by norm_num)
  have hv4 : MemLp (v 0) 4 P := by
    have hinner4 : MemLp (fun ω => ⟪Z 0 ω, lam_A⟫) 4 P := by
      have heq : (fun ω => ⟪Z 0 ω, lam_A⟫) = fun ω => ∑ c : Fin ℓ, lam_A c * Z 0 ω c := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun c _ => (hZ4.eval_piLp c).const_mul _
    have hv0_eq : v 0 = fun ω => Y 0 ω - ⟪Z 0 ω, lam_A⟫ := by funext ω; exact hv_eq_lam 0 ω
    rw [hv0_eq]
    exact hY4.sub hinner4
  have hv2 : MemLp (v 0) 2 P := hv4.mono_exponent (by norm_num)
  have hZ4_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 4) P := integrable_norm_pow_four_b hZ4
  have hv4_int : Integrable (fun ω => |v 0 ω| ^ 4) P := by
    simpa [Real.norm_eq_abs] using integrable_norm_pow_four_b hv4
  have hscore_L2 : MemLp (fun ω => v 0 ω • Z 0 ω) 2 P :=
    memLp_two_smul_of_memLp_four_b hv4 hZ4
  -- Helper for WLLN on (Y_i, Z_i)
  have hwlln_YZ : ∀ {g : ℝ × EuclideanSpace ℝ (Fin ℓ) → ℝ}, Measurable g →
      Integrable (fun ω => g (Y 0 ω, Z 0 ω)) P →
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y i ω, Z i ω))
        atTop (fun _ => ∫ ω, g (Y 0 ω, Z 0 ω) ∂P) := by
    intro g hg_meas hg_int
    exact Hansen_PSE.Ch07.theorem_7_4
      (hindep.comp (fun _ => g) (fun _ => hg_meas))
      (fun i => (hident i).comp hg_meas) hg_int
  -- 2. Score covariance = covMatrix and V_β.PosSemidef
  set Ω_v := scoreCovGenReg P (Y 0) (Z 0) A β
  have hΩ_cov : Ω_v = covMatrix (fun ω => v 0 ω • Z 0 ω) P := by
    have hmean0 : ∀ a : Fin ℓ, ∫ ω, v 0 ω * Z 0 ω a ∂P = 0 := fun a => by
      simpa [v, mul_comm] using hexog a
    rw [covMatrix_eq_integral_outer]
    ext a b
    simp only [Ω_v, scoreCovGenReg, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
      hmean0 a, hmean0 b, sub_zero]
    exact integral_congr_ae (ae_of_all P fun ω => by dsimp [v]; ring)
  have hΩ_psd : Ω_v.PosSemidef := by rw [hΩ_cov]; exact covMatrix_posSemidef hscore_L2
  let M₀ := Aᵀ * popCrossMat P (Z 0) (Z 0) * A
  have hM₀_det : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hAQA.isUnit
  have hM₀inv_symm : (M₀⁻¹)ᵀ = M₀⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hAQA.inv.isHermitian
  let G₀ : Matrix (Fin (k₁ + q)) (Fin ℓ) ℝ := M₀⁻¹ * Aᵀ
  have hG₀_eq_V : G₀ * Ω_v * G₀ᵀ = V_β := by
    dsimp only [G₀, V_β, asympVarGenReg, M₀, Ω_v]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hM₀inv_symm]
    simp only [M₀, Matrix.mul_assoc]
  have hVβ_psd : V_β.PosSemidef := by
    rw [← hG₀_eq_V]
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΩ_psd.conjTranspose_mul_mul_same G₀ᵀ
  -- 3. Score CLT: n^{-1/2} ∑ v_i • Z_i →d N(0, Ω_v)
  let S_v : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, v i ω • Z i ω
  have hSv_clt : TendstoInDistribution S_v atTop (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (fun _ => P) (multivariateGaussian 0 Ω_v) := by
    let scMap : ℝ × EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ) :=
      fun p => (p.1 - ⟪p.2, lam_A⟫) • p.2
    have hsc_meas : Measurable scMap :=
      ((continuous_fst.sub ((continuous_inner_const_b lam_A).comp continuous_snd)).smul
        continuous_snd).measurable
    let U : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => scMap (Y i ω, Z i ω)
    have hU_eq : ∀ i ω, U i ω = v i ω • Z i ω := fun i ω => by
      dsimp [U, scMap]; rw [← hv_eq_lam i ω]
    have hU0_eq : U 0 = fun ω => v 0 ω • Z 0 ω := by funext ω; exact hU_eq 0 ω
    have hU_L2 : MemLp (U 0) 2 P := by rw [hU0_eq]; exact hscore_L2
    have hcov_U : covMatrix (U 0) P = Ω_v := by
      rw [hΩ_cov, hU0_eq]
    have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → _)
        (multivariateGaussian 0 (covMatrix (U 0) P)) (multivariateGaussian 0 Ω_v) := by
      rw [hcov_U]; exact ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := Hansen_PSE.Ch08.theorem_8_5
      (hindep.comp (fun _ => scMap) (fun _ => hsc_meas))
      (fun i => (hident i).comp hsc_meas) hU_L2 hW_law
    have hmean0 : P[U 0] = 0 := by
      ext a
      rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hU_L2.eval_piLp b).integrable one_le_two)]
      have hz := hexog a
      simpa [U, scMap, ← hv_eq_lam 0, PiLp.smul_apply, mul_comm] using hz
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [S_v, Function.comp_apply]
    change (Real.sqrt (n : ℝ))⁻¹ • (∑ j ∈ Finset.range n, U j ω - n • P[U 0]) = _
    rw [hmean0, smul_zero, sub_zero]
    congr 1; exact Finset.sum_congr rfl fun i _ => hU_eq i ω
  -- 4. WLLN for Q̂_{ZZ} and Q̂_{Zv}, and Slutsky for √n(β̂ - β)
  have hQZZ_inm : TendstoInMeasure P (sampleCrossMat Z Z) atTop
      (fun _ => popCrossMat P (Z 0) (Z 0)) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) => p.2 a * p.2 b) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) b).comp continuous_snd)).measurable
    exact (hwlln_YZ hm ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp b))).congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  let M_hat : ℕ → Ω → Matrix (Fin (k₁ + q)) (Fin (k₁ + q)) ℝ :=
    fun n ω => (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω
  have hMhat_inm : TendstoInMeasure P M_hat atTop (fun _ => M₀) :=
    tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b (tendstoInMeasure_matTranspose_const_b hAhat_inm) hQZZ_inm)
      hAhat_inm
  have hMinv_inm : TendstoInMeasure P (fun n ω => (M_hat n ω)⁻¹) atTop (fun _ => M₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hAQA) hMhat_inm
  let G_hat : ℕ → Ω → Matrix (Fin (k₁ + q)) (Fin ℓ) ℝ := fun n ω => (M_hat n ω)⁻¹ * (A_hat n ω)ᵀ
  have hGhat_inm : TendstoInMeasure P G_hat atTop (fun _ => G₀) :=
    tendstoInMeasure_matMul_const_b hMinv_inm (tendstoInMeasure_matTranspose_const_b hAhat_inm)
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((hident i).comp measurable_fst).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((hident i).comp measurable_snd).aemeasurable_fst
  have hZZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hZ_aem n r s
  have hMhat_aem : ∀ n r s, AEMeasurable (fun ω => M_hat n ω r s) P := by
    intro n r s
    simp only [M_hat, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hAhat_aem n d r).mul (hZZ_aem n d c)).mul (hAhat_aem n c s)
  have hMinv_aem : ∀ n r s, AEMeasurable (fun ω => (M_hat n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_b (hMhat_aem n) r s
  have hGhat_aem : ∀ n r s, AEMeasurable (fun ω => G_hat n ω r s) P := by
    intro n r s
    simp only [G_hat, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (hMinv_aem n r c).mul (hAhat_aem n s c)
  have hZY_aem : ∀ n, AEMeasurable (Ch07.sampleCross Z Y n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have hβhat_aem : ∀ n, AEMeasurable (genRegEstimator Y Z A_hat n) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun r => ?_)
    dsimp only [genRegEstimator]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (hMinv_aem n r c).mul (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hAhat_aem n a c).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZY_aem n)))
  -- Key algebraic decomposition under H₀: A_hatᵀ Q̂_{ZY} = M_hat *ᵥ β + A_hatᵀ Q̂_{Zv}
  have hZY_decomp : ∀ (n : ℕ) ω, (n : ℝ) ≠ 0 →
      (A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z Y n ω).ofLp =
        M_hat n ω *ᵥ β.ofLp + (A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z v n ω).ofLp := by
    intro n ω _
    have hZv : (Ch07.sampleCross Z Y n ω).ofLp =
        sampleCrossMat Z Z n ω *ᵥ (A_hat n ω *ᵥ β.ofLp) +
          (Ch07.sampleCross Z v n ω).ofLp := by
      rw [hAhat_β n ω]
      change (Ch07.sampleCross Z Y n ω).ofLp =
        sampleCrossMat Z Z n ω *ᵥ lam_A.ofLp + (Ch07.sampleCross Z v n ω).ofLp
      ext a
      have hsc1 := euclideanSpace_sum_apply_b (Finset.range n) (fun i => Y i ω • Z i ω) a
      have hsc2 := euclideanSpace_sum_apply_b (Finset.range n) (fun i => v i ω • Z i ω) a
      dsimp only [Ch07.sampleCross, Pi.add_apply]
      rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
      simp only [sampleCrossMat, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, hv_eq_lam,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hcomm : (∑ b : Fin ℓ, (∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Z i ω a * Z i ω b)) * lam_A b) =
          ∑ i ∈ Finset.range n, ∑ b : Fin ℓ, (n : ℝ)⁻¹ * (Z i ω a * Z i ω b) * lam_A b := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum_i : (∑ b : Fin ℓ, (n : ℝ)⁻¹ * (Z i ω a * Z i ω b) * lam_A b) =
          (n : ℝ)⁻¹ * ((∑ b : Fin ℓ, lam_A b * Z i ω b) * Z i ω a) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hsum_i]; ring
    rw [hZv, Matrix.mulVec_add]
    congr 1
    dsimp [M_hat]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hdet_M_inm : TendstoInMeasure P (fun n ω => (M_hat n ω).det) atTop (fun _ => M₀.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_inm
  let T_β : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + q)) :=
    fun n ω => Real.sqrt (n : ℝ) • (genRegEstimator Y Z A_hat n ω - β)
  have hT_aem : ∀ n, AEMeasurable (T_β n) P :=
    fun n => ((hβhat_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))
  have hR_β_inm : TendstoInMeasure P
      (fun n ω => T_β n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S_v n ω).ofLp)) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hdet_M_inm) (M₀.det / 2) (half_pos hAQA.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | ε ≤ ‖(T_β 0 ω - WithLp.toLp 2 (G_hat 0 ω *ᵥ (S_v 0 ω).ofLp)) - 0‖} = ∅ := by
        ext ω; simp [T_β, S_v, hε.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(M_hat n ω).det - M₀.det| < M₀.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdet_pos : 0 < (M_hat n ω).det := by linarith [(abs_lt.mp hclose).1, hAQA.det_pos]
      have hdet_u : IsUnit (M_hat n ω).det := Ne.isUnit hdet_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hdiff : (genRegEstimator Y Z A_hat n ω - β).ofLp =
          G_hat n ω *ᵥ (Ch07.sampleCross Z v n ω).ofLp := by
        change (M_hat n ω)⁻¹ *ᵥ ((A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z Y n ω).ofLp) - β.ofLp = _
        rw [hZY_decomp n ω hn0, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, add_sub_cancel_left,
          Matrix.mulVec_mulVec]
      have hsqrt_Zv : Real.sqrt (n : ℝ) • (Ch07.sampleCross Z v n ω).ofLp = (S_v n ω).ofLp := by
        ext a
        have hsc := euclideanSpace_sum_apply_b (Finset.range n) (fun i => v i ω • Z i ω) a
        simp only [Ch07.sampleCross, S_v, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul]
        have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
        have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hn0, hp.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← mul_assoc, hsq]
      have h0 : T_β n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S_v n ω).ofLp) = 0 := by
        apply WithLp.ofLp_injective 2
        change Real.sqrt (n : ℝ) • (genRegEstimator Y Z A_hat n ω - β).ofLp -
          G_hat n ω *ᵥ (S_v n ω).ofLp = 0
        rw [hdiff, ← hsqrt_Zv, Matrix.mulVec_smul, sub_self]
      simp [h0, hε.not_ge] at hω
  -- 5. Consistency β̂ →p β and V̂_β →p V_β
  have hQZv_inm : TendstoInMeasure P (Ch07.sampleCross Z v) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) =>
        p.2 a * (p.1 - ⟪p.2, lam_A⟫)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp continuous_snd).mul
        (continuous_fst.sub ((continuous_inner_const_b lam_A).comp continuous_snd))).measurable
    have hw := hwlln_YZ hm (((hZ2.eval_piLp a).integrable_mul hv2).congr
      (ae_of_all P fun ω => by dsimp only [Pi.mul_apply]; rw [hv_eq_lam 0 ω]))
    have hm0 : (∫ ω, Z 0 ω a * (Y 0 ω - ⟪Z 0 ω, lam_A⟫) ∂P) = 0 := by
      simpa [← hv_eq_lam 0] using hexog a
    rw [hm0] at hw
    exact hw.congr (fun n => Eventually.of_forall fun ω => by
      have hsc := euclideanSpace_sum_apply_b (Finset.range n) (fun i => v i ω • Z i ω) a
      dsimp only [Ch07.sampleCross]
      rw [PiLp.smul_apply, hsc]
      simp only [PiLp.smul_apply, smul_eq_mul, hv_eq_lam]
      congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (Eventually.of_forall fun _ => rfl)
  have hβhat_inm : TendstoInMeasure P (genRegEstimator Y Z A_hat) atTop (fun _ => β) := by
    have hGZv_inm : TendstoInMeasure P
        (fun n ω => β + WithLp.toLp 2 (G_hat n ω *ᵥ (Ch07.sampleCross Z v n ω).ofLp))
        atTop (fun _ => β) := by
      have hm := tendstoInMeasure_matVec_const_b hGhat_inm hQZv_inm
      simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero] at hm
      have hadd := tendstoInMeasure_comp_continuousAt_const
        (h := fun x : EuclideanSpace ℝ (Fin (k₁ + q)) => β + x)
        (continuous_const.add continuous_id).continuousAt hm
      simpa using hadd
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hdet_M_inm) (M₀.det / 2) (half_pos hAQA.det_pos)
    have h2 := (tendstoInMeasure_iff_norm.mp hGZv_inm) ε hε
    have hsum : Tendsto (fun n =>
        P {ω | M₀.det / 2 ≤ ‖(M_hat n ω).det - M₀.det‖} +
        P {ω | ε ≤ ‖(β + WithLp.toLp 2 (G_hat n ω *ᵥ (Ch07.sampleCross Z v n ω).ofLp)) - β‖})
        atTop (𝓝 0) := by simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hclose : |(M_hat n ω).det - M₀.det| < M₀.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hnot.1
    have hdet_u : IsUnit (M_hat n ω).det :=
      Ne.isUnit (by linarith [(abs_lt.mp hclose).1, hAQA.det_pos] : 0 < (M_hat n ω).det).ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq_β : genRegEstimator Y Z A_hat n ω =
        β + WithLp.toLp 2 (G_hat n ω *ᵥ (Ch07.sampleCross Z v n ω).ofLp) := by
      apply WithLp.ofLp_injective 2
      change (M_hat n ω)⁻¹ *ᵥ ((A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z Y n ω).ofLp) =
        β.ofLp + G_hat n ω *ᵥ (Ch07.sampleCross Z v n ω).ofLp
      rw [hZY_decomp n ω hn0, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [Set.mem_ofPred_eq, heq_β] at hω
    exact hnot.2 hω
  -- Consistency of Ω_hat_Z →p Ω_v via δ_n := A_hat *ᵥ β̂ - A *ᵥ β →p 0
  let lam_hat : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => WithLp.toLp 2 (A_hat n ω *ᵥ (genRegEstimator Y Z A_hat n ω).ofLp)
  have hlam_inm : TendstoInMeasure P lam_hat atTop (fun _ => lam_A) :=
    tendstoInMeasure_matVec_const_b hAhat_inm hβhat_inm
  let δ_norm : ℕ → Ω → ℝ := fun n ω => ‖lam_hat n ω - lam_A‖
  have hδ_inm : TendstoInMeasure P δ_norm atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun x : EuclideanSpace ℝ (Fin ℓ) => ‖x - lam_A‖)
      (continuous_id.sub continuous_const).norm.continuousAt hlam_inm
    simpa [δ_norm] using hm
  have hZ3v_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 3 * |Y 0 ω - ⟪Z 0 ω, lam_A⟫|) P := by
    refine (hZ4_int.add hv4_int).mono'
      ((hZ4.aestronglyMeasurable.norm.pow 3).mul
        ((hY4.aestronglyMeasurable.sub
          ((continuous_inner_const_b lam_A).comp_aestronglyMeasurable hZ4.aestronglyMeasurable)).norm))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [← hv_eq_lam 0 ω]
    set u := ‖Z 0 ω‖
    set w := |v 0 ω|
    have hu : 0 ≤ u := norm_nonneg _
    have hw : 0 ≤ w := abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hid : 4 * (u ^ 4 + w ^ 4 - u ^ 3 * w) =
        (u - w) ^ 2 * (2 * u ^ 2 + (u + w) ^ 2) + u ^ 4 + 3 * w ^ 4 := by ring
    have hnn : 0 ≤ (u - w) ^ 2 * (2 * u ^ 2 + (u + w) ^ 2) + u ^ 4 + 3 * w ^ 4 := by positivity
    linarith
  let Z3vAvg : ℕ → Ω → ℝ :=
    fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 3 * |v i ω|
  have hZ3v_wlln : TendstoInMeasure P Z3vAvg atTop
      (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 3 * |Y 0 ω - ⟪Z 0 ω, lam_A⟫| ∂P) := by
    have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) =>
        ‖p.2‖ ^ 3 * |p.1 - ⟪p.2, lam_A⟫|) :=
      ((continuous_snd.norm.pow 3).mul
        (continuous_fst.sub ((continuous_inner_const_b lam_A).comp continuous_snd)).abs).measurable
    exact (hwlln_YZ hm hZ3v_int).congr
      (fun n => Eventually.of_forall fun ω => by simp [Z3vAvg, hv_eq_lam])
      (Eventually.of_forall fun _ => rfl)
  let Z4Avg : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 4
  have hZ4_wlln : TendstoInMeasure P Z4Avg atTop (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 4 ∂P) := by
    have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) => ‖p.2‖ ^ 4) :=
      (continuous_snd.norm.pow 4).measurable
    exact (hwlln_YZ hm hZ4_int).congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  let Ω_hat_Z : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.of fun a b => Z i ω a * Z i ω b * (genRegResidual Y Z A_hat n i ω) ^ 2
  have hΩZ_inm : TendstoInMeasure P Ω_hat_Z atTop (fun _ => Ω_v) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let trueAvg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * Z i ω b * (v i ω) ^ 2
    have htrue_wlln : TendstoInMeasure P trueAvg atTop (fun _ => Ω_v a b) := by
      have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) =>
          p.2 a * p.2 b * (p.1 - ⟪p.2, lam_A⟫) ^ 2) :=
        ((((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp continuous_snd).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) b).comp continuous_snd)).mul
          ((continuous_fst.sub ((continuous_inner_const_b lam_A).comp continuous_snd)).pow 2)).measurable
      have hint : Integrable (fun ω => Z 0 ω a * Z 0 ω b * (Y 0 ω - ⟪Z 0 ω, lam_A⟫) ^ 2) P :=
        ((hscore_L2.eval_piLp a).integrable_mul (hscore_L2.eval_piLp b)).congr
          (ae_of_all P fun ω => by simp [PiLp.smul_apply, hv_eq_lam 0 ω]; ring)
      exact (hwlln_YZ hm hint).congr
        (fun n => Eventually.of_forall fun ω => by simp [trueAvg, hv_eq_lam])
        (Eventually.of_forall fun _ => by
          dsimp [Ω_v, scoreCovGenReg]
          refine integral_congr_ae (ae_of_all P fun ω => ?_)
          dsimp only; rw [← hv_eq_lam 0 ω])
    let maj : ℕ → Ω → ℝ := fun n ω => 2 * δ_norm n ω * Z3vAvg n ω + (δ_norm n ω) ^ 2 * Z4Avg n ω
    have hmaj_inm : TendstoInMeasure P maj atTop (fun _ => 0) := by
      let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
      have hcomb_cont : Continuous comb :=
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
      have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hcomb_cont.continuousAt
        (tendstoInMeasure_prodMk_const hδ_inm (tendstoInMeasure_prodMk_const hZ3v_wlln hZ4_wlln))
      have h0 : comb (0, (∫ ω, ‖Z 0 ω‖ ^ 3 * |Y 0 ω - ⟪Z 0 ω, lam_A⟫| ∂P,
          ∫ ω, ‖Z 0 ω‖ ^ 4 ∂P)) = 0 := by simp [comb]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    have hrem_ab : TendstoInMeasure P (fun n ω => Ω_hat_Z n ω a b - trueAvg n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmaj_inm) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      have hle : |Ω_hat_Z n ω a b - trueAvg n ω| ≤ maj n ω := by
        dsimp only [Ω_hat_Z, trueAvg, maj, Z3vAvg, Z4Avg, δ_norm]
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hstep1 : |∑ i ∈ Finset.range n,
            (Z i ω a * Z i ω b * (genRegResidual Y Z A_hat n i ω) ^ 2 -
              Z i ω a * Z i ω b * (v i ω) ^ 2)| ≤
            ∑ i ∈ Finset.range n,
              (2 * ‖lam_hat n ω - lam_A‖ * (‖Z i ω‖ ^ 3 * |v i ω|) +
                ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 4) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← mul_sub, abs_mul]
          have hZa : |Z i ω a| ≤ ‖Z i ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z i ω) a
          have hZb : |Z i ω b| ≤ ‖Z i ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z i ω) b
          have hZZ_le : |Z i ω a * Z i ω b| ≤ ‖Z i ω‖ ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hZa hZb (abs_nonneg _) (norm_nonneg _)
          have hvhat_eq : genRegResidual Y Z A_hat n i ω =
              v i ω - ⟪Z i ω, lam_hat n ω - lam_A⟫ := by
            dsimp only [genRegResidual, lam_hat]
            rw [hadj_A, inner_sub_right, hv_eq_lam i ω]; ring
          rw [hvhat_eq]
          set vi := v i ω
          set d := ⟪Z i ω, lam_hat n ω - lam_A⟫
          have hcs : |d| ≤ ‖Z i ω‖ * ‖lam_hat n ω - lam_A‖ := abs_real_inner_le_norm _ _
          have hsq_d : d ^ 2 ≤ ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 2 := by
            have h1 : |d| ^ 2 ≤ (‖Z i ω‖ * ‖lam_hat n ω - lam_A‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg d) hcs 2
            rw [sq_abs] at h1
            linarith [show (‖Z i ω‖ * ‖lam_hat n ω - lam_A‖) ^ 2 =
              ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 2 by ring]
          have hdiff_v : |(vi - d) ^ 2 - vi ^ 2| ≤
              2 * ‖lam_hat n ω - lam_A‖ * (‖Z i ω‖ * |vi|) +
                ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 2 := by
            have hid : (vi - d) ^ 2 - vi ^ 2 = -2 * vi * d + d ^ 2 := by ring
            rw [hid]
            have htri : |-2 * vi * d + d ^ 2| ≤ 2 * |vi| * |d| + d ^ 2 := by
              calc |-2 * vi * d + d ^ 2| ≤ |-2 * vi * d| + |d ^ 2| := abs_add_le _ _
                _ = 2 * |vi| * |d| + d ^ 2 := by
                    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                      abs_of_nonneg (sq_nonneg d)]
            have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |vi|)
            linarith [show 2 * |vi| * (‖Z i ω‖ * ‖lam_hat n ω - lam_A‖) =
              2 * ‖lam_hat n ω - lam_A‖ * (‖Z i ω‖ * |vi|) by ring]
          have hprod := mul_le_mul hZZ_le hdiff_v (abs_nonneg _) (sq_nonneg _)
          linarith [show ‖Z i ω‖ ^ 2 *
              (2 * ‖lam_hat n ω - lam_A‖ * (‖Z i ω‖ * |vi|) +
                ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 2) =
              2 * ‖lam_hat n ω - lam_A‖ * (‖Z i ω‖ ^ 3 * |vi|) +
                ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 4 by ring]
        have hstep2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 * ‖lam_hat n ω - lam_A‖ * (‖Z i ω‖ ^ 3 * |v i ω|) +
              ‖lam_hat n ω - lam_A‖ ^ 2 * ‖Z i ω‖ ^ 4) =
            2 * ‖lam_hat n ω - lam_A‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 3 * |v i ω|) +
              ‖lam_hat n ω - lam_A‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        exact (mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hstep2)
      have hmaj_nn : 0 ≤ maj n ω := (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg hmaj_nn]
      exact hω.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const htrue_wlln hrem_ab)
    rw [add_zero] at hsum
    exact hsum.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  have hVhat_inm : TendstoInMeasure P (varHatGenReg Y Z A_hat) atTop (fun _ => V_β) := by
    have hmeat := tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b (tendstoInMeasure_matTranspose_const_b hAhat_inm) hΩZ_inm)
      hAhat_inm
    have hsand := tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b hMinv_inm hmeat) hMinv_inm
    exact hsand.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  -- 6. Subvector Wald statistic W →d χ²_q via wald_chiSq_slutsky
  let R_sel : Matrix (Fin q) (Fin (k₁ + q)) ℝ :=
    Matrix.of fun m c => if c = Fin.natAdd k₁ m then 1 else 0
  let L_sel : EuclideanSpace ℝ (Fin (k₁ + q)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ProbabilityTheory.matrixToEuclideanCLMRect R_sel
  let Z₂_n : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => WithLp.toLp 2 fun m => Real.sqrt (n : ℝ) * genRegEstimator Y Z A_hat n ω (Fin.natAdd k₁ m)
  have hZ₂_eq : Z₂_n = fun n => L_sel ∘ T_β n := by
    ext n ω m
    dsimp only [Z₂_n, L_sel, T_β, Function.comp_apply]
    simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, R_sel,
      Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, PiLp.sub_apply,
      hH₀ m, sub_zero, smul_eq_mul]
  set V₂₂ := V_β.submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
  have hR_V_R : R_sel * V_β * R_selᵀ = V₂₂ := by
    ext a b
    simp [R_sel, V₂₂, Matrix.mul_apply, Matrix.transpose_apply]
  have hZ₂_clt : TendstoInDistribution Z₂_n atTop (id : EuclideanSpace ℝ (Fin q) → _)
      (fun _ => P) (multivariateGaussian 0 V₂₂) := by
    have hid_Vβ : HasLaw (id : EuclideanSpace ℝ (Fin (k₁ + q)) → _)
        (multivariateGaussian 0 V_β) (multivariateGaussian 0 V_β) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hc := (clt_linear_slutsky hΩ_psd hSv_clt hGhat_inm hGhat_aem hT_aem hR_β_inm hG₀_eq_V
      hid_Vβ).continuous_comp L_sel.continuous
    rw [← hZ₂_eq] at hc
    have hmap_L : (multivariateGaussian 0 V_β).map (L_sel ∘ id) = multivariateGaussian 0 V₂₂ := by
      change (multivariateGaussian 0 V_β).map L_sel = multivariateGaussian 0 V₂₂
      rw [multivariateGaussian_map_clm L_sel 0 hVβ_psd, map_zero,
        clmToMatrix_matrixToEuclideanCLMRect, hR_V_R]
    have : IsProbabilityMeasure ((multivariateGaussian 0 V_β).map (L_sel ∘ id)) :=
      isProbabilityMeasure_map_of_aemeasurable hc.aemeasurable_limit
    refine ⟨hc.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpt : (⟨(multivariateGaussian 0 V_β).map (L_sel ∘ id), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) =
        ⟨(multivariateGaussian 0 V₂₂).map id, inferInstance⟩ := by
      apply Subtype.ext
      change (multivariateGaussian 0 V_β).map (L_sel ∘ id) = (multivariateGaussian 0 V₂₂).map id
      rw [hmap_L, Measure.map_id]
    rw [← hpt]
    exact hc.tendsto
  let V_hat₂₂ : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ :=
    fun n ω => (varHatGenReg Y Z A_hat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
  have hVhat₂₂_inm : TendstoInMeasure P V_hat₂₂ atTop (fun _ => V₂₂) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVhat_inm) (Fin.natAdd k₁ a) (Fin.natAdd k₁ b)
  have hres_aem : ∀ n i, AEMeasurable (genRegResidual Y Z A_hat n i) P := by
    intro n i
    unfold genRegResidual
    refine (hY_aem i).sub ?_
    have heq : (fun ω => ⟪WithLp.toLp 2 ((A_hat n ω)ᵀ *ᵥ (Z i ω).ofLp), genRegEstimator Y Z A_hat n ω⟫) =
        fun ω => ∑ c : Fin (k₁ + q), genRegEstimator Y Z A_hat n ω c *
          ∑ a : Fin ℓ, A_hat n ω a c * Z i ω a := by
      ext ω; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin (k₁ + q) => ℝ) c).measurable.comp_aemeasurable
        (hβhat_aem n)).mul
        (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
          (hAhat_aem n a c).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZ_aem i)))
  have hΩZ_aem : ∀ n a b, AEMeasurable (fun ω => Ω_hat_Z n ω a b) P := by
    intro n a b
    simp only [Ω_hat_Z, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZ_aem i)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) b).measurable.comp_aemeasurable (hZ_aem i))).mul
        ((hres_aem n i).pow_const 2)).const_mul _
  have hVhat_aem : ∀ n r s, AEMeasurable (fun ω => varHatGenReg Y Z A_hat n ω r s) P := by
    intro n r s
    simp only [varHatGenReg, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.aemeasurable_fun_sum Finset.univ fun c _ => ?_
    refine (Finset.aemeasurable_fun_sum Finset.univ fun d _ => ?_).mul (hMinv_aem n c s)
    refine (hMinv_aem n r d).mul ?_
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        (hAhat_aem n b d).mul (hΩZ_aem n b a)).mul (hAhat_aem n a c)
  have hVhat₂₂_aem : ∀ n a b, AEMeasurable (fun ω => V_hat₂₂ n ω a b) P :=
    fun n a b => hVhat_aem n (Fin.natAdd k₁ a) (Fin.natAdd k₁ b)
  have hW_eq_qf : ∀ n ω, waldStatisticGenReg k₁ q Y Z A_hat n ω =
      (Z₂_n n ω).ofLp ⬝ᵥ ((V_hat₂₂ n ω)⁻¹ *ᵥ (Z₂_n n ω).ofLp) := by
    intro n ω
    simp only [waldStatisticGenReg, Z₂_n, V_hat₂₂, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (n : ℝ) * (genRegEstimator Y Z A_hat n ω (Fin.natAdd k₁ a) *
            (((varHatGenReg Y Z A_hat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁))⁻¹ a b *
              genRegEstimator Y Z A_hat n ω (Fin.natAdd k₁ b)))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            (genRegEstimator Y Z A_hat n ω (Fin.natAdd k₁ a) *
              (((varHatGenReg Y Z A_hat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁))⁻¹ a b *
                genRegEstimator Y Z A_hat n ω (Fin.natAdd k₁ b))) := by rw [hsq]
      _ = _ := by ring
  have hW_aem : ∀ n, AEMeasurable (waldStatisticGenReg k₁ q Y Z A_hat n) P := by
    intro n
    have heq : waldStatisticGenReg k₁ q Y Z A_hat n =
        fun ω => ∑ a : Fin q, ∑ b : Fin q,
          (Z₂_n n ω a) * ((V_hat₂₂ n ω)⁻¹ a b * (Z₂_n n ω b)) := by
      ext ω; rw [hW_eq_qf n ω]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) a).measurable.comp_aemeasurable
          (hZ₂_clt.forall_aemeasurable n)).mul
          ((aemeasurable_matrix_inv_entry_b (hVhat₂₂_aem n) a b).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) b).measurable.comp_aemeasurable
              (hZ₂_clt.forall_aemeasurable n)))
  have hW_rem0 : TendstoInMeasure P
      (fun n ω => waldStatisticGenReg k₁ q Y Z A_hat n ω -
        (Z₂_n n ω).ofLp ⬝ᵥ ((V_hat₂₂ n ω)⁻¹ *ᵥ (Z₂_n n ω).ofLp))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hempty : ∀ n, {ω : Ω | ε ≤ ‖(waldStatisticGenReg k₁ q Y Z A_hat n ω -
        (Z₂_n n ω).ofLp ⬝ᵥ ((V_hat₂₂ n ω)⁻¹ *ᵥ (Z₂_n n ω).ofLp)) - 0‖} = ∅ := by
      intro n; ext ω; simp [hW_eq_qf n ω, hε.not_ge]
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  obtain ⟨hW_chi, hW_size⟩ := wald_chiSq_slutsky hq hV₂₂ hZ₂_clt hVhat₂₂_inm hVhat₂₂_aem hW_aem hW_rem0
  exact ⟨hVβ_psd,
    fun hΞ => clt_linear_slutsky hΩ_psd hSv_clt hGhat_inm hGhat_aem hT_aem hR_β_inm hG₀_eq_V hΞ,
    hVhat_inm, hW_chi, hW_size⟩

/-! ### Theorem 12.11 (Linear-Projection Generated Regressors = 2SLS) -/

/-- ECON Theorem 12.11.
Generated-regressor covariance matrix estimator (12.57) using composite residuals
`ê_i = Y_i - ⟪X_i, β̂⟫` and generated regressors `Ŵ_i = Â_n' Z_i`:
`V̂_β = (n⁻¹ ∑ Ŵ_i Ŵ_i')⁻¹ (n⁻¹ ∑ Ŵ_i Ŵ_i' ê_i²) (n⁻¹ ∑ Ŵ_i Ŵ_i')⁻¹`. -/
def varHatGenRegProj {Ω : Type*} {ℓ k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  let β_hat := genRegEstimator Y Z A_hat n ω
  let M_hat := (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω
  let Ω_hat : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.of fun a b => Z i ω a * Z i ω b * (Y i ω - ⟪X i ω, β_hat⟫) ^ 2
  M_hat⁻¹ * ((A_hat n ω)ᵀ * Ω_hat * A_hat n ω) * M_hat⁻¹

/-- ECON Theorem 12.11.
Asymptotic Normality and Equivalence to 2SLS for Linear-Projection Generated Regressors:
take i.i.d. `(Y_i, X_i, Z_i)` satisfying model (12.48) (`W = A' Z`, `v = Y - ⟪W, β⟫`, `E[Z v] = 0`)
and multivariate linear projection first stage (12.54) (`X = A' Z + u`, `E[Z u'] = 0`) with
`MemLp (Y 0) 4 P`, `MemLp (X 0) 4 P`, `MemLp (Z 0) 4 P`, `(popCrossMat P (Z 0) (Z 0)).PosDef`,
`(Aᵀ * popCrossMat P (Z 0) (Z 0) * A).PosDef`, and least-squares first stage
`A_hat n ω = (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω`. With composite error
`e = v - ⟪u, β⟫ = Y - ⟪X, β⟫` (12.55) and `V_β = (A' Q_{ZZ} A)⁻¹ (A' E[Z Z' e²] A) (A' Q_{ZZ} A)⁻¹`
(12.56):
1. Population equivalence: `A = Q_{ZZ}⁻¹ Q_{ZX}`, `(popCrossMat P (Z 0) (X 0)).rank = k`,
   `E[Z e] = 0`, `Assumption12_1 P Y X Z β` holds, and `V_β = asympVar2SLS P (Y 0) (X 0) (Z 0) β`.
2. Sample algebraic identity: whenever `(sampleCrossMat Z Z n ω).det ≠ 0`,
   `genRegEstimator Y Z A_hat n ω = twoSLSEstimator Y X Z n ω` and
   `varHatGenRegProj Y X Z A_hat n ω = varHat2SLS Y X Z n ω`.
3. Asymptotic normality and covariance consistency:
   `√n (genRegEstimator Y Z A_hat n ω - β) →d N(0, V_β)` and
   `varHatGenRegProj Y X Z A_hat →p V_β` (and if `(Aᵀ * scoreCov2SLS P (Y 0) (X 0) (Z 0) β * A).PosDef`,
   then `V_β.PosDef`). -/
theorem theorem_12_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y i ω, X i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω, Z i ω))
      (fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P) (hZ4 : MemLp (Z 0) 4 P)
    (hQZZ : (popCrossMat P (Z 0) (Z 0)).PosDef)
    {A : Matrix (Fin ℓ) (Fin k) ℝ}
    (hAQA : (Aᵀ * popCrossMat P (Z 0) (Z 0) * A).PosDef)
    (hproj_u : ∀ a : Fin ℓ, ∀ b : Fin k,
      ∫ ω, Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) ∂P = 0)
    {β : EuclideanSpace ℝ (Fin k)}
    (hexog_v : ∀ a : Fin ℓ,
      ∫ ω, Z 0 ω a * (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) ∂P = 0) :
    let A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ :=
      fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
    let Ω_e := scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    let V_β := (Aᵀ * popCrossMat P (Z 0) (Z 0) * A)⁻¹ * (Aᵀ * Ω_e * A) *
      (Aᵀ * popCrossMat P (Z 0) (Z 0) * A)⁻¹
    (A = (popCrossMat P (Z 0) (Z 0))⁻¹ * popCrossMat P (Z 0) (X 0) ∧
      (popCrossMat P (Z 0) (X 0)).rank = k ∧
      Assumption12_1 P Y X Z β ∧
      V_β = asympVar2SLS P (Y 0) (X 0) (Z 0) β ∧
      ((Aᵀ * Ω_e * A).PosDef → V_β.PosDef)) ∧
    (∀ n ω, (sampleCrossMat Z Z n ω).det ≠ 0 →
      genRegEstimator Y Z A_hat n ω = twoSLSEstimator Y X Z n ω ∧
        varHatGenRegProj Y X Z A_hat n ω = varHat2SLS Y X Z n ω) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Ξ : Ω' → EuclideanSpace ℝ (Fin k)},
      HasLaw Ξ (multivariateGaussian 0 V_β) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (genRegEstimator Y Z A_hat n ω - β))
        atTop Ξ (fun _ => P) P') ∧
    TendstoInMeasure P (varHatGenRegProj Y X Z A_hat) atTop (fun _ => V_β) := by
  intro A_hat Ω_e V_β
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  have hY2 : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hX2 : MemLp (X 0) 2 P := hX4.mono_exponent (by norm_num)
  have hZ2 : MemLp (Z 0) 2 P := hZ4.mono_exponent (by norm_num)
  -- 1. QZX = QZZ * A, so A = QZZ⁻¹ * QZX and rank(QZX) = k
  have hQZX_eq : QZX = QZZ * A := by
    ext a b
    have h0 := hproj_u a b
    have hZX_int : Integrable (fun ω => Z 0 ω a * X 0 ω b) P :=
      (hZ2.eval_piLp a).integrable_mul (hX2.eval_piLp b)
    have hZZ_int : ∀ c : Fin ℓ, Integrable (fun ω => A c b * (Z 0 ω a * Z 0 ω c)) P :=
      fun c => ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp c)).const_mul (A c b)
    have hpt : (fun ω => Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b)) =
        fun ω => Z 0 ω a * X 0 ω b - ∑ c : Fin ℓ, A c b * (Z 0 ω a * Z 0 ω c) := by
      ext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hpt, integral_sub hZX_int (integrable_finsetSum Finset.univ fun c _ => hZZ_int c),
      integral_finsetSum Finset.univ fun c _ => hZZ_int c] at h0
    have hsum : (∑ c : Fin ℓ, ∫ ω, A c b * (Z 0 ω a * Z 0 ω c) ∂P) = (QZZ * A) a b := by
      simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, mul_comm]
    rw [hsum] at h0
    exact sub_eq_zero.mp h0
  have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp hQZZ.isUnit
  have hQZZinv_symm : (QZZ⁻¹)ᵀ = QZZ⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hQZZ.inv.isHermitian
  have hA_eq : A = QZZ⁻¹ * QZX := by
    rw [hQZX_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.one_mul]
  have hAT : Aᵀ = QXZ * QZZ⁻¹ := by
    rw [hA_eq, Matrix.transpose_mul, hQZZinv_symm, popCrossMat_transpose_b]
  have hAQA_bread : Aᵀ * QZZ * A = QXZ * QZZ⁻¹ * QZX := by
    rw [hAT, hA_eq]
    calc QXZ * QZZ⁻¹ * QZZ * (QZZ⁻¹ * QZX)
        = QXZ * (QZZ⁻¹ * QZZ) * QZZ⁻¹ * QZX := by simp only [Matrix.mul_assoc]
      _ = QXZ * QZZ⁻¹ * QZX := by rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.mul_one]
  have hrank_QZX : QZX.rank = k := by
    rw [Ch07.matrix_rank_eq_iff_injective_mulVec]
    intro u v huv
    have hsub : QZX *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : (QXZ * QZZ⁻¹ * QZX) *ᵥ (u - v) = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    rw [← hAQA_bread] at h1
    have hd : IsUnit (Aᵀ * QZZ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAQA.isUnit
    have h2 : (Aᵀ * QZZ * A)⁻¹ *ᵥ ((Aᵀ * QZZ * A) *ᵥ (u - v)) = 0 := by
      rw [h1, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec] at h2
    exact sub_eq_zero.mp h2
  have hexog_e : ∀ a : Fin ℓ, ∫ ω, Z 0 ω a * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := by
    intro a
    have hv_int : Integrable (fun ω => Z 0 ω a * (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫)) P := by
      have hw : MemLp (fun ω => Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) 2 P := by
        have hlin : MemLp (fun ω => ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) 2 P := by
          have heq : (fun ω => ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) =
              fun ω => ∑ b : Fin k, β b * ∑ c : Fin ℓ, A c b * Z 0 ω c := by
            ext ω; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
          rw [heq]
          exact memLp_finsetSum Finset.univ fun b _ =>
            (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _).const_mul _
        exact hY2.sub hlin
      exact (hZ2.eval_piLp a).integrable_mul hw
    have hu_int : ∀ b : Fin k,
        Integrable (fun ω => β b * (Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b))) P := by
      intro b
      have hub : MemLp (fun ω => X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) 2 P :=
        (hX2.eval_piLp b).sub (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _)
      exact ((hZ2.eval_piLp a).integrable_mul hub).const_mul (β b)
    have hpt : (fun ω => Z 0 ω a * (Y 0 ω - ⟪X 0 ω, β⟫)) =
        fun ω => Z 0 ω a * (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) -
          ∑ b : Fin k, β b * (Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b)) := by
      ext ω
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hs : ∑ b : Fin k, β b * (Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b)) =
          Z 0 ω a * ∑ b : Fin k, β b * X 0 ω b -
            Z 0 ω a * ∑ b : Fin k, β b * (Aᵀ *ᵥ (Z 0 ω).ofLp) b := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hs]; ring
    rw [hpt, integral_sub hv_int (integrable_finsetSum Finset.univ fun b _ => hu_int b),
      hexog_v a, integral_finsetSum Finset.univ fun b _ => hu_int b]
    have h0 : (∑ b : Fin k, ∫ ω, β b * (Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b)) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [integral_const_mul, hproj_u a b, mul_zero]
    rw [h0, sub_zero]
  have hassm1 : Assumption12_1 P Y X Z β :=
    { indep := hindep
      ident := hident
      memLp_Y₁ := hY2
      memLp_X := hX2
      memLp_Z := hZ2
      posDef_QZZ := hQZZ
      rank_QZX := hrank_QZX
      exog := hexog_e }
  have hVβ_eq_2sls : V_β = asympVar2SLS P (Y 0) (X 0) (Z 0) β := by
    dsimp only [V_β, asympVar2SLS, Ω_e]
    rw [hAQA_bread, hAT, hA_eq]
    dsimp only [QXZ, QZZ, QZX]
    simp only [Matrix.mul_assoc]
  have hVβ_pd_imp : (Aᵀ * Ω_e * A).PosDef → V_β.PosDef := by
    intro hmid_pd
    have hd : IsUnit (Aᵀ * QZZ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAQA.isUnit
    have hsym : ((Aᵀ * QZZ * A)⁻¹)ᵀ = (Aᵀ * QZZ * A)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hAQA.inv.isHermitian
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      dsimp only [V_β]
      change ((Aᵀ * QZZ * A)⁻¹ * (Aᵀ * Ω_e * A) * (Aᵀ * QZZ * A)⁻¹)ᵀ =
        (Aᵀ * QZZ * A)⁻¹ * (Aᵀ * Ω_e * A) * (Aᵀ * QZZ * A)⁻¹
      have hmid_sym : (Aᵀ * Ω_e * A)ᵀ = Aᵀ * Ω_e * A := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hmid_pd.isHermitian
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hsym, hmid_sym, ← Matrix.mul_assoc]
    · simp only [star_trivial]
      have hne : (Aᵀ * QZZ * A)⁻¹ *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        have h1 : (Aᵀ * QZZ * A) *ᵥ ((Aᵀ * QZZ * A)⁻¹ *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec] at h1
      have hrew : x ⬝ᵥ (V_β *ᵥ x) =
          ((Aᵀ * QZZ * A)⁻¹ *ᵥ x) ⬝ᵥ ((Aᵀ * Ω_e * A) *ᵥ ((Aᵀ * QZZ * A)⁻¹ *ᵥ x)) := by
        dsimp only [V_β]
        change x ⬝ᵥ (((Aᵀ * QZZ * A)⁻¹ * (Aᵀ * Ω_e * A) * (Aᵀ * QZZ * A)⁻¹) *ᵥ x) = _
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
      rw [hrew]
      simpa [star_trivial] using hmid_pd.dotProduct_mulVec_pos hne
  -- 2. Sample algebraic equivalence on {det(Q̂_{ZZ}) ≠ 0}
  have hsample_eq : ∀ n ω, (sampleCrossMat Z Z n ω).det ≠ 0 →
      genRegEstimator Y Z A_hat n ω = twoSLSEstimator Y X Z n ω ∧
        varHatGenRegProj Y X Z A_hat n ω = varHat2SLS Y X Z n ω := by
    intro n ω hdet_ne
    have hdet_u : IsUnit (sampleCrossMat Z Z n ω).det := Ne.isUnit hdet_ne
    have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
      sampleCrossMat_transpose_b Z Z n ω
    have hZZinv_sym : ((sampleCrossMat Z Z n ω)⁻¹)ᵀ = (sampleCrossMat Z Z n ω)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hZZ_sym]
    have hAhat_T : (A_hat n ω)ᵀ = sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ := by
      dsimp [A_hat]
      rw [Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b]
    have hM_eq : (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω =
        sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω := by
      rw [hAhat_T]
      dsimp [A_hat]
      calc sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω *
              ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)
          = sampleCrossMat X Z n ω *
              ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω) *
              (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω := by simp only [Matrix.mul_assoc]
        _ = sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω := by
              rw [Matrix.nonsing_inv_mul _ hdet_u, Matrix.mul_one]
    have hβ_eq : genRegEstimator Y Z A_hat n ω = twoSLSEstimator Y X Z n ω := by
      unfold genRegEstimator twoSLSEstimator
      dsimp only
      rw [hM_eq, hAhat_T]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    refine ⟨hβ_eq, ?_⟩
    unfold varHatGenRegProj varHat2SLS
    dsimp only
    rw [hβ_eq, hM_eq, hAhat_T]
    have hΩ_eq : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.of fun a b => Z i ω a * Z i ω b * (Y i ω - ⟪X i ω, twoSLSEstimator Y X Z n ω⟫) ^ 2) =
        omegaHat2SLS Y X Z n ω := by
      ext a b
      simp only [omegaHat2SLS, twoSLSResidual, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hΩ_eq]
    dsimp only [A_hat]
    simp only [Matrix.mul_assoc]
  -- 3. Asymptotic normality and V̂_β →p V_β (without requiring Ω_e.PosDef!)
  obtain ⟨hM_pd, hQZZ_inm, hQXZ_inm, hQZX_inm, _, _, hbread_inv_inm, h2sls_inm, _⟩ :=
    theorem_12_1 hassm1
  -- Score CLT for structError Y X β
  have he4 : MemLp (structError Y X β 0) 4 P := by
    have hinner : MemLp (fun ω => ⟪X 0 ω, β⟫) 4 P := by
      have heq : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ b : Fin k, β b * X 0 ω b := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]; exact memLp_finsetSum Finset.univ fun b _ => (hX4.eval_piLp b).const_mul _
    exact hY4.sub hinner
  have hZ4_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 4) P := integrable_norm_pow_four_b hZ4
  have hX4_int : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P := integrable_norm_pow_four_b hX4
  have he4_int : Integrable (fun ω => |structError Y X β 0 ω| ^ 4) P := by
    simpa [Real.norm_eq_abs] using integrable_norm_pow_four_b he4
  have hscore_L2 : MemLp (fun ω => structError Y X β 0 ω • Z 0 ω) 2 P :=
    memLp_two_smul_of_memLp_four_b he4 hZ4
  have hΩ_cov : Ω_e = covMatrix (fun ω => structError Y X β 0 ω • Z 0 ω) P := by
    have hm0 : ∀ a : Fin ℓ, ∫ ω, structError Y X β 0 ω * Z 0 ω a ∂P = 0 :=
      fun a => by simpa [structError, mul_comm] using hexog_e a
    rw [covMatrix_eq_integral_outer]
    ext a b
    simp only [Ω_e, scoreCov2SLS, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, hm0 a, hm0 b, sub_zero]
    exact integral_congr_ae (ae_of_all P fun ω => by dsimp [structError]; ring)
  have hΩ_psd : Ω_e.PosSemidef := by rw [hΩ_cov]; exact covMatrix_posSemidef hscore_L2
  let S_e : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y X β i ω • Z i ω
  have hSe_clt : TendstoInDistribution S_e atTop (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (fun _ => P) (multivariateGaussian 0 Ω_e) := by
    let scMap : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) →
        EuclideanSpace ℝ (Fin ℓ) := fun t => (t.1 - ⟪t.2.1, β⟫) • t.2.2
    have hsc_meas : Measurable scMap := (by fun_prop : Continuous scMap).measurable
    let U : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => structError Y X β i ω • Z i ω
    have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → _)
        (multivariateGaussian 0 (covMatrix (U 0) P)) (multivariateGaussian 0 Ω_e) := by
      rw [← hΩ_cov]; exact ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := Hansen_PSE.Ch08.theorem_8_5
      (hindep.comp (fun _ => scMap) (fun _ => hsc_meas))
      (fun i => (hident i).comp hsc_meas) hscore_L2 hW_law
    have hm0 : P[U 0] = 0 := by
      ext a
      rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hscore_L2.eval_piLp b).integrable one_le_two)]
      simpa [U, structError, PiLp.smul_apply, mul_comm] using hexog_e a
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [S_e, Function.comp_apply]
    change (Real.sqrt (n : ℝ))⁻¹ • (∑ j ∈ Finset.range n, U j ω - n • P[U 0]) = _
    rw [hm0, smul_zero, sub_zero]
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQZZ) hQZZ_inm
  have hAhat_inm : TendstoInMeasure P A_hat atTop (fun _ => A) := by
    rw [hA_eq]
    exact tendstoInMeasure_matMul_const_b hQZZ_inv_inm hQZX_inm
  let M_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω
  have hMhat_inm : TendstoInMeasure P M_hat atTop (fun _ => Aᵀ * QZZ * A) :=
    tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b (tendstoInMeasure_matTranspose_const_b hAhat_inm) hQZZ_inm)
      hAhat_inm
  have hMinv_inm : TendstoInMeasure P (fun n ω => (M_hat n ω)⁻¹) atTop
      (fun _ => (Aᵀ * QZZ * A)⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hAQA) hMhat_inm
  let G_hat : ℕ → Ω → Matrix (Fin k) (Fin ℓ) ℝ := fun n ω => (M_hat n ω)⁻¹ * (A_hat n ω)ᵀ
  let G₀ : Matrix (Fin k) (Fin ℓ) ℝ := (Aᵀ * QZZ * A)⁻¹ * Aᵀ
  have hGhat_inm : TendstoInMeasure P G_hat atTop (fun _ => G₀) :=
    tendstoInMeasure_matMul_const_b hMinv_inm (tendstoInMeasure_matTranspose_const_b hAhat_inm)
  have hG₀_V : G₀ * Ω_e * G₀ᵀ = V_β := by
    have hsym : ((Aᵀ * QZZ * A)⁻¹)ᵀ = (Aᵀ * QZZ * A)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hAQA.inv.isHermitian
    dsimp only [G₀, V_β, QZZ]
    have hsym' : ((Aᵀ * popCrossMat P (Z 0) (Z 0) * A)⁻¹)ᵀ =
        (Aᵀ * popCrossMat P (Z 0) (Z 0) * A)⁻¹ := hsym
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsym']
    simp only [Matrix.mul_assoc]
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((hident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((hident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((hident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hZZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hZ_aem n r s
  have hZX_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hX_aem n r s
  have hZZinv_aem : ∀ n r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_b (hZZ_aem n) r s
  have hAhat_aem : ∀ n r s, AEMeasurable (fun ω => A_hat n ω r s) P := by
    intro n r s
    simp only [A_hat, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (hZZinv_aem n r c).mul (hZX_aem n c s)
  have hMhat_aem : ∀ n r s, AEMeasurable (fun ω => M_hat n ω r s) P := by
    intro n r s
    simp only [M_hat, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hAhat_aem n d r).mul (hZZ_aem n d c)).mul (hAhat_aem n c s)
  have hMinv_aem : ∀ n r s, AEMeasurable (fun ω => (M_hat n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_b (hMhat_aem n) r s
  have hGhat_aem : ∀ n r s, AEMeasurable (fun ω => G_hat n ω r s) P := by
    intro n r s
    simp only [G_hat, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (hMinv_aem n r c).mul (hAhat_aem n s c)
  have hZY_aem : ∀ n, AEMeasurable (Ch07.sampleCross Z Y n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have hβhat_aem : ∀ n, AEMeasurable (genRegEstimator Y Z A_hat n) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun r => ?_)
    dsimp only [genRegEstimator]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (hMinv_aem n r c).mul (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hAhat_aem n a c).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZY_aem n)))
  let T_β : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (genRegEstimator Y Z A_hat n ω - β)
  have hT_aem : ∀ n, AEMeasurable (T_β n) P :=
    fun n => ((hβhat_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))
  have hdet_ZZ_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω).det) atTop
      (fun _ => QZZ.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hQZZ_inm
  have hdet_M_inm : TendstoInMeasure P (fun n ω => (M_hat n ω).det) atTop
      (fun _ => (Aᵀ * QZZ * A).det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_inm
  have hR_β_inm : TendstoInMeasure P
      (fun n ω => T_β n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S_e n ω).ofLp)) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hdet_ZZ_inm) (QZZ.det / 2) (half_pos hQZZ.det_pos)
    have h2 := (tendstoInMeasure_iff_norm.mp hdet_M_inm) ((Aᵀ * QZZ * A).det / 2)
      (half_pos hAQA.det_pos)
    have hsum : Tendsto (fun n =>
        P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
        P {ω | (Aᵀ * QZZ * A).det / 2 ≤ ‖(M_hat n ω).det - (Aᵀ * QZZ * A).det‖})
        atTop (𝓝 0) := by simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | ε ≤ ‖(T_β 0 ω - WithLp.toLp 2 (G_hat 0 ω *ᵥ (S_e 0 ω).ofLp)) - 0‖} = ∅ := by
        ext ω; simp [T_β, S_e, hε.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hzz_close : |(sampleCrossMat Z Z n ω).det - QZZ.det| < QZZ.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hnot.1
      have hm_close : |(M_hat n ω).det - (Aᵀ * QZZ * A).det| < (Aᵀ * QZZ * A).det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hnot.2
      have hzz_ne : (sampleCrossMat Z Z n ω).det ≠ 0 := by
        linarith [(abs_lt.mp hzz_close).1, hQZZ.det_pos]
      have hm_u : IsUnit (M_hat n ω).det :=
        Ne.isUnit (by linarith [(abs_lt.mp hm_close).1, hAQA.det_pos] : 0 < (M_hat n ω).det).ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hZZ_u : IsUnit (sampleCrossMat Z Z n ω).det := Ne.isUnit hzz_ne
      have hZY : (Ch07.sampleCross Z Y n ω).ofLp =
          sampleCrossMat Z X n ω *ᵥ β.ofLp + (Ch07.sampleCross Z (structError Y X β) n ω).ofLp := by
        ext c
        have hsc1 := euclideanSpace_sum_apply_b (Finset.range n) (fun i => Y i ω • Z i ω) c
        have hsc2 := euclideanSpace_sum_apply_b (Finset.range n)
          (fun i => structError Y X β i ω • Z i ω) c
        dsimp only [Ch07.sampleCross, Pi.add_apply]
        rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
        simp only [structError, sampleCrossMat, PiLp.smul_apply, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2' : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) * β b =
            (n : ℝ)⁻¹ * ((∑ b : Fin k, β b * X i ω b) * Z i ω c) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h2']; ring
      have hAhat_ZX : (A_hat n ω)ᵀ * sampleCrossMat Z X n ω = M_hat n ω := by
        have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
          sampleCrossMat_transpose_b Z Z n ω
        have hZZinv_sym : ((sampleCrossMat Z Z n ω)⁻¹)ᵀ = (sampleCrossMat Z Z n ω)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hZZ_sym]
        dsimp [M_hat, A_hat]
        rw [Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b]
        calc sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
            = sampleCrossMat X Z n ω * ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω) *
                ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) := by
                  rw [Matrix.nonsing_inv_mul _ hZZ_u, Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hdiff : (genRegEstimator Y Z A_hat n ω - β).ofLp =
          G_hat n ω *ᵥ (Ch07.sampleCross Z (structError Y X β) n ω).ofLp := by
        change (M_hat n ω)⁻¹ *ᵥ ((A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z Y n ω).ofLp) - β.ofLp = _
        rw [hZY, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAhat_ZX, Matrix.mulVec_add,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hm_u, Matrix.one_mulVec,
          add_sub_cancel_left, Matrix.mulVec_mulVec]
      have hsqrt_Ze : Real.sqrt (n : ℝ) • (Ch07.sampleCross Z (structError Y X β) n ω).ofLp =
          (S_e n ω).ofLp := by
        ext c
        have hsc := euclideanSpace_sum_apply_b (Finset.range n)
          (fun i => structError Y X β i ω • Z i ω) c
        simp only [Ch07.sampleCross, S_e, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul]
        have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
        have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hn0, hp.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← mul_assoc, hsq]
      have h0 : T_β n ω - WithLp.toLp 2 (G_hat n ω *ᵥ (S_e n ω).ofLp) = 0 := by
        apply WithLp.ofLp_injective 2
        change Real.sqrt (n : ℝ) • (genRegEstimator Y Z A_hat n ω - β).ofLp -
          G_hat n ω *ᵥ (S_e n ω).ofLp = 0
        rw [hdiff, ← hsqrt_Ze, Matrix.mulVec_smul, sub_self]
      simp [h0, hε.not_ge] at hω
  -- Consistency of varHatGenRegProj →p V_β: first show Ω_hat_2sls →p Ω_e (without needing Ω_e.PosDef!)
  -- Note β_hat := genRegEstimator Y Z A_hat →p β since it agrees with twoSLSEstimator on det(Q̂_{ZZ}) ≠ 0
  have hβ_gen_inm : TendstoInMeasure P (genRegEstimator Y Z A_hat) atTop (fun _ => β) :=
    (theorem_12_1 hassm1).2.2.2.2.2.2.2.2 _ (fun n ω hzz _ => (hsample_eq n ω hzz).1)
  have hZ2Xe_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y X β 0 ω|) P := by
    refine ((hZ4_int.add hX4_int).add he4_int).mono'
      (((hZ4.aestronglyMeasurable.norm.pow 2).mul hX4.aestronglyMeasurable.norm).mul
        (by simpa [Real.norm_eq_abs] using he4.aestronglyMeasurable.norm))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    set u := ‖Z 0 ω‖; set w := ‖X 0 ω‖; set z := |structError Y X β 0 ω|
    have hu : 0 ≤ u := norm_nonneg _; have hw : 0 ≤ w := norm_nonneg _; have hz : 0 ≤ z := abs_nonneg _
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have hz4 : 0 ≤ z ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (u ^ 2 - w * z), sq_nonneg (w ^ 2 - z ^ 2)]
  have hZ2X2_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2) P := by
    refine (hZ4_int.add hX4_int).mono'
      ((hZ4.aestronglyMeasurable.norm.pow 2).mul (hX4.aestronglyMeasurable.norm.pow 2))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (‖Z 0 ω‖ ^ 2 - ‖X 0 ω‖ ^ 2)]
  have hwlln_YXZ : ∀ {g : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) → ℝ},
      Measurable g → Integrable (fun ω => g (Y 0 ω, X 0 ω, Z 0 ω)) P →
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y i ω, X i ω, Z i ω))
        atTop (fun _ => ∫ ω, g (Y 0 ω, X 0 ω, Z 0 ω) ∂P) := by
    intro g hg hi
    exact Hansen_PSE.Ch07.theorem_7_4 (hindep.comp (fun _ => g) (fun _ => hg))
      (fun i => (hident i).comp hg) hi
  let Ω_hat_proj : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.of fun a b => Z i ω a * Z i ω b * (Y i ω - ⟪X i ω, genRegEstimator Y Z A_hat n ω⟫) ^ 2
  have hΩproj_inm : TendstoInMeasure P Ω_hat_proj atTop (fun _ => Ω_e) := by
    let δ_β : ℕ → Ω → ℝ := fun n ω => ‖genRegEstimator Y Z A_hat n ω - β‖
    have hδβ_inm : TendstoInMeasure P δ_β atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun x : EuclideanSpace ℝ (Fin k) => ‖x - β‖)
        (continuous_id.sub continuous_const).norm.continuousAt hβ_gen_inm
      simpa [δ_β] using hm
    let avg1 : ℕ → Ω → ℝ :=
      fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y X β i ω|
    have havg1_inm : TendstoInMeasure P avg1 atTop
        (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y X β 0 ω| ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.2‖ ^ 2 * ‖t.2.1‖ * |t.1 - ⟪t.2.1, β⟫|) :=
        (((((continuous_snd.comp continuous_snd).norm.pow 2).mul
          (continuous_fst.comp continuous_snd).norm)).mul
          ((continuous_fst.sub ((continuous_inner_const_b β).comp
            (continuous_fst.comp continuous_snd))).abs)).measurable
      exact (hwlln_YXZ hm hZ2Xe_int).congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    let avg2 : ℕ → Ω → ℝ :=
      fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2
    have havg2_inm : TendstoInMeasure P avg2 atTop
        (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2 ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.2‖ ^ 2 * ‖t.2.1‖ ^ 2) :=
        (((continuous_snd.comp continuous_snd).norm.pow 2).mul
          ((continuous_fst.comp continuous_snd).norm.pow 2)).measurable
      exact (hwlln_YXZ hm hZ2X2_int).congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let trueΩ : ℕ → Ω → ℝ :=
      fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * Z i ω b * (structError Y X β i ω) ^ 2
    have htrueΩ : TendstoInMeasure P trueΩ atTop (fun _ => Ω_e a b) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          t.2.2 a * t.2.2 b * (t.1 - ⟪t.2.1, β⟫) ^ 2) :=
        ((((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp
            (continuous_snd.comp continuous_snd)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) b).comp
            (continuous_snd.comp continuous_snd))).mul
          ((continuous_fst.sub ((continuous_inner_const_b β).comp
            (continuous_fst.comp continuous_snd))).pow 2)).measurable
      have hint : Integrable (fun ω => Z 0 ω a * Z 0 ω b * (structError Y X β 0 ω) ^ 2) P :=
        ((hscore_L2.eval_piLp a).integrable_mul (hscore_L2.eval_piLp b)).congr
          (ae_of_all P fun ω => by simp [PiLp.smul_apply]; ring)
      exact (hwlln_YXZ hm hint).congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    let maj : ℕ → Ω → ℝ := fun n ω => 2 * δ_β n ω * avg1 n ω + (δ_β n ω) ^ 2 * avg2 n ω
    have hmaj : TendstoInMeasure P maj atTop (fun _ => 0) := by
      let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
      have hc : Continuous comb :=
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
      have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hc.continuousAt
        (tendstoInMeasure_prodMk_const hδβ_inm (tendstoInMeasure_prodMk_const havg1_inm havg2_inm))
      have h0 : comb (0, (∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y X β 0 ω| ∂P,
          ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2 ∂P)) = 0 := by simp [comb]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    have hrem : TendstoInMeasure P (fun n ω => Ω_hat_proj n ω a b - trueΩ n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmaj) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      have hle : |Ω_hat_proj n ω a b - trueΩ n ω| ≤ maj n ω := by
        dsimp only [Ω_hat_proj, trueΩ, maj, avg1, avg2, δ_β]
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hs1 : |∑ i ∈ Finset.range n,
            (Z i ω a * Z i ω b * (Y i ω - ⟪X i ω, genRegEstimator Y Z A_hat n ω⟫) ^ 2 -
              Z i ω a * Z i ω b * (structError Y X β i ω) ^ 2)| ≤
            ∑ i ∈ Finset.range n,
              (2 * ‖genRegEstimator Y Z A_hat n ω - β‖ * (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y X β i ω|) +
                ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← mul_sub, abs_mul]
          have hZa : |Z i ω a| ≤ ‖Z i ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z i ω) a
          have hZb : |Z i ω b| ≤ ‖Z i ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z i ω) b
          have hZZ_le : |Z i ω a * Z i ω b| ≤ ‖Z i ω‖ ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hZa hZb (abs_nonneg _) (norm_nonneg _)
          have he_sub : Y i ω - ⟪X i ω, genRegEstimator Y Z A_hat n ω⟫ =
              structError Y X β i ω - ⟪X i ω, genRegEstimator Y Z A_hat n ω - β⟫ := by
            dsimp [structError]; rw [inner_sub_right]; ring
          rw [he_sub]
          set ei := structError Y X β i ω
          set d := ⟪X i ω, genRegEstimator Y Z A_hat n ω - β⟫
          have hcs : |d| ≤ ‖X i ω‖ * ‖genRegEstimator Y Z A_hat n ω - β‖ :=
            abs_real_inner_le_norm _ _
          have hsq_d : d ^ 2 ≤ ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have h1' : |d| ^ 2 ≤ (‖X i ω‖ * ‖genRegEstimator Y Z A_hat n ω - β‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg d) hcs 2
            rw [sq_abs] at h1'
            linarith [show (‖X i ω‖ * ‖genRegEstimator Y Z A_hat n ω - β‖) ^ 2 =
              ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 by ring]
          have hdiff_e : |(ei - d) ^ 2 - ei ^ 2| ≤
              2 * ‖genRegEstimator Y Z A_hat n ω - β‖ * (‖X i ω‖ * |ei|) +
                ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have hid : (ei - d) ^ 2 - ei ^ 2 = -2 * ei * d + d ^ 2 := by ring
            rw [hid]
            have htri : |-2 * ei * d + d ^ 2| ≤ 2 * |ei| * |d| + d ^ 2 := by
              calc |-2 * ei * d + d ^ 2| ≤ |-2 * ei * d| + |d ^ 2| := abs_add_le _ _
                _ = 2 * |ei| * |d| + d ^ 2 := by
                    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                      abs_of_nonneg (sq_nonneg d)]
            have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |ei|)
            linarith [show 2 * |ei| * (‖X i ω‖ * ‖genRegEstimator Y Z A_hat n ω - β‖) =
              2 * ‖genRegEstimator Y Z A_hat n ω - β‖ * (‖X i ω‖ * |ei|) by ring]
          have hp := mul_le_mul hZZ_le hdiff_e (abs_nonneg _) (sq_nonneg _)
          linarith [show ‖Z i ω‖ ^ 2 *
              (2 * ‖genRegEstimator Y Z A_hat n ω - β‖ * (‖X i ω‖ * |ei|) +
                ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2) =
              2 * ‖genRegEstimator Y Z A_hat n ω - β‖ * (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |ei|) +
                ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) by ring]
        have hs2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 * ‖genRegEstimator Y Z A_hat n ω - β‖ *
              (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y X β i ω|) +
              ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) =
            2 * ‖genRegEstimator Y Z A_hat n ω - β‖ * avg1 n ω +
              ‖genRegEstimator Y Z A_hat n ω - β‖ ^ 2 * avg2 n ω := by
          dsimp [avg1, avg2]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        exact (mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hs2)
      have hmnn : 0 ≤ maj n ω := (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg hmnn]
      exact hω.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const htrueΩ hrem)
    rw [add_zero] at hsum
    exact hsum.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  have hVproj_inm : TendstoInMeasure P (varHatGenRegProj Y X Z A_hat) atTop (fun _ => V_β) := by
    have hmeat := tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b (tendstoInMeasure_matTranspose_const_b hAhat_inm) hΩproj_inm)
      hAhat_inm
    have hsand := tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b hMinv_inm hmeat) hMinv_inm
    exact hsand.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨⟨hA_eq, hrank_QZX, hassm1, hVβ_eq_2sls, hVβ_pd_imp⟩,
    hsample_eq,
    fun hΞ => clt_linear_slutsky hΩ_psd hSe_clt hGhat_inm hGhat_aem hT_aem hR_β_inm hG₀_V hΞ,
    hVproj_inm⟩

/-! ### General Expectation-Error Engine + Theorems 12.12 & 12.13 -/

/- Internal unified `(k, k_u, ℓ)` expectation-error joint CLT lemma powering both
`theorem_12_12` (`k_u = k`, `X_u = X`) and `theorem_12_13` (`k = k₁ + k₂`, `k_u = k₂`, `X_u = X₂`,
`γ = α + β₂`). -/
private lemma expectation_error_joint_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k k_u ℓ : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {X_u : ℕ → Ω → EuclideanSpace ℝ (Fin k_u)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y i ω, X i ω, X_u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω, X_u i ω, Z i ω))
      (fun ω => (Y 0 ω, X 0 ω, X_u 0 ω, Z 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    (hXu4 : MemLp (X_u 0) 4 P) (hZ4 : MemLp (Z 0) 4 P)
    (hQZZ : (popCrossMat P (Z 0) (Z 0)).PosDef)
    {A : Matrix (Fin ℓ) (Fin k) ℝ}
    (hAQA : (Aᵀ * popCrossMat P (Z 0) (Z 0) * A).PosDef)
    (hproj_X : ∀ a : Fin ℓ, ∀ b : Fin k,
      ∫ ω, Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) ∂P = 0)
    {A_u : Matrix (Fin ℓ) (Fin k_u) ℝ}
    (hproj_Xu : ∀ a : Fin ℓ, ∀ b : Fin k_u,
      ∫ ω, Z 0 ω a * (X_u 0 ω b - (A_uᵀ *ᵥ (Z 0 ω).ofLp) b) ∂P = 0)
    (hSigma_uu : (popCrossMat P
      (fun ω => X_u 0 ω - WithLp.toLp 2 (A_uᵀ *ᵥ (Z 0 ω).ofLp))
      (fun ω => X_u 0 ω - WithLp.toLp 2 (A_uᵀ *ᵥ (Z 0 ω).ofLp))).PosDef)
    {β : EuclideanSpace ℝ (Fin k)} {γ : EuclideanSpace ℝ (Fin k_u)}
    (hexog_Zν : ∀ a : Fin ℓ,
      ∫ ω, Z 0 ω a * (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫ -
        ⟪X_u 0 ω - WithLp.toLp 2 (A_uᵀ *ᵥ (Z 0 ω).ofLp), γ⟫) ∂P = 0)
    (hexog_uν : ∀ b : Fin k_u,
      ∫ ω, (X_u 0 ω b - (A_uᵀ *ᵥ (Z 0 ω).ofLp) b) *
        (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫ -
          ⟪X_u 0 ω - WithLp.toLp 2 (A_uᵀ *ᵥ (Z 0 ω).ofLp), γ⟫) ∂P = 0)
    (hexog_Ze : ∀ a : Fin ℓ, ∫ ω, Z 0 ω a * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0) :
    let u₀ : Ω → EuclideanSpace ℝ (Fin k_u) :=
      fun ω => X_u 0 ω - WithLp.toLp 2 (A_uᵀ *ᵥ (Z 0 ω).ofLp)
    let e₀ : Ω → ℝ := fun ω => Y 0 ω - ⟪X 0 ω, β⟫
    let ν₀ : Ω → ℝ := fun ω => Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫ - ⟪u₀ ω, γ⟫
    let Sigma_uu := popCrossMat P u₀ u₀
    let M₀ := Aᵀ * popCrossMat P (Z 0) (Z 0) * A
    let Ω_Ze : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
      Matrix.of fun a b => ∫ ω, Z 0 ω a * Z 0 ω b * (e₀ ω) ^ 2 ∂P
    let Ω_uZ : Matrix (Fin k_u) (Fin ℓ) ℝ :=
      Matrix.of fun r a => ∫ ω, u₀ ω r * Z 0 ω a * (e₀ ω * ν₀ ω) ∂P
    let Ω_uν : Matrix (Fin k_u) (Fin k_u) ℝ :=
      Matrix.of fun r s => ∫ ω, u₀ ω r * u₀ ω s * (ν₀ ω) ^ 2 ∂P
    let V_ββ := M₀⁻¹ * (Aᵀ * Ω_Ze * A) * M₀⁻¹
    let V_γβ := Sigma_uu⁻¹ * (Ω_uZ * A) * M₀⁻¹
    let V_γγ := Sigma_uu⁻¹ * Ω_uν * Sigma_uu⁻¹
    let V_joint : Matrix (Fin (k + k_u)) (Fin (k + k_u)) ℝ :=
      (Matrix.fromBlocks V_ββ V_γβᵀ V_γβ V_γγ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ :=
      fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
    let A_u_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k_u) ℝ :=
      fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X_u n ω
    let u_hat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k_u) :=
      fun n i ω => X_u i ω - WithLp.toLp 2 ((A_u_hat n ω)ᵀ *ᵥ (Z i ω).ofLp)
    let Sigma_u_hat : ℕ → Ω → Matrix (Fin k_u) (Fin k_u) ℝ := fun n ω =>
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of fun r s => u_hat n i ω r * u_hat n i ω s
    let β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k) := genRegEstimator Y Z A_hat
    let γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k_u) := fun n ω =>
      WithLp.toLp 2 ((Sigma_u_hat n ω)⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun r : Fin k_u => u_hat n i ω r * Y i ω))
    let θ_diff : ℕ → Ω → EuclideanSpace ℝ (Fin (k + k_u)) := fun n ω =>
      WithLp.toLp 2 (Sum.elim (fun j => Real.sqrt (n : ℝ) * (β_hat n ω j - β j))
        (fun r => Real.sqrt (n : ℝ) * (γ_hat n ω r - γ r)) ∘ finSumFinEquiv.symm)
    V_joint.PosSemidef ∧
      TendstoInMeasure P Sigma_u_hat atTop (fun _ => Sigma_uu) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Ξ : Ω' → EuclideanSpace ℝ (Fin (k + k_u))},
        HasLaw Ξ (multivariateGaussian 0 V_joint) P' →
        TendstoInDistribution θ_diff atTop Ξ (fun _ => P) P') := by
  intro u₀ e₀ ν₀ Sigma_uu M₀ Ω_Ze Ω_uZ Ω_uν V_ββ V_γβ V_γγ V_joint
    A_hat A_u_hat u_hat Sigma_u_hat β_hat γ_hat θ_diff
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set QZXu := popCrossMat P (Z 0) (X_u 0)
  have hY2 : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hX2 : MemLp (X 0) 2 P := hX4.mono_exponent (by norm_num)
  have hXu2 : MemLp (X_u 0) 2 P := hXu4.mono_exponent (by norm_num)
  have hZ2 : MemLp (Z 0) 2 P := hZ4.mono_exponent (by norm_num)
  have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp hQZZ.isUnit
  have hM₀_det : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hAQA.isUnit
  have hSigma_uu_det : IsUnit Sigma_uu.det := (Matrix.isUnit_iff_isUnit_det _).mp hSigma_uu.isUnit
  have hM₀inv_symm : (M₀⁻¹)ᵀ = M₀⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hAQA.inv.isHermitian
  have hSigma_uuinv_symm : (Sigma_uu⁻¹)ᵀ = Sigma_uu⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hSigma_uu.inv.isHermitian
  -- 1. A = QZZ⁻¹ * QZX and A_u = QZZ⁻¹ * QZXu
  have hA_eq : A = QZZ⁻¹ * QZX := by
    suffices h : QZX = QZZ * A by
      rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.one_mul]
    ext a b
    have h0 := hproj_X a b
    have h1 : Integrable (fun ω => Z 0 ω a * X 0 ω b) P :=
      (hZ2.eval_piLp a).integrable_mul (hX2.eval_piLp b)
    have h2 : ∀ c : Fin ℓ, Integrable (fun ω => A c b * (Z 0 ω a * Z 0 ω c)) P :=
      fun c => ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp c)).const_mul _
    have hpt : (fun ω => Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b)) =
        fun ω => Z 0 ω a * X 0 ω b - ∑ c : Fin ℓ, A c b * (Z 0 ω a * Z 0 ω c) := by
      ext ω; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hpt, integral_sub h1 (integrable_finsetSum Finset.univ fun c _ => h2 c),
      integral_finsetSum Finset.univ fun c _ => h2 c] at h0
    have hs : (∑ c : Fin ℓ, ∫ ω, A c b * (Z 0 ω a * Z 0 ω c) ∂P) = (QZZ * A) a b := by
      simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [integral_const_mul, mul_comm]
    rw [hs] at h0; exact sub_eq_zero.mp h0
  have hAu_eq : A_u = QZZ⁻¹ * QZXu := by
    suffices h : QZXu = QZZ * A_u by
      rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.one_mul]
    ext a b
    have h0 := hproj_Xu a b
    have h1 : Integrable (fun ω => Z 0 ω a * X_u 0 ω b) P :=
      (hZ2.eval_piLp a).integrable_mul (hXu2.eval_piLp b)
    have h2 : ∀ c : Fin ℓ, Integrable (fun ω => A_u c b * (Z 0 ω a * Z 0 ω c)) P :=
      fun c => ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp c)).const_mul _
    have hpt : (fun ω => Z 0 ω a * (X_u 0 ω b - (A_uᵀ *ᵥ (Z 0 ω).ofLp) b)) =
        fun ω => Z 0 ω a * X_u 0 ω b - ∑ c : Fin ℓ, A_u c b * (Z 0 ω a * Z 0 ω c) := by
      ext ω; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hpt, integral_sub h1 (integrable_finsetSum Finset.univ fun c _ => h2 c),
      integral_finsetSum Finset.univ fun c _ => h2 c] at h0
    have hs : (∑ c : Fin ℓ, ∫ ω, A_u c b * (Z 0 ω a * Z 0 ω c) ∂P) = (QZZ * A_u) a b := by
      simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [integral_const_mul, mul_comm]
    rw [hs] at h0; exact sub_eq_zero.mp h0
  -- 2. Define process versions u, e, ν and prove 4th-moment bounds
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin k_u) :=
    fun i ω => X_u i ω - WithLp.toLp 2 (A_uᵀ *ᵥ (Z i ω).ofLp)
  let e_pr : ℕ → Ω → ℝ := fun i ω => Y i ω - ⟪X i ω, β⟫
  let ν_pr : ℕ → Ω → ℝ :=
    fun i ω => Y i ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z i ω).ofLp), β⟫ - ⟪u i ω, γ⟫
  have hu4 : MemLp (u 0) 4 P := by
    have hlin : MemLp (fun ω => WithLp.toLp 2 (A_uᵀ *ᵥ (Z 0 ω).ofLp)) 4 P :=
      memLp_piLp_iff.mpr fun b =>
        memLp_finsetSum Finset.univ fun c _ => (hZ4.eval_piLp c).const_mul _
    exact hXu4.sub hlin
  have hu2 : MemLp (u 0) 2 P := hu4.mono_exponent (by norm_num)
  have he4 : MemLp (e_pr 0) 4 P := by
    have hlin : MemLp (fun ω => ⟪X 0 ω, β⟫) 4 P := by
      have heq : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ b : Fin k, β b * X 0 ω b := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]; exact memLp_finsetSum Finset.univ fun b _ => (hX4.eval_piLp b).const_mul _
    exact hY4.sub hlin
  have hν4 : MemLp (ν_pr 0) 4 P := by
    have hlin1 : MemLp (fun ω => ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) 4 P := by
      have heq : (fun ω => ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) =
          fun ω => ∑ b : Fin k, β b * ∑ c : Fin ℓ, A c b * Z 0 ω c := by
        ext ω; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun b _ =>
        (memLp_finsetSum Finset.univ fun c _ => (hZ4.eval_piLp c).const_mul _).const_mul _
    have hlin2 : MemLp (fun ω => ⟪u 0 ω, γ⟫) 4 P := by
      have heq : (fun ω => ⟪u 0 ω, γ⟫) = fun ω => ∑ b : Fin k_u, γ b * u 0 ω b := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]; exact memLp_finsetSum Finset.univ fun b _ => (hu4.eval_piLp b).const_mul _
    exact (hY4.sub hlin1).sub hlin2
  have hZe_L2 : MemLp (fun ω => e_pr 0 ω • Z 0 ω) 2 P := memLp_two_smul_of_memLp_four_b he4 hZ4
  have hZν_L2 : MemLp (fun ω => ν_pr 0 ω • Z 0 ω) 2 P := memLp_two_smul_of_memLp_four_b hν4 hZ4
  have huν_L2 : MemLp (fun ω => ν_pr 0 ω • u 0 ω) 2 P := memLp_two_smul_of_memLp_four_b hν4 hu4
  -- 3. Stacked score ψ_i = (e_i • Z_i, ν_i • u_i) ∈ ℝ^{ℓ + k_u} and joint score CLT
  let e_sum := (finSumFinEquiv : Fin ℓ ⊕ Fin k_u ≃ Fin (ℓ + k_u))
  let Tup := ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k_u) × EuclideanSpace ℝ (Fin ℓ)
  let ψMap : Tup → EuclideanSpace ℝ (Fin (ℓ + k_u)) := fun t =>
    let u_t : EuclideanSpace ℝ (Fin k_u) := t.2.2.1 - WithLp.toLp 2 (A_uᵀ *ᵥ t.2.2.2.ofLp)
    let e_t : ℝ := t.1 - ⟪t.2.1, β⟫
    let ν_t : ℝ := t.1 - ⟪WithLp.toLp 2 (Aᵀ *ᵥ t.2.2.2.ofLp), β⟫ - ⟪u_t, γ⟫
    WithLp.toLp 2 (Sum.elim (fun a => e_t * t.2.2.2 a) (fun r => ν_t * u_t r) ∘ e_sum.symm)
  have hψ_cont : Continuous ψMap := by
    have hu_cont : Continuous (fun t : Tup =>
        (t.2.2.1 - WithLp.toLp 2 (A_uᵀ *ᵥ t.2.2.2.ofLp) : EuclideanSpace ℝ (Fin k_u))) := by
      refine (continuous_fst.comp (continuous_snd.comp continuous_snd)).sub ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact continuous_finsetSum Finset.univ fun c _ =>
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have he_cont : Continuous (fun t : Tup => t.1 - ⟪t.2.1, β⟫) :=
      continuous_fst.sub ((continuous_inner_const_b β).comp (continuous_fst.comp continuous_snd))
    have hW_cont : Continuous (fun t : Tup =>
        (WithLp.toLp 2 (Aᵀ *ᵥ t.2.2.2.ofLp) : EuclideanSpace ℝ (Fin k))) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact continuous_finsetSum Finset.univ fun c _ =>
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hν_cont : Continuous (fun t : Tup =>
        t.1 - ⟪WithLp.toLp 2 (Aᵀ *ᵥ t.2.2.2.ofLp), β⟫ -
          ⟪t.2.2.1 - WithLp.toLp 2 (A_uᵀ *ᵥ t.2.2.2.ofLp), γ⟫) :=
      (continuous_fst.sub ((continuous_inner_const_b β).comp hW_cont)).sub
        ((continuous_inner_const_b γ).comp hu_cont)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)
    dsimp only [Function.comp_apply]
    cases e_sum.symm q with
    | inl a =>
      exact he_cont.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    | inr r =>
      exact hν_cont.mul ((PiLp.continuous_apply 2 (fun _ : Fin k_u => ℝ) r).comp hu_cont)
  let ψ : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ + k_u)) :=
    fun i ω => ψMap (Y i ω, X i ω, X_u i ω, Z i ω)
  have hψ_L2 : MemLp (ψ 0) 2 P := by
    refine memLp_piLp_iff.mpr fun q => ?_
    obtain ⟨s, rfl⟩ := e_sum.surjective q
    cases s with
    | inl a =>
      have heq : (fun ω => (ψ 0 ω).ofLp (e_sum (Sum.inl a))) =
          fun ω => (e_pr 0 ω • Z 0 ω).ofLp a := by
        funext ω; simp [ψ, ψMap, e_pr]
      rw [heq]; exact hZe_L2.eval_piLp a
    | inr r =>
      have heq : (fun ω => (ψ 0 ω).ofLp (e_sum (Sum.inr r))) =
          fun ω => (ν_pr 0 ω • u 0 ω).ofLp r := by
        funext ω; simp [ψ, ψMap, ν_pr, u]
      rw [heq]; exact huν_L2.eval_piLp r
  have hψ_mean0 : ∀ q : Fin (ℓ + k_u), ∫ ω, ψ 0 ω q ∂P = 0 := by
    intro q
    obtain ⟨s, rfl⟩ := e_sum.surjective q
    cases s with
    | inl a => simpa [ψ, ψMap, e_pr, mul_comm] using hexog_Ze a
    | inr r => simpa [ψ, ψMap, ν_pr, u, mul_comm] using hexog_uν r
  let Ω_stack : Matrix (Fin (ℓ + k_u)) (Fin (ℓ + k_u)) ℝ :=
    (Matrix.fromBlocks Ω_Ze Ω_uZᵀ Ω_uZ Ω_uν).submatrix e_sum.symm e_sum.symm
  have hΩstack_cov : Ω_stack = covMatrix (ψ 0) P := by
    rw [covMatrix_eq_integral_outer]
    ext q₁ q₂
    obtain ⟨s₁, rfl⟩ := e_sum.surjective q₁
    obtain ⟨s₂, rfl⟩ := e_sum.surjective q₂
    simp only [hψ_mean0, sub_zero, Ω_stack, Matrix.submatrix_apply, e_sum.symm_apply_apply]
    cases s₁ with
    | inl a₁ =>
      cases s₂ with
      | inl a₂ =>
        simp only [Matrix.fromBlocks_apply₁₁, Ω_Ze, Matrix.of_apply, ψ, ψMap, Function.comp_apply,
          e_sum.symm_apply_apply, Sum.elim_inl]
        exact integral_congr_ae (ae_of_all P fun ω => by dsimp [e₀]; ring)
      | inr r₂ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Ω_uZ, Matrix.of_apply,
          ψ, ψMap, Function.comp_apply, e_sum.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        exact integral_congr_ae (ae_of_all P fun ω => by dsimp [u₀, e₀, ν₀]; ring)
    | inr r₁ =>
      cases s₂ with
      | inl a₂ =>
        simp only [Matrix.fromBlocks_apply₂₁, Ω_uZ, Matrix.of_apply, ψ, ψMap, Function.comp_apply,
          e_sum.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        exact integral_congr_ae (ae_of_all P fun ω => by dsimp [u₀, e₀, ν₀]; ring)
      | inr r₂ =>
        simp only [Matrix.fromBlocks_apply₂₂, Ω_uν, Matrix.of_apply, ψ, ψMap, Function.comp_apply,
          e_sum.symm_apply_apply, Sum.elim_inr]
        exact integral_congr_ae (ae_of_all P fun ω => by dsimp [u₀, ν₀]; ring)
  have hΩstack_psd : Ω_stack.PosSemidef := by rw [hΩstack_cov]; exact covMatrix_posSemidef hψ_L2
  let S_ψ : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ + k_u)) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ i ω
  have hSψ_clt : TendstoInDistribution S_ψ atTop (id : EuclideanSpace ℝ (Fin (ℓ + k_u)) → _)
      (fun _ => P) (multivariateGaussian 0 Ω_stack) := by
    have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin (ℓ + k_u)) → _)
        (multivariateGaussian 0 (covMatrix (ψ 0) P)) (multivariateGaussian 0 Ω_stack) := by
      rw [← hΩstack_cov]; exact ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := Hansen_PSE.Ch08.theorem_8_5
      (hindep.comp (fun _ => ψMap) (fun _ => hψ_cont.measurable))
      (fun i => (hident i).comp hψ_cont.measurable) hψ_L2 hW_law
    have hm0 : P[ψ 0] = 0 := by
      ext q
      rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hψ_L2.eval_piLp b).integrable one_le_two)]
      exact hψ_mean0 q
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [S_ψ, Function.comp_apply]
    change (Real.sqrt (n : ℝ))⁻¹ • (∑ j ∈ Finset.range n, ψ j ω - n • P[ψ 0]) = _
    rw [hm0, smul_zero, sub_zero]
  -- 4. WLLNs on (Y, X, X_u, Z)
  have hwlln4 : ∀ {g : Tup → ℝ}, Measurable g →
      Integrable (fun ω => g (Y 0 ω, X 0 ω, X_u 0 ω, Z 0 ω)) P →
      TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y i ω, X i ω, X_u i ω, Z i ω))
        atTop (fun _ => ∫ ω, g (Y 0 ω, X 0 ω, X_u 0 ω, Z 0 ω) ∂P) := by
    intro g hg hi
    exact Hansen_PSE.Ch07.theorem_7_4 (hindep.comp (fun _ => g) (fun _ => hg))
      (fun i => (hident i).comp hg) hi
  have hQZZ_inm : TendstoInMeasure P (sampleCrossMat Z Z) atTop (fun _ => QZZ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : Tup => t.2.2.2 a * t.2.2.2 b) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) b).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))).measurable
    exact (hwlln4 hm ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp b))).congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQZX_inm : TendstoInMeasure P (sampleCrossMat Z X) atTop (fun _ => QZX) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : Tup => t.2.2.2 a * t.2.1 b) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) b).comp
          (continuous_fst.comp continuous_snd))).measurable
    exact (hwlln4 hm ((hZ2.eval_piLp a).integrable_mul (hX2.eval_piLp b))).congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQZXu_inm : TendstoInMeasure P (sampleCrossMat Z X_u) atTop (fun _ => QZXu) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : Tup => t.2.2.2 a * t.2.2.1 b) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin k_u => ℝ) b).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).measurable
    exact (hwlln4 hm ((hZ2.eval_piLp a).integrable_mul (hXu2.eval_piLp b))).congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQuu_inm : TendstoInMeasure P (sampleCrossMat u u) atTop (fun _ => Sigma_uu) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro r s
    have hu_c : ∀ b : Fin k_u, Continuous (fun t : Tup =>
        t.2.2.1 b - (A_uᵀ *ᵥ t.2.2.2.ofLp) b) := fun b =>
      ((PiLp.continuous_apply 2 (fun _ : Fin k_u => ℝ) b).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
        (by simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact continuous_finsetSum Finset.univ fun c _ =>
              continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (hwlln4 ((hu_c r).mul (hu_c s)).measurable
      ((hu2.eval_piLp r).integrable_mul (hu2.eval_piLp s))).congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply, u])
      (Eventually.of_forall fun _ => rfl)
  have hQuZ_inm : TendstoInMeasure P (sampleCrossMat u Z) atTop (fun _ => 0) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro r a
    have hu_c : Continuous (fun t : Tup => (t.2.2.1 r - (A_uᵀ *ᵥ t.2.2.2.ofLp) r) * t.2.2.2 a) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin k_u => ℝ) r).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
        (by simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact continuous_finsetSum Finset.univ fun c _ =>
              continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hw := hwlln4 hu_c.measurable ((hu2.eval_piLp r).integrable_mul (hZ2.eval_piLp a))
    have hm0 : (∫ ω, (X_u 0 ω r - (A_uᵀ *ᵥ (Z 0 ω).ofLp) r) * Z 0 ω a ∂P) = 0 := by
      simpa [mul_comm] using hproj_Xu a r
    rw [hm0] at hw
    exact hw.congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply, u])
      (Eventually.of_forall fun _ => rfl)
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQZZ) hQZZ_inm
  have hAhat_inm : TendstoInMeasure P A_hat atTop (fun _ => A) := by
    rw [hA_eq]; exact tendstoInMeasure_matMul_const_b hQZZ_inv_inm hQZX_inm
  have hAuhat_inm : TendstoInMeasure P A_u_hat atTop (fun _ => A_u) := by
    rw [hAu_eq]; exact tendstoInMeasure_matMul_const_b hQZZ_inv_inm hQZXu_inm
  -- 5. Algebraic identity on {det(Q̂_{ZZ}) ≠ 0}: Sigma_u_hat = Q̂_{uu} - Q̂_{uZ} Q̂_{ZZ}⁻¹ Q̂_{Zu} →p Sigma_uu
  have hdet_ZZ_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω).det) atTop
      (fun _ => QZZ.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hQZZ_inm
  have hSigma_u_hat_algebra : ∀ n ω, (sampleCrossMat Z Z n ω).det ≠ 0 →
      Sigma_u_hat n ω = sampleCrossMat u u n ω -
        sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω := by
    intro n ω hzz_ne
    have hzz_u : IsUnit (sampleCrossMat Z Z n ω).det := Ne.isUnit hzz_ne
    have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
      sampleCrossMat_transpose_b Z Z n ω
    have hZZinv_sym : ((sampleCrossMat Z Z n ω)⁻¹)ᵀ = (sampleCrossMat Z Z n ω)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hZZ_sym]
    -- Note A_u_hat - A_u = Q̂_{ZZ}⁻¹ * Q̂_{Zu} since Q̂_{Z X_u} = Q̂_{ZZ} * A_u + Q̂_{Zu}!
    have hZXu_decomp : sampleCrossMat Z X_u n ω =
        sampleCrossMat Z Z n ω * A_u + sampleCrossMat Z u n ω := by
      ext a r
      simp only [sampleCrossMat, u, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.of_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
      have hcomm : (∑ c : Fin ℓ, (∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Z i ω a * Z i ω c)) * A_u c r) =
          ∑ i ∈ Finset.range n, ∑ c : Fin ℓ, (n : ℝ)⁻¹ * (Z i ω a * Z i ω c) * A_u c r := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (∑ c : Fin ℓ, (n : ℝ)⁻¹ * (Z i ω a * Z i ω c) * A_u c r) =
          (n : ℝ)⁻¹ * (Z i ω a * ∑ c : Fin ℓ, A_u c r * Z i ω c) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hs]; ring
    have hAu_diff : A_u_hat n ω - A_u = (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω := by
      dsimp [A_u_hat]
      rw [hZXu_decomp, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hzz_u,
        Matrix.one_mul, add_sub_cancel_left]
    let Δ := A_u_hat n ω - A_u
    have huhat_u : ∀ i, u_hat n i ω = u i ω - WithLp.toLp 2 (Δᵀ *ᵥ (Z i ω).ofLp) := by
      intro i; ext r
      dsimp only [u_hat, u, Δ]
      simp only [PiLp.sub_apply, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    have hexpand : Sigma_u_hat n ω = sampleCrossMat u u n ω - sampleCrossMat u Z n ω * Δ -
        Δᵀ * sampleCrossMat Z u n ω + Δᵀ * sampleCrossMat Z Z n ω * Δ := by
      ext r s
      simp only [Sigma_u_hat, sampleCrossMat, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      simp_rw [huhat_u]
      simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hterm1 : (∑ c : Fin ℓ, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i ω r * Z i ω c) * Δ c s) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i ω r * ∑ c, Δ c s * Z i ω c := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      have hterm2 : (∑ c : Fin ℓ, Δ c r * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω c * u i ω s)) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (∑ c, Δ c r * Z i ω c) * u i ω s := by
        have hrw : (∑ c : Fin ℓ, Δ c r * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω c * u i ω s)) =
            (n : ℝ)⁻¹ * ∑ c : Fin ℓ, ∑ i ∈ Finset.range n, Δ c r * (Z i ω c * u i ω s) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by
            rw [← mul_assoc, mul_comm (Δ c r) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        rw [hrw]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
      have hterm3 : (∑ c : Fin ℓ, (∑ d : Fin ℓ, Δ d r *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω d * Z i ω c)) * Δ c s) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (∑ d, Δ d r * Z i ω d) * (∑ c, Δ c s * Z i ω c) := by
        have hrw : (∑ c : Fin ℓ, (∑ d : Fin ℓ, Δ d r *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω d * Z i ω c)) * Δ c s) =
            (n : ℝ)⁻¹ * ∑ c : Fin ℓ, ∑ d : Fin ℓ, ∑ i ∈ Finset.range n,
              (Δ d r * Z i ω d) * (Δ c s * Z i ω c) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hrw]; congr 1
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        -- Wait: swap range n to outer!
        calc (∑ d : Fin ℓ, ∑ c : Fin ℓ, ∑ i ∈ Finset.range n, (Δ d r * Z i ω d) * (Δ c s * Z i ω c))
            = ∑ d : Fin ℓ, ∑ i ∈ Finset.range n, ∑ c : Fin ℓ, (Δ d r * Z i ω d) * (Δ c s * Z i ω c) :=
                Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range n, ∑ d : Fin ℓ, ∑ c : Fin ℓ, (Δ d r * Z i ω d) * (Δ c s * Z i ω c) :=
                Finset.sum_comm
          _ = ∑ i ∈ Finset.range n, (∑ d, Δ d r * Z i ω d) * (∑ c, Δ c s * Z i ω c) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      rw [hterm1, hterm2, hterm3, ← mul_sub, ← mul_sub, ← mul_add,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexpand]
    dsimp only [Δ]
    rw [hAu_diff, Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b]
    have hc1 : sampleCrossMat u Z n ω * ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω) =
        sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω :=
      (Matrix.mul_assoc _ _ _).symm
    have hc2 : sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω *
        ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω) =
        sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω := by
      calc sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω *
              ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω)
          = sampleCrossMat u Z n ω * ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω) *
              (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hzz_u, Matrix.mul_one]
    rw [hc1, hc2]
    abel
  have hSigma_u_inm : TendstoInMeasure P Sigma_u_hat atTop (fun _ => Sigma_uu) := by
    let approx : ℕ → Ω → Matrix (Fin k_u) (Fin k_u) ℝ := fun n ω =>
      sampleCrossMat u u n ω -
        sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω
    have hQZu_inm : TendstoInMeasure P (sampleCrossMat Z u) atTop (fun _ => 0) := by
      simpa [sampleCrossMat_transpose_b] using tendstoInMeasure_matTranspose_const_b hQuZ_inm
    have hsub_inm := tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b hQuZ_inm hQZZ_inv_inm) hQZu_inm
    rw [Matrix.zero_mul, Matrix.zero_mul] at hsub_inm
    have happrox_inm : TendstoInMeasure P approx atTop (fun _ => Sigma_uu) := by
      rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro r s
      have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 - p.2)
        (continuous_fst.sub continuous_snd).continuousAt
        (tendstoInMeasure_prodMk_const
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hQuu_inm) r s)
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hsub_inm) r s))
      rw [Matrix.zero_apply, sub_zero] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hdet_ZZ_inm) (QZZ.det / 2) (half_pos hQZZ.det_pos)
    have h2 := (tendstoInMeasure_iff_norm.mp happrox_inm) ε hε
    have hsum : Tendsto (fun n =>
        P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
        P {ω | ε ≤ ‖approx n ω - Sigma_uu‖}) atTop (𝓝 0) := by simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hzz_close : |(sampleCrossMat Z Z n ω).det - QZZ.det| < QZZ.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hnot.1
    have hzz_ne : (sampleCrossMat Z Z n ω).det ≠ 0 := by
      linarith [(abs_lt.mp hzz_close).1, hQZZ.det_pos]
    rw [Set.mem_ofPred_eq, hSigma_u_hat_algebra n ω hzz_ne] at hω
    exact hnot.2 hω
  -- 6. Show Q̂_{uZ} Q̂_{ZZ}⁻¹ (n^{-1/2} ∑ ν_i • Z_i) →p 0 via CLT + Slutsky + result_8_2
  let Ω_Zν : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    covMatrix (fun ω => ν_pr 0 ω • Z 0 ω) P
  let S_Zν : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ν_pr i ω • Z i ω
  have hSZν_clt : TendstoInDistribution S_Zν atTop (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (fun _ => P) (multivariateGaussian 0 Ω_Zν) := by
    let scZν : Tup → EuclideanSpace ℝ (Fin ℓ) := fun t =>
      let u_t : EuclideanSpace ℝ (Fin k_u) := t.2.2.1 - WithLp.toLp 2 (A_uᵀ *ᵥ t.2.2.2.ofLp)
      (t.1 - ⟪WithLp.toLp 2 (Aᵀ *ᵥ t.2.2.2.ofLp), β⟫ - ⟪u_t, γ⟫) • t.2.2.2
    have hsc_meas : Measurable scZν := by
      have hu_c : Continuous (fun t : Tup =>
          (t.2.2.1 - WithLp.toLp 2 (A_uᵀ *ᵥ t.2.2.2.ofLp) : EuclideanSpace ℝ (Fin k_u))) := by
        refine (continuous_fst.comp (continuous_snd.comp continuous_snd)).sub ?_
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => ?_)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact continuous_finsetSum Finset.univ fun c _ =>
          continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hW_c : Continuous (fun t : Tup =>
          (WithLp.toLp 2 (Aᵀ *ᵥ t.2.2.2.ofLp) : EuclideanSpace ℝ (Fin k))) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact continuous_finsetSum Finset.univ fun c _ =>
          continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      exact (((continuous_fst.sub ((continuous_inner_const_b β).comp hW_c)).sub
        ((continuous_inner_const_b γ).comp hu_c)).smul
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).measurable
    have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → _)
        (multivariateGaussian 0 Ω_Zν) (multivariateGaussian 0 Ω_Zν) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := Hansen_PSE.Ch08.theorem_8_5
      (hindep.comp (fun _ => scZν) (fun _ => hsc_meas))
      (fun i => (hident i).comp hsc_meas) hZν_L2 hW_law
    have hm0 : P[fun ω => ν_pr 0 ω • Z 0 ω] = 0 := by
      ext a
      rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hZν_L2.eval_piLp b).integrable one_le_two)]
      simpa [ν_pr, u, PiLp.smul_apply, mul_comm] using hexog_Zν a
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [S_Zν, scZν, ν_pr, u, hm0]
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((hident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((hident i).comp (measurable_fst.comp continuous_snd.measurable)).aemeasurable_fst
  have hXu_aem : ∀ i, AEMeasurable (X_u i) P :=
    fun i => ((hident i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((hident i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).aemeasurable_fst
  have hu_aem : ∀ i, AEMeasurable (u i) P := fun i =>
    (hXu_aem i).sub ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun r => Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).measurable.comp_aemeasurable
          (hZ_aem i)).const_mul (A_u c r)))
  let F_uZ : ℕ → Ω → Matrix (Fin k_u) (Fin ℓ) ℝ :=
    fun n ω => sampleCrossMat u Z n ω * (sampleCrossMat Z Z n ω)⁻¹
  have hFuZ_inm : TendstoInMeasure P F_uZ atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_matMul_const_b hQuZ_inm hQZZ_inv_inm
    rwa [Matrix.zero_mul] at hm
  have hFuZ_aem : ∀ n r a, AEMeasurable (fun ω => F_uZ n ω r a) P := by
    intro n r a
    simp only [F_uZ, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (aemeasurable_sampleCrossMat_entry_b hu_aem hZ_aem n r c).mul
        (aemeasurable_matrix_inv_entry_b (aemeasurable_sampleCrossMat_entry_b hZ_aem hZ_aem n) c a)
  let nu_err : ℕ → Ω → EuclideanSpace ℝ (Fin k_u) :=
    fun n ω => WithLp.toLp 2 (F_uZ n ω *ᵥ (S_Zν n ω).ofLp)
  have hnu_err_aem : ∀ n, AEMeasurable (nu_err n) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun r => Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hFuZ_aem n r a).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable
            (hSZν_clt.forall_aemeasurable n)))
  have hnu_err_inm : TendstoInMeasure P nu_err atTop (fun _ => 0) := by
    let matToVec : Matrix (Fin k_u) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin k_u × Fin ℓ) :=
      fun M => WithLp.toLp 2 fun p => M p.1 p.2
    have hF_inm : TendstoInMeasure P (fun n ω => matToVec (F_uZ n ω)) atTop
        (fun _ => matToVec 0) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      intro p
      exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hFuZ_inm) p.1 p.2
    have hF_aem : ∀ n, AEMeasurable (fun ω => matToVec (F_uZ n ω)) P := fun n =>
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => hFuZ_aem n p.1 p.2)
    let act0 : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin k_u × Fin ℓ) →
        EuclideanSpace ℝ (Fin k_u) :=
      fun p => WithLp.toLp 2 ((Matrix.of fun r a => p.2 (r, a)) *ᵥ p.1.ofLp)
    have hact0_cont : Continuous act0 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact continuous_finsetSum Finset.univ fun a _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin k_u × Fin ℓ => ℝ) (r, a)).comp continuous_snd).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).comp continuous_fst)
    have hclt0 := hSZν_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact0_cont hF_inm hF_aem
    have hlhs0 : (fun n ω => act0 (S_Zν n ω, matToVec (F_uZ n ω))) = nu_err := by
      ext n ω r; simp [act0, matToVec, nu_err, Matrix.mulVec, dotProduct]
    have hrhs0 : (fun z : EuclideanSpace ℝ (Fin ℓ) => act0 (id z, matToVec 0)) = fun _ => 0 := by
      ext z r; dsimp [act0, matToVec]; simp [Matrix.mulVec, dotProduct]
    rw [hlhs0, hrhs0] at hclt0
    exact (Hansen_PSE.Ch08.result_8_2_convergence_constant_inMeasure hnu_err_aem 0).mp hclt0
  -- 7. Block-diagonal G_stack_hat →p G_stack and Slutsky for θ_diff!
  let M_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω
  have hMhat_inm : TendstoInMeasure P M_hat atTop (fun _ => M₀) :=
    tendstoInMeasure_matMul_const_b
      (tendstoInMeasure_matMul_const_b (tendstoInMeasure_matTranspose_const_b hAhat_inm) hQZZ_inm)
      hAhat_inm
  have hMinv_inm : TendstoInMeasure P (fun n ω => (M_hat n ω)⁻¹) atTop (fun _ => M₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hAQA) hMhat_inm
  have hSigma_uinv_inm : TendstoInMeasure P (fun n ω => (Sigma_u_hat n ω)⁻¹) atTop (fun _ => Sigma_uu⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hSigma_uu) hSigma_u_inm
  let e_out := (finSumFinEquiv : Fin k ⊕ Fin k_u ≃ Fin (k + k_u))
  let G_stack : Matrix (Fin (k + k_u)) (Fin (ℓ + k_u)) ℝ :=
    (Matrix.fromBlocks (M₀⁻¹ * Aᵀ) 0 0 Sigma_uu⁻¹).submatrix e_out.symm e_sum.symm
  let G_stack_hat : ℕ → Ω → Matrix (Fin (k + k_u)) (Fin (ℓ + k_u)) ℝ := fun n ω =>
    (Matrix.fromBlocks ((M_hat n ω)⁻¹ * (A_hat n ω)ᵀ) 0 0 (Sigma_u_hat n ω)⁻¹).submatrix
      e_out.symm e_sum.symm
  have hGstack_inm : TendstoInMeasure P G_stack_hat atTop (fun _ => G_stack) := by
    have h1 := tendstoInMeasure_matMul_const_b hMinv_inm
      (tendstoInMeasure_matTranspose_const_b hAhat_inm)
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro r c
    obtain ⟨sr, rfl⟩ := e_out.surjective r
    obtain ⟨sc, rfl⟩ := e_sum.surjective c
    simp only [G_stack_hat, G_stack, Matrix.submatrix_apply, e_out.symm_apply_apply,
      e_sum.symm_apply_apply]
    cases sr with
    | inl j =>
      cases sc with
      | inl a => exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp h1) j a
      | inr _ =>
        rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
    | inr b =>
      cases sc with
      | inl _ =>
        rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
      | inr d => exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hSigma_uinv_inm) b d
  have hGstack_V : G_stack * Ω_stack * G_stackᵀ = V_joint := by
    ext q₁ q₂
    obtain ⟨r₁, rfl⟩ := e_out.surjective q₁
    obtain ⟨r₂, rfl⟩ := e_out.surjective q₂
    have hlhs : (G_stack * Ω_stack * G_stackᵀ) (e_out r₁) (e_out r₂) =
        (Matrix.fromBlocks (M₀⁻¹ * Aᵀ) 0 0 Sigma_uu⁻¹ *
          Matrix.fromBlocks Ω_Ze Ω_uZᵀ Ω_uZ Ω_uν *
          (Matrix.fromBlocks (M₀⁻¹ * Aᵀ) 0 0 Sigma_uu⁻¹)ᵀ) r₁ r₂ := by
      simp only [G_stack, Ω_stack, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        e_out.symm_apply_apply]
      rw [← e_sum.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [e_sum.symm_apply_apply]
      congr 1
      rw [← e_sum.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [e_sum.symm_apply_apply]
    rw [hlhs]
    have hrhs : V_joint (e_out r₁) (e_out r₂) = Matrix.fromBlocks V_ββ V_γβᵀ V_γβ V_γγ r₁ r₂ := by
      dsimp only [V_joint, Matrix.submatrix_apply, e_out]
      rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    rw [hrhs, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose, hM₀inv_symm, hSigma_uuinv_symm]
    cases r₁ <;> cases r₂ <;>
      simp [V_ββ, V_γβ, V_γγ, Matrix.transpose_mul, hM₀inv_symm, hSigma_uuinv_symm, Matrix.mul_assoc]
  have hVjoint_psd : V_joint.PosSemidef := by
    rw [← hGstack_V]
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΩstack_psd.conjTranspose_mul_mul_same G_stackᵀ
  -- Measurability of G_stack_hat and θ_diff
  have hZZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hZ_aem n r s
  have hZX_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hX_aem n r s
  have hZXu_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z X_u n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hXu_aem n r s
  have hZZinv_aem : ∀ n r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_b (hZZ_aem n) r s
  have hAhat_aem : ∀ n r s, AEMeasurable (fun ω => A_hat n ω r s) P := fun n r s => by
    simp only [A_hat, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (hZZinv_aem n r c).mul (hZX_aem n c s)
  have hAuhat_aem : ∀ n r s, AEMeasurable (fun ω => A_u_hat n ω r s) P := fun n r s => by
    simp only [A_u_hat, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (hZZinv_aem n r c).mul (hZXu_aem n c s)
  have hMhat_aem : ∀ n r s, AEMeasurable (fun ω => M_hat n ω r s) P := fun n r s => by
    simp only [M_hat, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hAhat_aem n d r).mul (hZZ_aem n d c)).mul (hAhat_aem n c s)
  have hMinv_aem : ∀ n r s, AEMeasurable (fun ω => (M_hat n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_b (hMhat_aem n) r s
  have huhat_aem : ∀ n i r, AEMeasurable (fun ω => u_hat n i ω r) P := fun n i r => by
    simp only [u_hat, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin k_u => ℝ) r).measurable.comp_aemeasurable
      (hXu_aem i)).sub
      (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (hAuhat_aem n c r).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) c).measurable.comp_aemeasurable (hZ_aem i)))
  have hSigma_uhat_aem : ∀ n r s, AEMeasurable (fun ω => Sigma_u_hat n ω r s) P := fun n r s => by
    simp only [Sigma_u_hat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (huhat_aem n i r).mul (huhat_aem n i s)).const_mul _
  have hSigma_uinv_aem : ∀ n r s, AEMeasurable (fun ω => (Sigma_u_hat n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry_b (hSigma_uhat_aem n) r s
  have hGstack_aem : ∀ n r c, AEMeasurable (fun ω => G_stack_hat n ω r c) P := by
    intro n r c
    obtain ⟨sr, rfl⟩ := e_out.surjective r
    obtain ⟨sc, rfl⟩ := e_sum.surjective c
    simp only [G_stack_hat, Matrix.submatrix_apply, e_out.symm_apply_apply, e_sum.symm_apply_apply]
    cases sr with
    | inl j =>
      cases sc with
      | inl a =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (hMinv_aem n j d).mul (hAhat_aem n a d)
      | inr _ => exact aemeasurable_const
    | inr b =>
      cases sc with
      | inl _ => exact aemeasurable_const
      | inr d => exact hSigma_uinv_aem n b d
  have hZY_aem : ∀ n, AEMeasurable (Ch07.sampleCross Z Y n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have hβhat_aem : ∀ n j, AEMeasurable (fun ω => β_hat n ω j) P := fun n j => by
    simp only [β_hat, genRegEstimator, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
      (hMinv_aem n j d).mul (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hAhat_aem n a d).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin ℓ => ℝ) a).measurable.comp_aemeasurable (hZY_aem n)))
  have hγhat_aem : ∀ n r, AEMeasurable (fun ω => γ_hat n ω r) P := fun n r => by
    simp only [γ_hat, Matrix.mulVec, dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact Finset.aemeasurable_fun_sum Finset.univ fun s _ =>
      (hSigma_uinv_aem n r s).mul
        ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
          (huhat_aem n i s).mul (hY_aem i)).const_mul (n : ℝ)⁻¹)
  have hθ_aem : ∀ n, AEMeasurable (θ_diff n) P := fun n => by
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun q => ?_)
    obtain ⟨s, rfl⟩ := e_out.surjective q
    simp only [Function.comp_apply, e_out, finSumFinEquiv.symm_apply_apply]
    cases s with
    | inl j => exact ((hβhat_aem n j).sub_const _).const_mul _
    | inr r => exact ((hγhat_aem n r).sub_const _).const_mul _
  -- 8. Remainder θ_diff - G_stack_hat *ᵥ S_ψ →p 0 on {det(Q̂_{ZZ}) ≠ 0, det(M_hat) ≠ 0, det(Sigma_u_hat) ≠ 0}!
  let rem_γ : ℕ → Ω → EuclideanSpace ℝ (Fin (k + k_u)) := fun n ω =>
    WithLp.toLp 2 (Sum.elim (0 : Fin k → ℝ)
      (-((Sigma_u_hat n ω)⁻¹ *ᵥ (nu_err n ω).ofLp)) ∘ e_out.symm)
  have hremγ_inm : TendstoInMeasure P rem_γ atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_matVec_const_b hSigma_uinv_inm hnu_err_inm
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero] at hm
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro q
    obtain ⟨s, rfl⟩ := e_out.surjective q
    simp only [rem_γ, Function.comp_apply, e_out.symm_apply_apply]
    cases s with
    | inl _ =>
      rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
    | inr r =>
      have hr := (tendstoInMeasure_euclideanSpace_iff_coord.mp hm) r
      have hneg := tendstoInMeasure_comp_continuousAt_const (h := Neg.neg)
        continuous_neg.continuousAt hr
      simpa using hneg
  have hdet_M_inm : TendstoInMeasure P (fun n ω => (M_hat n ω).det) atTop (fun _ => M₀.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_inm
  have hdet_Sigma_inm : TendstoInMeasure P (fun n ω => (Sigma_u_hat n ω).det) atTop (fun _ => Sigma_uu.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hSigma_u_inm
  have hR_joint_inm : TendstoInMeasure P
      (fun n ω => θ_diff n ω - WithLp.toLp 2 (G_stack_hat n ω *ᵥ (S_ψ n ω).ofLp))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hdet_ZZ_inm) (QZZ.det / 2) (half_pos hQZZ.det_pos)
    have h2 := (tendstoInMeasure_iff_norm.mp hdet_M_inm) (M₀.det / 2) (half_pos hAQA.det_pos)
    have h3 := (tendstoInMeasure_iff_norm.mp hdet_Sigma_inm) (Sigma_uu.det / 2) (half_pos hSigma_uu.det_pos)
    have h4 := (tendstoInMeasure_iff_norm.mp hremγ_inm) ε hε
    have hsum : Tendsto (fun n =>
        P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
        P {ω | M₀.det / 2 ≤ ‖(M_hat n ω).det - M₀.det‖} +
        P {ω | Sigma_uu.det / 2 ≤ ‖(Sigma_u_hat n ω).det - Sigma_uu.det‖} +
        P {ω | ε ≤ ‖rem_γ n ω - 0‖}) atTop (𝓝 0) := by
      simpa using ((h1.add h2).add h3).add h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have he0 : {ω : Ω | ε ≤ ‖(θ_diff 0 ω - WithLp.toLp 2 (G_stack_hat 0 ω *ᵥ (S_ψ 0 ω).ofLp)) - 0‖} = ∅ := by
        ext ω
        have h0 : θ_diff 0 ω - WithLp.toLp 2 (G_stack_hat 0 ω *ᵥ (S_ψ 0 ω).ofLp) = 0 := by
          ext q; simp [θ_diff, S_ψ]
        simp [h0, hε.not_ge]
      rw [he0, measure_empty]; exact zero_le
    · have hsub : {ω : Ω | ε ≤ ‖(θ_diff n ω - WithLp.toLp 2 (G_stack_hat n ω *ᵥ (S_ψ n ω).ofLp)) - 0‖} ⊆
          (({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
            {ω | M₀.det / 2 ≤ ‖(M_hat n ω).det - M₀.det‖}) ∪
            {ω | Sigma_uu.det / 2 ≤ ‖(Sigma_u_hat n ω).det - Sigma_uu.det‖}) ∪
            {ω | ε ≤ ‖rem_γ n ω - 0‖} := by
        intro ω hω
        by_contra hnot
        rw [Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or, not_or] at hnot
        rcases hnot with ⟨⟨⟨hzz_lt, hm_lt⟩, hσ_lt⟩, hrem_lt⟩
        rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hzz_lt hm_lt hσ_lt
        have hzz_u : IsUnit (sampleCrossMat Z Z n ω).det := Ne.isUnit
          (by linarith [(abs_lt.mp (not_le.mp hzz_lt)).1, hQZZ.det_pos] :
            0 < (sampleCrossMat Z Z n ω).det).ne'
        have hm_u : IsUnit (M_hat n ω).det := Ne.isUnit
          (by linarith [(abs_lt.mp (not_le.mp hm_lt)).1, hAQA.det_pos] :
            0 < (M_hat n ω).det).ne'
        have hσ_u : IsUnit (Sigma_u_hat n ω).det := Ne.isUnit
          (by linarith [(abs_lt.mp (not_le.mp hσ_lt)).1, hSigma_uu.det_pos] :
            0 < (Sigma_u_hat n ω).det).ne'
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
        have hsq_inv : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hn0, hp.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
          sampleCrossMat_transpose_b Z Z n ω
        have hZZinv_sym : ((sampleCrossMat Z Z n ω)⁻¹)ᵀ = (sampleCrossMat Z Z n ω)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hZZ_sym]
        -- Show θ_diff - G_stack_hat *ᵥ S_ψ = rem_γ on this nonsingular event!
        have heq_rem : θ_diff n ω - WithLp.toLp 2 (G_stack_hat n ω *ᵥ (S_ψ n ω).ofLp) =
            rem_γ n ω := by
          ext q
          obtain ⟨s, rfl⟩ := e_out.surjective q
          have hG_S : (G_stack_hat n ω *ᵥ (S_ψ n ω).ofLp) (e_out s) =
              match s with
              | Sum.inl j => (((M_hat n ω)⁻¹ * (A_hat n ω)ᵀ) *ᵥ
                  fun a => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, e_pr i ω * Z i ω a) j
              | Sum.inr r => ((Sigma_u_hat n ω)⁻¹ *ᵥ
                  fun b => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ν_pr i ω * u i ω b) r := by
            simp only [G_stack_hat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              e_out.symm_apply_apply]
            rw [← e_sum.sum_comp, Fintype.sum_sum_type]
            have hS_inl : ∀ a : Fin ℓ, (S_ψ n ω).ofLp (e_sum (Sum.inl a)) =
                (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, e_pr i ω * Z i ω a := fun a => by
              have hsc := euclideanSpace_sum_apply_b (Finset.range n) (fun i => ψ i ω) (e_sum (Sum.inl a))
              simp only [S_ψ, PiLp.smul_apply, hsc, smul_eq_mul, ψ, ψMap, Function.comp_apply,
                e_sum.symm_apply_apply, Sum.elim_inl, e_pr]
            have hS_inr : ∀ b : Fin k_u, (S_ψ n ω).ofLp (e_sum (Sum.inr b)) =
                (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ν_pr i ω * u i ω b := fun b => by
              have hsc := euclideanSpace_sum_apply_b (Finset.range n) (fun i => ψ i ω) (e_sum (Sum.inr b))
              simp only [S_ψ, PiLp.smul_apply, hsc, smul_eq_mul, ψ, ψMap, Function.comp_apply,
                e_sum.symm_apply_apply, Sum.elim_inr, ν_pr, u]
            cases s with
            | inl j =>
              simp only [e_sum.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hS_inl]
            | inr r =>
              simp only [e_sum.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
                Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hS_inr]
          simp only [PiLp.sub_apply]
          rw [hG_S]
          dsimp only [θ_diff, rem_γ, e_out]
          simp only [Function.comp_apply, finSumFinEquiv.symm_apply_apply]
          cases s with
          | inl j =>
            simp only [Sum.elim_inl, Pi.zero_apply]
            -- First block: exact equality √n(β_hat - β) = (M_hat⁻¹ A_hatᵀ) S_Ze
            have hZY : (Ch07.sampleCross Z Y n ω).ofLp =
                sampleCrossMat Z X n ω *ᵥ β.ofLp + (Ch07.sampleCross Z e_pr n ω).ofLp := by
              ext c
              have hsc1 := euclideanSpace_sum_apply_b (Finset.range n) (fun i => Y i ω • Z i ω) c
              have hsc2 := euclideanSpace_sum_apply_b (Finset.range n) (fun i => e_pr i ω • Z i ω) c
              dsimp only [Ch07.sampleCross, Pi.add_apply]
              rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
              simp only [e_pr, sampleCrossMat, PiLp.smul_apply, Matrix.mulVec, dotProduct,
                Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
                Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
              rw [Finset.sum_comm, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have h2' : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) * β b =
                  (n : ℝ)⁻¹ * ((∑ b : Fin k, β b * X i ω b) * Z i ω c) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by ring
              rw [h2']; ring
            have hAhat_ZX : (A_hat n ω)ᵀ * sampleCrossMat Z X n ω = M_hat n ω := by
              dsimp [M_hat, A_hat]
              rw [Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b]
              calc sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
                  = sampleCrossMat X Z n ω * ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω) *
                      ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) := by
                        rw [Matrix.nonsing_inv_mul _ hzz_u, Matrix.mul_one, Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
            have hβ_diff : (β_hat n ω).ofLp - β.ofLp =
                ((M_hat n ω)⁻¹ * (A_hat n ω)ᵀ) *ᵥ (Ch07.sampleCross Z e_pr n ω).ofLp := by
              change (M_hat n ω)⁻¹ *ᵥ ((A_hat n ω)ᵀ *ᵥ (Ch07.sampleCross Z Y n ω).ofLp) - β.ofLp = _
              rw [hZY, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAhat_ZX, Matrix.mulVec_add,
                Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hm_u, Matrix.one_mulVec,
                add_sub_cancel_left, Matrix.mulVec_mulVec]
            have hj := congrFun hβ_diff j
            simp only [Pi.sub_apply] at hj
            have hlin_β : Real.sqrt (n : ℝ) * (β_hat n ω j - β j) =
                (((M_hat n ω)⁻¹ * (A_hat n ω)ᵀ) *ᵥ
                  (Real.sqrt (n : ℝ) • (Ch07.sampleCross Z e_pr n ω).ofLp)) j := by
              rw [hj]
              simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by ring
            have hZe_eq : Real.sqrt (n : ℝ) • (Ch07.sampleCross Z e_pr n ω).ofLp =
                fun a => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, e_pr i ω * Z i ω a := by
              ext a
              have hsc := euclideanSpace_sum_apply_b (Finset.range n) (fun i => e_pr i ω • Z i ω) a
              simp only [Ch07.sampleCross, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
                ← mul_assoc, hsq_inv]
            rw [hlin_β, hZe_eq, sub_self]
          | inr r =>
            simp only [Sum.elim_inr, Pi.neg_apply]
            have huhat_Z0 : ∀ a : Fin ℓ, ∀ b : Fin k_u,
                (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * Z i ω a = 0 := by
              have hmat0 : sampleCrossMat X_u Z n ω - (A_u_hat n ω)ᵀ * sampleCrossMat Z Z n ω = 0 := by
                dsimp [A_u_hat]
                rw [Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b, Matrix.mul_assoc,
                  Matrix.nonsing_inv_mul _ hzz_u, Matrix.mul_one, sub_self]
              intro a b
              have hab := congrFun (congrArg (fun M => M b) hmat0) a
              simp only [sampleCrossMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
                Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply,
                smul_eq_mul, Finset.mul_sum] at hab
              rw [Finset.sum_comm (s := Finset.univ)] at hab
              have hlhs_eq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * Z i ω a =
                  (∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (X_u i ω b * Z i ω a)) -
                  ∑ i ∈ Finset.range n, ∑ c : Fin ℓ,
                    A_u_hat n ω c b * ((n : ℝ)⁻¹ * (Z i ω c * Z i ω a)) := by
                simp only [u_hat, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_mul, Finset.mul_sum]
                congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                exact Finset.sum_congr rfl fun c _ => by ring
              rw [hlhs_eq, hab]
            let w_Z : Fin ℓ → ℝ := A *ᵥ β.ofLp + (A_u_hat n ω - A_u) *ᵥ γ.ofLp
            have hY_uhat : ∀ i, Y i ω =
                (∑ s : Fin k_u, u_hat n i ω s * γ s) +
                (∑ a : Fin ℓ, Z i ω a * w_Z a) + ν_pr i ω := by
              intro i
              dsimp only [ν_pr, u, u_hat, w_Z]
              simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
                Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Pi.add_apply]
              have h1 : (∑ s : Fin k_u, (X_u i ω s - ∑ a, A_u_hat n ω a s * Z i ω a) * γ s) =
                  (∑ s : Fin k_u, γ s * X_u i ω s) -
                  ∑ a : Fin ℓ, Z i ω a * ∑ s : Fin k_u, A_u_hat n ω a s * γ s := by
                simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
                congr 1
                · exact Finset.sum_congr rfl fun s _ => mul_comm _ _
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
              have h2 : (∑ s : Fin k_u, γ s * (X_u i ω s - ∑ a, A_u a s * Z i ω a)) =
                  (∑ s : Fin k_u, γ s * X_u i ω s) -
                  ∑ a : Fin ℓ, Z i ω a * ∑ s : Fin k_u, A_u a s * γ s := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                congr 1; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
              have h3 : (∑ j : Fin k, β j * ∑ a : Fin ℓ, A a j * Z i ω a) =
                  ∑ a : Fin ℓ, Z i ω a * ∑ j : Fin k, A a j * β j := by
                simp only [Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
              have h4 : (∑ a : Fin ℓ, Z i ω a *
                  ((∑ j, A a j * β j) + ∑ s, (A_u_hat n ω a s - A_u a s) * γ s)) =
                  (∑ a : Fin ℓ, Z i ω a * ∑ j, A a j * β j) +
                  (∑ a : Fin ℓ, Z i ω a * ∑ s, A_u_hat n ω a s * γ s) -
                  (∑ a : Fin ℓ, Z i ω a * ∑ s, A_u a s * γ s) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun a _ => by
                  simp only [sub_mul, Finset.sum_sub_distrib]; ring
              rw [h1, h2, h3, h4]; ring
            have huY_decomp : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun b : Fin k_u => u_hat n i ω b * Y i ω) =
                Sigma_u_hat n ω *ᵥ γ.ofLp +
                fun b : Fin k_u => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ν_pr i ω := by
              ext b
              simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul, Sigma_u_hat,
                Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply]
              simp_rw [hY_uhat]
              have hZ_part : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                  u_hat n i ω b * (∑ a : Fin ℓ, Z i ω a * w_Z a) = 0 := by
                have hrw : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                    u_hat n i ω b * (∑ a : Fin ℓ, Z i ω a * w_Z a) =
                    ∑ a : Fin ℓ, w_Z a * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * Z i ω a) := by
                  simp only [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
                rw [hrw]
                exact Finset.sum_eq_zero fun a _ => by rw [huhat_Z0 a b, mul_zero]
              have hsplit : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                  u_hat n i ω b * ((∑ s, u_hat n i ω s * γ s) + (∑ a, Z i ω a * w_Z a) + ν_pr i ω) =
                  ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ∑ s, u_hat n i ω s * γ s) +
                  ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ∑ a, Z i ω a * w_Z a) +
                  ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ν_pr i ω) := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
              rw [hsplit, hZ_part, add_zero]
              congr 1
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
            have hγ_diff : (γ_hat n ω).ofLp - γ.ofLp =
                (Sigma_u_hat n ω)⁻¹ *ᵥ
                  fun b : Fin k_u => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ν_pr i ω := by
              change (Sigma_u_hat n ω)⁻¹ *ᵥ
                ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun b : Fin k_u => u_hat n i ω b * Y i ω) - γ.ofLp = _
              rw [huY_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec,
                Matrix.nonsing_inv_mul _ hσ_u, Matrix.one_mulVec, add_sub_cancel_left]
            have hZXu_decomp : sampleCrossMat Z X_u n ω =
                sampleCrossMat Z Z n ω * A_u + sampleCrossMat Z u n ω := by
              ext a b
              simp only [sampleCrossMat, u, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
                Matrix.sum_apply, Matrix.of_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
              have hcomm : (∑ c : Fin ℓ, (∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Z i ω a * Z i ω c)) * A_u c b) =
                  ∑ i ∈ Finset.range n, ∑ c : Fin ℓ, (n : ℝ)⁻¹ * (Z i ω a * Z i ω c) * A_u c b := by
                simp_rw [Finset.sum_mul]; exact Finset.sum_comm
              rw [hcomm, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hs : (∑ c : Fin ℓ, (n : ℝ)⁻¹ * (Z i ω a * Z i ω c) * A_u c b) =
                  (n : ℝ)⁻¹ * (Z i ω a * ∑ c : Fin ℓ, A_u c b * Z i ω c) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun c _ => by ring
              rw [hs]; ring
            have hAu_diff : (A_u_hat n ω - A_u)ᵀ = F_uZ n ω := by
              have hd : A_u_hat n ω - A_u = (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z u n ω := by
                dsimp [A_u_hat]
                rw [hZXu_decomp, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hzz_u,
                  Matrix.one_mul, add_sub_cancel_left]
              rw [hd, Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b]
            have huν_vec : (fun b : Fin k_u => Real.sqrt (n : ℝ) *
                ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ν_pr i ω)) =
                (fun b : Fin k_u => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ν_pr i ω * u i ω b) -
                  (nu_err n ω).ofLp := by
              ext b
              have hsc := euclideanSpace_sum_apply_b (Finset.range n)
                (fun i => ν_pr i ω • Z i ω)
              have huhat_i : ∀ i, u_hat n i ω b =
                  u i ω b - ∑ a : Fin ℓ, F_uZ n ω b a * Z i ω a := by
                intro i
                have hdiff_i : u_hat n i ω b = u i ω b - ((A_u_hat n ω - A_u)ᵀ *ᵥ (Z i ω).ofLp) b := by
                  dsimp only [u_hat, u]
                  simp only [PiLp.sub_apply, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]
                  ring
                rw [hdiff_i, hAu_diff]
                rfl
              have hSz : ∀ a : Fin ℓ, (S_Zν n ω).ofLp a =
                  (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ν_pr i ω * Z i ω a := fun a => by
                rw [PiLp.smul_apply, hsc a]
                simp [smul_eq_mul]
              dsimp only [nu_err, Pi.sub_apply]
              simp only [Matrix.mulVec, dotProduct, hSz]
              simp_rw [huhat_i]
              simp only [sub_mul, Finset.sum_sub_distrib, ← mul_assoc, hsq_inv, mul_sub]
              congr 1
              · congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
              · simp only [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
            have hr_diff := congrFun hγ_diff r
            simp only [Pi.sub_apply] at hr_diff
            have hlin : Real.sqrt (n : ℝ) * (γ_hat n ω r - γ r) =
                ((Sigma_u_hat n ω)⁻¹ *ᵥ fun b : Fin k_u =>
                  Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u_hat n i ω b * ν_pr i ω)) r := by
              rw [hr_diff]
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring_nf
            rw [hlin, huν_vec, Matrix.mulVec_sub, Pi.sub_apply]
            ring
        rw [Set.mem_ofPred_eq, heq_rem] at hω
        exact hrem_lt hω
      calc P {ω | ε ≤ ‖(θ_diff n ω - WithLp.toLp 2 (G_stack_hat n ω *ᵥ (S_ψ n ω).ofLp)) - 0‖}
          ≤ P ((({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
              {ω | M₀.det / 2 ≤ ‖(M_hat n ω).det - M₀.det‖}) ∪
              {ω | Sigma_uu.det / 2 ≤ ‖(Sigma_u_hat n ω).det - Sigma_uu.det‖}) ∪
              {ω | ε ≤ ‖rem_γ n ω - 0‖}) := measure_mono hsub
        _ ≤ P (({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
              {ω | M₀.det / 2 ≤ ‖(M_hat n ω).det - M₀.det‖}) ∪
              {ω | Sigma_uu.det / 2 ≤ ‖(Sigma_u_hat n ω).det - Sigma_uu.det‖}) +
            P {ω | ε ≤ ‖rem_γ n ω - 0‖} := measure_union_le _ _
        _ ≤ P ({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
              {ω | M₀.det / 2 ≤ ‖(M_hat n ω).det - M₀.det‖}) +
            P {ω | Sigma_uu.det / 2 ≤ ‖(Sigma_u_hat n ω).det - Sigma_uu.det‖} +
            P {ω | ε ≤ ‖rem_γ n ω - 0‖} := add_le_add (measure_union_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
  exact ⟨hVjoint_psd, hSigma_u_inm, fun hΞ =>
    clt_linear_slutsky hΩstack_psd hSψ_clt hGstack_inm hGstack_aem hθ_aem hR_joint_inm hGstack_V hΞ⟩

/-- ECON Theorem 12.12.
Joint Asymptotic Normality for Regression with Expectation Errors (12.58):
in the Section 12.27 expectation-error model `Y = ⟪W, β⟫ + ⟪u, α⟫ + ν` with `W = A' Z`, `X = W + u`,
`E[Z ν] = 0`, `E[u ν] = 0`, `E[Z u'] = 0`, i.i.d. `(Y_i, X_i, Z_i)`, `MemLp (Y 0) 4 P`,
`MemLp (X 0) 4 P`, `MemLp (Z 0) 4 P`, `(popCrossMat P (Z 0) (Z 0)).PosDef`,
`(Aᵀ * popCrossMat P (Z 0) (Z 0) * A).PosDef`, and `(popCrossMat P u₀ u₀).PosDef`:
1. Sample decoupling: whenever `(sampleCrossMat Z Z n ω).det ≠ 0`, `n⁻¹ ∑_{i<n} Ŵ_i û_i' = 0`.
2. Joint asymptotic covariance `V = [[V_ββ, V_βα], [V_αβ, V_αα]]` has `V_βα = V_αβᵀ` and
   `V.PosSemidef`, where `e = ν + ⟪u, α - β⟫ = Y - ⟪X, β⟫`.
3. Joint asymptotic normality (12.58):
   `√n ((β̂ - β)', (α̂ - α)')' →d N(0, V)`. -/
theorem theorem_12_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y i ω, X i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω, Z i ω))
      (fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P) (hZ4 : MemLp (Z 0) 4 P)
    (hQZZ : (popCrossMat P (Z 0) (Z 0)).PosDef)
    {A : Matrix (Fin ℓ) (Fin k) ℝ}
    (hAQA : (Aᵀ * popCrossMat P (Z 0) (Z 0) * A).PosDef)
    (hproj_u : ∀ a : Fin ℓ, ∀ b : Fin k,
      ∫ ω, Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) ∂P = 0)
    (hSigma_uu : (popCrossMat P
      (fun ω => X 0 ω - WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp))
      (fun ω => X 0 ω - WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp))).PosDef)
    {β α : EuclideanSpace ℝ (Fin k)}
    (hexog_Zν : ∀ a : Fin ℓ,
      ∫ ω, Z 0 ω a * (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫ -
        ⟪X 0 ω - WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), α⟫) ∂P = 0)
    (hexog_uν : ∀ b : Fin k,
      ∫ ω, (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) *
        (Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫ -
          ⟪X 0 ω - WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), α⟫) ∂P = 0) :
    let u₀ : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω => X 0 ω - WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp)
    let e₀ : Ω → ℝ := fun ω => Y 0 ω - ⟪X 0 ω, β⟫
    let ν₀ : Ω → ℝ := fun ω => Y 0 ω - ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫ - ⟪u₀ ω, α⟫
    let Sigma_uu := popCrossMat P u₀ u₀
    let M₀ := Aᵀ * popCrossMat P (Z 0) (Z 0) * A
    let Ω_Ze : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
      Matrix.of fun a b => ∫ ω, Z 0 ω a * Z 0 ω b * (e₀ ω) ^ 2 ∂P
    let Ω_uZ : Matrix (Fin k) (Fin ℓ) ℝ :=
      Matrix.of fun r a => ∫ ω, u₀ ω r * Z 0 ω a * (e₀ ω * ν₀ ω) ∂P
    let Ω_uν : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun r s => ∫ ω, u₀ ω r * u₀ ω s * (ν₀ ω) ^ 2 ∂P
    let V_ββ := M₀⁻¹ * (Aᵀ * Ω_Ze * A) * M₀⁻¹
    let V_αβ := Sigma_uu⁻¹ * (Ω_uZ * A) * M₀⁻¹
    let V_βα := V_αβᵀ
    let V_αα := Sigma_uu⁻¹ * Ω_uν * Sigma_uu⁻¹
    let V : Matrix (Fin (k + k)) (Fin (k + k)) ℝ :=
      (Matrix.fromBlocks V_ββ V_βα V_αβ V_αα).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let A_hat : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ :=
      fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
    let W_hat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
      fun n i ω => WithLp.toLp 2 ((A_hat n ω)ᵀ *ᵥ (Z i ω).ofLp)
    let u_hat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
      fun n i ω => X i ω - W_hat n i ω
    let Sigma_u_hat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of fun r s => u_hat n i ω r * u_hat n i ω s
    let β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k) := genRegEstimator Y Z A_hat
    let α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
      WithLp.toLp 2 ((Sigma_u_hat n ω)⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun r : Fin k => u_hat n i ω r * Y i ω))
    let θ_diff : ℕ → Ω → EuclideanSpace ℝ (Fin (k + k)) := fun n ω =>
      WithLp.toLp 2 (Sum.elim (fun j => Real.sqrt (n : ℝ) * (β_hat n ω j - β j))
        (fun r => Real.sqrt (n : ℝ) * (α_hat n ω r - α r)) ∘ finSumFinEquiv.symm)
    (∀ ω, e₀ ω = ν₀ ω + ⟪u₀ ω, α - β⟫) ∧
      (∀ n ω, (sampleCrossMat Z Z n ω).det ≠ 0 →
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.of (fun j r => W_hat n i ω j * u_hat n i ω r) = 0) ∧
      V.PosSemidef ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Ξ : Ω' → EuclideanSpace ℝ (Fin (k + k))},
        HasLaw Ξ (multivariateGaussian 0 V) P' →
        TendstoInDistribution θ_diff atTop Ξ (fun _ => P) P') := by
  intro u₀ e₀ ν₀ Sigma_uu M₀ Ω_Ze Ω_uZ Ω_uν V_ββ V_αβ V_βα V_αα V
    A_hat W_hat u_hat Sigma_u_hat β_hat α_hat θ_diff
  -- 1. e₀ = ν₀ + ⟪u₀, α - β⟫ and E[Z e₀] = 0
  have he₀_eq : ∀ ω, e₀ ω = ν₀ ω + ⟪u₀ ω, α - β⟫ := fun ω => by
    dsimp [e₀, ν₀, u₀]
    rw [inner_sub_right]
    have hx : X 0 ω = WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp) +
        (X 0 ω - WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp)) := by abel
    conv_lhs => rw [hx, inner_add_left]
    ring
  have hY2 : MemLp (Y 0) 2 P := hY4.mono_exponent (by norm_num)
  have hX2 : MemLp (X 0) 2 P := hX4.mono_exponent (by norm_num)
  have hZ2 : MemLp (Z 0) 2 P := hZ4.mono_exponent (by norm_num)
  have hexog_Ze : ∀ a : Fin ℓ, ∫ ω, Z 0 ω a * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := by
    intro a
    have hν2 : MemLp ν₀ 2 P := by
      have h1 : MemLp (fun ω => ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) 2 P := by
        have heq : (fun ω => ⟪WithLp.toLp 2 (Aᵀ *ᵥ (Z 0 ω).ofLp), β⟫) =
            fun ω => ∑ b : Fin k, β b * ∑ c : Fin ℓ, A c b * Z 0 ω c := by
          ext ω; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
        rw [heq]; exact memLp_finsetSum Finset.univ fun b _ =>
          (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _).const_mul _
      have h2 : MemLp (fun ω => ⟪u₀ ω, α⟫) 2 P := by
        have heq : (fun ω => ⟪u₀ ω, α⟫) =
            fun ω => ∑ b : Fin k, α b * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) := by
          ext ω; simp [u₀, PiLp.inner_apply]
        rw [heq]; exact memLp_finsetSum Finset.univ fun b _ =>
          ((hX2.eval_piLp b).sub
            (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _)).const_mul _
      exact (hY2.sub h1).sub h2
    have hZν_int : Integrable (fun ω => Z 0 ω a * ν₀ ω) P := (hZ2.eval_piLp a).integrable_mul hν2
    have hZu_int : ∀ b : Fin k,
        Integrable (fun ω => (α b - β b) * (Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b))) P := by
      intro b
      have hub : MemLp (fun ω => X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b) 2 P :=
        (hX2.eval_piLp b).sub (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _)
      exact ((hZ2.eval_piLp a).integrable_mul hub).const_mul _
    have hpt : (fun ω => Z 0 ω a * (Y 0 ω - ⟪X 0 ω, β⟫)) =
        fun ω => Z 0 ω a * ν₀ ω +
          ∑ b : Fin k, (α b - β b) * (Z 0 ω a * (X 0 ω b - (Aᵀ *ᵥ (Z 0 ω).ofLp) b)) := by
      ext ω
      change Z 0 ω a * e₀ ω = _
      rw [he₀_eq ω, mul_add]
      congr 1
      simp only [u₀, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hpt, integral_add hZν_int (integrable_finsetSum Finset.univ fun b _ => hZu_int b),
      hexog_Zν a, integral_finsetSum Finset.univ fun b _ => hZu_int b, zero_add]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [integral_const_mul, hproj_u a b, mul_zero]
  -- 2. Sample block orthogonality n⁻¹ ∑ Ŵ_i û_i' = 0 on {det(Q̂_{ZZ}) ≠ 0}
  have hWu_zero : ∀ n ω, (sampleCrossMat Z Z n ω).det ≠ 0 →
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.of (fun j r => W_hat n i ω j * u_hat n i ω r) = 0 := by
    intro n ω hzz_ne
    have hzz_u : IsUnit (sampleCrossMat Z Z n ω).det := Ne.isUnit hzz_ne
    have hZu_zero : sampleCrossMat Z X n ω - sampleCrossMat Z Z n ω * A_hat n ω = 0 := by
      dsimp [A_hat]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hzz_u, Matrix.one_mul, sub_self]
    have hWu_eq : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.of (fun j r => W_hat n i ω j * u_hat n i ω r)) =
        (A_hat n ω)ᵀ * (sampleCrossMat Z X n ω - sampleCrossMat Z Z n ω * A_hat n ω) := by
      ext j r
      simp only [W_hat, u_hat, sampleCrossMat, PiLp.sub_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_comm (s := Finset.range n)]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm (s := Finset.range n)]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hWu_eq, hZu_zero, Matrix.mul_zero]
  -- 3. Lift (Y, X, Z) to (Y, X, X, Z) and apply expectation_error_joint_clt!
  let dupX : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) :=
    fun t => (t.1, t.2.1, t.2.1, t.2.2)
  have hdup_meas : Measurable dupX := (by fun_prop : Continuous dupX).measurable
  obtain ⟨hV_psd, _, hclt⟩ := expectation_error_joint_clt
    (hindep.comp (fun _ => dupX) (fun _ => hdup_meas))
    (fun i => (hident i).comp hdup_meas)
    hY4 hX4 hX4 hZ4 hQZZ hAQA hproj_u hproj_u hSigma_uu hexog_Zν hexog_uν hexog_Ze
  exact ⟨he₀_eq, hWu_zero, hV_psd, hclt⟩

/-- ECON Theorem 12.13.
Asymptotic Normality of the Control-Function Residual Coefficient `α̂`:
in the partitioned linear IV model with `X = (X₁, X₂)` (`dim = k₁ + k₂`), `Z = (X₁, Z₂)`
(`dim = k₁ + ℓ₂`), `Assumption12_1 P Y X Z β`, `MemLp (Y 0) 4 P`, `MemLp (X 0) 4 P`,
`MemLp (Z 0) 4 P`, and `(popCrossMat P u₂₀ u₂₀).PosDef` where `Γ̄₂ = Q_{ZZ}⁻¹ Q_{Z X₂}`,
`u₂ = X₂ - Γ̄₂' Z`, `α = Sigma22⁻¹ E[u₂ e]`, `ν = e - ⟪u₂, α⟫`, and `α̂` is the OLS slope on `Û₂` in
the control-function regression `Y = X β̂ + Û₂ α̂ + ν̂` (12.60):
1. Population control-function projection orthogonality: `E[Z ν] = 0`, `E[X₁ ν] = 0`, `E[X₂ ν] = 0`,
   and `E[u₂ ν] = 0` (12.59).
2. `V_α = V₂₂ + V_γγ - V_γ2 - V_γ2ᵀ` is positive semidefinite.
3. Both the decoupled difference `γ̂ - β̂_{2sls,2}` and the control-function OLS slope `α̂` satisfy
   `√n (α̂ - α) →d N(0, V_α)`. -/
theorem theorem_12_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ}
    {Y : ℕ → Ω → ℝ}
    {X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {X₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (hassm1 : Assumption12_1 P Y
      (fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp ∘ finSumFinEquiv.symm))
      (fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (Z₂ i ω).ofLp ∘ finSumFinEquiv.symm)) β)
    (hY4 : MemLp (Y 0) 4 P)
    (hX₁4 : MemLp (X₁ 0) 4 P) (hX₂4 : MemLp (X₂ 0) 4 P) (hZ₂4 : MemLp (Z₂ 0) 4 P)
    (hSigma22 : (let Z₀ : Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
        fun ω => WithLp.toLp 2 (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp ∘ finSumFinEquiv.symm)
      let Γ₂ := (popCrossMat P Z₀ Z₀)⁻¹ * popCrossMat P Z₀ (X₂ 0)
      let u₂₀ : Ω → EuclideanSpace ℝ (Fin k₂) :=
        fun ω => X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z₀ ω).ofLp)
      popCrossMat P u₂₀ u₂₀).PosDef) :
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + k₂)) :=
      fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp ∘ finSumFinEquiv.symm)
    let Z : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
      fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (Z₂ i ω).ofLp ∘ finSumFinEquiv.symm)
    let Γ_bar := (popCrossMat P (Z 0) (Z 0))⁻¹ * popCrossMat P (Z 0) (X 0)
    let Γ₂ := (popCrossMat P (Z 0) (Z 0))⁻¹ * popCrossMat P (Z 0) (X₂ 0)
    let u₂₀ : Ω → EuclideanSpace ℝ (Fin k₂) :=
      fun ω => X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp)
    let Sigma22 := popCrossMat P u₂₀ u₂₀
    let e₀ : Ω → ℝ := structError Y X β 0
    let α : EuclideanSpace ℝ (Fin k₂) :=
      WithLp.toLp 2 (Sigma22⁻¹ *ᵥ (Ch07.popCross P u₂₀ e₀).ofLp)
    let ν₀ : Ω → ℝ := fun ω => e₀ ω - ⟪u₂₀ ω, α⟫
    let V₂₂ : Matrix (Fin k₂) (Fin k₂) ℝ :=
      (asympVar2SLS P (Y 0) (X 0) (Z 0) β).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
    let Ω_u₂Z : Matrix (Fin k₂) (Fin (k₁ + ℓ₂)) ℝ :=
      Matrix.of fun r a => ∫ ω, u₂₀ ω r * Z 0 ω a * (e₀ ω * ν₀ ω) ∂P
    let V_γ2 : Matrix (Fin k₂) (Fin k₂) ℝ :=
      (Sigma22⁻¹ * (Ω_u₂Z * Γ_bar) * (Γ_barᵀ * popCrossMat P (Z 0) (Z 0) * Γ_bar)⁻¹).submatrix
        id (Fin.natAdd k₁)
    let Ω_u₂ν : Matrix (Fin k₂) (Fin k₂) ℝ :=
      Matrix.of fun r s => ∫ ω, u₂₀ ω r * u₂₀ ω s * (ν₀ ω) ^ 2 ∂P
    let V_γγ : Matrix (Fin k₂) (Fin k₂) ℝ := Sigma22⁻¹ * Ω_u₂ν * Sigma22⁻¹
    let V_α : Matrix (Fin k₂) (Fin k₂) ℝ := V₂₂ + V_γγ - V_γ2 - V_γ2ᵀ
    let Γ₂_hat : ℕ → Ω → Matrix (Fin (k₁ + ℓ₂)) (Fin k₂) ℝ :=
      fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X₂ n ω
    let u₂_hat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k₂) :=
      fun n i ω => X₂ i ω - WithLp.toLp 2 ((Γ₂_hat n ω)ᵀ *ᵥ (Z i ω).ofLp)
    let Sigma22_hat : ℕ → Ω → Matrix (Fin k₂) (Fin k₂) ℝ := fun n ω =>
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of fun r s => u₂_hat n i ω r * u₂_hat n i ω s
    let γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k₂) := fun n ω =>
      WithLp.toLp 2 ((Sigma22_hat n ω)⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fun r : Fin k₂ => u₂_hat n i ω r * Y i ω))
    let α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k₂) := fun n ω =>
      γ_hat n ω - WithLp.toLp 2 (fun j : Fin k₂ => twoSLSEstimator Y X Z n ω (Fin.natAdd k₁ j))
    ((∀ a : Fin (k₁ + ℓ₂), ∫ ω, Z 0 ω a * ν₀ ω ∂P = 0) ∧
      (∀ i : Fin k₁, ∫ ω, X₁ 0 ω i * ν₀ ω ∂P = 0) ∧
      (∀ j : Fin k₂, ∫ ω, X₂ 0 ω j * ν₀ ω ∂P = 0) ∧
      (∀ j : Fin k₂, ∫ ω, u₂₀ ω j * ν₀ ω ∂P = 0)) ∧
    V_α.PosSemidef ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Ξ : Ω' → EuclideanSpace ℝ (Fin k₂)},
      HasLaw Ξ (multivariateGaussian 0 V_α) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (α_hat n ω - α))
        atTop Ξ (fun _ => P) P') := by
  intro X Z Γ_bar Γ₂ u₂₀ Sigma22 e₀ α ν₀ V₂₂ Ω_u₂Z V_γ2 Ω_u₂ν V_γγ V_α
    Γ₂_hat u₂_hat Sigma22_hat γ_hat α_hat
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp hassm1.posDef_QZZ.isUnit
  have hQZZinv_symm : (QZZ⁻¹)ᵀ = QZZ⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hassm1.posDef_QZZ.inv.isHermitian
  have hSigma22_det : IsUnit Sigma22.det := (Matrix.isUnit_iff_isUnit_det _).mp hSigma22.isUnit
  -- 4th moments of X and Z
  have hX4 : MemLp (X 0) 4 P := by
    refine memLp_piLp_iff.mpr fun q => ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    cases s with
    | inl i => simpa [X] using hX₁4.eval_piLp i
    | inr j => simpa [X] using hX₂4.eval_piLp j
  have hZ4 : MemLp (Z 0) 4 P := by
    refine memLp_piLp_iff.mpr fun q => ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    cases s with
    | inl i => simpa [Z] using hX₁4.eval_piLp i
    | inr j => simpa [Z] using hZ₂4.eval_piLp j
  have hY2 := hassm1.memLp_Y₁
  have hX2 := hassm1.memLp_X
  have hZ2 := hassm1.memLp_Z
  have hX₂2 : MemLp (X₂ 0) 2 P := hX₂4.mono_exponent (by norm_num)
  have he2 : MemLp e₀ 2 P := by
    have hlin : MemLp (fun ω => ⟪X 0 ω, β⟫) 2 P := by
      have heq : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ q, β q * X 0 ω q := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]; exact memLp_finsetSum Finset.univ fun q _ => (hX2.eval_piLp q).const_mul _
    exact hY2.sub hlin
  -- 1. First-stage projection orthogonality E[Z (X - Γ_bar' Z)'] = 0 and E[Z u₂'] = 0
  have hproj_X : ∀ a : Fin (k₁ + ℓ₂), ∀ q : Fin (k₁ + k₂),
      ∫ ω, Z 0 ω a * (X 0 ω q - (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) q) ∂P = 0 := by
    intro a q
    have h1 : Integrable (fun ω => Z 0 ω a * X 0 ω q) P :=
      (hZ2.eval_piLp a).integrable_mul (hX2.eval_piLp q)
    have h2 : ∀ c : Fin (k₁ + ℓ₂), Integrable (fun ω => Γ_bar c q * (Z 0 ω a * Z 0 ω c)) P :=
      fun c => ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp c)).const_mul _
    have hpt : (fun ω => Z 0 ω a * (X 0 ω q - (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) q)) =
        fun ω => Z 0 ω a * X 0 ω q - ∑ c, Γ_bar c q * (Z 0 ω a * Z 0 ω c) := by
      ext ω; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hpt, integral_sub h1 (integrable_finsetSum Finset.univ fun c _ => h2 c),
      integral_finsetSum Finset.univ fun c _ => h2 c]
    have hs : (∑ c, ∫ ω, Γ_bar c q * (Z 0 ω a * Z 0 ω c) ∂P) = (QZZ * Γ_bar) a q := by
      simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [integral_const_mul, mul_comm]
    have hQΓ : QZZ * Γ_bar = QZX := by
      dsimp [Γ_bar]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQZZ_det, Matrix.one_mul]
    rw [hs, hQΓ]
    exact sub_self (QZX a q)
  have hproj_u₂ : ∀ a : Fin (k₁ + ℓ₂), ∀ j : Fin k₂,
      ∫ ω, Z 0 ω a * u₂₀ ω j ∂P = 0 := by
    intro a j
    have h1 : Integrable (fun ω => Z 0 ω a * X₂ 0 ω j) P :=
      (hZ2.eval_piLp a).integrable_mul (hX₂2.eval_piLp j)
    have h2 : ∀ c : Fin (k₁ + ℓ₂), Integrable (fun ω => Γ₂ c j * (Z 0 ω a * Z 0 ω c)) P :=
      fun c => ((hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp c)).const_mul _
    have hpt : (fun ω => Z 0 ω a * u₂₀ ω j) =
        fun ω => Z 0 ω a * X₂ 0 ω j - ∑ c, Γ₂ c j * (Z 0 ω a * Z 0 ω c) := by
      ext ω
      simp only [u₂₀, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hpt, integral_sub h1 (integrable_finsetSum Finset.univ fun c _ => h2 c),
      integral_finsetSum Finset.univ fun c _ => h2 c]
    have hs : (∑ c, ∫ ω, Γ₂ c j * (Z 0 ω a * Z 0 ω c) ∂P) = (QZZ * Γ₂) a j := by
      simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [integral_const_mul, mul_comm]
    have hQΓ₂ : QZZ * Γ₂ = popCrossMat P (Z 0) (X₂ 0) := by
      dsimp [Γ₂]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQZZ_det, Matrix.one_mul]
    rw [hs, hQΓ₂]
    exact sub_self _
  -- Check that the first k₁ columns of `Γ_bar` equal `[I_{k₁}; 0]`, so `(X - Γ_bar' Z)_1 = 0` and `(X - Γ_bar' Z)_2 = u₂₀`.
  have hΓ_bar_split : ∀ c : Fin (k₁ + ℓ₂),
      (∀ i : Fin k₁, Γ_bar c (Fin.castAdd k₂ i) = if c = Fin.castAdd ℓ₂ i then 1 else 0) ∧
      (∀ j : Fin k₂, Γ_bar c (Fin.natAdd k₁ j) = Γ₂ c j) := by
    have hQZX_col1 : ∀ a : Fin (k₁ + ℓ₂), ∀ i : Fin k₁,
        QZX a (Fin.castAdd k₂ i) = QZZ a (Fin.castAdd ℓ₂ i) := by
      intro a i
      have hXZ : ∀ ω, X 0 ω (Fin.castAdd k₂ i) = Z 0 ω (Fin.castAdd ℓ₂ i) := fun ω => by
        change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) =
          (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
        simp
      dsimp only [QZX, QZZ, popCrossMat]
      simp only [Matrix.of_apply]
      exact integral_congr_ae (ae_of_all P fun ω => by dsimp only; rw [hXZ ω])
    have hQZX_col2 : ∀ a : Fin (k₁ + ℓ₂), ∀ j : Fin k₂,
        QZX a (Fin.natAdd k₁ j) = popCrossMat P (Z 0) (X₂ 0) a j := by
      intro a j
      have hX₂_eq : ∀ ω, X 0 ω (Fin.natAdd k₁ j) = X₂ 0 ω j := fun ω => by
        change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ 0 ω j
        simp
      dsimp only [QZX, popCrossMat]
      simp only [Matrix.of_apply]
      exact integral_congr_ae (ae_of_all P fun ω => by dsimp only; rw [hX₂_eq ω])
    intro c
    refine ⟨fun i => ?_, fun j => ?_⟩
    · dsimp only [Γ_bar]
      simp only [Matrix.mul_apply]
      have hs : (∑ a, (popCrossMat P (Z 0) (Z 0))⁻¹ c a * popCrossMat P (Z 0) (X 0) a (Fin.castAdd k₂ i)) =
          (QZZ⁻¹ * QZZ) c (Fin.castAdd ℓ₂ i) := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (hQZX_col1 a i)
      rw [hs, Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.one_apply]
    · dsimp only [Γ_bar, Γ₂]
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (hQZX_col2 a j)
  -- Population orthogonality of ν₀ = e₀ - ⟪u₂₀, α⟫
  have hu₂2 : ∀ j : Fin k₂, MemLp (fun ω => u₂₀ ω j) 2 P := fun j =>
    (hX₂2.eval_piLp j).sub (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _)
  have hZν_zero : ∀ a : Fin (k₁ + ℓ₂), ∫ ω, Z 0 ω a * ν₀ ω ∂P = 0 := by
    intro a
    have hZe_int : Integrable (fun ω => Z 0 ω a * e₀ ω) P := (hZ2.eval_piLp a).integrable_mul he2
    have hZu_int : ∀ j : Fin k₂, Integrable (fun ω => α j * (Z 0 ω a * u₂₀ ω j)) P :=
      fun j => ((hZ2.eval_piLp a).integrable_mul (hu₂2 j)).const_mul _
    have hpt : (fun ω => Z 0 ω a * ν₀ ω) =
        fun ω => Z 0 ω a * e₀ ω - ∑ j : Fin k₂, α j * (Z 0 ω a * u₂₀ ω j) := by
      ext ω
      simp only [ν₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have hex_a : ∫ ω, Z 0 ω a * e₀ ω ∂P = 0 := hassm1.exog a
    rw [hpt, integral_sub hZe_int (integrable_finsetSum Finset.univ fun j _ => hZu_int j),
      hex_a, integral_finsetSum Finset.univ fun j _ => hZu_int j]
    have h0 : (∑ j : Fin k₂, ∫ ω, α j * (Z 0 ω a * u₂₀ ω j) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, hproj_u₂ a j, mul_zero]
    rw [h0, sub_zero]
  have hX₁ν_zero : ∀ i : Fin k₁, ∫ ω, X₁ 0 ω i * ν₀ ω ∂P = 0 := by
    intro i
    have hi := hZν_zero (Fin.castAdd ℓ₂ i)
    refine (integral_congr_ae (ae_of_all P fun ω => ?_)).trans hi
    have hZ₁ : Z 0 ω (Fin.castAdd ℓ₂ i) = X₁ 0 ω i := by
      change (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = X₁ 0 ω i
      simp
    dsimp only; rw [hZ₁]
  have hu₂ν_zero : ∀ j : Fin k₂, ∫ ω, u₂₀ ω j * ν₀ ω ∂P = 0 := by
    intro j
    have hue_int : Integrable (fun ω => u₂₀ ω j * e₀ ω) P := (hu₂2 j).integrable_mul he2
    have huu_int : ∀ s : Fin k₂, Integrable (fun ω => α s * (u₂₀ ω j * u₂₀ ω s)) P :=
      fun s => ((hu₂2 j).integrable_mul (hu₂2 s)).const_mul _
    have hpt : (fun ω => u₂₀ ω j * ν₀ ω) =
        fun ω => u₂₀ ω j * e₀ ω - ∑ s : Fin k₂, α s * (u₂₀ ω j * u₂₀ ω s) := by
      ext ω
      simp only [ν₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    rw [hpt, integral_sub hue_int (integrable_finsetSum Finset.univ fun s _ => huu_int s),
      integral_finsetSum Finset.univ fun s _ => huu_int s]
    have hs : (∑ s : Fin k₂, ∫ ω, α s * (u₂₀ ω j * u₂₀ ω s) ∂P) = (Sigma22 *ᵥ α.ofLp) j := by
      simp only [Sigma22, popCrossMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun s _ => by rw [integral_const_mul, mul_comm]
    have hSigma_alpha : Sigma22 *ᵥ α.ofLp = (Ch07.popCross P u₂₀ e₀).ofLp := by
      dsimp [α]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSigma22_det, Matrix.one_mulVec]
    have hpop_ue : (Ch07.popCross P u₂₀ e₀).ofLp j = ∫ ω, u₂₀ ω j * e₀ ω ∂P := rfl
    rw [hs, hSigma_alpha, hpop_ue, sub_self]
  have hX₂ν_zero : ∀ j : Fin k₂, ∫ ω, X₂ 0 ω j * ν₀ ω ∂P = 0 := by
    intro j
    have hlin_α : MemLp (fun ω => ⟪u₂₀ ω, α⟫) 2 P := by
      have heq : (fun ω => ⟪u₂₀ ω, α⟫) = fun ω => ∑ s : Fin k₂, α s * u₂₀ ω s := by
        funext ω; simp [PiLp.inner_apply]
      rw [heq]; exact memLp_finsetSum Finset.univ fun s _ => (hu₂2 s).const_mul _
    have hν2 : MemLp ν₀ 2 P := he2.sub hlin_α
    have hu_int : Integrable (fun ω => u₂₀ ω j * ν₀ ω) P := (hu₂2 j).integrable_mul hν2
    have hz_int : ∀ c : Fin (k₁ + ℓ₂), Integrable (fun ω => Γ₂ c j * (Z 0 ω c * ν₀ ω)) P :=
      fun c => ((hZ2.eval_piLp c).integrable_mul hν2).const_mul _
    have hpt : (fun ω => X₂ 0 ω j * ν₀ ω) =
        fun ω => u₂₀ ω j * ν₀ ω + ∑ c, Γ₂ c j * (Z 0 ω c * ν₀ ω) := by
      ext ω
      simp only [u₂₀, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        sub_mul, Finset.sum_mul]
      have hs : (∑ c, Γ₂ c j * Z 0 ω c * ν₀ ω) = ∑ c, Γ₂ c j * (Z 0 ω c * ν₀ ω) :=
        Finset.sum_congr rfl fun c _ => by ring
      rw [hs]; ring
    rw [hpt, integral_add hu_int (integrable_finsetSum Finset.univ fun c _ => hz_int c),
      hu₂ν_zero j, integral_finsetSum Finset.univ fun c _ => hz_int c, zero_add]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, hZν_zero c, mul_zero]
  -- 2. Reparametrize γ := α + β₂ so Y_0 - ⟪Γ_bar' Z_0, β⟫ - ⟪u₂₀, γ⟫ = ν₀!
  let γ : EuclideanSpace ℝ (Fin k₂) :=
    α + WithLp.toLp 2 (fun j : Fin k₂ => β (Fin.natAdd k₁ j))
  have hν_reparam : ∀ ω,
      Y 0 ω - ⟪WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp), β⟫ - ⟪u₂₀ ω, γ⟫ = ν₀ ω := by
    intro ω
    have hX_split : ⟪X 0 ω, β⟫ = ⟪WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp), β⟫ +
        ∑ j : Fin k₂, β (Fin.natAdd k₁ j) * u₂₀ ω j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      have h1 : (∑ i : Fin k₁, β (Fin.castAdd k₂ i) * X 0 ω (Fin.castAdd k₂ i)) =
          ∑ i : Fin k₁, β (Fin.castAdd k₂ i) * (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) (Fin.castAdd k₂ i) := by
        refine Finset.sum_congr rfl fun i _ => congrArg (β (Fin.castAdd k₂ i) * ·) ?_
        have hcol := fun c => (hΓ_bar_split c).1 i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcol, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) =
          (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
        simp
      have h2 : (∑ j : Fin k₂, β (Fin.natAdd k₁ j) * X 0 ω (Fin.natAdd k₁ j)) =
          (∑ j : Fin k₂, β (Fin.natAdd k₁ j) * (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) (Fin.natAdd k₁ j)) +
          ∑ j : Fin k₂, β (Fin.natAdd k₁ j) * u₂₀ ω j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcol := fun c => (hΓ_bar_split c).2 j
        have hXj : X 0 ω (Fin.natAdd k₁ j) = X₂ 0 ω j := by
          change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ 0 ω j
          simp
        rw [hXj]
        simp only [u₂₀, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcol]
        ring
      rw [h1, h2, add_assoc]
    dsimp only [ν₀, e₀, structError, γ]
    rw [hX_split, inner_add_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    ring
  -- Check Γ_barᵀ * QZZ * Γ_bar = QXZ * QZZ⁻¹ * QZX is PosDef
  have hΓ_bar_T : Γ_barᵀ = QXZ * QZZ⁻¹ := by
    dsimp [Γ_bar]; rw [Matrix.transpose_mul, hQZZinv_symm, popCrossMat_transpose_b]
  have hΓQΓ_eq : Γ_barᵀ * QZZ * Γ_bar = QXZ * QZZ⁻¹ * QZX := by
    rw [hΓ_bar_T]
    dsimp [Γ_bar]
    calc QXZ * QZZ⁻¹ * QZZ * (QZZ⁻¹ * QZX)
        = QXZ * (QZZ⁻¹ * QZZ) * QZZ⁻¹ * QZX := by simp only [Matrix.mul_assoc]
      _ = QXZ * QZZ⁻¹ * QZX := by rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.mul_one]
  have hΓQΓ_pd : (Γ_barᵀ * QZZ * Γ_bar).PosDef := by
    rw [hΓQΓ_eq]; exact (theorem_12_1 hassm1).1
  -- Extract X₂ from X via continuous projection selX₂
  let selX₂ : EuclideanSpace ℝ (Fin (k₁ + k₂)) → EuclideanSpace ℝ (Fin k₂) :=
    fun v => WithLp.toLp 2 fun j => v (Fin.natAdd k₁ j)
  have hselX₂_cont : Continuous selX₂ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      PiLp.continuous_apply 2 (fun _ : Fin (k₁ + k₂) => ℝ) (Fin.natAdd k₁ j))
  have hselX₂_eq : ∀ i ω, selX₂ (X i ω) = X₂ i ω := fun i ω => by
    ext j
    change (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ i ω j
    simp
  let lift4 : ℝ × EuclideanSpace ℝ (Fin (k₁ + k₂)) × EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) →
      ℝ × EuclideanSpace ℝ (Fin (k₁ + k₂)) × EuclideanSpace ℝ (Fin k₂) ×
        EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
    fun t => (t.1, t.2.1, selX₂ t.2.1, t.2.2)
  have hlift4_meas : Measurable lift4 :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((hselX₂_cont.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))
  have hindep4 : iIndepFun (fun i ω => (Y i ω, X i ω, X₂ i ω, Z i ω)) P := by
    have hc := hassm1.indep.comp (fun _ => lift4) (fun _ => hlift4_meas)
    have hfn : (fun i => lift4 ∘ fun ω => (Y i ω, X i ω, Z i ω)) =
        fun i ω => (Y i ω, X i ω, X₂ i ω, Z i ω) := by
      ext i ω <;> simp [lift4, hselX₂_eq]
    exact hfn ▸ hc
  have hident4 : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω, X₂ i ω, Z i ω))
      (fun ω => (Y 0 ω, X 0 ω, X₂ 0 ω, Z 0 ω)) P P := fun i => by
    have hc := (hassm1.ident i).comp hlift4_meas
    have hfn1 : (lift4 ∘ fun ω => (Y i ω, X i ω, Z i ω)) =
        fun ω => (Y i ω, X i ω, X₂ i ω, Z i ω) := by
      ext ω <;> simp [lift4, hselX₂_eq]
    have hfn0 : (lift4 ∘ fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) =
        fun ω => (Y 0 ω, X 0 ω, X₂ 0 ω, Z 0 ω) := by
      ext ω <;> simp [lift4, hselX₂_eq]
    change IdentDistrib (lift4 ∘ fun ω => (Y i ω, X i ω, Z i ω))
      (lift4 ∘ fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) P P at hc
    rwa [hfn1, hfn0] at hc
  obtain ⟨hVjoint_psd, _, hjoint_clt⟩ := expectation_error_joint_clt
    hindep4 hident4 hY4 hX4 hX₂4 hZ4 hassm1.posDef_QZZ hΓQΓ_pd hproj_X
    (fun a b => hproj_u₂ a b) hSigma22
    (fun a => by
      refine (integral_congr_ae (ae_of_all P fun ω => ?_)).trans (hZν_zero a)
      dsimp only; rw [← hν_reparam ω])
    (fun b => by
      refine (integral_congr_ae (ae_of_all P fun ω => ?_)).trans (hu₂ν_zero b)
      dsimp only [u₂₀]
      rw [PiLp.sub_apply, ← hν_reparam ω])
    hassm1.exog
  -- 3. Apply linear contrast map L_diff : ℝ^{(k₁ + k₂) + k₂} →L[ℝ] ℝ^{k₂} sending (b, g) ↦ g - b₂!
  let e_out := (finSumFinEquiv : Fin (k₁ + k₂) ⊕ Fin k₂ ≃ Fin ((k₁ + k₂) + k₂))
  let C_diff : Matrix (Fin k₂) (Fin ((k₁ + k₂) + k₂)) ℝ :=
    (Matrix.fromBlocks
      (Matrix.of fun (r : Fin k₂) (q : Fin (k₁ + k₂)) => if q = Fin.natAdd k₁ r then (-1 : ℝ) else 0)
      (1 : Matrix (Fin k₂) (Fin k₂) ℝ)
      (0 : Matrix (Fin 0) (Fin (k₁ + k₂)) ℝ)
      (0 : Matrix (Fin 0) (Fin k₂) ℝ)).submatrix Sum.inl e_out.symm
  let L_diff : EuclideanSpace ℝ (Fin ((k₁ + k₂) + k₂)) →L[ℝ] EuclideanSpace ℝ (Fin k₂) :=
    ProbabilityTheory.matrixToEuclideanCLMRect C_diff
  -- Verify C_diff * V_joint * C_diffᵀ = V_α!
  let Ω_Ze : Matrix (Fin (k₁ + ℓ₂)) (Fin (k₁ + ℓ₂)) ℝ :=
    Matrix.of fun a b => ∫ ω, Z 0 ω a * Z 0 ω b * (e₀ ω) ^ 2 ∂P
  let M₀ := Γ_barᵀ * QZZ * Γ_bar
  let V_ββ := M₀⁻¹ * (Γ_barᵀ * Ω_Ze * Γ_bar) * M₀⁻¹
  let V_γβ := Sigma22⁻¹ * (Ω_u₂Z * Γ_bar) * M₀⁻¹
  let V_joint : Matrix (Fin ((k₁ + k₂) + k₂)) (Fin ((k₁ + k₂) + k₂)) ℝ :=
    (Matrix.fromBlocks V_ββ V_γβᵀ V_γβ V_γγ).submatrix e_out.symm e_out.symm
  have hVββ_2sls : V_ββ = asympVar2SLS P (Y 0) (X 0) (Z 0) β := by
    dsimp only [V_ββ, M₀, asympVar2SLS, Ω_Ze, e₀, structError]
    rw [hΓQΓ_eq, hΓ_bar_T]
    dsimp only [Γ_bar, scoreCov2SLS, QZZ, QZX, QXZ]
    simp only [Matrix.mul_assoc]
  have hΩu₂Z_eq : (Matrix.of fun r a =>
      ∫ ω, (X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp)) r * Z 0 ω a *
        ((Y 0 ω - ⟪X 0 ω, β⟫) *
          (Y 0 ω - ⟪WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp), β⟫ -
            ⟪X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp), γ⟫)) ∂P) = Ω_u₂Z := by
    ext r a
    dsimp only [Ω_u₂Z, u₂₀, e₀, structError, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    dsimp only; rw [← hν_reparam ω]
  have hΩu₂ν_eq : (Matrix.of fun r s =>
      ∫ ω, (X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp)) r *
        (X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp)) s *
        (Y 0 ω - ⟪WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp), β⟫ -
          ⟪X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp), γ⟫) ^ 2 ∂P) = Ω_u₂ν := by
    ext r s
    dsimp only [Ω_u₂ν, u₂₀, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    dsimp only; rw [← hν_reparam ω]
  have hC_V_CT : C_diff * V_joint * C_diffᵀ = V_α := by
    let S₂ : Matrix (Fin k₂) (Fin (k₁ + k₂)) ℝ :=
      Matrix.of fun r q => if q = Fin.natAdd k₁ r then (-1 : ℝ) else 0
    have hC_sum : ∀ r : Fin k₂, ∀ s : Fin (k₁ + k₂) ⊕ Fin k₂,
        C_diff r (e_out s) = match s with
          | Sum.inl q => S₂ r q
          | Sum.inr m => if r = m then 1 else 0 := by
      intro r s
      simp only [C_diff, S₂, Matrix.submatrix_apply, e_out.symm_apply_apply]
      cases s <;> simp [Matrix.one_apply]
    ext a b
    have hmul : (C_diff * V_joint * C_diffᵀ) a b =
        ∑ s₁ : Fin (k₁ + k₂) ⊕ Fin k₂, ∑ s₂ : Fin (k₁ + k₂) ⊕ Fin k₂,
          C_diff a (e_out s₁) * (Matrix.fromBlocks V_ββ V_γβᵀ V_γβ V_γγ s₁ s₂ *
            C_diff b (e_out s₂)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← e_out.sum_comp]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← e_out.sum_comp]
      refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
      have hvj : V_joint (e_out s₁) (e_out s₂) =
          Matrix.fromBlocks V_ββ V_γβᵀ V_γβ V_γγ s₁ s₂ := by
        dsimp only [V_joint, Matrix.submatrix_apply, e_out]
        rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
      rw [hvj]; ring
    rw [hmul, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, hC_sum, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    have h11 : (∑ q₁ : Fin (k₁ + k₂), ∑ q₂ : Fin (k₁ + k₂),
        S₂ a q₁ * (V_ββ q₁ q₂ * S₂ b q₂)) = V₂₂ a b := by
      have inner_eq : ∀ q₁ : Fin (k₁ + k₂),
          (∑ q₂ : Fin (k₁ + k₂), S₂ a q₁ * (V_ββ q₁ q₂ * S₂ b q₂)) =
            -(S₂ a q₁ * V_ββ q₁ (Fin.natAdd k₁ b)) := fun q₁ => by
        rw [← Finset.mul_sum]
        simp [S₂]
      simp_rw [inner_eq]
      simp [S₂, V₂₂, hVββ_2sls]
    have h12 : (∑ q₁ : Fin (k₁ + k₂), ∑ m₂ : Fin k₂,
        S₂ a q₁ * (V_γβᵀ q₁ m₂ * if b = m₂ then (1 : ℝ) else 0)) = -V_γ2ᵀ a b := by
      simp [S₂, V_γ2, V_γβ, M₀, QZZ]
    have h21 : (∑ m₁ : Fin k₂, ∑ q₂ : Fin (k₁ + k₂),
        (if a = m₁ then (1 : ℝ) else 0) * (V_γβ m₁ q₂ * S₂ b q₂)) = -V_γ2 a b := by
      simp [S₂, V_γ2, V_γβ, M₀, QZZ]
    have h22 : (∑ m₁ : Fin k₂, ∑ m₂ : Fin k₂,
        (if a = m₁ then (1 : ℝ) else 0) * (V_γγ m₁ m₂ * if b = m₂ then (1 : ℝ) else 0)) = V_γγ a b := by
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h11, h12, h21, h22]
    dsimp only [V_α, Matrix.sub_apply, Matrix.add_apply]
    ring
  have hVjoint_psd' : V_joint.PosSemidef := by
    refine Eq.mp (congrArg Matrix.PosSemidef ?_) hVjoint_psd
    ext q₁ q₂
    dsimp only [V_joint, V_γβ, V_γγ, Matrix.submatrix_apply, e_out]
    cases finSumFinEquiv.symm q₁ <;> cases finSumFinEquiv.symm q₂
    · dsimp only [Matrix.fromBlocks_apply₁₁, V_ββ, M₀, QZZ, Ω_Ze, e₀, structError]
    · dsimp only [Matrix.fromBlocks_apply₁₂, M₀, QZZ]; rw [hΩu₂Z_eq]
    · dsimp only [Matrix.fromBlocks_apply₂₁, M₀, QZZ]; rw [hΩu₂Z_eq]
    · dsimp only [Matrix.fromBlocks_apply₂₂]; rw [hΩu₂ν_eq]
  have hVα_psd : V_α.PosSemidef := by
    rw [← hC_V_CT]
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hVjoint_psd'.conjTranspose_mul_mul_same C_diffᵀ
  -- Deduce CLT for √n(α_hat - α) by pushing hjoint_clt through L_diff + agreement on det(Q̂_{ZZ}) ≠ 0!
  refine ⟨⟨hZν_zero, hX₁ν_zero, hX₂ν_zero, hu₂ν_zero⟩, hVα_psd, fun {Ω'} _ {P'} _ {Ξ} hΞ => ?_⟩
  let A_hat : ℕ → Ω → Matrix (Fin (k₁ + ℓ₂)) (Fin (k₁ + k₂)) ℝ :=
    fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
  let θ_diff : ℕ → Ω → EuclideanSpace ℝ (Fin ((k₁ + k₂) + k₂)) := fun n ω =>
    WithLp.toLp 2 (Sum.elim
      (fun q => Real.sqrt (n : ℝ) * (genRegEstimator Y Z A_hat n ω q - β q))
      (fun r => Real.sqrt (n : ℝ) * (γ_hat n ω r - γ r)) ∘ e_out.symm)
  have hid_Vj : HasLaw (id : EuclideanSpace ℝ (Fin ((k₁ + k₂) + k₂)) → _)
      (multivariateGaussian 0 V_joint) (multivariateGaussian 0 V_joint) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hjoint_id := hjoint_clt (by
    refine Eq.mp (congrArg (fun M => HasLaw (id : EuclideanSpace ℝ (Fin ((k₁ + k₂) + k₂)) → _)
      (multivariateGaussian 0 M) (multivariateGaussian 0 V_joint)) ?_) hid_Vj
    ext q₁ q₂
    dsimp only [V_joint, V_γβ, V_γγ, Matrix.submatrix_apply, e_out]
    cases finSumFinEquiv.symm q₁ <;> cases finSumFinEquiv.symm q₂
    · dsimp only [Matrix.fromBlocks_apply₁₁, V_ββ, M₀, QZZ, Ω_Ze, e₀, structError]
    · dsimp only [Matrix.fromBlocks_apply₁₂, M₀, QZZ]; rw [← hΩu₂Z_eq]
    · dsimp only [Matrix.fromBlocks_apply₂₁, M₀, QZZ]; rw [← hΩu₂Z_eq]
    · dsimp only [Matrix.fromBlocks_apply₂₂]; rw [← hΩu₂ν_eq])
  have hc := hjoint_id.continuous_comp L_diff.continuous
  let L_θ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂) := fun n ω => L_diff (θ_diff n ω)
  -- Show √n(α_hat - α) - L_θ →p 0 (they are EQUAL on {det(Q̂_{ZZ}) ≠ 0}!)
  have hQZZ_inm := (theorem_12_1 hassm1).2.1
  have hdet_ZZ_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω).det) atTop
      (fun _ => QZZ.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hQZZ_inm
  let R_α : ℕ → Ω → EuclideanSpace ℝ (Fin k₂) :=
    fun n ω => Real.sqrt (n : ℝ) • (α_hat n ω - α) - L_θ n ω
  have hRα_inm : TendstoInMeasure P R_α atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hdet_ZZ_inm) (QZZ.det / 2)
      (half_pos hassm1.posDef_QZZ.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    by_contra hlt
    have hzz_ne : (sampleCrossMat Z Z n ω).det ≠ 0 := by
      have hc' : |(sampleCrossMat Z Z n ω).det - QZZ.det| < QZZ.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      linarith [(abs_lt.mp hc').1, hassm1.posDef_QZZ.det_pos]
    have hzz_u : IsUnit (sampleCrossMat Z Z n ω).det := Ne.isUnit hzz_ne
    have hZZ_sym : (sampleCrossMat Z Z n ω)ᵀ = sampleCrossMat Z Z n ω :=
      sampleCrossMat_transpose_b Z Z n ω
    have hZZinv_sym : ((sampleCrossMat Z Z n ω)⁻¹)ᵀ = (sampleCrossMat Z Z n ω)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hZZ_sym]
    have hβ_eq : genRegEstimator Y Z A_hat n ω = twoSLSEstimator Y X Z n ω := by
      have hAT : (A_hat n ω)ᵀ = sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ := by
        dsimp [A_hat]; rw [Matrix.transpose_mul, hZZinv_sym, sampleCrossMat_transpose_b]
      have hM : (A_hat n ω)ᵀ * sampleCrossMat Z Z n ω * A_hat n ω =
          sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω := by
        rw [hAT]; dsimp [A_hat]
        calc sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω *
                ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)
            = sampleCrossMat X Z n ω * ((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z Z n ω) *
                (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [Matrix.nonsing_inv_mul _ hzz_u, Matrix.mul_one]
      unfold genRegEstimator twoSLSEstimator; dsimp only; rw [hM, hAT]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hR0 : R_α n ω = 0 := by
      ext m
      simp only [R_α, L_θ, L_diff, θ_diff, C_diff, α_hat, γ,
        ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul]
      rw [← e_out.sum_comp, Fintype.sum_sum_type]
      simp only [e_out.symm_apply_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.one_apply,
        ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_eq, hβ_eq]
      ring
    simp [hR0, hε.not_ge] at hω
  -- Measurability of R_α
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((hassm1.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((hassm1.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((hassm1.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have h2sls_aem : ∀ n, AEMeasurable (twoSLSEstimator Y X Z n) P := by
    intro n
    have hZZ_a : ∀ r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
      fun r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hZ_aem n r s
    have hXZ_a : ∀ r s, AEMeasurable (fun ω => sampleCrossMat X Z n ω r s) P :=
      fun r s => aemeasurable_sampleCrossMat_entry_b hX_aem hZ_aem n r s
    have hZX_a : ∀ r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
      fun r s => aemeasurable_sampleCrossMat_entry_b hZ_aem hX_aem n r s
    have hZZi : ∀ r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
      fun r s => aemeasurable_matrix_inv_entry_b hZZ_a r s
    have hbr : ∀ r s, AEMeasurable (fun ω =>
        (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) r s) P :=
      fun r s => by
        simp only [Matrix.mul_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
            (hXZ_a r d).mul (hZZi d c)).mul (hZX_a c s)
    have hbri : ∀ r s, AEMeasurable (fun ω =>
        (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ r s) P :=
      fun r s => aemeasurable_matrix_inv_entry_b hbr r s
    have hZY_a : AEMeasurable (Ch07.sampleCross Z Y n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun q => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
          (hbri q d).mul (hXZ_a d c)).mul (hZZi c a)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (k₁ + ℓ₂) => ℝ) a).measurable.comp_aemeasurable hZY_a)
  have hγhat_aem : ∀ n, AEMeasurable (γ_hat n) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun r => ?_)
    have hθr : AEMeasurable (fun ω => θ_diff n ω (e_out (Sum.inr r))) P :=
      (PiLp.continuous_apply 2 (fun _ : Fin ((k₁ + k₂) + k₂) => ℝ)
        (e_out (Sum.inr r))).measurable.comp_aemeasurable
        (hjoint_id.forall_aemeasurable n)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : (fun ω => γ_hat 0 ω r) = fun _ => 0 := by ext ω; simp [γ_hat]
      rw [h0]; exact aemeasurable_const
    · have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      have heq : (fun ω => γ_hat n ω r) =
          fun ω => (Real.sqrt (n : ℝ))⁻¹ * θ_diff n ω (e_out (Sum.inr r)) + γ r := by
        ext ω
        simp only [θ_diff, Function.comp_apply, e_out.symm_apply_apply, Sum.elim_inr]
        field_simp [hp.ne']; ring
      rw [heq]
      exact (hθr.const_mul _).add_const _
  have hαhat_aem : ∀ n, AEMeasurable (α_hat n) P := fun n =>
    (hγhat_aem n).sub (hselX₂_cont.measurable.comp_aemeasurable (h2sls_aem n))
  have hRα_aem : ∀ n, AEMeasurable (R_α n) P := fun n =>
    (((hαhat_aem n).sub_const α).const_smul (Real.sqrt (n : ℝ))).sub (hc.forall_aemeasurable n)
  have hsum_clt : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (α_hat n ω - α))
      atTop (fun x => (L_diff ∘ id) x + 0) (fun _ => P) (multivariateGaussian 0 V_joint) :=
    (hc.add_of_tendstoInMeasure_const hRα_inm hRα_aem).congr
      (fun n => Eventually.of_forall fun ω => by
        ext m; dsimp only [Pi.add_apply, Function.comp_apply, R_α, L_θ, θ_diff, A_hat, γ_hat,
          Sigma22_hat, u₂_hat, Γ₂_hat, e_out]; simp)
      (Eventually.of_forall fun _ => rfl)
  have hmap_L : (multivariateGaussian 0 V_joint).map (fun x => (L_diff ∘ id) x + 0) =
      P'.map Ξ := by
    change (multivariateGaussian 0 V_joint).map (fun x => L_diff x + 0) = P'.map Ξ
    have h0 : (fun x => L_diff x + 0) = (L_diff : _ → _) := by ext x; simp
    rw [h0, multivariateGaussian_map_clm L_diff 0 hVjoint_psd', map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hC_V_CT, hΞ.map_eq]
  have : IsProbabilityMeasure
      ((multivariateGaussian 0 V_joint).map (fun x => (L_diff ∘ id) x + 0)) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Ξ) :=
    isProbabilityMeasure_map_of_aemeasurable hΞ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hΞ.aemeasurable, ?_⟩
  have hpt : (⟨(multivariateGaussian 0 V_joint).map (fun x => (L_diff ∘ id) x + 0),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k₂))) =
      ⟨P'.map Ξ, inferInstance⟩ := Subtype.ext hmap_L
  rw [← hpt]
  exact hsum_clt.tendsto

/-! ### Theorem 12.14 (Control-Function Wald Endogeneity Test) -/

/-- ECON Theorem 12.14.
Asymptotic Chi-Square Null Distribution and Asymptotic Size of the Control-Function Endogeneity Test:
under `0 < k₂`, `Assumption12_1 P Y X Z β` (`X = (X₁, X₂)`, `Z = (X₁, Z₂)`), fourth moments
(`MemLp` 4 for `Y 0, X₁ 0, X₂ 0, Z₂ 0`), `(popCrossMat P u₂₀ u₂₀).PosDef`, the exogeneity null
`H₀ : E[X₂ e] = 0`, and positive-definite null asymptotic variance `V_α⁰ = [V_θ^{H₀}]_{αα}`:
1. Under `H₀`, the population control-function parameter `α = Sigma22⁻¹ E[u₂ e]` equals `0`.
2. The unadjusted OLS Eicker-Huber-White Wald statistic `W` testing `α = 0` in the estimated
   control-function regression `Y_i = X_{1,i}' β̂₁ + X_{2,i}' β̂₂ + û_{2,i}' α̂ + ν̂_i` (12.63)
   converges in distribution to `χ²_{k₂}`.
3. For any critical value `c` satisfying `P(χ²_{k₂} ≤ c) = 1 - α_sig`
   (`cdf (chiSquared k₂) c = 1 - α_sig`), `P.real {ω | c < W n ω} → α_sig`. -/
theorem theorem_12_14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ} (hk₂ : 0 < k₂)
    {Y : ℕ → Ω → ℝ}
    {X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {X₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (hassm1 : Assumption12_1 P Y
      (fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp ∘ finSumFinEquiv.symm))
      (fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (Z₂ i ω).ofLp ∘ finSumFinEquiv.symm)) β)
    (hY4 : MemLp (Y 0) 4 P)
    (hX₁4 : MemLp (X₁ 0) 4 P) (hX₂4 : MemLp (X₂ 0) 4 P) (hZ₂4 : MemLp (Z₂ 0) 4 P)
    (hSigma22 : (let Z₀ : Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
        fun ω => WithLp.toLp 2 (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp ∘ finSumFinEquiv.symm)
      let Γ₂ := (popCrossMat P Z₀ Z₀)⁻¹ * popCrossMat P Z₀ (X₂ 0)
      let u₂₀ : Ω → EuclideanSpace ℝ (Fin k₂) :=
        fun ω => X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z₀ ω).ofLp)
      popCrossMat P u₂₀ u₂₀).PosDef)
    (hH₀ : ∀ j : Fin k₂, ∫ ω, X₂ 0 ω j *
      structError Y
        (fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp ∘ finSumFinEquiv.symm))
        β 0 ω ∂P = 0)
    (hVα0_pd :
      let Z₀ : Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
        fun ω => WithLp.toLp 2 (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp ∘ finSumFinEquiv.symm)
      let Z_exp₀ : Ω → EuclideanSpace ℝ (Fin ((k₁ + ℓ₂) + k₂)) :=
        fun ω => WithLp.toLp 2 (Sum.elim (Z₀ ω).ofLp (X₂ 0 ω).ofLp ∘ finSumFinEquiv.symm)
      let Γ₂ := (popCrossMat P Z₀ Z₀)⁻¹ * popCrossMat P Z₀ (X₂ 0)
      let A_cf : Matrix (Fin ((k₁ + ℓ₂) + k₂)) (Fin ((k₁ + k₂) + k₂)) ℝ :=
        Matrix.of fun r c =>
          match finSumFinEquiv.symm c with
          | Sum.inl q =>
            match finSumFinEquiv.symm q with
            | Sum.inl i => if r = Fin.castAdd k₂ (Fin.castAdd ℓ₂ i) then 1 else 0
            | Sum.inr j => if r = Fin.natAdd (k₁ + ℓ₂) j then 1 else 0
          | Sum.inr j =>
            match finSumFinEquiv.symm r with
            | Sum.inl a => -Γ₂ a j
            | Sum.inr m => if m = j then 1 else 0
      let θ₀ : EuclideanSpace ℝ (Fin ((k₁ + k₂) + k₂)) :=
        WithLp.toLp 2 (Sum.elim β.ofLp (0 : Fin k₂ → ℝ) ∘ finSumFinEquiv.symm)
      ((asympVarGenReg P (Y 0) Z_exp₀ A_cf θ₀).submatrix
        (Fin.natAdd (k₁ + k₂)) (Fin.natAdd (k₁ + k₂))).PosDef) :
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + k₂)) :=
      fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp ∘ finSumFinEquiv.symm)
    let Z : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
      fun i ω => WithLp.toLp 2 (Sum.elim (X₁ i ω).ofLp (Z₂ i ω).ofLp ∘ finSumFinEquiv.symm)
    let Z_exp : ℕ → Ω → EuclideanSpace ℝ (Fin ((k₁ + ℓ₂) + k₂)) :=
      fun i ω => WithLp.toLp 2 (Sum.elim (Z i ω).ofLp (X₂ i ω).ofLp ∘ finSumFinEquiv.symm)
    let Γ₂ := (popCrossMat P (Z 0) (Z 0))⁻¹ * popCrossMat P (Z 0) (X₂ 0)
    let u₂₀ : Ω → EuclideanSpace ℝ (Fin k₂) :=
      fun ω => X₂ 0 ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z 0 ω).ofLp)
    let Sigma22 := popCrossMat P u₂₀ u₂₀
    let α_pop : EuclideanSpace ℝ (Fin k₂) :=
      WithLp.toLp 2 (Sigma22⁻¹ *ᵥ (Ch07.popCross P u₂₀ (structError Y X β 0)).ofLp)
    let Γ₂_hat : ℕ → Ω → Matrix (Fin (k₁ + ℓ₂)) (Fin k₂) ℝ :=
      fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X₂ n ω
    let A_cf_hat : ℕ → Ω → Matrix (Fin ((k₁ + ℓ₂) + k₂)) (Fin ((k₁ + k₂) + k₂)) ℝ :=
      fun n ω => Matrix.of fun r c =>
        match finSumFinEquiv.symm c with
        | Sum.inl q =>
          match finSumFinEquiv.symm q with
          | Sum.inl i => if r = Fin.castAdd k₂ (Fin.castAdd ℓ₂ i) then 1 else 0
          | Sum.inr j => if r = Fin.natAdd (k₁ + ℓ₂) j then 1 else 0
        | Sum.inr j =>
          match finSumFinEquiv.symm r with
          | Sum.inl a => -(Γ₂_hat n ω a j)
          | Sum.inr m => if m = j then 1 else 0
    let W_cf : ℕ → Ω → ℝ := waldStatisticGenReg (k₁ + k₂) k₂ Y Z_exp A_cf_hat
    α_pop = 0 ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared k₂) P' →
        TendstoInDistribution W_cf atTop Q_lim (fun _ => P) P') ∧
      (∀ {c α_sig : ℝ},
        ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared k₂) c = 1 - α_sig →
        Tendsto (fun n => P.real {ω | c < W_cf n ω}) atTop (𝓝 α_sig)) := by
  intro X Z Z_exp Γ₂ u₂₀ Sigma22 α_pop Γ₂_hat A_cf_hat W_cf
  let A_cf : Matrix (Fin ((k₁ + ℓ₂) + k₂)) (Fin ((k₁ + k₂) + k₂)) ℝ :=
    Matrix.of fun r c =>
      match finSumFinEquiv.symm c with
      | Sum.inl q =>
        match finSumFinEquiv.symm q with
        | Sum.inl i => if r = Fin.castAdd k₂ (Fin.castAdd ℓ₂ i) then 1 else 0
        | Sum.inr j => if r = Fin.natAdd (k₁ + ℓ₂) j then 1 else 0
      | Sum.inr j =>
        match finSumFinEquiv.symm r with
        | Sum.inl a => -Γ₂ a j
        | Sum.inr m => if m = j then 1 else 0
  let θ₀ : EuclideanSpace ℝ (Fin ((k₁ + k₂) + k₂)) :=
    WithLp.toLp 2 (Sum.elim β.ofLp (0 : Fin k₂ → ℝ) ∘ finSumFinEquiv.symm)
  -- 1. Verify α_pop = 0 under H₀ : E[X₂ e] = 0 and E[Z e] = 0
  have hY2 := hassm1.memLp_Y₁
  have hX2 := hassm1.memLp_X
  have hZ2 := hassm1.memLp_Z
  have hX₂2 : MemLp (X₂ 0) 2 P := hX₂4.mono_exponent (by norm_num)
  have he2 : MemLp (structError Y X β 0) 2 P := by
    have hlin : MemLp (fun ω => ⟪X 0 ω, β⟫) 2 P := by
      have heq : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ q, β q * X 0 ω q := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]; exact memLp_finsetSum Finset.univ fun q _ => (hX2.eval_piLp q).const_mul _
    exact hY2.sub hlin
  have hu₂2 : ∀ j : Fin k₂, MemLp (fun ω => u₂₀ ω j) 2 P := fun j =>
    (hX₂2.eval_piLp j).sub (memLp_finsetSum Finset.univ fun c _ => (hZ2.eval_piLp c).const_mul _)
  have hα0 : α_pop = 0 := by
    suffices h0 : (Ch07.popCross P u₂₀ (structError Y X β 0)).ofLp = 0 by
      ext j
      change (Sigma22⁻¹ *ᵥ (Ch07.popCross P u₂₀ (structError Y X β 0)).ofLp) j = 0
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
    ext j
    change ∫ ω, u₂₀ ω j * structError Y X β 0 ω ∂P = 0
    have h1 : Integrable (fun ω => X₂ 0 ω j * structError Y X β 0 ω) P :=
      (hX₂2.eval_piLp j).integrable_mul he2
    have h2 : ∀ a : Fin (k₁ + ℓ₂),
        Integrable (fun ω => Γ₂ a j * (Z 0 ω a * structError Y X β 0 ω)) P :=
      fun a => ((hZ2.eval_piLp a).integrable_mul he2).const_mul _
    have hpt : (fun ω => u₂₀ ω j * structError Y X β 0 ω) =
        fun ω => X₂ 0 ω j * structError Y X β 0 ω -
          ∑ a, Γ₂ a j * (Z 0 ω a * structError Y X β 0 ω) := by
      ext ω
      simp only [u₂₀, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hpt, integral_sub h1 (integrable_finsetSum Finset.univ fun a _ => h2 a),
      hH₀ j, integral_finsetSum Finset.univ fun a _ => h2 a]
    have hs : (∑ a, ∫ ω, Γ₂ a j * (Z 0 ω a * structError Y X β 0 ω) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hex_a : ∫ ω, Z 0 ω a * structError Y X β 0 ω ∂P = 0 := hassm1.exog a
      rw [integral_const_mul, hex_a, mul_zero]
    rw [hs, sub_zero]
  -- 2. Verify A_cfᵀ *ᵥ Z_exp_i = (X₁_i, X₂_i, u₂_i) and ⟪A_cfᵀ Z_exp_i, θ₀⟫ = ⟪X_i, β⟫!
  have hAcf_mulVec : ∀ i ω, A_cfᵀ *ᵥ (Z_exp i ω).ofLp =
      Sum.elim (X i ω).ofLp (X₂ i ω - WithLp.toLp 2 (Γ₂ᵀ *ᵥ (Z i ω).ofLp)).ofLp ∘
        finSumFinEquiv.symm := by
    intro i ω; ext c
    obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Function.comp_apply,
      finSumFinEquiv.symm_apply_apply]
    cases sc with
    | inl q =>
      obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
      simp only [A_cf, Matrix.of_apply, finSumFinEquiv.symm_apply_apply]
      cases sq with
      | inl i₁ =>
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Sum.elim_inl]
        change Z_exp i ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i₁)))) =
          X i ω (finSumFinEquiv (Sum.inl i₁))
        simp [Z_exp, Z, X]
      | inr j₂ =>
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Sum.elim_inl]
        change Z_exp i ω (finSumFinEquiv (Sum.inr j₂)) = X i ω (finSumFinEquiv (Sum.inr j₂))
        simp [Z_exp, X]
    | inr j =>
      simp only [A_cf, Matrix.of_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [finSumFinEquiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.sub_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have h1 : (∑ a : Fin (k₁ + ℓ₂), -Γ₂ a j * Z_exp i ω (finSumFinEquiv (Sum.inl a))) =
          -∑ a : Fin (k₁ + ℓ₂), Γ₂ a j * Z i ω a := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => by simp [Z_exp]
      have h2 : Z_exp i ω (finSumFinEquiv (Sum.inr j)) = X₂ i ω j := by simp [Z_exp]
      rw [h1, h2]; ring
  have hinner_θ₀ : ∀ i ω,
      ⟪WithLp.toLp 2 (A_cfᵀ *ᵥ (Z_exp i ω).ofLp), θ₀⟫ = ⟪X i ω, β⟫ := by
    intro i ω
    have hlhs : ⟪WithLp.toLp 2 (A_cfᵀ *ᵥ (Z_exp i ω).ofLp), θ₀⟫ =
        (∑ q : Fin (k₁ + k₂), θ₀ (finSumFinEquiv (Sum.inl q)) *
          (A_cfᵀ *ᵥ (Z_exp i ω).ofLp) (finSumFinEquiv (Sum.inl q))) +
        (∑ j : Fin k₂, θ₀ (finSumFinEquiv (Sum.inr j)) *
          (A_cfᵀ *ᵥ (Z_exp i ω).ofLp) (finSumFinEquiv (Sum.inr j))) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have h1 : (∑ q : Fin (k₁ + k₂), θ₀ (finSumFinEquiv (Sum.inl q)) *
        (A_cfᵀ *ᵥ (Z_exp i ω).ofLp) (finSumFinEquiv (Sum.inl q))) = ⟪X i ω, β⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hA := congrFun (hAcf_mulVec i ω) (finSumFinEquiv (Sum.inl q))
      simp only [Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl] at hA
      rw [hA]
      change (Sum.elim β.ofLp (0 : Fin k₂ → ℝ) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl q)))) *
        X i ω q = β q * X i ω q
      rw [finSumFinEquiv.symm_apply_apply, Sum.elim_inl]
    have h2 : (∑ j : Fin k₂, θ₀ (finSumFinEquiv (Sum.inr j)) *
        (A_cfᵀ *ᵥ (Z_exp i ω).ofLp) (finSumFinEquiv (Sum.inr j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [θ₀]
    rw [hlhs, h1, h2, add_zero]
  -- 3. Verify (A_cfᵀ * popCrossMat P (Z_exp 0) (Z_exp 0) * A_cf).PosDef!
  have hAcf_Q_pd : (A_cfᵀ * popCrossMat P (Z_exp 0) (Z_exp 0) * A_cf).PosDef := by
    set G_cf := A_cfᵀ * popCrossMat P (Z_exp 0) (Z_exp 0) * A_cf
    have hZa_L2 : ∀ a : Fin (k₁ + ℓ₂), MemLp (fun ω => Z 0 ω a) 2 P := fun a => hZ2.eval_piLp a
    have hZexp_L2 : ∀ r : Fin ((k₁ + ℓ₂) + k₂), MemLp (fun ω => Z_exp 0 ω r) 2 P := by
      intro r
      obtain ⟨sr, rfl⟩ := finSumFinEquiv.surjective r
      cases sr with
      | inl a =>
        have heq : (fun ω => Z_exp 0 ω (finSumFinEquiv (Sum.inl a))) = fun ω => Z 0 ω a := by
          funext ω; simp [Z_exp]
        rw [heq]; exact hZa_L2 a
      | inr j =>
        have heq : (fun ω => Z_exp 0 ω (finSumFinEquiv (Sum.inr j))) = fun ω => X₂ 0 ω j := by
          funext ω; simp [Z_exp]
        rw [heq]; exact hX₂2.eval_piLp j
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      dsimp [G_cf]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        popCrossMat_transpose_b, Matrix.mul_assoc]
    · simp only [star_trivial]
      -- Note c ⬝ᵥ (G_cf *ᵥ c) = ∫ ω, (c ⬝ᵥ (A_cfᵀ *ᵥ Z_exp 0 ω))² ∂P!
      have hquad_int : c ⬝ᵥ (G_cf *ᵥ c) =
          ∫ ω, (c ⬝ᵥ (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp)) ^ 2 ∂P := by
        let d := A_cf *ᵥ c
        have hd_eq : ∀ ω, c ⬝ᵥ (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp) = ∑ r, d r * Z_exp 0 ω r := by
          intro ω
          simp only [d, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ => by ring
        have hpt : ∀ ω, (c ⬝ᵥ (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp)) ^ 2 =
            ∑ r₁, ∑ r₂, (d r₁ * d r₂) * (Z_exp 0 ω r₁ * Z_exp 0 ω r₂) := by
          intro ω
          rw [hd_eq ω, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r₂ _ => by ring
        simp_rw [hpt]
        have hint : ∀ r₁ r₂, Integrable (fun ω => (d r₁ * d r₂) * (Z_exp 0 ω r₁ * Z_exp 0 ω r₂)) P :=
          fun r₁ r₂ => ((hZexp_L2 r₁).integrable_mul (hZexp_L2 r₂)).const_mul _
        rw [integral_finsetSum Finset.univ fun r₁ _ =>
          integrable_finsetSum Finset.univ fun r₂ _ => hint r₁ r₂]
        have hs : (∑ r₁, ∫ ω, ∑ r₂, (d r₁ * d r₂) * (Z_exp 0 ω r₁ * Z_exp 0 ω r₂) ∂P) =
            d ⬝ᵥ (popCrossMat P (Z_exp 0) (Z_exp 0) *ᵥ d) := by
          simp only [popCrossMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [integral_finsetSum Finset.univ fun r₂ _ => hint r₁ r₂]
          exact Finset.sum_congr rfl fun r₂ _ => by rw [integral_const_mul]; ring
        rw [hs]
        dsimp only [G_cf, d]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [hquad_int]
      -- Decompose c = (b, a_c) where b ∈ ℝ^{k₁+k₂}, a_c ∈ ℝ^{k₂}, and b = (b₁, b₂)
      let b : Fin (k₁ + k₂) → ℝ := c ∘ Fin.castAdd k₂
      let a_c : Fin k₂ → ℝ := c ∘ Fin.natAdd (k₁ + k₂)
      let b₂ : Fin k₂ → ℝ := b ∘ Fin.natAdd k₁
      set QZZ := popCrossMat P (Z 0) (Z 0)
      set QZX := popCrossMat P (Z 0) (X 0)
      set QXZ := popCrossMat P (X 0) (Z 0)
      set Γ_bar := QZZ⁻¹ * QZX
      have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp hassm1.posDef_QZZ.isUnit
      -- Note X_0 - Γ_bar' Z_0 = (0, u₂₀), so c ⬝ᵥ (X_0, u₂₀) = b ⬝ᵥ (Γ_bar' Z_0) + (b₂ + a_c) ⬝ᵥ u₂₀!
      have hlin_decomp : ∀ ω, c ⬝ᵥ (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp) =
          (b ⬝ᵥ (Γ_barᵀ *ᵥ (Z 0 ω).ofLp)) + ((b₂ + a_c) ⬝ᵥ (u₂₀ ω).ofLp) := by
        intro ω
        rw [hAcf_mulVec 0 ω]
        simp only [dotProduct]
        rw [Fin.sum_univ_add]
        have hs1 : (∑ q : Fin (k₁ + k₂), c (Fin.castAdd k₂ q) *
            (Sum.elim (X 0 ω).ofLp (u₂₀ ω).ofLp ∘ finSumFinEquiv.symm) (Fin.castAdd k₂ q)) =
            ∑ q : Fin (k₁ + k₂), b q * X 0 ω q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          change b q * (Sum.elim (X 0 ω).ofLp (u₂₀ ω).ofLp)
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl q))) = _
          simp
        have hs2 : (∑ j : Fin k₂, c (Fin.natAdd (k₁ + k₂) j) *
            (Sum.elim (X 0 ω).ofLp (u₂₀ ω).ofLp ∘ finSumFinEquiv.symm) (Fin.natAdd (k₁ + k₂) j)) =
            ∑ j : Fin k₂, a_c j * u₂₀ ω j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change a_c j * (Sum.elim (X 0 ω).ofLp (u₂₀ ω).ofLp)
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
          simp
        rw [hs1, hs2]
        have hbX : (∑ q : Fin (k₁ + k₂), b q * X 0 ω q) =
            (∑ q : Fin (k₁ + k₂), b q * (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) q) +
            ∑ j : Fin k₂, b₂ j * u₂₀ ω j := by
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          have h1' : (∑ i : Fin k₁, b (Fin.castAdd k₂ i) * X 0 ω (Fin.castAdd k₂ i)) =
              ∑ i : Fin k₁, b (Fin.castAdd k₂ i) * (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) (Fin.castAdd k₂ i) := by
            refine Finset.sum_congr rfl fun i _ => congrArg (b (Fin.castAdd k₂ i) * ·) ?_
            have hcol : ∀ r : Fin (k₁ + ℓ₂), Γ_bar r (Fin.castAdd k₂ i) =
                if r = Fin.castAdd ℓ₂ i then 1 else 0 := by
              intro r
              have hQ1 : ∀ r', QZX r' (Fin.castAdd k₂ i) = QZZ r' (Fin.castAdd ℓ₂ i) := fun r' => by
                dsimp [QZX, QZZ, popCrossMat]
                refine integral_congr_ae (ae_of_all P fun ω' => congrArg (Z 0 ω' r' * ·) ?_)
                change (Sum.elim (X₁ 0 ω').ofLp (X₂ 0 ω').ofLp)
                  (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) =
                  (Sum.elim (X₁ 0 ω').ofLp (Z₂ 0 ω').ofLp)
                  (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
                simp
              dsimp [Γ_bar]; simp only [Matrix.mul_apply, hQ1]
              change (QZZ⁻¹ * QZZ) r (Fin.castAdd ℓ₂ i) = _
              rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.one_apply]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcol, ite_mul,
              one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) =
              (Sum.elim (X₁ 0 ω).ofLp (Z₂ 0 ω).ofLp)
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
            simp
          have h2' : (∑ j : Fin k₂, b (Fin.natAdd k₁ j) * X 0 ω (Fin.natAdd k₁ j)) =
              (∑ j : Fin k₂, b (Fin.natAdd k₁ j) * (Γ_barᵀ *ᵥ (Z 0 ω).ofLp) (Fin.natAdd k₁ j)) +
              ∑ j : Fin k₂, b₂ j * u₂₀ ω j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcol2 : ∀ r : Fin (k₁ + ℓ₂), Γ_bar r (Fin.natAdd k₁ j) = Γ₂ r j := fun r => by
              have hQ2 : ∀ r', QZX r' (Fin.natAdd k₁ j) = popCrossMat P (Z 0) (X₂ 0) r' j := fun r' => by
                dsimp [QZX, popCrossMat]
                refine integral_congr_ae (ae_of_all P fun ω' => congrArg (Z 0 ω' r' * ·) ?_)
                change (Sum.elim (X₁ 0 ω').ofLp (X₂ 0 ω').ofLp)
                  (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ 0 ω' j
                simp
              dsimp [Γ_bar, Γ₂, QZZ]; simp only [Matrix.mul_apply, hQ2]
            have hXj : X 0 ω (Fin.natAdd k₁ j) = X₂ 0 ω j := by
              change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ 0 ω j
              simp
            rw [hXj]
            simp only [u₂₀, b₂, Function.comp_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply, hcol2]
            ring
          rw [h1', h2', add_assoc]
        rw [hbX, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply, add_mul]
      have hZu₂_zero : ∀ r : Fin (k₁ + ℓ₂), ∀ j : Fin k₂, ∫ ω, Z 0 ω r * u₂₀ ω j ∂P = 0 := by
        intro r j
        have h1' : Integrable (fun ω => Z 0 ω r * X₂ 0 ω j) P :=
          (hZa_L2 r).integrable_mul (hX₂2.eval_piLp j)
        have h2' : ∀ d : Fin (k₁ + ℓ₂), Integrable (fun ω => Γ₂ d j * (Z 0 ω r * Z 0 ω d)) P :=
          fun d => ((hZa_L2 r).integrable_mul (hZa_L2 d)).const_mul _
        have hpt : (fun ω => Z 0 ω r * u₂₀ ω j) =
            fun ω => Z 0 ω r * X₂ 0 ω j - ∑ d, Γ₂ d j * (Z 0 ω r * Z 0 ω d) := by
          ext ω
          simp only [u₂₀, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            mul_sub, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun d _ => by ring
        rw [hpt, integral_sub h1' (integrable_finsetSum Finset.univ fun d _ => h2' d),
          integral_finsetSum Finset.univ fun d _ => h2' d]
        have hs : (∑ d, ∫ ω, Γ₂ d j * (Z 0 ω r * Z 0 ω d) ∂P) = (QZZ * Γ₂) r j := by
          simp only [QZZ, popCrossMat, Matrix.mul_apply, Matrix.of_apply]
          exact Finset.sum_congr rfl fun d _ => by rw [integral_const_mul, mul_comm]
        have hQΓ₂ : (QZZ * Γ₂) r j = ∫ ω, Z 0 ω r * X₂ 0 ω j ∂P := by
          have hm : QZZ * Γ₂ = popCrossMat P (Z 0) (X₂ 0) := by
            dsimp [Γ₂]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQZZ_det, Matrix.one_mul]
          rw [hm]; rfl
        rw [hs, hQΓ₂, sub_self]
      let f₁ : Ω → ℝ := fun ω => b ⬝ᵥ (Γ_barᵀ *ᵥ (Z 0 ω).ofLp)
      let f₂ : Ω → ℝ := fun ω => (b₂ + a_c) ⬝ᵥ (u₂₀ ω).ofLp
      have hf₁_eq : f₁ = fun ω => ∑ r, (Γ_bar *ᵥ b) r * Z 0 ω r := by
        ext ω
        simp only [f₁, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by ring
      have hf₁_L2 : MemLp f₁ 2 P := by
        rw [hf₁_eq]; exact memLp_finsetSum Finset.univ fun r _ => (hZa_L2 r).const_mul _
      have hf₂_L2 : MemLp f₂ 2 P :=
        memLp_finsetSum Finset.univ fun j _ => (hu₂2 j).const_mul _
      have hcross0 : ∫ ω, 2 * (f₁ ω * f₂ ω) ∂P = 0 := by
        rw [integral_const_mul]
        suffices h0 : ∫ ω, f₁ ω * f₂ ω ∂P = 0 by rw [h0, mul_zero]
        have hint_rj : ∀ r j, Integrable (fun ω =>
            ((Γ_bar *ᵥ b) r * (b₂ + a_c) j) * (Z 0 ω r * u₂₀ ω j)) P :=
          fun r j => ((hZa_L2 r).integrable_mul (hu₂2 j)).const_mul _
        have hpt : (fun ω => f₁ ω * f₂ ω) =
            fun ω => ∑ r, ∑ j, ((Γ_bar *ᵥ b) r * (b₂ + a_c) j) * (Z 0 ω r * u₂₀ ω j) := by
          ext ω; rw [hf₁_eq]; dsimp [f₂, dotProduct]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hpt, integral_finsetSum Finset.univ fun r _ =>
          integrable_finsetSum Finset.univ fun j _ => hint_rj r j]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ => hint_rj r j]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [integral_const_mul, hZu₂_zero r j, mul_zero]
      have hpyth : ∫ ω, (c ⬝ᵥ (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp)) ^ 2 ∂P =
          (∫ ω, (f₁ ω) ^ 2 ∂P) + ∫ ω, (f₂ ω) ^ 2 ∂P := by
        have hi1 : Integrable (fun ω => (f₁ ω) ^ 2) P := hf₁_L2.integrable_sq
        have hi2 : Integrable (fun ω => 2 * (f₁ ω * f₂ ω)) P :=
          (hf₁_L2.integrable_mul hf₂_L2).const_mul 2
        have hi3 : Integrable (fun ω => (f₂ ω) ^ 2) P := hf₂_L2.integrable_sq
        have hi12 : Integrable (fun ω => (f₁ ω) ^ 2 + 2 * (f₁ ω * f₂ ω)) P := hi1.add hi2
        have hpt : (fun ω => (c ⬝ᵥ (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp)) ^ 2) =
            fun ω => ((f₁ ω) ^ 2 + 2 * (f₁ ω * f₂ ω)) + (f₂ ω) ^ 2 := by
          ext ω; rw [hlin_decomp ω]; dsimp [f₁, f₂]; ring
        rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, hcross0, add_zero]
      rw [hpyth]
      have hf₁_val : ∫ ω, (f₁ ω) ^ 2 ∂P = (Γ_bar *ᵥ b) ⬝ᵥ (QZZ *ᵥ (Γ_bar *ᵥ b)) := by
        set g := Γ_bar *ᵥ b
        have hint_rr : ∀ r₁ r₂, Integrable (fun ω => (g r₁ * g r₂) * (Z 0 ω r₁ * Z 0 ω r₂)) P :=
          fun r₁ r₂ => ((hZa_L2 r₁).integrable_mul (hZa_L2 r₂)).const_mul _
        have hpt : (fun ω => (f₁ ω) ^ 2) =
            fun ω => ∑ r₁, ∑ r₂, (g r₁ * g r₂) * (Z 0 ω r₁ * Z 0 ω r₂) := by
          ext ω; rw [hf₁_eq]; dsimp [g]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ => by ring
        rw [hpt, integral_finsetSum Finset.univ fun r₁ _ =>
          integrable_finsetSum Finset.univ fun r₂ _ => hint_rr r₁ r₂]
        simp only [QZZ, popCrossMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [integral_finsetSum Finset.univ fun r₂ _ => hint_rr r₁ r₂]
        exact Finset.sum_congr rfl fun r₂ _ => by rw [integral_const_mul]; ring
      have hf₂_val : ∫ ω, (f₂ ω) ^ 2 ∂P = (b₂ + a_c) ⬝ᵥ (Sigma22 *ᵥ (b₂ + a_c)) := by
        let g := b₂ + a_c
        have hint_jj : ∀ j₁ j₂, Integrable (fun ω => (g j₁ * g j₂) * (u₂₀ ω j₁ * u₂₀ ω j₂)) P :=
          fun j₁ j₂ => ((hu₂2 j₁).integrable_mul (hu₂2 j₂)).const_mul _
        have hpt : (fun ω => (f₂ ω) ^ 2) =
            fun ω => ∑ j₁, ∑ j₂, (g j₁ * g j₂) * (u₂₀ ω j₁ * u₂₀ ω j₂) := by
          ext ω; dsimp [f₂, g, dotProduct]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ => by ring
        rw [hpt, integral_finsetSum Finset.univ fun j₁ _ =>
          integrable_finsetSum Finset.univ fun j₂ _ => hint_jj j₁ j₂]
        simp only [Sigma22, popCrossMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [integral_finsetSum Finset.univ fun j₂ _ => hint_jj j₁ j₂]
        exact Finset.sum_congr rfl fun j₂ _ => by rw [integral_const_mul]; ring
      rw [hf₁_val, hf₂_val]
      have hSig_pd : Sigma22.PosDef := hSigma22
      have hnn1 : 0 ≤ (Γ_bar *ᵥ b) ⬝ᵥ (QZZ *ᵥ (Γ_bar *ᵥ b)) := by
        simpa [star_trivial] using hassm1.posDef_QZZ.posSemidef.dotProduct_mulVec_nonneg (Γ_bar *ᵥ b)
      have hnn2 : 0 ≤ (b₂ + a_c) ⬝ᵥ (Sigma22 *ᵥ (b₂ + a_c)) := by
        simpa [star_trivial] using hSig_pd.posSemidef.dotProduct_mulVec_nonneg (b₂ + a_c)
      by_cases hb0 : b = 0
      · have ha_ne : a_c ≠ 0 := by
          intro ha0; apply hc; ext q
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
          cases s with
          | inl q₁ => exact congrFun hb0 q₁
          | inr j => exact congrFun ha0 j
        have hb₂0 : b₂ = 0 := by dsimp [b₂]; rw [hb0]; rfl
        have hba_ne : b₂ + a_c ≠ 0 := by rw [hb₂0, zero_add]; exact ha_ne
        have hp2 : 0 < (b₂ + a_c) ⬝ᵥ (Sigma22 *ᵥ (b₂ + a_c)) := by
          simpa [star_trivial] using hSig_pd.dotProduct_mulVec_pos hba_ne
        linarith
      · have hinj_QZX : Function.Injective QZX.mulVec :=
          (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hassm1.rank_QZX
        have hΓb_ne : Γ_bar *ᵥ b ≠ 0 := by
          intro h0
          have h1 : QZZ *ᵥ (Γ_bar *ᵥ b) = 0 := by rw [h0, Matrix.mulVec_zero]
          dsimp [Γ_bar] at h1
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQZZ_det,
            Matrix.one_mul] at h1
          exact hb0 (hinj_QZX (h1.trans (Matrix.mulVec_zero _).symm))
        have hp1 : 0 < (Γ_bar *ᵥ b) ⬝ᵥ (QZZ *ᵥ (Γ_bar *ᵥ b)) := by
          simpa [star_trivial] using hassm1.posDef_QZZ.dotProduct_mulVec_pos hΓb_ne
        linarith
  -- 4. Verify remaining hypotheses of theorem_12_9 for (Y, Z_exp, A_cf, A_cf_hat, θ₀)!
  let mapYZexp : ℝ × EuclideanSpace ℝ (Fin (k₁ + k₂)) × EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) →
      ℝ × EuclideanSpace ℝ (Fin ((k₁ + ℓ₂) + k₂)) := fun t =>
    (t.1, WithLp.toLp 2 (Sum.elim t.2.2.ofLp (fun j => t.2.1 (Fin.natAdd k₁ j)) ∘
      finSumFinEquiv.symm))
  have hmapYZ_cont : Continuous mapYZexp := by
    refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => ?_))
    dsimp only [Function.comp_apply]
    cases finSumFinEquiv.symm r with
    | inl a =>
      exact (PiLp.continuous_apply 2 (fun _ : Fin (k₁ + ℓ₂) => ℝ) a).comp
        (continuous_snd.comp continuous_snd)
    | inr j =>
      exact (PiLp.continuous_apply 2 (fun _ : Fin (k₁ + k₂) => ℝ) (Fin.natAdd k₁ j)).comp
        (continuous_fst.comp continuous_snd)
  have hmapYZ_eq : ∀ i ω, mapYZexp (Y i ω, X i ω, Z i ω) = (Y i ω, Z_exp i ω) := by
    intro i ω; ext
    · rfl
    · rename_i r
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
      cases s <;> simp [mapYZexp, Z_exp, X]
  have hindep_exp : iIndepFun (fun i ω => (Y i ω, Z_exp i ω)) P := by
    have hc := hassm1.indep.comp (fun _ => mapYZexp) (fun _ => hmapYZ_cont.measurable)
    have hfn : (fun i => mapYZexp ∘ fun ω => (Y i ω, X i ω, Z i ω)) =
        fun i ω => (Y i ω, Z_exp i ω) := by
      ext i ω <;> simp [hmapYZ_eq]
    exact hfn ▸ hc
  have hident_exp : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, Z_exp i ω))
      (fun ω => (Y 0 ω, Z_exp 0 ω)) P P := fun i => by
    have hc := (hassm1.ident i).comp hmapYZ_cont.measurable
    have hfn1 : (mapYZexp ∘ fun ω => (Y i ω, X i ω, Z i ω)) = fun ω => (Y i ω, Z_exp i ω) := by
      ext ω <;> simp [hmapYZ_eq]
    have hfn0 : (mapYZexp ∘ fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) = fun ω => (Y 0 ω, Z_exp 0 ω) := by
      ext ω <;> simp [hmapYZ_eq]
    change IdentDistrib (mapYZexp ∘ fun ω => (Y i ω, X i ω, Z i ω))
      (mapYZexp ∘ fun ω => (Y 0 ω, X 0 ω, Z 0 ω)) P P at hc
    rwa [hfn1, hfn0] at hc
  have hZ4 : MemLp (Z 0) 4 P := by
    refine memLp_piLp_iff.mpr fun a => ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
    cases s with
    | inl i => simpa [Z] using hX₁4.eval_piLp i
    | inr j => simpa [Z] using hZ₂4.eval_piLp j
  have hZexp4 : MemLp (Z_exp 0) 4 P := by
    refine memLp_piLp_iff.mpr fun r => ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    cases s with
    | inl a => simpa [Z_exp] using hZ4.eval_piLp a
    | inr j => simpa [Z_exp] using hX₂4.eval_piLp j
  -- Γ₂_hat →p Γ₂ and A_cf_hat →p A_cf
  obtain ⟨_, hQZZ_inm, _, hQZX_inm, _, _, _, _, _⟩ := theorem_12_1 hassm1
  have hQZX₂_inm : TendstoInMeasure P (sampleCrossMat Z X₂) atTop
      (fun _ => popCrossMat P (Z 0) (X₂ 0)) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have h1 := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQZX_inm) a (Fin.natAdd k₁ j)
    refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => ?_)
    · simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => congrArg (Z i ω a * ·) ?_
      change (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ i ω j
      simp
    · dsimp [popCrossMat]
      refine integral_congr_ae (ae_of_all P fun ω => congrArg (Z 0 ω a * ·) ?_)
      change (Sum.elim (X₁ 0 ω).ofLp (X₂ 0 ω).ofLp)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ 0 ω j
      simp
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => (popCrossMat P (Z 0) (Z 0))⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hassm1.posDef_QZZ) hQZZ_inm
  have hΓ₂hat_inm : TendstoInMeasure P Γ₂_hat atTop (fun _ => Γ₂) :=
    tendstoInMeasure_matMul_const_b hQZZ_inv_inm hQZX₂_inm
  have hAcf_hat_inm : TendstoInMeasure P A_cf_hat atTop (fun _ => A_cf) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro r c
    obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective c
    simp only [A_cf_hat, A_cf, Matrix.of_apply, finSumFinEquiv.symm_apply_apply]
    cases sc with
    | inl q =>
      rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
    | inr j =>
      obtain ⟨sr, rfl⟩ := finSumFinEquiv.surjective r
      simp only [finSumFinEquiv.symm_apply_apply]
      cases sr with
      | inl a =>
        have h1 := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hΓ₂hat_inm) a j
        exact tendstoInMeasure_comp_continuousAt_const (h := Neg.neg)
          continuous_neg.continuousAt h1
      | inr m =>
        rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((hassm1.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((hassm1.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hX₂_aem : ∀ i, AEMeasurable (X₂ i) P := fun i =>
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      PiLp.continuous_apply 2 (fun _ : Fin (k₁ + k₂) => ℝ)
        (Fin.natAdd k₁ j))).measurable.comp_aemeasurable (hX_aem i) |>.congr
      (ae_of_all P fun ω => by
        ext j
        change (Sum.elim (X₁ i ω).ofLp (X₂ i ω).ofLp)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = X₂ i ω j
        simp)
  have hAcf_hat_aem : ∀ n r c, AEMeasurable (fun ω => A_cf_hat n ω r c) P := by
    intro n r c
    obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective c
    simp only [A_cf_hat, Matrix.of_apply, finSumFinEquiv.symm_apply_apply]
    cases sc with
    | inl _ => exact aemeasurable_const
    | inr j =>
      obtain ⟨sr, rfl⟩ := finSumFinEquiv.surjective r
      simp only [finSumFinEquiv.symm_apply_apply]
      cases sr with
      | inl a =>
        have hΓ_aem : AEMeasurable (fun ω => Γ₂_hat n ω a j) P := by
          simp only [Γ₂_hat, Matrix.mul_apply]
          exact Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
            (aemeasurable_matrix_inv_entry_b
              (aemeasurable_sampleCrossMat_entry_b hZ_aem hZ_aem n) a d).mul
              (aemeasurable_sampleCrossMat_entry_b hZ_aem hX₂_aem n d j)
        exact hΓ_aem.neg
      | inr _ => exact aemeasurable_const
  have hexog_exp : ∀ r : Fin ((k₁ + ℓ₂) + k₂),
      ∫ ω, Z_exp 0 ω r * (Y 0 ω - ⟪WithLp.toLp 2 (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp), θ₀⟫) ∂P = 0 := by
    intro r
    have heq : (fun ω => Z_exp 0 ω r * (Y 0 ω - ⟪WithLp.toLp 2 (A_cfᵀ *ᵥ (Z_exp 0 ω).ofLp), θ₀⟫)) =
        fun ω => Z_exp 0 ω r * structError Y X β 0 ω := by
      ext ω; rw [hinner_θ₀ 0 ω]; rfl
    rw [heq]
    obtain ⟨sr, rfl⟩ := finSumFinEquiv.surjective r
    cases sr with
    | inl a =>
      have hex_a : ∫ ω, Z 0 ω a * structError Y X β 0 ω ∂P = 0 := hassm1.exog a
      refine (integral_congr_ae (ae_of_all P fun ω => ?_)).trans hex_a
      simp [Z_exp]
    | inr j =>
      have hh_j : ∫ ω, X₂ 0 ω j * structError Y X β 0 ω ∂P = 0 := hH₀ j
      refine (integral_congr_ae (ae_of_all P fun ω => ?_)).trans hh_j
      simp [Z_exp]
  have hcol1_cf : ∀ n ω r (q : Fin (k₁ + k₂)),
      A_cf_hat n ω r (Fin.castAdd k₂ q) = A_cf r (Fin.castAdd k₂ q) := fun n ω r q => by
    change A_cf_hat n ω r (finSumFinEquiv (Sum.inl q)) = A_cf r (finSumFinEquiv (Sum.inl q))
    simp [A_cf_hat, A_cf]
  have hθ₀_sub : ∀ m : Fin k₂, θ₀ (Fin.natAdd (k₁ + k₂) m) = 0 := fun m => by
    change θ₀ (finSumFinEquiv (Sum.inr m)) = 0
    simp [θ₀]
  refine ⟨hα0,
    fun hQ => (theorem_12_9.{_, 0, _} hk₂ hindep_exp hident_exp hY4 hZexp4
      hAcf_Q_pd hAcf_hat_aem hAcf_hat_inm hcol1_cf hexog_exp hθ₀_sub hVα0_pd).2.2.2.1 hQ,
    fun {c α_sig} hcdf => (theorem_12_9.{_, 0, 0} hk₂ hindep_exp hident_exp hY4 hZexp4
      hAcf_Q_pd hAcf_hat_aem hAcf_hat_inm hcol1_cf hexog_exp hθ₀_sub hVα0_pd).2.2.2.2
      (by rw [hcdf]; ring)⟩

end Hansen_METRICS.Ch12
