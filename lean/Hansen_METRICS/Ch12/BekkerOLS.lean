import Hansen_METRICS.Ch12.BekkerMoments

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ProbabilityTheory Topology ENNReal Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12
open Hansen_PSE.Common

set_option maxHeartbeats 500000 in
private theorem bekker_ols_normalized_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    (V : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ)
    (Um : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (1+k)) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ)
    (hQ : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((V n ω)ᵀ * V n ω)) atTop (fun _ => H))
    (hR : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((V n ω)ᵀ * Um n ω)) atTop (fun _ => 0))
    (hT : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((Um n ω)ᵀ * Um n ω)) atTop (fun _ => Sig)) :
    let J : Fin k → Fin (1+k) := Fin.natAdd 1
    let X (n : ℕ) (ω : Ω) := V n ω + (Um n ω).submatrix id J
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)) atTop
        (fun _ => H + Sig.submatrix J J) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((X n ω)ᵀ * Um n ω)) atTop
        (fun _ => Sig.submatrix J id) := by
  intro J X
  let U2 (n : ℕ) (ω : Ω) := (Um n ω).submatrix id J
  have hX (n : ℕ) (ω : Ω) : X n ω = V n ω + U2 n ω := rfl
  let Q (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((V n ω)ᵀ * V n ω)
  let R (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((V n ω)ᵀ * Um n ω)
  let T (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((Um n ω)ᵀ * Um n ω)
  let Sig22 := Sig.submatrix J J
  let E := Matrix (Fin k) (Fin k) ℝ ×
    (Matrix (Fin k) (Fin (1+k)) ℝ × Matrix (Fin (1+k)) (Fin (1+k)) ℝ)
  let g (p : E) := p.1 + p.2.1.submatrix id J + (p.2.1.submatrix id J)ᵀ + p.2.2.submatrix J J
  let b (p : E) := p.2.1 + p.2.2.submatrix J id
  have hg : Continuous g := by
    have ht : Continuous (fun p : E => p.2.1.submatrix id J) :=
      ((continuous_fst : Continuous (Prod.fst : (Matrix (Fin k) (Fin (1+k)) ℝ ×
        Matrix (Fin (1+k)) (Fin (1+k)) ℝ) → Matrix (Fin k) (Fin (1+k)) ℝ)).comp
        (continuous_snd : Continuous (Prod.snd : E → _))).matrix_submatrix id J
    exact (((continuous_fst.add ht).add ht.matrix_transpose).add
      ((continuous_snd.comp continuous_snd).matrix_submatrix J J))
  have hb : Continuous b := (continuous_fst.comp continuous_snd).add
    ((continuous_snd.comp continuous_snd).matrix_submatrix J id)
  have hRS : TendstoInMeasure P (fun (n : ℕ) ω => (R n ω, T n ω)) atTop
      (fun _ => ((0 : Matrix (Fin k) (Fin (1+k)) ℝ), Sig)) :=
    tendstoInMeasure_prodMk_const (X := R) (Y := T) (c₁ := 0) (c₂ := Sig) hR hT
  have hTrip : TendstoInMeasure P (fun (n : ℕ) ω => (Q n ω, R n ω, T n ω)) atTop
      (fun _ => (H, (0 : Matrix (Fin k) (Fin (1+k)) ℝ), Sig)) :=
    tendstoInMeasure_prodMk_const (X := Q) (Y := fun n ω => (R n ω, T n ω))
      (c₁ := H) (c₂ := (0, Sig)) hQ hRS
  let G (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)
  let S (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((X n ω)ᵀ * Um n ω)
  have hG : TendstoInMeasure P G atTop (fun _ => H + Sig22) := by
    have hMapped := tendstoInMeasure_comp_continuousAt_const (h := g) (Z := fun n ω => (Q n ω, R n ω, T n ω))
      (c := (H, 0, Sig)) hg.continuousAt hTrip
    refine hMapped.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => ?_)
    · ext i j
      simp only [g, G, Q, R, T, hX, U2, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.add_apply, id_eq, smul_eq_mul, add_mul, mul_add,
        Finset.sum_add_distrib, mul_add]
      have hh : (∑ x, V n ω x j * Um n ω x (J i)) = ∑ x, Um n ω x (J i) * V n ω x j := by
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hh]
      ring
    · simp [g, Sig22, J]
  have hS : TendstoInMeasure P S atTop (fun _ => Sig.submatrix J id) := by
    have hMapped := tendstoInMeasure_comp_continuousAt_const (h := b) (Z := fun n ω => (Q n ω, R n ω, T n ω))
      (c := (H, 0, Sig)) hb.continuousAt hTrip
    refine hMapped.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => ?_)
    · ext i j
      simp only [b, S, R, T, hX, U2, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, Matrix.add_apply, id_eq, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      ring
    · simp [b]
  exact ⟨hG,hS⟩

set_option maxHeartbeats 350000 in
private theorem bekker_ols_of_normalized_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d : ℕ}
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ)
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (β : Fin k → ℝ) (γ : Fin d → ℝ)
    {G₀ : Matrix (Fin k) (Fin k) ℝ} (hGpos : G₀.PosDef)
    {S₀ : Matrix (Fin k) (Fin d) ℝ}
    (hG : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((X n ω)ᵀ * X n ω))
      atTop (fun _ => G₀))
    (hS : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((X n ω)ᵀ * U n ω))
      atTop (fun _ => S₀)) :
    let Y (n : ℕ) (ω : Ω) := X n ω *ᵥ β + U n ω *ᵥ γ
    let β_ols (n : ℕ) (ω : Ω) := ((X n ω)ᵀ * X n ω)⁻¹ *ᵥ ((X n ω)ᵀ *ᵥ Y n ω)
    TendstoInMeasure P β_ols atTop (fun _ => β + G₀⁻¹ *ᵥ (S₀ *ᵥ γ)) := by
  intro Y β_ols
  let G (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)
  let S (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((X n ω)ᵀ * U n ω)
  have hDet := (Matrix.isUnit_iff_isUnit_det _).1 hGpos.isUnit
  have hInv : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => M⁻¹) G₀ := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hDet)
  let W (n : ℕ) (ω : Ω) := G n ω *ᵥ β + S n ω *ᵥ γ
  let W₀ := G₀ *ᵥ β + S₀ *ᵥ γ
  have hWc : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ =>
      p.1 *ᵥ β + p.2 *ᵥ γ) :=
    (continuous_fst.matrix_mulVec continuous_const).add (continuous_snd.matrix_mulVec continuous_const)
  have hGS : TendstoInMeasure P (fun (n : ℕ) ω => (G n ω, S n ω)) atTop (fun _ => (G₀, S₀)) :=
    tendstoInMeasure_prodMk_const (X := G) (Y := S) (c₁ := G₀) (c₂ := S₀) hG hS
  have hW : TendstoInMeasure P W atTop (fun _ => W₀) :=
    tendstoInMeasure_comp_continuousAt_const (Z := fun n ω => (G n ω, S n ω)) (c := (G₀,S₀))
      hWc.continuousAt hGS
  have hMul :
      Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hGin : TendstoInMeasure P (fun n ω => (G n ω)⁻¹) atTop (fun _ => G₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Z := G) (c := G₀) hInv hG
  have hInvW : TendstoInMeasure P (fun (n : ℕ) ω => ((G n ω)⁻¹, W n ω)) atTop (fun _ => (G₀⁻¹,W₀)) :=
    tendstoInMeasure_prodMk_const (X := fun n ω => (G n ω)⁻¹) (Y := W) (c₁ := G₀⁻¹) (c₂ := W₀) hGin hW
  have hF := tendstoInMeasure_comp_continuousAt_const (Z := fun n ω => ((G n ω)⁻¹, W n ω))
    (c := (G₀⁻¹,W₀)) hMul.continuousAt hInvW
  refine hF.congr' (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun ω => ?_⟩)
    (ae_of_all _ fun _ => ?_)
  · have hNorm : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : n ≠ 0))
    have hWn : W n ω = (n : ℝ)⁻¹ • ((X n ω)ᵀ *ᵥ Y n ω) := by
      simp only [W, G, S, Y, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_add, Matrix.smul_mulVec]
    change (G n ω)⁻¹ *ᵥ W n ω = β_ols n ω
    dsimp only [G]
    rw [Ch07.matrix_smul_inv hNorm, hWn, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, inv_mul_cancel₀ hNorm, one_smul]
  · change G₀⁻¹ *ᵥ W₀ = β + G₀⁻¹ *ᵥ (S₀ *ᵥ γ)
    dsimp only [W₀]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec β G₀⁻¹ G₀, Matrix.nonsing_inv_mul _ hDet,
      Matrix.one_mulVec]

set_option maxHeartbeats 450000 in
/-- ECON Theorem 12.19. Joint convergence of the signal, cross and
reduced-form error moments under the Bekker specification. -/
theorem bekker_reduced_form_moments {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (ℓ : ℕ → ℕ)
    (Zm : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZm : ∀ n, Measurable (Zm n))
    (Um : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (1+k)) ℝ) (hUm : ∀ n, Measurable (Um n))
    (Γ : ∀ n : ℕ, Matrix (Fin (ℓ n)) (Fin k) ℝ)
    (Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) (B : ℝ)
    (hcondInd : ∀ n : ℕ, iCondIndepFun (MeasurableSpace.comap (Zm n) inferInstance)
      (hZm n).comap_le (fun (i : Fin n) (ω : Ω) => Um n ω i) P)
    (hint4 : ∀ (n : ℕ) (i : Fin n), Integrable (fun ω => (∑ j, (Um n ω i j) ^ 2) ^ 2) P)
    (hmean : ∀ (n : ℕ) (i : Fin n) (j : Fin (1+k)),
      P[fun ω => Um n ω i j | MeasurableSpace.comap (Zm n) inferInstance] =ᵐ[P] 0)
    (hcov : ∀ (n : ℕ) (i : Fin n) (j j' : Fin (1+k)),
      P[fun ω => Um n ω i j * Um n ω i j' | MeasurableSpace.comap (Zm n) inferInstance]
        =ᵐ[P] fun _ => Sig j j')
    (hfourth : ∀ (n : ℕ) (i : Fin n),
      P[fun ω => (∑ j, (Um n ω i j) ^ 2) ^ 2 | MeasurableSpace.comap (Zm n) inferInstance]
        ≤ᵐ[P] fun _ => B)
    (H : Matrix (Fin k) (Fin k) ℝ)
    (hsignal : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((Γ n)ᵀ * (Zm n ω)ᵀ * Zm n ω * Γ n)) atTop (fun _ => H)) :
    let V (n : ℕ) (ω : Ω) := Zm n ω * Γ n
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((V n ω)ᵀ * V n ω))
      atTop (fun _ => H) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((V n ω)ᵀ * Um n ω))
      atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((Um n ω)ᵀ * Um n ω))
      atTop (fun _ => Sig) := by
  let M (n : ℕ) := MeasurableSpace.comap (Zm n) inferInstance
  have hM (n : ℕ) : M n ≤ mΩ := (hZm n).comap_le
  let V (n : ℕ) (ω : Ω) := Zm n ω * Γ n
  have hUe (n : ℕ) (i : Fin n) (j : Fin (1+k)) : Measurable (fun ω => Um n ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hUm n))
  have hU2p (n : ℕ) (i : Fin n) (j : Fin (1+k)) : MemLp (fun ω => Um n ω i j) 2 P := by
    apply (memLp_two_iff_integrable_sq (hUe n i j).aestronglyMeasurable).2
    refine ((hint4 n i).add (integrable_const (1 : ℝ))).mono'
      ((hUe n i j).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Um n ω i j)), Pi.add_apply]
    let q := ∑ p, (Um n ω i p)^2
    have hq : (Um n ω i j)^2 ≤ q :=
      Finset.single_le_sum (fun p (_ : p ∈ Finset.univ) => sq_nonneg (Um n ω i p)) (Finset.mem_univ j)
    change (Um n ω i j)^2 ≤ q^2 + 1
    nlinarith [sq_nonneg (q - 1)]
  have hSigN := bekker_reduced_covariance_wlln Um hUe M hM hcondInd Sig hcov B hint4 hfourth
  let Q (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((V n ω)ᵀ * V n ω)
  let R (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((V n ω)ᵀ * Um n ω)
  have hQ : TendstoInMeasure P Q atTop (fun _ => H) := by
    refine hsignal.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    simp only [Q, V, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR : TendstoInMeasure P R atTop (fun _ => 0) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let w (n : ℕ) (ω : Ω) (i : Fin n) := V n ω i a
    have hw (n : ℕ) (i : Fin n) : Measurable[M n] (fun ω => w n ω i) := by
      change Measurable[M n] (fun ω => (Zm n ω * Γ n) i a)
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum Finset.univ (fun r _ =>
        (((measurable_pi_apply r).comp (measurable_pi_apply i)).comp
          (comap_measurable (Zm n) : Measurable[M n] (Zm n))).mul_const _)
    have hW : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i, (w n ω i)^2)
        atTop (fun _ => H a a) := by
      exact ((Ch07.tendstoInMeasure_matrix_iff_entry.1 hQ) a a).congr
        (fun n => ae_of_all _ fun ω => by simp [Q, w, Matrix.mul_apply, pow_two])
        (ae_of_all _ fun _ => rfl)
    have hR' := bekker_signal_error_wlln Um hUe hU2p M hM hcondInd hmean Sig hcov w hw (H a a) hW b
    exact hR'.congr
      (fun n => ae_of_all _ fun ω => by simp [R, w, Matrix.mul_apply])
      (ae_of_all _ fun _ => rfl)
  exact ⟨hQ, hR, hSigN⟩

set_option maxHeartbeats 450000 in
/-- ECON Theorem 12.19. Ordinary least squares under the Bekker specification. -/
theorem bekker_ols_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (ℓ : ℕ → ℕ)
    (Zm : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZm : ∀ n, Measurable (Zm n))
    (Um : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (1+k)) ℝ) (hUm : ∀ n, Measurable (Um n))
    (Γ : ∀ n : ℕ, Matrix (Fin (ℓ n)) (Fin k) ℝ) (β : Fin k → ℝ)
    (Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) (hSig : Sig.PosDef) (B : ℝ)
    (hcondInd : ∀ n : ℕ, iCondIndepFun (MeasurableSpace.comap (Zm n) inferInstance)
      (hZm n).comap_le (fun (i : Fin n) (ω : Ω) => Um n ω i) P)
    (hint4 : ∀ (n : ℕ) (i : Fin n), Integrable (fun ω => (∑ j, (Um n ω i j) ^ 2) ^ 2) P)
    (hmean : ∀ (n : ℕ) (i : Fin n) (j : Fin (1+k)),
      P[fun ω => Um n ω i j | MeasurableSpace.comap (Zm n) inferInstance] =ᵐ[P] 0)
    (hcov : ∀ (n : ℕ) (i : Fin n) (j j' : Fin (1+k)),
      P[fun ω => Um n ω i j * Um n ω i j' | MeasurableSpace.comap (Zm n) inferInstance]
        =ᵐ[P] fun _ => Sig j j')
    (hfourth : ∀ (n : ℕ) (i : Fin n),
      P[fun ω => (∑ j, (Um n ω i j) ^ 2) ^ 2 | MeasurableSpace.comap (Zm n) inferInstance]
        ≤ᵐ[P] fun _ => B)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H.PosDef)
    (hsignal : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((Γ n)ᵀ * (Zm n ω)ᵀ * Zm n ω * Γ n)) atTop (fun _ => H)) :
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => (1 : ℝ)) (fun j => -β j)
    let X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ := fun n ω =>
      Zm n ω * Γ n + (Um n ω).submatrix id (Fin.natAdd 1)
    let Y : ∀ n : ℕ, Ω → Fin n → ℝ := fun n ω => X n ω *ᵥ β + Um n ω *ᵥ γ
    let Sig22 : Matrix (Fin k) (Fin k) ℝ := Sig.submatrix (Fin.natAdd 1) (Fin.natAdd 1)
    let Sig2e : Fin k → ℝ := fun j => ∑ q, Sig (Fin.natAdd 1 j) q * γ q
    let β_ols : ℕ → Ω → Fin k → ℝ := fun n ω =>
      ((X n ω)ᵀ * X n ω)⁻¹ *ᵥ ((X n ω)ᵀ *ᵥ Y n ω)
    TendstoInMeasure P β_ols atTop (fun _ => β + (H + Sig22)⁻¹ *ᵥ Sig2e) := by
  intro γ X Y Sig22 Sig2e β_ols
  let V (n : ℕ) (ω : Ω) := Zm n ω * Γ n
  obtain ⟨hQ, hR, hSigN⟩ := bekker_reduced_form_moments ℓ Zm hZm Um hUm Γ Sig B
    hcondInd hint4 hmean hcov hfourth H hsignal
  obtain ⟨hG,hS⟩ := bekker_ols_normalized_moments V Um H Sig hQ hR hSigN
  have hJinj : Function.Injective (Fin.natAdd 1 : Fin k → Fin (1+k)) := by
    intro i j hh
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val hh)
  have hGpos : (H + Sig22).PosDef := hH.add_posSemidef (hSig.submatrix hJinj).posSemidef
  exact bekker_ols_of_normalized_moments X Um β γ hGpos hG hS

end Hansen_METRICS.Ch12

