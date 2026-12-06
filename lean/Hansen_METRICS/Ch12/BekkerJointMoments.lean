import Hansen_METRICS.Ch12.BekkerOLS
import Hansen_METRICS.Ch12.BekkerProjectedMoments

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal ProbabilityTheory Topology Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12
open Hansen_PSE.Common

private theorem tendstoInMeasure_congr_good_samples {Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] {P : Measure Ω}
    {f g : ℕ → Ω → E} {x : E} (h : TendstoInMeasure P f atTop (fun _ => x))
    {bad : ℕ → Set Ω} (hb : Tendsto (fun n => P (bad n)) atTop (𝓝 0))
    (heq : ∀ n ω, ω ∉ bad n → f n ω = g n ω) :
    TendstoInMeasure P g atTop (fun _ => x) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  have hh := (h ε hε).add hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hh) (fun _ => zero_le) fun n => ?_
  refine (measure_mono (show {ω | ε ≤ ‖g n ω - x‖} ⊆
    {ω | ε ≤ ‖f n ω - x‖} ∪ bad n from ?_)).trans (measure_union_le _ _)
  intro ω hω
  by_cases hw : ω ∈ bad n
  · exact Or.inr hw
  · apply Or.inl
    change ε ≤ ‖f n ω - x‖
    rwa [heq n ω hw]

private theorem reduced_joint_moment_identity {n k d : ℕ}
    (V : Matrix (Fin n) (Fin k) ℝ) (U : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hWt : Wᵀ = W) (hWV : W * V = V) (c : ℝ) :
    c • ((V * R + U)ᵀ * W * (V * R + U)) =
      Rᵀ * (c • (Vᵀ * V)) * R + Rᵀ * (c • (Vᵀ * U)) +
        (c • (Vᵀ * U))ᵀ * R + c • (Uᵀ * W * U) := by
  have hVW : Vᵀ * W = Vᵀ := by
    simpa only [Matrix.transpose_mul, hWt] using congrArg Matrix.transpose hWV
  have h1 : (Rᵀ * Vᵀ) * (V * R) = Rᵀ * (Vᵀ * V) * R := by
    simp only [Matrix.mul_assoc]
  have h2 : (Rᵀ * Vᵀ) * (W * U) = Rᵀ * (Vᵀ * U) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ W, hVW]
  have h3 : Uᵀ * (V * R) = (Vᵀ * U)ᵀ * R := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h4 : Uᵀ * (W * U) = Uᵀ * W * U := (Matrix.mul_assoc _ _ _).symm
  rw [Matrix.mul_assoc, Matrix.mul_add W, ← Matrix.mul_assoc W V R, hWV,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, h1, h2, h3, h4]
  simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  abel

private theorem reduced_joint_moments_of_components {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k d : ℕ}
    (V : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ)
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ n ω, (W n ω)ᵀ = W n ω)
    {bad : ℕ → Set Ω} (hb : Tendsto (fun n => P (bad n)) atTop (𝓝 0))
    (hFix : ∀ n ω, ω ∉ bad n → W n ω * V n ω = V n ω)
    (H : Matrix (Fin k) (Fin k) ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (hQ : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((V n ω)ᵀ * V n ω))
      atTop (fun _ => H))
    (hR : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((V n ω)ᵀ * U n ω))
      atTop (fun _ => 0))
    (hS : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((U n ω)ᵀ * W n ω * U n ω))
      atTop (fun _ => S)) :
    let J (n : ℕ) (ω : Ω) := V n ω * R + U n ω
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((J n ω)ᵀ * W n ω * J n ω))
      atTop (fun _ => Rᵀ * H * R + S) := by
  intro J
  let pair := tendstoInMeasure_prodMk_const hR hS
  let triple := tendstoInMeasure_prodMk_const hQ pair
  let E := Matrix (Fin k) (Fin k) ℝ ×
    (Matrix (Fin k) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)
  let A (t : E) := Rᵀ * t.1 * R + Rᵀ * t.2.1 + t.2.1ᵀ * R + t.2.2
  have hA : Continuous A :=
    ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).add
      (continuous_const.matrix_mul (continuous_fst.comp continuous_snd))).add
      ((continuous_fst.comp continuous_snd).matrix_transpose.matrix_mul continuous_const)).add
      (continuous_snd.comp continuous_snd)
  have h := tendstoInMeasure_comp_continuousAt_const (h := A) hA.continuousAt triple
  refine tendstoInMeasure_congr_good_samples (h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_) hb
    (fun n ω hω => ?_)
  · exact ae_of_all _ fun _ => by simp [A]
  · exact (reduced_joint_moment_identity (V n ω) (U n ω) R (W n ω) (hW n ω)
      (hFix n ω hω) (n : ℝ)⁻¹).symm

/-- ECON Theorem 12.19. The reduced-form joint moments projected onto the
instruments and residualized against them have the stated matrix limits. -/
theorem bekker_projected_joint_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k d : ℕ} {ℓ : ℕ → ℕ} {α : ℝ}
    (Z : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZ : ∀ n, Measurable (Z n))
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ) (hU : ∀ n, Measurable (U n))
    (Γ : ∀ n : ℕ, Matrix (Fin (ℓ n)) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (hSigSym : Sigᵀ = Sig)
    (hℓ : Tendsto (fun n : ℕ => (ℓ n : ℝ) / n) atTop (𝓝 α))
    (hRank : Tendsto (fun n => P {ω | (Z n ω).rank = ℓ n}) atTop (𝓝 1))
    (hInd : ∀ n, iCondIndepFun (MeasurableSpace.comap (Z n) inferInstance)
      (hZ n).comap_le (fun i ω => U n ω i) P)
    (h0 : ∀ n i j, P[fun ω => U n ω i j | MeasurableSpace.comap (Z n) inferInstance] =ᵐ[P] 0)
    (hSig : ∀ n i a b, P[fun ω => U n ω i a * U n ω i b | MeasurableSpace.comap (Z n) inferInstance]
      =ᵐ[P] fun _ => Sig a b)
    (B : ℝ) (hI4 : ∀ n i, Integrable (fun ω => (∑ j, (U n ω i j)^2)^2) P)
    (h4 : ∀ n i, P[fun ω => (∑ j, (U n ω i j)^2)^2 | MeasurableSpace.comap (Z n) inferInstance]
      ≤ᵐ[P] fun _ => B)
    (hQ : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ •
      ((Z n ω * Γ n)ᵀ * (Z n ω * Γ n))) atTop (fun _ => H))
    (hR : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ •
      ((Z n ω * Γ n)ᵀ * U n ω)) atTop (fun _ => 0))
    (hS : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((U n ω)ᵀ * U n ω))
      atTop (fun _ => Sig)) :
    let J (n : ℕ) (ω : Ω) := Z n ω * Γ n * R + U n ω
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((J n ω)ᵀ * projMat (Z n ω) * J n ω))
      atTop (fun _ => Rᵀ * H * R + α • Sig) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((J n ω)ᵀ * annihMat (Z n ω) * J n ω))
      atTop (fun _ => (1 - α) • Sig) := by
  intro J
  let V (n : ℕ) (ω : Ω) := Z n ω * Γ n
  let W (n : ℕ) (ω : Ω) := projMat (Z n ω)
  have hBad := bekker_proj_bad_rank_tendsto Z hZ hRank
  have hWS := bekker_projected_covariance_wlln Z hZ hℓ hRank U hU hInd h0 Sig hSigSym hSig B hI4 h4
  have hProj := reduced_joint_moments_of_components V U R W
    (fun n ω => (bekker_proj_transpose_idempotent (Z n ω)).1) hBad
    (fun n ω hω => (bekker_proj_trace_fix_signal (Z n ω) (by simpa using hω) (Γ n)).2)
    H (α • Sig) hQ hR hWS
  have hAll := reduced_joint_moments_of_components V U R (fun n _ => (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun _ _ => transpose_one) (bad := fun _ => ∅) (by simp)
    (fun _ _ _ => Matrix.one_mul _) H Sig hQ hR
    (by simpa only [Matrix.mul_one] using hS)
  refine ⟨hProj, ?_⟩
  let L := Matrix (Fin d) (Fin d) ℝ
  have hSub : Continuous (fun t : L × L => t.1 - t.2) := continuous_fst.sub continuous_snd
  have h := tendstoInMeasure_comp_continuousAt_const hSub.continuousAt
    (tendstoInMeasure_prodMk_const hAll hProj)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => ?_)
  · simp only [annihMat, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, smul_sub]
    rfl
  · rw [add_sub_add_left_eq_sub, sub_smul, one_smul]

end Hansen_METRICS.Ch12
