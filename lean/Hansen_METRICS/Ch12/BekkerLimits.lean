import Hansen_METRICS.Ch12.BekkerJointMoments
import Hansen_METRICS.Ch12.LIMLReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

set_option maxHeartbeats 2600000 in
/-- ECON Theorem 12.19.
Bekker many-instrument limits. For each sample size `n` the instrument matrix
`Z_n ∈ ℝ^{n×ℓ_n}` and the reduced-form error matrix `U_n ∈ ℝ^{n×(1+k)}` (rows `u_i = (u_{1i}, u_{2i})`)
satisfy: the rows of `U_n` are independent conditionally on `σ(Z_n)`, `E[u_i | Z_n] = 0`,
`E[u_i u_i' | Z_n] = Σ ≻ 0` (12.74), `E[‖u_i‖⁴ | Z_n] ≤ B` (12.75), `ℓ_n / n → α ∈ [0, 1)` (12.76),
`P(rank Z_n = ℓ_n) → 1`, and `n⁻¹ Γ_n' Z_n' Z_n Γ_n →p H ≻ 0` (12.77). With
`X = Z_n Γ_n + U_{n,2}`, `e = U_n γ`, `γ = (1, -β')'`, `Y = X β + e`:
`β̂_ols →p β + (H + Σ₂₂)⁻¹ Σ_{2e}`, `β̂_2sls →p β + (H + α Σ₂₂)⁻¹ α Σ_{2e}`, `β̂_liml →p β`. -/
theorem theorem_12_19 {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (ℓ : ℕ → ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hℓ : Tendsto (fun n : ℕ => (ℓ n : ℝ) / n) atTop (𝓝 α))
    (Zm : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZm : ∀ n, Measurable (Zm n))
    (Um : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (1 + k)) ℝ) (hUm : ∀ n, Measurable (Um n))
    (Γ : ∀ n : ℕ, Matrix (Fin (ℓ n)) (Fin k) ℝ) (β : Fin k → ℝ)
    (Sig : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) (hSig : Sig.PosDef) (B : ℝ)
    (hcondInd : ∀ n : ℕ, iCondIndepFun (MeasurableSpace.comap (Zm n) inferInstance)
      (hZm n).comap_le (fun (i : Fin n) (ω : Ω) => Um n ω i) P)
    (hint4 : ∀ (n : ℕ) (i : Fin n), Integrable (fun ω => (∑ j, (Um n ω i j) ^ 2) ^ 2) P)
    (hmean : ∀ (n : ℕ) (i : Fin n) (j : Fin (1 + k)),
      P[fun ω => Um n ω i j | MeasurableSpace.comap (Zm n) inferInstance] =ᵐ[P] 0)
    (hcov : ∀ (n : ℕ) (i : Fin n) (j j' : Fin (1 + k)),
      P[fun ω => Um n ω i j * Um n ω i j' | MeasurableSpace.comap (Zm n) inferInstance]
        =ᵐ[P] fun _ => Sig j j')
    (hfourth : ∀ (n : ℕ) (i : Fin n),
      P[fun ω => (∑ j, (Um n ω i j) ^ 2) ^ 2 | MeasurableSpace.comap (Zm n) inferInstance]
        ≤ᵐ[P] fun _ => B)
    (hrank : Tendsto (fun n => P {ω | (Zm n ω).rank = ℓ n}) atTop (𝓝 1))
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H.PosDef)
    (hsignal : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((Γ n)ᵀ * (Zm n ω)ᵀ * Zm n ω * Γ n)) atTop (fun _ => H)) :
    let γ : Fin (1 + k) → ℝ := Fin.addCases (fun _ => (1 : ℝ)) (fun j => -β j)
    let X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ := fun n ω =>
      Zm n ω * Γ n + (Um n ω).submatrix id (Fin.natAdd 1)
    let Y : ∀ n : ℕ, Ω → Fin n → ℝ := fun n ω => X n ω *ᵥ β + Um n ω *ᵥ γ
    let Sig22 : Matrix (Fin k) (Fin k) ℝ := Sig.submatrix (Fin.natAdd 1) (Fin.natAdd 1)
    let Sig2e : Fin k → ℝ := fun j => ∑ q, Sig (Fin.natAdd 1 j) q * γ q
    let β_ols : ℕ → Ω → Fin k → ℝ := fun n ω =>
      ((X n ω)ᵀ * X n ω)⁻¹ *ᵥ ((X n ω)ᵀ *ᵥ Y n ω)
    let β_2sls : ℕ → Ω → Fin k → ℝ := fun n ω => twoSLSMat (X n ω) (Zm n ω) (Y n ω)
    let β_liml : ℕ → Ω → Fin k → ℝ := fun n ω =>
      kClassMat (limlKappaMat (Y n ω) (0 : Matrix (Fin n) (Fin 0) ℝ) (X n ω) (Zm n ω))
        (X n ω) (Zm n ω) (Y n ω)
    TendstoInMeasure P β_ols atTop (fun _ => β + (H + Sig22)⁻¹ *ᵥ Sig2e) ∧
      TendstoInMeasure P β_2sls atTop (fun _ => β + (H + α • Sig22)⁻¹ *ᵥ (α • Sig2e)) ∧
      TendstoInMeasure P β_liml atTop (fun _ => β) := by
  intro γ X Y Sig22 Sig2e β_ols β_2sls β_liml
  refine ⟨bekker_ols_limit ℓ Zm hZm Um hUm Γ β Sig hSig B hcondInd hint4 hmean hcov hfourth H hH hsignal, ?_⟩
  let d := 1 + k
  let J : Fin k → Fin d := Fin.natAdd 1
  let R : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun i =>
    Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
  let T := Rᵀ * H * R
  let A₀ := T + α • Sig
  let B₀ := (1 - α) • Sig
  let c (n : ℕ) := (n : ℝ)⁻¹
  let YX (n : ℕ) (ω : Ω) := endogMat (Y n ω) (X n ω)
  let A (n : ℕ) (ω : Ω) := c n • ((YX n ω)ᵀ * projMat (Zm n ω) * YX n ω)
  let D (n : ℕ) (ω : Ω) := c n • ((YX n ω)ᵀ * annihMat (Zm n ω) * YX n ω)
  have hYX (n : ℕ) (ω : Ω) : YX n ω = Zm n ω * Γ n * R + Um n ω :=
    ivEndog_eq_reduced_form (Zm n ω * Γ n) (Um n ω) β
  obtain ⟨hQ, hR, hS⟩ := bekker_reduced_form_moments ℓ Zm hZm Um hUm Γ Sig B
    hcondInd hint4 hmean hcov hfourth H hsignal
  have hSigSym : Sigᵀ = Sig := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSig.isHermitian.eq
  obtain ⟨hProj, hResid⟩ := bekker_projected_joint_moments Zm hZm Um hUm Γ R H Sig hSigSym hℓ
    hrank hcondInd hmean hcov B hint4 hfourth hQ hR hS
  have hA : TendstoInMeasure P A atTop (fun _ => A₀) :=
    hProj.congr (fun n => ae_of_all _ fun ω => by simp only [A, c, hYX]) (ae_of_all _ fun _ => rfl)
  have hD : TendstoInMeasure P D atTop (fun _ => B₀) :=
    hResid.congr (fun n => ae_of_all _ fun ω => by simp only [D, c, hYX]) (ae_of_all _ fun _ => rfl)
  have hRId : R.submatrix id J = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp [R, J, Matrix.one_apply, eq_comm]
  have hT : T.submatrix J J = H := by
    calc
      _ = (R.submatrix id J)ᵀ * H * (R.submatrix id J) := by
        ext i j
        simp only [T, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
      _ = H := by simp [hRId]
  have hTrail : A₀.submatrix J J = H + α • Sig22 := by
    change T.submatrix J J + α • Sig.submatrix J J = _
    rw [hT]
  have hJinj : Function.Injective J := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  have hAPos : (A₀.submatrix J J).PosDef := by
    rw [hTrail]
    exact hH.add_posSemidef ((hSig.submatrix hJinj).posSemidef.smul hα0)
  have hRγ : R *ᵥ γ = 0 := (bekker_signal_residual β).2
  have hTγ : T *ᵥ γ = 0 := by
    dsimp [T]
    rw [← Matrix.mulVec_mulVec, hRγ, Matrix.mulVec_zero]
  have hReadA : ivCoefficientFromMoments A₀ = β + (H + α • Sig22)⁻¹ *ᵥ (α • Sig2e) := by
    have hh := ivCoefficientFromMoments_eq_add A₀ β hAPos.isUnit
    change ivCoefficientFromMoments A₀ =
      β + (A₀.submatrix J J)⁻¹ *ᵥ (fun i => (A₀ *ᵥ γ) (J i)) at hh
    rw [hh, hTrail]
    congr 2
    funext i
    simp only [A₀, Matrix.add_mulVec, Matrix.smul_mulVec, hTγ, zero_add]
    rfl
  have hReadT : ivCoefficientFromMoments T = β := by
    have hh := ivCoefficientFromMoments_eq_add T β (show IsUnit (T.submatrix J J) from hT.symm ▸ hH.isUnit)
    change ivCoefficientFromMoments T =
      β + (T.submatrix J J)⁻¹ *ᵥ (fun i => (T *ᵥ γ) (J i)) at hh
    rw [hh, hTγ]
    change β + (T.submatrix J J)⁻¹ *ᵥ (0 : Fin k → ℝ) = β
    rw [Matrix.mulVec_zero, add_zero]
  have hc (n : ℕ) (hn : 1 ≤ n) : 0 < c n :=
    inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  constructor
  · have h := tendstoInMeasure_comp_continuousAt_const
      (continuousAt_ivCoefficientFromMoments hAPos.isUnit) hA
    refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun ω => ?_⟩)
      (ae_of_all _ fun _ => hReadA)
    exact (twoSLSMat_eq_joint_projection (X n ω) (Zm n ω) (Y n ω) (hc n hn).ne').symm
  · let μ₀ := α / (1 - α)
    let μ (n : ℕ) (ω : Ω) := positiveIVRayleigh (A n ω) (D n ω)
    have hBPos : B₀.PosDef := hSig.smul (sub_pos.mpr hα1)
    have hBValue : positiveIVRayleigh A₀ B₀ = μ₀ := by
      calc
        _ = minimumIVRayleigh A₀ B₀ := (minimumIVRayleigh_eq_positive_denominator A₀ B₀ hBPos).symm
        _ = _ := bekker_population_rayleigh R hH.posSemidef hSig hα1 (bekker_signal_residual β).1 hRγ
    have hd : 0 < d := by dsimp [d]; omega
    have hMu : TendstoInMeasure P μ atTop (fun _ => μ₀) :=
      (tendstoInMeasure_comp_continuousAt_const
        (continuousAt_positiveIVRayleigh hd A₀ B₀ hBPos)
        (tendstoInMeasure_prodMk_const hA hD)).congr
          (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => hBValue)
    have hAdjValue : A₀ - μ₀ • B₀ = T := bekker_adjusted_bread T Sig hα1
    let E := Matrix (Fin d) (Fin d) ℝ × (ℝ × Matrix (Fin d) (Fin d) ℝ)
    let adjust (p : E) := p.1 - p.2.1 • p.2.2
    have hAdjC : Continuous adjust := continuous_fst.sub
      ((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd))
    have hAdj : TendstoInMeasure P (fun n ω => A n ω - μ n ω • D n ω) atTop (fun _ => T) :=
      (tendstoInMeasure_comp_continuousAt_const hAdjC.continuousAt
        (tendstoInMeasure_prodMk_const hA (tendstoInMeasure_prodMk_const hMu hD))).congr
      (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => hAdjValue)
    have hTPos : (T.submatrix J J).PosDef := hT.symm ▸ hH
    have h := tendstoInMeasure_comp_continuousAt_const
      (continuousAt_ivCoefficientFromMoments hTPos.isUnit) hAdj
    refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun ω => ?_⟩)
      (ae_of_all _ fun _ => hReadT)
    have hμeq : limlMuMat (Y n ω) (0 : Matrix (Fin n) (Fin 0) ℝ) (X n ω) (Zm n ω) = μ n ω :=
      limlMuMat_eq_joint_moments (X n ω) (Zm n ω) (Y n ω) (hc n hn)
    change ivCoefficientFromMoments (A n ω - μ n ω • D n ω) = β_liml n ω
    unfold β_liml limlKappaMat
    rw [hμeq]
    exact (kClassMat_eq_joint_moments (X n ω) (Zm n ω) (Y n ω) (μ n ω) (hc n hn).ne').symm

end Hansen_METRICS.Ch12
