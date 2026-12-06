import Hansen_METRICS.Ch12.WeakIVLIMLMap
import Hansen_METRICS.Ch12.WeakIVSeparation
import Hansen_METRICS.Ch12.WeakIVOLS
import Hansen_METRICS.Ch12.BekkerMoments

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

local instance {a b : ℕ} : BorelSpace (Matrix (Fin a) (Fin b) ℝ) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → ℝ))

local instance {a b : ℕ} : SecondCountableTopology (Matrix (Fin a) (Fin b) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → ℝ))

private theorem weakIV_liml_population_readout {k ℓ : ℕ}
    (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ) (C : Matrix (Fin ℓ) (Fin k) ℝ)
    (Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) (β : EuclideanSpace ℝ (Fin k))
    (Ξ : Matrix (Fin ℓ) (Fin (1+k)) ℝ) (μ : ℝ) :
    let J : Fin k → Fin (1+k) := Fin.natAdd 1
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    let R : Matrix (Fin k) (Fin (1+k)) ℝ := Matrix.of fun i =>
      Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
    let V := Q * C * R + Ξ
    let G := Vᵀ * Q⁻¹ * V - μ • Sig
    let A := Q * C + Ξ.submatrix id J
    IsUnit (G.submatrix J J) →
    (WithLp.toLp 2 (ivCoefficientFromMoments G) : EuclideanSpace ℝ (Fin k)) - β =
      WithLp.toLp 2 ((Aᵀ * Q⁻¹ * A - μ • Sig.submatrix J J)⁻¹ *ᵥ
        ((Aᵀ * Q⁻¹) *ᵥ (Ξ *ᵥ γ) - μ • (fun i => (Sig *ᵥ γ) (J i)))) := by
  intro J γ R V G A hG
  have hA : V.submatrix id J = A := by
    ext i j
    simp [V, A, R, J, Matrix.mul_apply, mul_ite]
  have hGram : (Vᵀ * Q⁻¹ * V).submatrix J J = Aᵀ * Q⁻¹ * A := by
    rw [← hA]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
  have hSub : G.submatrix J J = Aᵀ * Q⁻¹ * A - μ • Sig.submatrix J J := by
    change (Vᵀ * Q⁻¹ * V).submatrix J J - μ • Sig.submatrix J J = _
    rw [hGram]
  have hVγ : V *ᵥ γ = Ξ *ᵥ γ := by
    have hR : R *ᵥ γ = 0 := (bekker_signal_residual β.ofLp).2
    simp only [V, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero, zero_add]
  have hScore (i : Fin k) : (G *ᵥ γ) (J i) =
      ((Aᵀ * Q⁻¹) *ᵥ (Ξ *ᵥ γ) - μ • (fun j => (Sig *ᵥ γ) (J j))) i := by
    have hCross : ((Vᵀ * Q⁻¹) *ᵥ (Ξ *ᵥ γ)) (J i) = ((Aᵀ * Q⁻¹) *ᵥ (Ξ *ᵥ γ)) i := by
      rw [← hA]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
    simp only [← Matrix.mulVec_mulVec] at hCross
    simp only [G, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, ← Matrix.mulVec_mulVec, hVγ, hCross]
  rw [ivCoefficientFromMoments_eq_add G β.ofLp hG]
  change (WithLp.toLp 2 (β.ofLp + (G.submatrix J J)⁻¹ *ᵥ (fun i => (G *ᵥ γ) (J i))) :
    EuclideanSpace ℝ (Fin k)) - β = _
  rw [hSub, funext hScore]
  apply PiLp.ext
  intro i
  change β i + _ - β i = _
  exact add_sub_cancel_left _ _

set_option maxHeartbeats 1200000 in
private theorem weakIV_liml_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} (hk : 0 < k) (horder : k ≤ ℓ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k))} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (u i ω, Z i ω)) (fun ω => (u 0 ω, Z 0 ω)) P P)
    (hu2 : MemLp (u 0) 2 P) (hZ2 : MemLp (Z 0) 2 P)
    (hZu : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖u 0 ω‖ ^ 2) P)
    (hexog : popCrossMat P (Z 0) (u 0) = 0)
    (hQ : (popCrossMat P (Z 0) (Z 0)).PosDef) (hSig : (popCrossMat P (u 0) (u 0)).PosDef)
    (hS : (weakIVScoreCovariance P (u 0) (Z 0)).PosDef)
    (C : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k))
    {ξ : Ω' → EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)}
    (hξ : HasLaw ξ (multivariateGaussian 0 (weakIVScoreCovariance P (u 0) (Z 0))) P') :
    let X (n i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i ω).ofLp) +
        WithLp.toLp 2 (fun j => u i ω (Fin.natAdd 1 j))
    let Y (n i : ℕ) (ω : Ω) : ℝ := ⟪X n i ω, β⟫ + (u i ω (Fin.castAdd k (0 : Fin 1)) -
      ⟪(WithLp.toLp 2 (fun j => u i ω (Fin.natAdd 1 j)) : EuclideanSpace ℝ (Fin k)), β⟫)
    let estimator (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
      let Xm : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X n i.1 ω a
      let Zm : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i b => Z i.1 ω b
      let y : Fin n → ℝ := fun i => Y n i.1 ω
      WithLp.toLp 2 (kClassMat (limlKappaMat y (0 : Matrix (Fin n) (Fin 0) ℝ) Xm Zm) Xm Zm y)
    let Q := popCrossMat P (Z 0) (Z 0)
    let Sig := popCrossMat P (u 0) (u 0)
    let J : Fin k → Fin (1+k) := Fin.natAdd 1
    let R : Matrix (Fin k) (Fin (1+k)) ℝ := Matrix.of fun i =>
      Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    TendstoInDistribution (fun n ω => estimator n ω - β) atTop
      (fun ω' =>
        let Ξ := weakIVXi (ξ ω')
        let V := Q * C * R + Ξ
        let D := Vᵀ * Q⁻¹ * V
        let μ := minimumIVRayleigh D Sig
        let A := Q * C + Ξ.submatrix id J
        WithLp.toLp 2 ((Aᵀ * Q⁻¹ * A - μ • Sig.submatrix J J)⁻¹ *ᵥ
          ((Aᵀ * Q⁻¹) *ᵥ (Ξ *ᵥ γ) - μ • (fun i => (Sig *ᵥ γ) (J i))))) (fun _ => P) P' := by
  intro X Y estimator Q Sig J R γ
  let L := C * R
  let VSpace := EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)
  have hInputBorel : BorelSpace (WeakIVInput (1+k) ℓ) :=
    inferInstanceAs (BorelSpace (VSpace ×
      ((Fin ℓ → Fin ℓ → ℝ) × ((Fin (1+k) → Fin (1+k) → ℝ) × ℝ))))
  have hInputCountable : SecondCountableTopology (WeakIVInput (1+k) ℓ) :=
    inferInstanceAs (SecondCountableTopology (VSpace ×
      ((Fin ℓ → Fin ℓ → ℝ) × ((Fin (1+k) → Fin (1+k) → ℝ) × ℝ))))
  let input (x : VSpace) : WeakIVInput (1+k) ℓ := (x,Q,Sig,0)
  let G (x : VSpace) := weakIVAdjusted L (input x)
  have hG (x : VSpace) :
      G x = (Q * C * R + weakIVXi x)ᵀ * Q⁻¹ * (Q * C * R + weakIVXi x) -
        minimumIVRayleigh ((Q * C * R + weakIVXi x)ᵀ * Q⁻¹ * (Q * C * R + weakIVXi x)) Sig • Sig := by
    simpa only [L, Matrix.mul_assoc] using (weakIVAdjusted_at_limit L Q Sig hSig x)
  have hEvent : MeasurableSet {x : VSpace | IsUnit ((G x).submatrix J J)} := by
    have hInput : Measurable input := measurable_id.prodMk measurable_const
    have hDet : Measurable (fun x : VSpace => ((G x).submatrix J J).det) :=
      (continuous_id.matrix_submatrix J J).matrix_det.measurable.comp
        ((measurable_weakIVAdjusted L).comp hInput)
    rw [show {x : VSpace | IsUnit ((G x).submatrix J J)} =
        {x : VSpace | ((G x).submatrix J J).det = 0}ᶜ from by
      ext x
      exact (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun hDet measurable_const).compl
  have hUnit : ∀ᵐ ω' ∂P', IsUnit ((G (ξ ω')).submatrix J J) := by
    apply (ae_map_iff hξ.aemeasurable hEvent).1
    rw [hξ.map_eq]
    filter_upwards [ae_weakIV_adjusted_bread_posDef hk horder hQ.inv hSig hS (Q * C * R)] with x hx
    rw [hG]
    exact hx.isUnit
  have hCont : ∀ᵐ ω' ∂P', ContinuousAt (weakIVLIMLDeviation L β) (input (ξ ω')) := by
    filter_upwards [hUnit] with ω' h
    exact continuousAt_weakIVLIMLDeviation L β Q Sig hQ hSig (ξ ω') h
  have hJoint := weakIVInput_limit hindep hident hu2 hZ2 hZu hexog hS.posSemidef hξ
  have hMapped := @tendstoInDistribution_comp_of_ae_continuousAt
    ℕ atTop _ (fun _ => Ω) _ Ω' _ (WeakIVInput (1+k) ℓ) (EuclideanSpace ℝ (Fin k))
    _ _ hInputBorel hInputCountable _ _ _ (fun _ => P) _ P' _ _ _ _
    hJoint (measurable_weakIVLIMLDeviation L β) hCont
  refine hMapped.congr (fun n => ae_of_all _ fun ω => ?_) ?_
  · exact congrArg (fun b : Fin k → ℝ =>
      (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin k)) - β)
      (weakIV_liml_sample_readout u Z C β n ω).symm
  · filter_upwards [hUnit] with ω' hu
    change (WithLp.toLp 2 (ivCoefficientFromMoments (G (ξ ω'))) : EuclideanSpace ℝ (Fin k)) - β = _
    rw [hG] at hu ⊢
    exact weakIV_liml_population_readout Q C Sig β (weakIVXi (ξ ω'))
      (minimumIVRayleigh _ Sig) hu

/-- ECON Theorem 12.18.
Staiger-Stock weak-instrument limits. The reduced-form errors
`u_i = (u_{1i}, u_{2i}) ∈ ℝ^{1+k}` and instruments `Z_i ∈ ℝ^ℓ` are i.i.d. with `E[Z u'] = 0`,
`E‖Z‖²‖u‖² < ∞`, `Q_Z = E[Z Z'] ≻ 0`, `Σ = E[u u'] ≻ 0` and `E[u u' ⊗ Z Z'] ≻ 0`. The observables
form the triangular array (12.71): `X_{ni} = n^{-1/2} C' Z_i + u_{2i}`, `Y_{ni} = X_{ni}' β + e_i`,
`e_i = γ' u_i`, `γ = (1, -β')'`. Then `β̂_ols - β →p Σ₂₂⁻¹ Σ_{2e}`, and for any
`vec ξ ~ N(0, E[u u' ⊗ Z Z'])`, with `ξ_e = ξ γ`, `A = Q_Z C + ξ₂`,
`D = (Q_Z C β̄ + ξ)' Q_Z⁻¹ (Q_Z C β̄ + ξ)` and `μ* = min_γ γ' D γ / γ' Σ γ`:
`β̂_2sls - β →d (A' Q_Z⁻¹ A)⁻¹ A' Q_Z⁻¹ ξ_e` (12.72) and
`β̂_liml - β →d (A' Q_Z⁻¹ A - μ* Σ₂₂)⁻¹ (A' Q_Z⁻¹ ξ_e - μ* Σ_{2e})`. -/
theorem theorem_12_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} (hk : 0 < k) (horder : k ≤ ℓ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin (1 + k))} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (u i ω, Z i ω)) (fun ω => (u 0 ω, Z 0 ω)) P P)
    (hu2 : MemLp (u 0) 2 P) (hZ2 : MemLp (Z 0) 2 P)
    (hZu : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖u 0 ω‖ ^ 2) P)
    (hexog : popCrossMat P (Z 0) (u 0) = 0)
    (hQZ : (popCrossMat P (Z 0) (Z 0)).PosDef)
    (hSig : (popCrossMat P (u 0) (u 0)).PosDef)
    (hΩξ : (Matrix.of fun (p q : Fin (1 + k) × Fin ℓ) =>
      ∫ ω, u 0 ω p.1 * u 0 ω q.1 * (Z 0 ω p.2 * Z 0 ω q.2) ∂P).PosDef)
    (C : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    let u₁ : ℕ → Ω → ℝ := fun i ω => u i ω (Fin.castAdd k (0 : Fin 1))
    let u₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
      fun i ω => WithLp.toLp 2 fun j => u i ω (Fin.natAdd 1 j)
    let e : ℕ → Ω → ℝ := fun i ω => u₁ i ω - ⟪u₂ i ω, β⟫
    let X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n i ω =>
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i ω).ofLp) + u₂ i ω
    let Y : ℕ → ℕ → Ω → ℝ := fun n i ω => ⟪X n i ω, β⟫ + e i ω
    let QZ := popCrossMat P (Z 0) (Z 0)
    let Sig := popCrossMat P (u 0) (u 0)
    let Sig22 : Matrix (Fin k) (Fin k) ℝ := Sig.submatrix (Fin.natAdd 1) (Fin.natAdd 1)
    let γ : Fin (1 + k) → ℝ := Fin.addCases (fun _ => (1 : ℝ)) (fun j => -β j)
    let Sig2e : Fin k → ℝ := fun j => ∑ q, Sig (Fin.natAdd 1 j) q * γ q
    let βbar : Matrix (Fin k) (Fin (1 + k)) ℝ :=
      Matrix.of fun j q => Fin.addCases (fun _ => β j) (fun j' => if j' = j then (1 : ℝ) else 0) q
    let Ωξ : Matrix (Fin (1 + k) × Fin ℓ) (Fin (1 + k) × Fin ℓ) ℝ :=
      Matrix.of fun p q => ∫ ω, u 0 ω p.1 * u 0 ω q.1 * (Z 0 ω p.2 * Z 0 ω q.2) ∂P
    let β_ols : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
      WithLp.toLp 2 ((sampleCrossMat (X n) (X n) n ω)⁻¹ *ᵥ (Ch07.sampleCross (X n) (Y n) n ω).ofLp)
    let β_2sls : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω => twoSLSEstimator (Y n) (X n) Z n ω
    let β_liml : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
      let Xm : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X n i.1 ω a
      let Zm : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i b => Z i.1 ω b
      let Ym : Fin n → ℝ := fun i => Y n i.1 ω
      WithLp.toLp 2 (kClassMat (limlKappaMat Ym (0 : Matrix (Fin n) (Fin 0) ℝ) Xm Zm) Xm Zm Ym)
    TendstoInMeasure P (fun n ω => β_ols n ω - β) atTop
        (fun _ => WithLp.toLp 2 (Sig22⁻¹ *ᵥ Sig2e)) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {ξ : Ω' → EuclideanSpace ℝ (Fin (1 + k) × Fin ℓ)},
        HasLaw ξ (multivariateGaussian 0 Ωξ) P' →
        let Ξ : Ω' → Matrix (Fin ℓ) (Fin (1 + k)) ℝ := fun ω' => Matrix.of fun a j => ξ ω' (j, a)
        let ξ₂ : Ω' → Matrix (Fin ℓ) (Fin k) ℝ := fun ω' => (Ξ ω').submatrix id (Fin.natAdd 1)
        let ξe : Ω' → Fin ℓ → ℝ := fun ω' => Ξ ω' *ᵥ γ
        let A : Ω' → Matrix (Fin ℓ) (Fin k) ℝ := fun ω' => QZ * C + ξ₂ ω'
        let D : Ω' → Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ := fun ω' =>
          (QZ * C * βbar + Ξ ω')ᵀ * QZ⁻¹ * (QZ * C * βbar + Ξ ω')
        let μstar : Ω' → ℝ := fun ω' => sInf {r : ℝ | ∃ g : Fin (1 + k) → ℝ, g ≠ 0 ∧
          r = (g ⬝ᵥ (D ω' *ᵥ g)) / (g ⬝ᵥ (Sig *ᵥ g))}
        TendstoInDistribution (fun n ω => β_2sls n ω - β) atTop
            (fun ω' => WithLp.toLp 2
              (((A ω')ᵀ * QZ⁻¹ * A ω')⁻¹ *ᵥ (((A ω')ᵀ * QZ⁻¹) *ᵥ ξe ω')))
            (fun _ => P) P' ∧
          TendstoInDistribution (fun n ω => β_liml n ω - β) atTop
            (fun ω' => WithLp.toLp 2
              (((A ω')ᵀ * QZ⁻¹ * A ω' - μstar ω' • Sig22)⁻¹ *ᵥ
                (((A ω')ᵀ * QZ⁻¹) *ᵥ ξe ω' - μstar ω' • Sig2e)))
            (fun _ => P) P' := by
  refine ⟨weakIV_ols_limit hindep hident hu2 hZ2 hSig C β, ?_⟩
  intro Ω' mΩ' P' hProb ξ hξ
  refine ⟨weakIV_2sls_limit horder hindep hident hZ2 hZu hexog hQZ hΩξ C β hξ, ?_⟩
  exact weakIV_liml_limit hk horder hindep hident hu2 hZ2 hZu hexog hQZ hSig hΩξ C β hξ


end Hansen_METRICS.Ch12
