import Hansen_METRICS.Ch17.Dummies
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov
import Mathlib.Tactic

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Hansen_METRICS.Ch17

private theorem expect_mulVec {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {Q : Measure (Fin n → ℝ)} (hL : ∀ i : Fin n, Integrable (fun e => e i) Q)
    (a : Fin k) :
    (∫ e, (A *ᵥ e) a ∂Q) = ∑ i : Fin n, A a i * ∫ e, e i ∂Q := by
  change (∫ e, ∑ i : Fin n, A a i * e i ∂Q) = _
  rw [integral_finsetSum _ fun i _ => (hL i).const_mul _]
  simp_rw [integral_const_mul]

private theorem mulVec_memLp {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {Q : Measure (Fin n → ℝ)} (hL : ∀ i : Fin n, MemLp (fun e => e i) 2 Q)
    (a : Fin k) : MemLp (fun e => (A *ᵥ e) a) 2 Q :=
  memLp_finsetSum Finset.univ fun i _ => (hL i).const_mul (A a i)

/-- ECON Result (17.9 conditional unbiasedness and variance of fixed effects estimator).
The finite-sample estimator conditions on the full design. The within
transform removes every value of the individual effects, and the covariance
is the sandwich of the conditional idiosyncratic error covariance. -/
theorem result_17_9_conditional_unbiasedness_variance_fixed {n N k : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ j, 0 < panelCount unit j)
    (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ)
    (u : (Fin n → ℝ) → (Fin N → ℝ))
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL : ∀ i : Fin n, MemLp (fun e => e i) 2 Q)
    (hMean : ∀ i, (∫ e, e i ∂Q) = 0)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hCov : ∀ i j, cov[fun e => e i, fun e => e j; Q] = S i j)
    (hRank : ((panelWithin unit * X)ᵀ * (panelWithin unit * X)).PosDef) :
    let D := panelDummies unit
    let M := panelWithin unit
    let Xt := M * X
    let βhat := fun e => Ch03.olsCoef Xt (M *ᵥ (X *ᵥ β + D *ᵥ (u e) + e))
    let G := (Xtᵀ * Xt)⁻¹
    (∫ e, βhat e ∂Q) = β ∧
      Ch02.covMat Q βhat = G * (Xtᵀ * S * Xt) * G ∧
      (∀ v : ℝ, S = v • (1 : Matrix (Fin n) (Fin n) ℝ) → Ch02.covMat Q βhat = v • G) := by
  intro D M Xt βhat G
  have hD : (Dᵀ * D).PosDef := by
    dsimp [D]
    rw [panelDummies_gram, Matrix.posDef_diagonal_iff]
    exact hCount
  have hM : Ch03.annih D = M := annih_panelDummies unit hCount
  have hMs := Ch03.annih_transpose D
  rw [hM] at hMs
  have hMi := Ch03.annih_idempotent hD
  rw [hM] at hMi
  have hMD := Ch03.annih_mul_self_design hD
  rw [hM] at hMD
  have hGsym : Gᵀ = G := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hRank.inv.isHermitian
  have hGdet := (Matrix.isUnit_iff_isUnit_det _).mp hRank.isUnit
  let A := G * Xtᵀ
  have hA (e : Fin n → ℝ) : βhat e = β + A *ᵥ e := by
    have hMX : Xtᵀ * M = Xtᵀ := by
      dsimp [Xt]
      rw [transpose_mul, hMs, Matrix.mul_assoc, hMi]
    dsimp only [βhat, Ch03.olsCoef, A]
    change (G *ᵥ (Xtᵀ *ᵥ (M *ᵥ (X *ᵥ β + D *ᵥ (u e) + e)))) = _
    have hMy : M *ᵥ (X *ᵥ β + D *ᵥ u e + e) = Xt *ᵥ β + M *ᵥ e := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec β M X,
        Matrix.mulVec_mulVec (u e) M D, hMD, Matrix.zero_mulVec, add_zero]
    rw [hMy, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec β Xtᵀ Xt,
      Matrix.mulVec_mulVec β G (Xtᵀ * Xt), Matrix.nonsing_inv_mul _ hGdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec e Xtᵀ M, hMX, Matrix.mulVec_mulVec e G Xtᵀ]
  have hL' (a : Fin k) : MemLp (fun e => βhat e a) 2 Q := by
    simp only [hA, Pi.add_apply]
    exact (memLp_const (β a)).add (mulVec_memLp A hL a)
  have hMean' : (∫ e, βhat e ∂Q) = β := by
    ext a
    rw [MeasureTheory.eval_integral (fun j => (hL' j).integrable one_le_two)]
    simp only [hA, Pi.add_apply]
    rw [integral_add (integrable_const _) ((mulVec_memLp A hL a).integrable one_le_two),
      expect_mulVec A (fun i => (hL i).integrable one_le_two)]
    simp [hMean]
  have hCov' : Ch02.covMat Q βhat = G * (Xtᵀ * S * Xt) * G := by
    have hB : A * S * Aᵀ = G * (Xtᵀ * S * Xt) * G := by
      change (G * Xtᵀ) * S * (G * Xtᵀ)ᵀ = G * (Xtᵀ * S * Xt) * G
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGsym, Matrix.mul_assoc]
    rw [← hB]
    ext a b
    simp only [Ch02.covMat, Matrix.of_apply, hA, Pi.add_apply]
    rw [covariance_const_add_left ((mulVec_memLp A hL a).integrable one_le_two),
      covariance_const_add_right ((mulVec_memLp A hL b).integrable one_le_two)]
    exact Ch04.result_4_6_covariance_linear_transformation A hL hCov a b
  refine ⟨hMean', hCov', fun v hv => ?_⟩
  rw [hCov', hv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hinv : G * (Xtᵀ * Xt) = 1 := Matrix.nonsing_inv_mul _ hGdet
  rw [hinv, Matrix.one_mul]

/-- ECON Result (17.12 unbiasedness of fixed effects error variance estimator).
Under conditional homoskedasticity the within residual sum of squares has
expectation equal to the idiosyncratic variance times the residual degrees
of freedom. The full dummy regression gives the same residual. -/
theorem result_17_12_unbiasedness_fixed_effects_error {n N k : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ j, 0 < panelCount unit j)
    (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ)
    (u : (Fin n → ℝ) → (Fin N → ℝ))
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL : ∀ i : Fin n, MemLp (fun e => e i) 2 Q)
    (hMean : ∀ i, (∫ e, e i ∂Q) = 0)
    (sigma2 : ℝ) (hCov : ∀ i j,
      cov[fun e : Fin n → ℝ => e i, fun e => e j; Q] =
        (sigma2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    (hRank : ((panelWithin unit * X)ᵀ * (panelWithin unit * X)).PosDef)
    (hdf : 0 < (n : ℝ) - N - k) :
    let D := panelDummies unit
    let M := panelWithin unit
    let Xt := M * X
    let Y := fun e => X *ᵥ β + D *ᵥ (u e) + e
    let r := fun e => Ch03.olsResid Xt (M *ᵥ Y e)
    (∫ e, (∑ i : Fin n, (r e i) ^ 2) / ((n : ℝ) - N - k) ∂Q) = sigma2 := by
  intro D M Xt Y r
  let Z := Matrix.fromCols D X
  let A := Ch03.annih Z
  have hD : (Dᵀ * D).PosDef := by
    dsimp [D]
    rw [panelDummies_gram, Matrix.posDef_diagonal_iff]
    exact hCount
  have hM : Ch03.annih D = M := annih_panelDummies unit hCount
  have hXt : Xtᵀ * Xt = Xᵀ * Ch03.annih D * X := by
    dsimp only [Xt]
    rw [← hM, transpose_mul, Ch03.annih_transpose, Matrix.mul_assoc _ _ (_ * _),
      ← Matrix.mul_assoc (Ch03.annih D), Ch03.annih_idempotent hD, Matrix.mul_assoc]
  have hZ : (Zᵀ * Z).PosDef :=
    (Ch03.posDef_fromCols_iff D X).mpr ⟨hD, hXt ▸ hRank⟩
  have hAZ := Ch03.annih_mul_self_design hZ
  have hRes (e : Fin n → ℝ) : r e = A *ᵥ e := by
    have hY : Y e = Z *ᵥ Sum.elim (u e) β + e := by
      dsimp [Y, Z]
      rw [Matrix.fromCols_mulVec_sumElim, add_comm (D *ᵥ (u e))]
    have h := (theorem_17_1 unit hCount X (Y e) hRank).2
    change Y e - Z *ᵥ Ch03.olsCoef Z (Y e) = r e at h
    rw [← h]
    change Ch03.olsResid Z (Y e) = _
    rw [← Ch03.annih_mulVec, hY, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec,
      zero_add]
  have hSecond (i : Fin n) :
      (∫ e, ((A *ᵥ e) i) ^ 2 ∂Q) = sigma2 * A i i := by
    have hMean0 : (∫ e, (A *ᵥ e) i ∂Q) = 0 := by
      rw [expect_mulVec A (fun i => (hL i).integrable one_le_two)]
      simp [hMean]
    have hAi := mulVec_memLp A hL i
    have hRaw := Ch04.result_4_6_covariance_linear_transformation A hL hCov i i
    rw [covariance_self hAi.aemeasurable,
      variance_eq_integral hAi.aemeasurable, hMean0] at hRaw
    simp only [sub_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      show Aᵀ = A from Ch03.annih_transpose Z, show A * A = A from Ch03.annih_idempotent hZ,
      Matrix.smul_apply, smul_eq_mul] at hRaw
    exact hRaw
  have hTrace : A.trace = (n : ℝ) - N - k := by
    have htr := (Ch03.result_3_12_annihilator_properties_trace hZ).2.2.1
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.cast_add] at htr
    linarith
  simp_rw [hRes, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (mulVec_memLp A hL i).integrable_sq]
  simp_rw [hSecond, ← Finset.mul_sum]
  change ((n : ℝ) - N - k)⁻¹ * (sigma2 * A.trace) = sigma2
  rw [hTrace]
  field_simp

end Hansen_METRICS.Ch17
