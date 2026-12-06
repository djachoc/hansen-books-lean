import Hansen_METRICS.Ch16.WoldRepresentation
import Hansen_METRICS.Ch16.TimeSeriesModels
import Mathlib.Analysis.Complex.Basic

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.17. The unsigned VAR levels coefficients have lag index
one or greater. The level polynomial uses their negatives. -/
def vecmGammaFromLevels {m : ℕ} (Alev : ℕ → Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -∑' j : ℕ, Alev (k+2+j)

/-- ECON Theorem 16.17. With A(z)=I−Σ Alev(j) z^j and Γ(z)=Σ Γ(k) z^k
multiplying the first difference lagged once, Γ(k) is the negative tail of
the unsigned levels coefficients. The signed polynomial's lag coefficients
obey the same identity with the opposite sign. -/
theorem vecm_signed_coefficient_identity {m : ℕ}
    (Alev : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : Summable (fun j : ℕ => Alev (j+1))) :
    let A1 : Matrix (Fin m) (Fin m) ℝ := 1 - ∑' j : ℕ, Alev (j+1)
    A1 - 1 - vecmGammaFromLevels Alev 0 = -Alev 1 ∧
    ∀ k : ℕ, vecmGammaFromLevels Alev k - vecmGammaFromLevels Alev (k+1) = -Alev (k+2) := by
  let theta (j : ℕ) := Alev (j+1)
  have h := beveridgeNelson_coefficient_identity (θ := theta) hA
  have hCoeff (j : ℕ) : beveridgeNelsonCoefficient theta j = vecmGammaFromLevels Alev j := by
    unfold beveridgeNelsonCoefficient woldTail vecmGammaFromLevels
    congr 1
    exact tsum_congr fun k => congrArg Alev (by omega)
  simp only [hCoeff, theta] at h
  constructor
  · have h' := h.1
    abel_nf at h' ⊢
    rw [h']
    abel
  · intro k
    rw [h.2 k]
    abel

/-- ECON Theorem 16.18. A constant vector belongs to the square-integrable
space on a probability space. -/
def constantTimeSeriesL2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) : TimeSeriesL2 P m :=
  (memLp_const a).toLp (fun _ => a)

/-- ECON Theorem 16.18. The VECM recurrence with lag k+1 of differences and
the plus convention for the loading times the cointegration error. -/
def satisfiesVECM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {m r : ℕ} (Y e : ℤ → TimeSeriesL2 P m)
    (A B : Matrix (Fin m) (Fin r) ℝ)
    (Gamma : ℕ → Matrix (Fin m) (Fin m) ℝ) (a : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t : ℤ, HasSum (fun k : ℕ => woldApply (Gamma k) (Y (t-k-1) - Y (t-k-2)))
    (Y t - Y (t-1) - woldApply (A * Bᵀ) (Y (t-1)) - constantTimeSeriesL2 P a - e t)

/-- ECON Theorem 16.18. The VECM polynomial in the original levels. -/
def vecmLevelPolynomial {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℝ)
    (Gamma : ℕ → Matrix (Fin m) (Fin m) ℝ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (1-z) • (1 - ∑' k : ℕ, z^(k+1) • (Gamma k).map Complex.ofReal) -
    z • (A * Bᵀ).map Complex.ofReal

/-- ECON Theorem 16.18. The level root separation condition. -/
def vecmRootsSeparated {m : ℕ} (A : ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, (A z).det = 0 → z = 1 ∨ 1+δ ≤ ‖z‖

/-- ECON Theorem 16.18. Stack stationary cointegration relations and
differences of complementary common-trend coordinates. -/
def cointegrationBlocks {Ω : Type*} {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Y : VectorSeries Ω m) : VectorSeries Ω m :=
  fun t ω =>
    let a := Bᵀ *ᵥ (Y t ω).ofLp
    let b := Bpᵀ *ᵥ (Y t ω - Y (t-1) ω).ofLp
    WithLp.toLp 2 (fun j : Fin m =>
      if hj : j.val < r then a ⟨j.val,hj⟩ else b ⟨j.val-r,by omega⟩)

/-- ECON Theorem 16.18. The full-rank I(0) criterion used for transformed
cointegrating relations and common-trend differences. -/
def fullRankShortMemory {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (Z : VectorSeries Ω m) : Prop :=
  let Z0 : VectorSeries Ω m := fun t ω => Z t ω - ∫ w, Z t w ∂P
  (∀ t, MemLp (Z t) 2 P) ∧
  MeasurePreserving seriesTimeShift (timeSeriesLaw P Z) (timeSeriesLaw P Z) ∧
  Summable (fun h : ℤ => ‖seriesLagCovariance P Z0 h‖) ∧
  (seriesLongRunCovariance P Z0).PosDef

/-- ECON Theorem 16.18. The zero cointegration loading and the complementary
recurrence identify the long-run multiplier. -/
theorem vecm_long_run_multiplier {m r q : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp Ap : Matrix (Fin m) (Fin q) ℝ)
    (M L : Matrix (Fin m) (Fin m) ℝ)
    (hB : B * Bᵀ + Bp * Bpᵀ = 1) (hBL : Bᵀ * L = 0)
    (hApL : Apᵀ * M * L = Apᵀ)
    (hInv : IsUnit (Apᵀ * M * Bp)) :
    L = Bp * (Apᵀ * M * Bp)⁻¹ * Apᵀ := by
  have hL : L = Bp * (Bpᵀ * L) := by
    calc
      L = (B * Bᵀ + Bp * Bpᵀ) * L := by rw [hB, Matrix.one_mul]
      _ = Bp * (Bpᵀ * L) := by
        rw [Matrix.add_mul, Matrix.mul_assoc B, hBL, Matrix.mul_zero, zero_add, Matrix.mul_assoc]
  have rhs : (Apᵀ * M * Bp) * (Bpᵀ * L) = Apᵀ := by
    conv_rhs => rw [← hApL]
    conv_rhs => rw [hL]
    simp only [Matrix.mul_assoc]
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hInv
  have hid : Bpᵀ * L = (Apᵀ * M * Bp)⁻¹ * Apᵀ := by
    calc
      _ = ((Apᵀ * M * Bp)⁻¹ * (Apᵀ * M * Bp)) * (Bpᵀ * L) := by
        rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, rhs]
  rw [Matrix.mul_assoc, ← hid, ← hL]

end Hansen_METRICS.Ch16
