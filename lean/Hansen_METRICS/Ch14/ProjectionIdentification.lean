import Hansen_METRICS.Ch14.SecondMoments
import Hansen_METRICS.Ch02.LinearProjectionAndCIA

/-! # ECON Chapter 14: Identification of Finite-Lag Linear Projections -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix ENNReal Topology ProbabilityTheory

noncomputable section

namespace Hansen_METRICS.Ch14

/-- A positive-variance linear innovation is orthogonal to constants and
all earlier outcomes, and its own inner product with the outcome is its
variance. This is the orthogonality characterization used for Wold or causal
martingale-difference innovations. -/
structure PositiveLinearInnovations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℤ → Ω → ℝ) : Prop where
  exists_at : ∀ t : ℤ, ∃ e : Ω → ℝ,
    MemLp e 2 P ∧ (∫ ω, e ω ∂P) = 0 ∧
    (∀ s < t, (∫ ω, Y s ω * e ω ∂P) = 0) ∧
    (∫ ω, Y t ω * e ω ∂P) = (∫ ω, e ω ^ 2 ∂P) ∧ 0 < (∫ ω, e ω ^ 2 ∂P)

/-- The intercept and the `p` most recent lags of a scalar process. -/
def lagRegressor {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (t : ℤ) (ω : Ω) :
    Fin (p + 1) → ℝ :=
  Fin.cons 1 (fun i : Fin p => Y (t - ((i : ℤ) + 1)) ω)

private lemma lagRegressor_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 P)
    (p : ℕ) (t : ℤ) (i : Fin (p + 1)) : MemLp (fun ω => lagRegressor Y p t ω i) 2 P := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact memLp_const 1
  · exact hY _

private lemma gram_quadratic_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} {X : Ω → I → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (b : I → ℝ) :
    b ⬝ᵥ Ch02.gramMatrix P X *ᵥ b = ∫ ω, (b ⬝ᵥ X ω) ^ 2 ∂P := by
  classical
  have hEntry (i j : I) : Integrable (fun ω => (b i * b j) * (X ω i * X ω j)) P :=
    ((hX i).integrable_mul (hX j)).const_mul _
  have hExp (ω : Ω) : (b ⬝ᵥ X ω) ^ 2 = ∑ i, ∑ j, (b i * b j) * (X ω i * X ω j) := by
    simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hExp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hEntry i j))]
  have hRow (i : I) :
      (∫ ω, ∑ j, (b i * b j) * (X ω i * X ω j) ∂P) =
      ∑ j, (b i * b j) * (∫ ω, X ω i * X ω j ∂P) := by
    rw [integral_finsetSum _ (fun j _ => hEntry i j)]
    simp only [integral_const_mul]
  simp_rw [hRow]
  change (∑ i, b i * ∑ j, Ch02.gramMatrix P X i j * b j) = _
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change b i * ((∫ ω, X ω i * X ω j ∂P) * b j) = _
  ring

private lemma lag_nonzero_combination {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 P)
    (hInnov : PositiveLinearInnovations P Y) (p : ℕ) (t : ℤ)
    {b : Fin (p + 1) → ℝ} (hb : b ≠ 0) :
    ¬ (fun ω => b ⬝ᵥ lagRegressor Y p t ω) =ᵐ[P] 0 := by
  intro hZero
  have hCombo (ω : Ω) : b ⬝ᵥ lagRegressor Y p t ω =
      b 0 + ∑ i : Fin p, b i.succ * Y (t - ((i : ℤ) + 1)) ω := by
    simp only [dotProduct, Fin.sum_univ_succ, lagRegressor, Fin.cons_zero, Fin.cons_succ, mul_one]
  classical
  let J := Finset.univ.filter (fun i : Fin p => b i.succ ≠ 0)
  have hJ : J.Nonempty := by
    by_contra hEmpty
    have hj (j : Fin p) : b j.succ = 0 := by
      by_contra h
      exact hEmpty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hB0 : b 0 = 0 := by
      have hConst : (fun _ : Ω => b 0) =ᵐ[P] 0 := by
        filter_upwards [hZero] with ω hω
        simpa [hCombo, hj] using hω
      exact (Eventually.exists hConst).choose_spec
    apply hb
    funext i
    exact Fin.cases hB0 hj i
  let j := J.min' hJ
  have hj : j ∈ J := Finset.min'_mem J hJ
  have hjN : b j.succ ≠ 0 := (Finset.mem_filter.mp hj).2
  let s := t - ((j : ℤ) + 1)
  obtain ⟨e, he, hMean, hPast, hOwn, hσ⟩ := hInnov.exists_at s
  have hA : (∫ ω, (b ⬝ᵥ lagRegressor Y p t ω) * e ω ∂P) = 0 := by
    have h := integral_congr_ae (hZero.mono fun ω hω => mul_eq_zero_of_left hω (e ω))
    simpa using h
  have hTerms (i : Fin p) : Integrable (fun ω => b i.succ * (Y (t - ((i : ℤ) + 1)) ω * e ω)) P :=
    ((hY _).integrable_mul he).const_mul _
  have hInt : Integrable (fun ω => b 0 * e ω) P := (he.integrable (by norm_num)).const_mul _
  have hElem (i : Fin p) :
      b i.succ * (∫ ω, Y (t - ((i : ℤ) + 1)) ω * e ω ∂P) =
        if i = j then b j.succ * (∫ ω, e ω ^ 2 ∂P) else 0 := by
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      change b j.succ * (∫ ω, Y s ω * e ω ∂P) = _
      rw [hOwn]
    · rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hbi : b i.succ = 0 := by
          by_contra h
          exact hlt.not_ge (Finset.min'_le J i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rw [hbi, zero_mul]
      · have hs : t - ((i : ℤ) + 1) < s := by
          dsimp [s]
          have hji : (j : ℤ) < (i : ℤ) := by exact_mod_cast hgt
          omega
        rw [hPast _ hs, mul_zero]
  have hSplit (ω : Ω) :
      (b ⬝ᵥ lagRegressor Y p t ω) * e ω = b 0 * e ω +
        ∑ i : Fin p, b i.succ * (Y (t - ((i : ℤ) + 1)) ω * e ω) := by
    rw [hCombo, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [hSplit] at hA
  rw [integral_add hInt (integrable_finsetSum _ (fun i _ => hTerms i)),
    integral_const_mul, hMean, mul_zero, zero_add, integral_finsetSum _ (fun i _ => hTerms i)] at hA
  simp_rw [integral_const_mul, hElem] at hA
  have hNo : b j.succ * (∫ ω, e ω ^ 2 ∂P) = 0 := by simpa using hA
  exact (mul_ne_zero hjN hσ.ne') hNo

/-- ECON Theorem 14.27.
Positive linear innovations make the autoregression Gram matrix positive
definite, and the normal equations identify a unique coefficient vector. -/
theorem theorem_14_27_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (p : ℕ) (t : ℤ)
    (hNonzero : ∀ b : Fin (p + 1) → ℝ, b ≠ 0 →
      ¬ (fun ω => b ⬝ᵥ lagRegressor Y p t ω) =ᵐ[P] 0) :
    let X := lagRegressor Y p t
    let Q := Ch02.gramMatrix P X
    let R := Ch02.crossMoment P X (Y t)
    Q.PosDef ∧ ∃! β : Fin (p + 1) → ℝ, Q *ᵥ β = R := by
  intro X Q R
  have hX := lagRegressor_memLp hY.memLp p t
  have hPd : Q.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      change (∫ ω, X ω j * X ω i ∂P) = ∫ ω, X ω i * X ω j ∂P
      simp only [mul_comm]
    · intro b hb
      simp only [star_trivial]
      rw [show b ⬝ᵥ Q *ᵥ b = _ from gram_quadratic_eq hX b]
      have hI : Integrable (fun ω => (b ⬝ᵥ X ω) ^ 2) P :=
        (show MemLp (fun ω => b ⬝ᵥ X ω) 2 P from
          memLp_finsetSum _ fun i _ => (hX i).const_mul (b i)).integrable_sq
      apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
      intro hz
      have hh := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hI).mp hz.symm
      apply hNonzero b hb
      exact hh.mono fun ω hω => eq_zero_of_pow_eq_zero hω
  refine ⟨hPd, ?_⟩
  have hd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hPd.isUnit
  refine ⟨Q⁻¹ *ᵥ R, ?_, ?_⟩
  · change Q *ᵥ (Q⁻¹ *ᵥ R) = R
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  · intro b hb
    change Q *ᵥ b = R at hb
    rw [← hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]

/-- With positive linear innovations all finite lag windows are identified. -/
theorem theorem_14_27 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hInnov : PositiveLinearInnovations P Y) (p : ℕ) (t : ℤ) :
    let X := lagRegressor Y p t
    let Q := Ch02.gramMatrix P X
    let R := Ch02.crossMoment P X (Y t)
    Q.PosDef ∧ ∃! β : Fin (p + 1) → ℝ, Q *ᵥ β = R :=
  theorem_14_27_window hY p t (fun _ hb => lag_nonzero_combination hY.memLp hInnov p t hb)

/-- ECON Theorem 14.28.
Every finite-lag approximating autoregression of a nondeterministic
stationary process is identified. -/
theorem theorem_14_28 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (_hStrict : StrictlyStationary P Y) (hInnov : PositiveLinearInnovations P Y) :
    ∀ p t, (Ch02.gramMatrix P (lagRegressor Y p t)).PosDef ∧
      ∃! β : Fin (p + 1) → ℝ,
        Ch02.gramMatrix P (lagRegressor Y p t) *ᵥ β = Ch02.crossMoment P (lagRegressor Y p t) (Y t) :=
  fun p t => theorem_14_27 hY hInnov p t

/-- Identification of all finite lag windows under their respective nondegeneracy conditions. -/
theorem theorem_14_28_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hNonzero : ∀ p t (b : Fin (p + 1) → ℝ), b ≠ 0 →
      ¬ (fun ω => b ⬝ᵥ lagRegressor Y p t ω) =ᵐ[P] 0) :
    ∀ p t, (Ch02.gramMatrix P (lagRegressor Y p t)).PosDef ∧
      ∃! β : Fin (p + 1) → ℝ,
        Ch02.gramMatrix P (lagRegressor Y p t) *ᵥ β = Ch02.crossMoment P (lagRegressor Y p t) (Y t) :=
  fun p t => theorem_14_27_window hY p t (hNonzero p t)

end Hansen_METRICS.Ch14
