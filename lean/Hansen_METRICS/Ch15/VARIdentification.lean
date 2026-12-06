import Hansen_METRICS.Ch02.LinearProjectionAndCIA
import Hansen_METRICS.Ch14.Stationarity

/-! # ECON Chapter 15: Identification of Vector Autoregressions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped Matrix ENNReal
noncomputable section
namespace Hansen_METRICS.Ch15

/-- The intercept and all component coordinates of the first `p` lags. -/
def varLagRegressor {Ω : Type*} {m : ℕ} (Y : ℤ → Ω → Fin m → ℝ) (p : ℕ) (t : ℤ) (ω : Ω) :
    Option (Fin p × Fin m) → ℝ
  | none => 1
  | some ⟨j, k⟩ => Y (t - ((j : ℤ) + 1)) ω k

/-- Linear vector innovations have positive covariance and are orthogonal to
the constants and all earlier outcome vectors. At the current date,
their cross moment with the outcome equals their own second moment. -/
structure PositiveVectorInnovations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (Y e : ℤ → Ω → Fin m → ℝ) : Prop where
  memLp : ∀ t i, MemLp (fun ω => e t ω i) 2 P
  mean_zero : ∀ t i, (∫ ω, e t ω i ∂P) = 0
  past_orthogonal : ∀ s t : ℤ, s < t → ∀ i j, (∫ ω, Y s ω i * e t ω j ∂P) = 0
  current_cross : ∀ t i j, (∫ ω, Y t ω i * e t ω j ∂P) = ∫ ω, e t ω i * e t ω j ∂P
  positive : ∀ t, (Ch02.gramMatrix P (e t)).PosDef

private lemma integral_dot_pair {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {P : Measure Ω} {X : Ω → I → ℝ} {Z : Ω → J → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 P)
    (a : I → ℝ) (b : J → ℝ) :
    (∫ ω, (a ⬝ᵥ X ω) * (b ⬝ᵥ Z ω) ∂P) =
      ∑ i, ∑ j, (a i * b j) * (∫ ω, X ω i * Z ω j ∂P) := by
  classical
  have hInt (i : I) (j : J) : Integrable (fun ω => (a i * b j) * (X ω i * Z ω j)) P :=
    ((hX i).integrable_mul (hZ j)).const_mul _
  have hEq (ω : Ω) : (a ⬝ᵥ X ω) * (b ⬝ᵥ Z ω) = ∑ i, ∑ j, (a i * b j) * (X ω i * Z ω j) := by
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  simp only [integral_const_mul]

private lemma dot_gram_integral {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
    {X : Ω → I → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) (b : I → ℝ) :
    b ⬝ᵥ Ch02.gramMatrix P X *ᵥ b = ∫ ω, (b ⬝ᵥ X ω) ^ 2 ∂P := by
  simp only [pow_two, integral_dot_pair hX hX b b]
  change (∑ i, b i * ∑ j, Ch02.gramMatrix P X i j * b j) = _
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change b i * ((∫ ω, X ω i * X ω j ∂P) * b j) = _
    ring

private lemma lagBlock_dot {Ω : Type*} {m p : ℕ}
    (Y : ℤ → Ω → Fin m → ℝ) (t : ℤ) (ω : Ω) (b : Option (Fin p × Fin m) → ℝ) :
    b ⬝ᵥ varLagRegressor Y p t ω =
      b none + ∑ i : Fin p, (fun j => b (some (i, j))) ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω := by
  classical
  simp only [dotProduct, Fintype.sum_option, varLagRegressor, mul_one, Fintype.sum_prod_type]

private lemma var_lag_nonzero_combination {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y e : ℤ → Ω → Fin m → ℝ}
    (hY : ∀ t i, MemLp (fun ω => Y t ω i) 2 P) (he : PositiveVectorInnovations P Y e)
    (p : ℕ) (t : ℤ) {b : Option (Fin p × Fin m) → ℝ} (hb : b ≠ 0) :
    ¬ (fun ω => b ⬝ᵥ varLagRegressor Y p t ω) =ᵐ[P] 0 := by
  classical
  intro hZero
  let a := fun (i : Fin p) (j : Fin m) => b (some (i, j))
  let J := Finset.univ.filter (fun i : Fin p => a i ≠ 0)
  have hJ : J.Nonempty := by
    by_contra hEmpty
    have ha (i : Fin p) : a i = 0 := by
      by_contra h
      exact hEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hB0 : b none = 0 := by
      have hConst : (fun _ : Ω => b none) =ᵐ[P] 0 := by
        filter_upwards [hZero] with ω hω
        have hOff (i : Fin p) : (fun j => b (some (i, j))) ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω = 0 := by
          change a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω = 0
          rw [ha i, zero_dotProduct]
        simpa only [lagBlock_dot, hOff, Finset.sum_const_zero, add_zero, Pi.zero_apply] using hω
      exact hConst.exists.choose_spec
    apply hb
    funext j
    cases j with
    | none => exact hB0
    | some ij =>
      exact congrFun (ha ij.1) ij.2
  let j := J.min' hJ
  have hMem : j ∈ J := Finset.min'_mem J hJ
  have haJ : a j ≠ 0 := (Finset.mem_filter.mp hMem).2
  let s := t - ((j : ℤ) + 1)
  let E := fun ω => a j ⬝ᵥ e s ω
  have hESq : 0 < (∫ ω, (E ω) ^ 2 ∂P) := by
    rw [show (∫ ω, (E ω) ^ 2 ∂P) = a j ⬝ᵥ Ch02.gramMatrix P (e s) *ᵥ a j from
      (dot_gram_integral (he.memLp s) (a j)).symm]
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (he.positive s)).2 haJ
  have hEM : MemLp E 2 P := memLp_finsetSum _ (fun i _ => (he.memLp s i).const_mul (a j i))
  have hEMean : (∫ ω, E ω ∂P) = 0 := by
    change (∫ ω, ∑ i, a j i * e s ω i ∂P) = 0
    rw [integral_finsetSum _ (fun i _ => ((he.memLp s i).integrable (by norm_num)).const_mul _)]
    simp only [integral_const_mul, he.mean_zero, mul_zero, Finset.sum_const_zero]
  let C := fun (i : Fin p) ω => (a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω) * E ω
  have hC (i : Fin p) : Integrable (C i) P := by
    exact (show MemLp (fun ω => a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω) 2 P from
      memLp_finsetSum _ (fun k _ => (hY _ k).const_mul _)).integrable_mul hEM
  have hItem (i : Fin p) : (∫ ω, C i ω ∂P) =
      if i = j then (∫ ω, (E ω) ^ 2 ∂P) else 0 := by
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      change (∫ ω, (a j ⬝ᵥ Y s ω) * (a j ⬝ᵥ e s ω) ∂P) = _
      simp only [E, pow_two, integral_dot_pair (hY s) (he.memLp s),
        integral_dot_pair (he.memLp s) (he.memLp s), he.current_cross]
    · rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hAi : a i = 0 := by
          by_contra hn
          exact hlt.not_ge (Finset.min'_le J i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
        simp [C, hAi]
      · have h₀ : (j : ℤ) < (i : ℤ) := by exact_mod_cast hgt
        have hs : t - ((i : ℤ) + 1) < s := by dsimp [s]; omega
        change (∫ ω, (a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω) * (a j ⬝ᵥ e s ω) ∂P) = _
        simp only [integral_dot_pair (hY _) (he.memLp s), he.past_orthogonal _ _ hs,
          mul_zero, Finset.sum_const_zero]
  have hAE : (fun ω => b none * E ω + ∑ i, C i ω) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hZero] with ω hω
    have h := congrArg (fun z : ℝ => z * E ω) hω
    simpa only [lagBlock_dot, ← show ∀ i j, a i j = b (some (i, j)) from fun _ _ => rfl,
      add_mul, Finset.sum_mul, C, Pi.zero_apply, zero_mul] using h
  have hINT := integral_congr_ae hAE
  rw [integral_add ((hEM.integrable (by norm_num)).const_mul _) (integrable_finsetSum _ fun i _ => hC i),
    integral_const_mul, hEMean, mul_zero, zero_add, integral_finsetSum _ (fun i _ => hC i)] at hINT
  simp only [hItem, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply, integral_zero] at hINT
  exact hESq.ne' hINT

/-- ECON Theorem 15.8.
Positive innovation covariance identifies the multivariate autoregression:
the lagged regressor Gram matrix is positive definite and every population
normal-equation system has exactly one solution. -/
theorem theorem_15_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Y e : ℤ → Ω → Fin m → ℝ}
    (hY : ∀ t i, MemLp (fun ω => Y t ω i) 2 P)
    (he : PositiveVectorInnovations P Y e) (p : ℕ) (t : ℤ) :
    let X := varLagRegressor Y p t
    let Q := Ch02.gramMatrix P X
    let R := Matrix.of fun i j => ∫ ω, X ω i * Y t ω j ∂P
    Q.PosDef ∧ ∃! A : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ, Q * A = R := by
  intro X Q R
  have hX (i : Option (Fin p × Fin m)) : MemLp (fun ω => X ω i) 2 P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact hY _ _
  have hQ : Q.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      change (∫ ω, X ω j * X ω i ∂P) = ∫ ω, X ω i * X ω j ∂P
      simp only [mul_comm]
    · intro b hb
      simp only [star_trivial]
      rw [show b ⬝ᵥ Q *ᵥ b = _ from dot_gram_integral hX b]
      have hI : Integrable (fun ω => (b ⬝ᵥ X ω) ^ 2) P :=
        (show MemLp (fun ω => b ⬝ᵥ X ω) 2 P from
          memLp_finsetSum _ (fun i _ => (hX i).const_mul (b i))).integrable_sq
      apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
      intro hz
      have hAe := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hI).mp hz.symm
      exact var_lag_nonzero_combination hY he p t hb (hAe.mono fun ω hω => eq_zero_of_pow_eq_zero hω)
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  refine ⟨hQ, Q⁻¹ * R, ?_, ?_⟩
  · change Q * (Q⁻¹ * R) = R
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  · intro A hA
    change Q * A = R at hA
    rw [← hA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- ECON Theorem 15.8.
Finite-window version of `PositiveVectorInnovations`: the error is orthogonal to the
constant and to the outcomes at the `p` most recent dates only, as for the
VAR(p) projection error `Y_t - P[Y_t | 1, Y_{t-1}, ..., Y_{t-p}]`. -/
structure PositiveVectorInnovations_window {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (Y e : ℤ → Ω → Fin m → ℝ) (p : ℕ) : Prop where
  memLp : ∀ t i, MemLp (fun ω => e t ω i) 2 P
  mean_zero : ∀ t i, (∫ ω, e t ω i ∂P) = 0
  past_orthogonal : ∀ s t : ℤ, s < t → t ≤ s + p → ∀ i j, (∫ ω, Y s ω i * e t ω j ∂P) = 0
  current_cross : ∀ t i j, (∫ ω, Y t ω i * e t ω j ∂P) = ∫ ω, e t ω i * e t ω j ∂P
  positive : ∀ t, (Ch02.gramMatrix P (e t)).PosDef

/-- ECON Theorem 15.8.
Full-past innovations satisfy the finite-window conditions for every lag length. -/
theorem PositiveVectorInnovations_window_of_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y e : ℤ → Ω → Fin m → ℝ} (he : PositiveVectorInnovations P Y e) (p : ℕ) :
    PositiveVectorInnovations_window P Y e p :=
  ⟨he.memLp, he.mean_zero, fun s t hst _ => he.past_orthogonal s t hst, he.current_cross,
    he.positive⟩

/-- ECON Theorem 15.8. No nonzero linear combination of the constant and the first
`p` lags vanishes almost surely, under the finite-window innovation conditions. -/
theorem theorem_15_8_window_nonzero_combination {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y e : ℤ → Ω → Fin m → ℝ}
    (hY : ∀ t i, MemLp (fun ω => Y t ω i) 2 P) (p : ℕ)
    (he : PositiveVectorInnovations_window P Y e p)
    (t : ℤ) {b : Option (Fin p × Fin m) → ℝ} (hb : b ≠ 0) :
    ¬ (fun ω => b ⬝ᵥ varLagRegressor Y p t ω) =ᵐ[P] 0 := by
  classical
  intro hZero
  let a := fun (i : Fin p) (j : Fin m) => b (some (i, j))
  let J := Finset.univ.filter (fun i : Fin p => a i ≠ 0)
  have hJ : J.Nonempty := by
    by_contra hEmpty
    have ha (i : Fin p) : a i = 0 := by
      by_contra h
      exact hEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hB0 : b none = 0 := by
      have hConst : (fun _ : Ω => b none) =ᵐ[P] 0 := by
        filter_upwards [hZero] with ω hω
        have hOff (i : Fin p) : (fun j => b (some (i, j))) ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω = 0 := by
          change a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω = 0
          rw [ha i, zero_dotProduct]
        simpa only [lagBlock_dot, hOff, Finset.sum_const_zero, add_zero,
          Pi.zero_apply] using hω
      exact hConst.exists.choose_spec
    apply hb
    funext j
    cases j with
    | none => exact hB0
    | some ij =>
      exact congrFun (ha ij.1) ij.2
  let j := J.min' hJ
  have hMem : j ∈ J := Finset.min'_mem J hJ
  have haJ : a j ≠ 0 := (Finset.mem_filter.mp hMem).2
  let s := t - ((j : ℤ) + 1)
  let E := fun ω => a j ⬝ᵥ e s ω
  have hESq : 0 < (∫ ω, (E ω) ^ 2 ∂P) := by
    rw [show (∫ ω, (E ω) ^ 2 ∂P) = a j ⬝ᵥ Ch02.gramMatrix P (e s) *ᵥ a j from
      (dot_gram_integral (he.memLp s) (a j)).symm]
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (he.positive s)).2 haJ
  have hEM : MemLp E 2 P := memLp_finsetSum _ (fun i _ => (he.memLp s i).const_mul (a j i))
  have hEMean : (∫ ω, E ω ∂P) = 0 := by
    change (∫ ω, ∑ i, a j i * e s ω i ∂P) = 0
    rw [integral_finsetSum _ (fun i _ => ((he.memLp s i).integrable (by norm_num)).const_mul _)]
    simp only [integral_const_mul, he.mean_zero, mul_zero, Finset.sum_const_zero]
  let C := fun (i : Fin p) ω => (a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω) * E ω
  have hC (i : Fin p) : Integrable (C i) P := by
    exact (show MemLp (fun ω => a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω) 2 P from
      memLp_finsetSum _ (fun k _ => (hY _ k).const_mul _)).integrable_mul hEM
  have hItem (i : Fin p) : (∫ ω, C i ω ∂P) =
      if i = j then (∫ ω, (E ω) ^ 2 ∂P) else 0 := by
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      change (∫ ω, (a j ⬝ᵥ Y s ω) * (a j ⬝ᵥ e s ω) ∂P) = _
      simp only [E, pow_two, integral_dot_pair (hY s) (he.memLp s),
        integral_dot_pair (he.memLp s) (he.memLp s), he.current_cross]
    · rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hAi : a i = 0 := by
          by_contra hn
          exact hlt.not_ge (Finset.min'_le J i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
        simp [C, hAi]
      · have h₀ : (j : ℤ) < (i : ℤ) := by exact_mod_cast hgt
        have hip : (i : ℤ) < p := by exact_mod_cast i.isLt
        have hs : t - ((i : ℤ) + 1) < s := by dsimp [s]; omega
        have hw : s ≤ t - ((i : ℤ) + 1) + p := by dsimp [s]; omega
        change (∫ ω, (a i ⬝ᵥ Y (t - ((i : ℤ) + 1)) ω) * (a j ⬝ᵥ e s ω) ∂P) = _
        simp only [integral_dot_pair (hY _) (he.memLp s),
          he.past_orthogonal _ _ hs hw, mul_zero, Finset.sum_const_zero]
  have hAE : (fun ω => b none * E ω + ∑ i, C i ω) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hZero] with ω hω
    have h := congrArg (fun z : ℝ => z * E ω) hω
    simpa only [lagBlock_dot, ← show ∀ i j, a i j = b (some (i, j)) from fun _ _ => rfl,
      add_mul, Finset.sum_mul, C, Pi.zero_apply, zero_mul] using h
  have hINT := integral_congr_ae hAE
  rw [integral_add ((hEM.integrable (by norm_num)).const_mul _) (integrable_finsetSum _ fun i _ => hC i),
    integral_const_mul, hEMean, mul_zero, zero_add, integral_finsetSum _ (fun i _ => hC i)] at hINT
  simp only [hItem, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply, integral_zero] at hINT
  exact hESq.ne' hINT

/-- ECON Theorem 15.8.
Finite-window form: positive covariance of the VAR(p) projection error (orthogonal to
the constant and the `p` most recent lags only) makes the lag Gram matrix positive
definite and identifies the projection coefficients. -/
theorem theorem_15_8_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Y e : ℤ → Ω → Fin m → ℝ}
    (hY : ∀ t i, MemLp (fun ω => Y t ω i) 2 P) (p : ℕ)
    (he : PositiveVectorInnovations_window P Y e p) (t : ℤ) :
    let X := varLagRegressor Y p t
    let Q := Ch02.gramMatrix P X
    let R := Matrix.of fun i j => ∫ ω, X ω i * Y t ω j ∂P
    Q.PosDef ∧ ∃! A : Matrix (Option (Fin p × Fin m)) (Fin m) ℝ, Q * A = R := by
  intro X Q R
  have hX (i : Option (Fin p × Fin m)) : MemLp (fun ω => X ω i) 2 P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact hY _ _
  have hQ : Q.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      change (∫ ω, X ω j * X ω i ∂P) = ∫ ω, X ω i * X ω j ∂P
      simp only [mul_comm]
    · intro b hb
      simp only [star_trivial]
      rw [show b ⬝ᵥ Q *ᵥ b = _ from dot_gram_integral hX b]
      have hI : Integrable (fun ω => (b ⬝ᵥ X ω) ^ 2) P :=
        (show MemLp (fun ω => b ⬝ᵥ X ω) 2 P from
          memLp_finsetSum _ (fun i _ => (hX i).const_mul (b i))).integrable_sq
      apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
      intro hz
      have hAe := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hI).mp hz.symm
      exact theorem_15_8_window_nonzero_combination hY p he t hb
        (hAe.mono fun ω hω => eq_zero_of_pow_eq_zero hω)
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  refine ⟨hQ, Q⁻¹ * R, ?_, ?_⟩
  · change Q * (Q⁻¹ * R) = R
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  · intro A hA
    change Q * A = R at hA
    rw [← hA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end Hansen_METRICS.Ch15
