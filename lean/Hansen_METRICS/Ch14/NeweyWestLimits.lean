import Hansen_METRICS.Ch14.NeweyWestOLS
import Mathlib.Algebra.Order.Chebyshev

/-! # ECON Theorem 14.34: substitution bound and entrywise limits -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Matrix RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section
namespace Hansen_METRICS.Ch14.NeweyWestAux

/-- ECON Theorem 14.34. Population autoregression coefficients. -/
def nwBeta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ) (p : ℕ) :
    Fin (p + 1) → ℝ :=
  (Ch07.projCoef P (Y 0) (fun ω => WithLp.toLp 2 (lagRegressor Y p 0 ω))).ofLp

/-- ECON Theorem 14.34. Least-squares autoregression coefficients. -/
def olsB {Ω : Type*} (Y : ℤ → Ω → ℝ) (p n : ℕ) (ω : Ω) : Fin (p + 1) → ℝ :=
  (Ch07.olsEstimator (fun i : ℕ => Y i) (fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p i ω))
    n ω).ofLp

/-- ECON Theorem 14.34. Entry `(a, c)` of the lag-`l` score autocovariance. -/
def lagCovG {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ) (p : ℕ)
    (a c : Fin (p + 1)) (l : ℤ) : ℝ :=
  ∫ ω, gU (nwBeta P Y p) a (win Y p (-l) ω) * gU (nwBeta P Y p) c (win Y p 0 ω) ∂P

/-- ECON Theorem 14.34. Uniform variance constant for lag products of scores. -/
def nwK {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  3 * ((8 * nwConst P Y p r (cbeta (nwBeta P Y p)) ^ 2 +
    64 * nwConst P Y p r (cbeta (nwBeta P Y p)) ^ 4) * ∑' k, gapZ P Y p (1 - 8 / r) k)

/-- ECON Theorem 14.34. Fitted residual times regressor as a window function. -/
theorem olsResidual_smul_eq_gU {Ω : Type*} (Y : ℤ → Ω → ℝ) (p n k : ℕ) (ω : Ω)
    (a : Fin (p + 1)) :
    (Ch07.olsResidual (fun i : ℕ => Y (i : ℤ))
        (fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p (i : ℤ) ω)) n k ω •
      WithLp.toLp 2 (lagRegressor Y p (k : ℤ) ω)) a = gU (olsB Y p n ω) a (win Y p k ω) := by
  rw [PiLp.smul_apply, smul_eq_mul]
  simp only [Ch07.olsResidual, olsB, gU]
  rw [inner_toLp_eq_dotProduct, lagRegressor_eq_lagW, win_zero]

/-- ECON Theorem 14.34. Changing the coefficient vector moves a score by at most the
coefficient distance times the squared envelope. -/
theorem abs_gU_sub_le {p : ℕ} (β β' : Fin (p + 1) → ℝ) (a : Fin (p + 1))
    (w : Fin (p + 1) → ℝ) :
    |gU β' a w - gU β a w| ≤ (∑ c, |β' c - β c|) * envH w ^ 2 := by
  have h1 : gU β' a w - gU β a w = -(dotProduct (lagW w) (β' - β)) * lagW w a := by
    unfold gU
    rw [dotProduct_sub]
    ring
  rw [h1, abs_mul, abs_neg]
  have hd0 : 0 ≤ ∑ c, |β' c - β c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd : |dotProduct (lagW w) (β' - β)| ≤ (∑ c, |β' c - β c|) * envH w := by
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul, Pi.sub_apply, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_lagW_le w c) (abs_nonneg _)
  calc |dotProduct (lagW w) (β' - β)| * |lagW w a| ≤
        ((∑ c, |β' c - β c|) * envH w) * envH w :=
        mul_le_mul hd (abs_lagW_le w a) (abs_nonneg _)
          (mul_nonneg hd0 (le_trans zero_le_one (one_le_envH w)))
    _ = _ := by ring

/-- ECON Theorem 14.34. Substitution bound for products of fitted scores. -/
theorem abs_gU_pair_sub_le {p : ℕ} (β β' : Fin (p + 1) → ℝ) (a b : Fin (p + 1))
    (w w' : Fin (p + 1) → ℝ) :
    |gU β' a w * gU β' b w' - gU β a w * gU β b w'| ≤
      (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) * (env w + env w') := by
  have hd0 : 0 ≤ ∑ c, |β' c - β c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA := abs_gU_le β a w
  have hB := abs_gU_le β b w'
  have hA' := abs_gU_sub_le β β' a w
  have hB' := abs_gU_sub_le β β' b w'
  have hcb := one_le_cbeta β
  have hH : 0 ≤ envH w ^ 2 := sq_nonneg _
  have hH' : 0 ≤ envH w' ^ 2 := sq_nonneg _
  have hHH : envH w ^ 2 * envH w' ^ 2 ≤ env w + env w' := by
    have e1 : env w = (envH w ^ 2) ^ 2 := by unfold env; ring
    have e2 : env w' = (envH w' ^ 2) ^ 2 := by unfold env; ring
    rw [e1, e2]
    nlinarith [sq_nonneg (envH w ^ 2 - envH w' ^ 2)]
  have key : gU β' a w * gU β' b w' - gU β a w * gU β b w' =
      (gU β' a w - gU β a w) * (gU β' b w' - gU β b w') +
        (gU β' a w - gU β a w) * gU β b w' + gU β a w * (gU β' b w' - gU β b w') := by ring
  rw [key]
  calc _ ≤ |(gU β' a w - gU β a w) * (gU β' b w' - gU β b w')| +
        |(gU β' a w - gU β a w) * gU β b w'| + |gU β a w * (gU β' b w' - gU β b w')| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ ((∑ c, |β' c - β c|) * envH w ^ 2) * ((∑ c, |β' c - β c|) * envH w' ^ 2) +
        ((∑ c, |β' c - β c|) * envH w ^ 2) * (cbeta β * envH w' ^ 2) +
        (cbeta β * envH w ^ 2) * ((∑ c, |β' c - β c|) * envH w' ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul hA' hB' (abs_nonneg _) (mul_nonneg hd0 hH))
          (mul_le_mul hA' hB (abs_nonneg _) (mul_nonneg hd0 hH)))
          (mul_le_mul hA hB' (abs_nonneg _) (mul_nonneg (by linarith) hH))
    _ = (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
        (envH w ^ 2 * envH w' ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHH
        (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hd0) (sq_nonneg _))

/-- ECON Theorem 14.34. Bartlett weights lie in `[-1, 1]`. -/
theorem abs_bartlett_le (M j : ℕ) (hj : j < 2 * M + 1) :
    |1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)| ≤ 1 := by
  have hx : ((j : ℤ) - M).natAbs ≤ M := by omega
  have hx' : (((j : ℤ) - M).natAbs : ℝ) ≤ M := by exact_mod_cast hx
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h1 : (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have h0 : 0 ≤ (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- ECON Theorem 14.34. Second moment of a bounded-weight sum (Cauchy-Schwarz). -/
theorem integral_sq_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : ℕ) (c : ℕ → ℝ) (hc : ∀ j ∈ Finset.range m, |c j| ≤ 1)
    (G : ℕ → Ω → ℝ) (hG : ∀ j, MemLp (G j) 2 P) {B : ℝ}
    (hB : ∀ j ∈ Finset.range m, ∫ ω, (G j ω) ^ 2 ∂P ≤ B) :
    ∫ ω, (∑ j ∈ Finset.range m, c j * G j ω) ^ 2 ∂P ≤ (m : ℝ) ^ 2 * B := by
  have hpt : ∀ ω, (∑ j ∈ Finset.range m, c j * G j ω) ^ 2 ≤
      m * ∑ j ∈ Finset.range m, (G j ω) ^ 2 := by
    intro ω
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_range]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _)
    rw [mul_pow]
    have h1 : c j ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (c j), hc j hj]
    nlinarith [sq_nonneg (G j ω)]
  have hint : Integrable (fun ω => (m : ℝ) * ∑ j ∈ Finset.range m, (G j ω) ^ 2) P :=
    (integrable_finsetSum _ fun j _ => (hG j).integrable_sq).const_mul _
  have hint2 : Integrable (fun ω => (∑ j ∈ Finset.range m, c j * G j ω) ^ 2) P :=
    (memLp_finsetSum _ fun j _ => (hG j).const_mul (c j)).integrable_sq
  calc ∫ ω, (∑ j ∈ Finset.range m, c j * G j ω) ^ 2 ∂P ≤
        ∫ ω, (m : ℝ) * ∑ j ∈ Finset.range m, (G j ω) ^ 2 ∂P := integral_mono hint2 hint hpt
    _ = m * ∑ j ∈ Finset.range m, ∫ ω, (G j ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hG j).integrable_sq]
    _ ≤ m * ∑ j ∈ Finset.range m, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 * B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- ECON Theorem 14.34. Deterministic substitution bound for the Bartlett sum: fitted
scores versus population scores. -/
theorem abs_hat_sub_tilde_le {p : ℕ} (β β' : Fin (p + 1) → ℝ) (W : ℤ → Fin (p + 1) → ℝ)
    (a b : Fin (p + 1)) (n M : ℕ) :
    |∑ j ∈ Finset.range (2 * M + 1), (1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β' a (W ((((i : ℤ) - ((j : ℤ) - M)).toNat : ℕ) : ℤ)) * gU β' b (W i)
          else 0) -
      ∑ j ∈ Finset.range (2 * M + 1), (1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β a (W ((i : ℤ) - ((j : ℤ) - M))) * gU β b (W i) else 0)| ≤
      2 * (2 * cbeta β * (∑ c, |(2 * (M : ℝ) + 1) * (β' c - β c)|) +
        (∑ c, |(2 * (M : ℝ) + 1) * (β' c - β c)|) *
          (∑ c, |(2 * (M : ℝ) + 1) * (β' c - β c)|)) *
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k)) := by
  have hm0 : (0 : ℝ) ≤ 2 * (M : ℝ) + 1 := by positivity
  have hd0 : 0 ≤ ∑ c, |β' c - β c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcb := one_le_cbeta β
  have hT0 : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => env_nonneg _)
  have hD0 : 0 ≤ 2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hd0) (sq_nonneg _)
  have hmd : ∑ c, |(2 * (M : ℝ) + 1) * (β' c - β c)| =
      (2 * (M : ℝ) + 1) * ∑ c, |β' c - β c| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [abs_mul, abs_of_nonneg hm0]
  rw [hmd, ← Finset.sum_sub_distrib]
  have hinner : ∀ j ∈ Finset.range (2 * M + 1),
      |(1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β' a (W ((((i : ℤ) - ((j : ℤ) - M)).toNat : ℕ) : ℤ)) * gU β' b (W i)
          else 0) -
      (1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β a (W ((i : ℤ) - ((j : ℤ) - M))) * gU β b (W i) else 0)| ≤
      2 * (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k)) := by
    intro j hj
    have hw := abs_bartlett_le M j (Finset.mem_range.mp hj)
    rw [← mul_sub, abs_mul]
    have hdiff : |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β' a (W ((((i : ℤ) - ((j : ℤ) - M)).toNat : ℕ) : ℤ)) * gU β' b (W i)
          else 0) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β a (W ((i : ℤ) - ((j : ℤ) - M))) * gU β b (W i) else 0| ≤
        2 * (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k)) := by
      rw [← mul_sub, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
      have hpt : ∀ i ∈ (Finset.range n).filter
          (fun i : ℕ => 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n),
          |gU β' a (W ((((i : ℤ) - ((j : ℤ) - M)).toNat : ℕ) : ℤ)) * gU β' b (W i) -
            gU β a (W ((i : ℤ) - ((j : ℤ) - M))) * gU β b (W i)| ≤
          (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
            (env (W ((i : ℤ) - ((j : ℤ) - M))) + env (W i)) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Int.toNat_of_nonneg hi.2.1]
        exact abs_gU_pair_sub_le β β' a b _ _
      calc (n : ℝ)⁻¹ * |∑ i ∈ (Finset.range n).filter
            (fun i : ℕ => 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n),
            (gU β' a (W ((((i : ℤ) - ((j : ℤ) - M)).toNat : ℕ) : ℤ)) * gU β' b (W i) -
              gU β a (W ((i : ℤ) - ((j : ℤ) - M))) * gU β b (W i))| ≤
          (n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).filter
            (fun i : ℕ => 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n),
            (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
              (env (W ((i : ℤ) - ((j : ℤ) - M))) + env (W i)) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)) (by positivity)
        _ = (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
            ((n : ℝ)⁻¹ * (∑ i ∈ (Finset.range n).filter
              (fun i : ℕ => 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n),
              env (W ((i : ℤ) - ((j : ℤ) - M))) +
              ∑ i ∈ (Finset.range n).filter
              (fun i : ℕ => 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n),
              env (W i))) := by
            rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
            ring
        _ ≤ (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
            ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, env (W k) +
              ∑ k ∈ Finset.range n, env (W k))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (add_le_add (sum_filter_shift_le (E := fun k => env (W k))
                (fun k => env_nonneg _) n ((j : ℤ) - M))
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun k _ _ => env_nonneg _)) (by positivity)) hD0
        _ = _ := by ring
    calc |1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)| * _ ≤ 1 * (2 *
          (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k))) :=
          mul_le_mul hw hdiff (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ ∑ j ∈ Finset.range (2 * M + 1), |(1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β' a (W ((((i : ℤ) - ((j : ℤ) - M)).toNat : ℕ) : ℤ)) * gU β' b (W i)
          else 0) -
      (1 - (((j : ℤ) - M).natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M) ∧ (i : ℤ) - ((j : ℤ) - M) < n
          then gU β a (W ((i : ℤ) - ((j : ℤ) - M))) * gU β b (W i) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * M + 1),
        2 * (2 * cbeta β * (∑ c, |β' c - β c|) + (∑ c, |β' c - β c|) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k)) := Finset.sum_le_sum hinner
    _ = (2 * (M : ℝ) + 1) * (2 * (2 * cbeta β * (∑ c, |β' c - β c|) +
          (∑ c, |β' c - β c|) ^ 2) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        have hm1 : (1 : ℝ) ≤ 2 * (M : ℝ) + 1 := by
          linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
        have h1 : (2 * (M : ℝ) + 1) * (∑ c, |β' c - β c|) ^ 2 ≤
            ((2 * (M : ℝ) + 1) * ∑ c, |β' c - β c|) *
              ((2 * (M : ℝ) + 1) * ∑ c, |β' c - β c|) := by
          have := mul_le_mul_of_nonneg_right hm1
            (mul_nonneg hm0 (sq_nonneg (∑ c, |β' c - β c|)))
          nlinarith [this]
        have h2 := mul_le_mul_of_nonneg_left h1
          (by linarith : (0 : ℝ) ≤ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (W k)))
        nlinarith [h2]

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) {r : ℝ}
  (hr : 8 < r) (hMom : MemLp (Y 0) (ENNReal.ofReal r) P) (p : ℕ)
  (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r)))
  (hInnov : PositiveLinearInnovations P Y)

include hY hS hr hMom hMix hInnov

omit hMix in
/-- ECON Theorem 14.34. Population scores have mean zero. -/
theorem integral_gU_nwBeta (t : ℤ) (c : Fin (p + 1)) :
    ∫ ω, gU (nwBeta P Y p) c (win Y p t ω) ∂P = 0 := by
  have h2 : MemLp (Y 0) 2 P := hMom.mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  exact integral_gU_eq_zero hY hS h2 hInnov p t c

omit hMix in
/-- ECON Theorem 14.34. Davydov bound for the score autocovariances. -/
theorem abs_lagCovG_le (a c : Fin (p + 1)) (l : ℤ) :
    |lagCovG P Y p a c l| ≤
      8 * nwConst P Y p r (cbeta (nwBeta P Y p)) ^ 2 * gapZ P Y p (1 - 8 / r) l := by
  have hb := fun (e : Fin (p + 1)) (w : Fin (p + 1) → ℝ) =>
    single_env_bound (one_le_cbeta (nwBeta P Y p)) (abs_gU_le (nwBeta P Y p) e w)
  have hm : ∀ (e : Fin (p + 1)) (t : ℤ),
      MemLp (fun ω => gU (nwBeta P Y p) e (win Y p t ω)) 2 P := fun e t =>
    memLp_two_of_env hY hS hr hMom p
      ((continuous_gU _ e).measurable.comp (measurable_win hY p t)).aestronglyMeasurable
      (fun ω => hb e _)
  have hcov := integral_mul_eq_cov (hm a (-l)) (hm c 0)
    (integral_gU_nwBeta hY hS hr hMom p hInnov (-l) a)
  have h := abs_cov_single_le hY hS hr hMom p (continuous_gU _ a).measurable
    (continuous_gU _ c).measurable (hb a) (hb c) (-l) 0
  rw [sub_neg_eq_add, zero_add] at h
  unfold lagCovG
  rw [hcov]
  exact h

/-- ECON Theorem 14.34. The score autocovariances are absolutely summable. -/
theorem summable_abs_lagCovG (a c : Fin (p + 1)) :
    Summable (fun l => |lagCovG P Y p a c l|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (abs_lagCovG_le hY hS hr hMom p hInnov a c)
    ((summable_gapZ p hr hMix).mul_left _)

omit hY hS hr hMom hMix hInnov in
/-- ECON Theorem 14.34. The uniform variance constant is nonnegative. -/
theorem nwK_nonneg : 0 ≤ nwK P Y p r := by
  unfold nwK
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (tsum_nonneg fun k => gapA_nonneg _ _ _ _ _))

/-- ECON Theorem 14.34. Uniform variance bound for sample lag products of scores. -/
theorem integral_sq_lag_sum_le (a c : Fin (p + 1)) (l : ℤ) (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, (gU (nwBeta P Y p) a (win Y p ((i : ℤ) - l) ω) *
        gU (nwBeta P Y p) c (win Y p i ω) -
      ∫ ω', gU (nwBeta P Y p) a (win Y p ((i : ℤ) - l) ω') *
        gU (nwBeta P Y p) c (win Y p i ω') ∂P)) ^ 2 ∂P ≤ s.card * nwK P Y p r := by
  have h0 := fun e t => integral_gU_nwBeta hY hS hr hMom p hInnov t e
  rcases le_or_gt 0 l with hl | hl
  · obtain ⟨L, rfl⟩ : ∃ L : ℕ, l = L := ⟨l.toNat, by omega⟩
    have h := integral_sq_lagProd_sum_le hY hS hr hMom p hMix
      (continuous_gU (nwBeta P Y p) a).measurable (continuous_gU (nwBeta P Y p) c).measurable
      (one_le_cbeta _) (abs_gU_le _ a) (abs_gU_le _ c) (h0 a) (h0 c) L (-(L : ℤ)) s
    refine Eq.trans_le ?_ h
    congr 1
    funext ω
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (i : ℤ) + -(L : ℤ) = i - L := by ring
    have e2 : (i : ℤ) - L + L = i := by ring
    rw [e1, e2]
  · obtain ⟨L, rfl⟩ : ∃ L : ℕ, l = -(L : ℤ) := ⟨(-l).toNat, by omega⟩
    have h := integral_sq_lagProd_sum_le hY hS hr hMom p hMix
      (continuous_gU (nwBeta P Y p) c).measurable (continuous_gU (nwBeta P Y p) a).measurable
      (one_le_cbeta _) (abs_gU_le _ c) (abs_gU_le _ a) (h0 c) (h0 a) L 0 s
    refine Eq.trans_le ?_ h
    congr 1
    funext ω
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (i : ℤ) - -(L : ℤ) = i + 0 + L := by ring
    have e2 : (i : ℤ) + 0 = i := by ring
    rw [e1, e2]
    congr 1
    · ring
    · congr 1
      funext ω'
      ring

/-- ECON Theorem 14.34. The Bartlett sum of population-score lag products converges
in probability to the long-run covariance entry. -/
theorem tendstoInMeasure_tilde_entry {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C) (a c : Fin (p + 1)) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (2 * M n + 1),
      (1 - (((j : ℤ) - M n).natAbs : ℝ) / ((M n : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M n) ∧ (i : ℤ) - ((j : ℤ) - M n) < n
          then gU (nwBeta P Y p) a (win Y p ((i : ℤ) - ((j : ℤ) - M n)) ω) *
            gU (nwBeta P Y p) c (win Y p i ω) else 0))
      atTop (fun _ => ∑' l : ℤ, lagCovG P Y p a c l) := by
  have hF : Measurable (fun z : (Fin (p + 1) → ℝ) × (Fin (p + 1) → ℝ) =>
      gU (nwBeta P Y p) a z.1 * gU (nwBeta P Y p) c z.2) :=
    (((continuous_gU _ a).comp continuous_fst).mul
      ((continuous_gU _ c).comp continuous_snd)).measurable
  have hEZ : ∀ (l : ℤ) (i : ℕ), ∫ ω, gU (nwBeta P Y p) a (win Y p ((i : ℤ) - l) ω) *
      gU (nwBeta P Y p) c (win Y p i ω) ∂P = lagCovG P Y p a c l := by
    intro l i
    have h := integral_pair_shift (measurable_win hY p) (strictlyStationary_win hY hS p) hF
      (-l) 0 i
    rw [zero_add, show -l + (i : ℤ) = (i : ℤ) - l by ring] at h
    exact h
  have hbias := tendsto_bartlett_bias hM (summable_abs_lagCovG hY hS hr hMom p hMix hInnov a c)
  let Z : ℤ → ℕ → Ω → ℝ := fun l i ω =>
    gU (nwBeta P Y p) a (win Y p ((i : ℤ) - l) ω) * gU (nwBeta P Y p) c (win Y p i ω)
  let sF : ℕ → ℤ → Finset ℕ := fun n l =>
    (Finset.range n).filter (fun i : ℕ => 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n)
  let Gj : ℕ → ℕ → Ω → ℝ := fun n j ω => (n : ℝ)⁻¹ *
    ∑ i ∈ sF n ((j : ℤ) - M n), (Z ((j : ℤ) - M n) i ω - ∫ ω', Z ((j : ℤ) - M n) i ω' ∂P)
  let wj : ℕ → ℕ → ℝ := fun n j => 1 - (((j : ℤ) - M n).natAbs : ℝ) / ((M n : ℝ) + 1)
  let V : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.range (2 * M n + 1), wj n j * Gj n j ω
  have hZm : ∀ (l : ℤ) (i : ℕ), MemLp (Z l i) 2 P := by
    intro l i
    refine memLp_two_of_env hY hS hr hMom p (c1 := cbeta (nwBeta P Y p)) ?_
      (fun ω => pair_env_bound (le_trans zero_le_one (one_le_cbeta _)) (abs_gU_le _ a _)
        (abs_gU_le _ c _))
    exact (((continuous_gU _ a).measurable.comp (measurable_win hY p _)).mul
      ((continuous_gU _ c).measurable.comp (measurable_win hY p _))).aestronglyMeasurable
  have hGm : ∀ n j, MemLp (Gj n j) 2 P := fun n j =>
    (memLp_finsetSum _ fun i _ => (hZm _ i).sub (memLp_const _)).const_mul _
  have hK0 := nwK_nonneg (P := P) (Y := Y) (r := r) p
  have hbound : ∀ n, ∫ ω, (V n ω) ^ 2 ∂P ≤
      ((2 * (M n : ℝ) + 1) ^ 2 / n) * nwK P Y p r := by
    intro n
    have hB : ∀ j ∈ Finset.range (2 * M n + 1), ∫ ω, (Gj n j ω) ^ 2 ∂P ≤
        (n : ℝ)⁻¹ * nwK P Y p r := by
      intro j _
      have hS' := integral_sq_lag_sum_le hY hS hr hMom p hMix hInnov a c ((j : ℤ) - M n)
        (sF n ((j : ℤ) - M n))
      have hcard : ((sF n ((j : ℤ) - M n)).card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le
      calc ∫ ω, (Gj n j ω) ^ 2 ∂P = (n : ℝ)⁻¹ ^ 2 * ∫ ω, (∑ i ∈ sF n ((j : ℤ) - M n),
            (Z ((j : ℤ) - M n) i ω - ∫ ω', Z ((j : ℤ) - M n) i ω' ∂P)) ^ 2 ∂P := by
            rw [← integral_const_mul]
            congr 1
            funext ω
            simp only [Gj]
            ring
        _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * nwK P Y p r) :=
            mul_le_mul_of_nonneg_left (hS'.trans (mul_le_mul_of_nonneg_right hcard hK0))
              (sq_nonneg _)
        _ = (n : ℝ)⁻¹ * nwK P Y p r := by
            rcases Nat.eq_zero_or_pos n with h0 | hpos
            · subst h0
              simp
            · have : (n : ℝ) ≠ 0 := by positivity
              field_simp
    have hw : ∀ j ∈ Finset.range (2 * M n + 1), |wj n j| ≤ 1 := fun j hj =>
      abs_bartlett_le (M n) j (Finset.mem_range.mp hj)
    have h := integral_sq_weighted_sum_le (2 * M n + 1) (wj n) hw (Gj n) (hGm n) hB
    calc ∫ ω, (V n ω) ^ 2 ∂P ≤ ((2 * M n + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ)⁻¹ * nwK P Y p r) := h
      _ = _ := by
        push_cast
        ring
  have hV : TendstoInMeasure P V atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_sq (fun n => memLp_finsetSum _ fun j _ => (hGm n j).const_mul _) ?_
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hbound ?_
    simpa using (tendsto_bandwidth_sq_div hM hRate).mul_const (nwK P Y p r)
  have h := tendstoInMeasure_add hV (tendstoInMeasure_of_tendsto (μ := P) hbias)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => by simp)
  simp only [V, Gj, wj, sF, Z]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_sub_distrib]
  simp only [hEZ, Finset.sum_const, nsmul_eq_mul, lagCount]
  ring

/-- ECON Theorem 14.34. Replacing population scores by fitted scores does not change
the Bartlett sum in the limit. -/
theorem tendstoInMeasure_hat_sub_tilde {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C) (a c : Fin (p + 1)) :
    TendstoInMeasure P (fun n ω =>
      ∑ j ∈ Finset.range (2 * M n + 1), (1 - (((j : ℤ) - M n).natAbs : ℝ) / ((M n : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M n) ∧ (i : ℤ) - ((j : ℤ) - M n) < n
          then gU (olsB Y p n ω) a (win Y p ((((i : ℤ) - ((j : ℤ) - M n)).toNat : ℕ) : ℤ) ω) *
            gU (olsB Y p n ω) c (win Y p i ω) else 0) -
      ∑ j ∈ Finset.range (2 * M n + 1), (1 - (((j : ℤ) - M n).natAbs : ℝ) / ((M n : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - ((j : ℤ) - M n) ∧ (i : ℤ) - ((j : ℤ) - M n) < n
          then gU (nwBeta P Y p) a (win Y p ((i : ℤ) - ((j : ℤ) - M n)) ω) *
            gU (nwBeta P Y p) c (win Y p i ω) else 0))
      atTop (fun _ => 0) := by
  have hDm : TendstoInMeasure P (fun n ω =>
      ∑ e, |(2 * (M n : ℝ) + 1) * (olsB Y p n ω e - nwBeta P Y p e)|) atTop (fun _ => 0) := by
    have h := tendstoInMeasure_finset_sum (μ := P) Finset.univ (fun e _ =>
      Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const (h := fun x : ℝ => |x|)
        continuous_abs.continuousAt
        (tendstoInMeasure_ols_rate hY hS hr hMom p hMix hInnov hM hRate e))
    unfold olsB nwBeta
    simpa only [abs_zero, Finset.sum_const_zero] using h
  have hTn : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, env (win Y p k ω))
      atTop (fun _ => ∫ ω, env (win Y p 0 ω) ∂P) := by
    have hone : Tendsto (fun n : ℕ => (1 : ℝ) ^ 2 / n) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h := tendstoInMeasure_scaled_mean hY hS hr hMom p hMix measurable_env (c1 := 1)
      (fun w => by
        rw [abs_of_nonneg (env_nonneg w)]
        nlinarith [env_nonneg w]) hone
    have h' := tendstoInMeasure_add h (tendstoInMeasure_of_tendsto (μ := P)
      (c := fun _ => ∫ ω, env (win Y p 0 ω) ∂P) tendsto_const_nhds)
    refine h'.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => by simp)
    simp only
    ring
  have hconst := fun (x : ℝ) => tendstoInMeasure_of_tendsto (μ := P) (c := fun _ : ℕ => x)
    tendsto_const_nhds
  have hg := tendstoInMeasure_mul (tendstoInMeasure_mul (hconst 2) (tendstoInMeasure_add
    (tendstoInMeasure_mul (hconst (2 * cbeta (nwBeta P Y p))) hDm)
    (tendstoInMeasure_mul hDm hDm))) hTn
  refine tendstoInMeasure_zero_of_abs_le (fun n ω => abs_hat_sub_tilde_le (nwBeta P Y p)
    (olsB Y p n ω) (fun k => win Y p k ω) a c n (M n)) ?_
  refine hg.congr (fun n => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => by simp)

end Limits
end Hansen_METRICS.Ch14.NeweyWestAux
