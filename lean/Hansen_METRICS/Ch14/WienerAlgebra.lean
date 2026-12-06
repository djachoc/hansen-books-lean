import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

open Filter Function Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch14

private def causalWeight (s n : ℕ) : ℝ := ((n : ℝ) + 1) ^ s

private theorem causalWeight_pos (s n : ℕ) : 0 < causalWeight s n := by
  unfold causalWeight
  positivity

private theorem causalWeight_ge_one (s n : ℕ) : 1 ≤ causalWeight s n := by
  unfold causalWeight
  exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem causalWeight_mul (s i j : ℕ) :
    causalWeight s (i + j) ≤ causalWeight s i * causalWeight s j := by
  unfold causalWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ _
  push_cast
  nlinarith only [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private def normWeightedCoeff (s : ℕ) (f : PowerSeries ℂ) (n : ℕ) : ℝ :=
  causalWeight s n * ‖PowerSeries.coeff n f‖

private theorem normWeightedCoeff_nonneg (s : ℕ) (f : PowerSeries ℂ) (n : ℕ) :
    0 ≤ normWeightedCoeff s f n :=
  mul_nonneg (causalWeight_pos s n).le (norm_nonneg _)

private theorem normWeightedCoeff_mul_le (s : ℕ) (f g : PowerSeries ℂ) (n : ℕ) :
    normWeightedCoeff s (f * g) n ≤ ∑ ij ∈ Finset.antidiagonal n,
      normWeightedCoeff s f ij.1 * normWeightedCoeff s g ij.2 := by
  unfold normWeightedCoeff
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ causalWeight s n *
        ∑ ij ∈ Finset.antidiagonal n, ‖PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (causalWeight_pos s n).le
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ij hij
      have h := Finset.mem_antidiagonal.mp hij
      rw [← h, norm_mul]
      calc
        _ ≤ (causalWeight s ij.1 * causalWeight s ij.2) *
            (‖PowerSeries.coeff ij.1 f‖ * ‖PowerSeries.coeff ij.2 g‖) :=
          mul_le_mul_of_nonneg_right (causalWeight_mul _ _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring

private def weightedCausalAlgebra (s : ℕ) : Subalgebra ℂ (PowerSeries ℂ) where
  carrier := {f | Summable (normWeightedCoeff s f)}
  add_mem' := by
    intro f g hf hg
    apply (hf.add hg).of_nonneg_of_le (normWeightedCoeff_nonneg s (f + g))
    intro n
    simp only [normWeightedCoeff, map_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (causalWeight_pos s n).le
  mul_mem' := by
    intro f g hf hg
    have hh := hf.mul_of_nonneg hg (normWeightedCoeff_nonneg s f) (normWeightedCoeff_nonneg s g)
    exact (summable_sum_mul_antidiagonal_of_summable_mul hh).of_nonneg_of_le
      (normWeightedCoeff_nonneg s (f * g)) (normWeightedCoeff_mul_le s f g)
  algebraMap_mem' := by
    intro c
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    change causalWeight s n * ‖PowerSeries.coeff n (PowerSeries.C c)‖ = 0
    rw [PowerSeries.coeff_C_of_ne_zero hn', norm_zero, mul_zero]

private abbrev CausalSeries (s : ℕ) := ↥(weightedCausalAlgebra s)

private def weightSeries (s : ℕ) : CausalSeries s →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 1 where
  toFun f := ⟨fun n => (causalWeight s n : ℂ) * PowerSeries.coeff n f.1, by
    apply memℓp_gen
    have hf : Summable (normWeightedCoeff s f.1) := f.2
    exact hf.congr (fun n => by norm_num [norm_mul, normWeightedCoeff, abs_of_pos (causalWeight_pos s n)])⟩
  map_add' f g := by
    ext n
    simp only [lp.coeFn_add, Subalgebra.coe_add, map_add, mul_add, Pi.add_apply]
  map_smul' c f := by
    ext n
    simp only [lp.coeFn_smul, Subalgebra.coe_smul, PowerSeries.coeff_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private theorem weightSeries_injective (s : ℕ) : Injective (weightSeries s) := by
  intro f g h
  apply Subtype.ext
  ext n
  have hn := congrArg (fun x : lp (fun _ : ℕ => ℂ) 1 => x n) h
  change (causalWeight s n : ℂ) * PowerSeries.coeff n f.1 =
    (causalWeight s n : ℂ) * PowerSeries.coeff n g.1 at hn
  exact mul_left_cancel₀ (by exact_mod_cast (causalWeight_pos s n).ne') hn

private theorem weightSeries_surjective (s : ℕ) : Surjective (weightSeries s) := by
  intro f
  let g := PowerSeries.mk (fun n => f n / (causalWeight s n : ℂ))
  have hG (n : ℕ) : normWeightedCoeff s g n = ‖f n‖ := by
    change causalWeight s n * ‖PowerSeries.coeff n (PowerSeries.mk (fun k => f k / (causalWeight s k : ℂ)))‖ = _
    rw [PowerSeries.coeff_mk, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (causalWeight_pos s n)]
    field_simp [(causalWeight_pos s n).ne']
  have hg : Summable (normWeightedCoeff s g) := by
    have h := (lp.memℓp f).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    exact h.congr fun n => by rw [hG, ENNReal.toReal_one, Real.rpow_one]
  refine ⟨⟨g, hg⟩, ?_⟩
  ext n
  change (causalWeight s n : ℂ) *
    PowerSeries.coeff n (PowerSeries.mk (fun k => f k / (causalWeight s k : ℂ))) = f n
  rw [PowerSeries.coeff_mk, ← mul_div_assoc, mul_div_cancel_left₀ _]
  exact_mod_cast (causalWeight_pos s n).ne'

private theorem norm_weightSeries (s : ℕ) (f : CausalSeries s) :
    ‖weightSeries s f‖ = ∑' n, normWeightedCoeff s f.1 n := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, Real.rpow_one]
  apply tsum_congr
  intro n
  change ‖(causalWeight s n : ℂ) * PowerSeries.coeff n f.1‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (causalWeight_pos s n)]
  rfl

private abbrev causalNormedAddGroup (s : ℕ) : NormedAddCommGroup (CausalSeries s) :=
  NormedAddCommGroup.induced _ _ (weightSeries s) (weightSeries_injective s)

private instance causalNormedCommRing (s : ℕ) : NormedCommRing (CausalSeries s) where
  __ := (inferInstance : CommRing (CausalSeries s))
  __ := (causalNormedAddGroup s).toMetricSpace
  __ := (causalNormedAddGroup s).toNorm
  dist_eq f g := (causalNormedAddGroup s).dist_eq f g
  norm_mul_le f g := by
    change ‖weightSeries s (f * g)‖ ≤ ‖weightSeries s f‖ * ‖weightSeries s g‖
    rw [norm_weightSeries, norm_weightSeries, norm_weightSeries]
    have hf : Summable (normWeightedCoeff s f.1) := f.2
    have hg : Summable (normWeightedCoeff s g.1) := g.2
    have hfg := hf.mul_of_nonneg hg (normWeightedCoeff_nonneg s f.1) (normWeightedCoeff_nonneg s g.1)
    rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
    exact (show Summable (normWeightedCoeff s (f * g).1) from (f * g).2).tsum_le_tsum
      (normWeightedCoeff_mul_le s f.1 g.1)
      (summable_sum_mul_antidiagonal_of_summable_mul hfg)

private theorem causalNorm_def (s : ℕ) (f : CausalSeries s) :
    ‖f‖ = ∑' n, normWeightedCoeff s f.1 n := norm_weightSeries s f

private instance causalNormedAlgebra (s : ℕ) : NormedAlgebra ℂ (CausalSeries s) where
  __ := (inferInstance : Algebra ℂ (CausalSeries s))
  norm_smul_le a f := by
    change ‖weightSeries s (a • f)‖ ≤ ‖a‖ * ‖weightSeries s f‖
    rw [map_smul, norm_smul]

private instance causalComplete (s : ℕ) : CompleteSpace (CausalSeries s) := by
  have hIso : Isometry (weightSeries s) := Isometry.of_dist_eq fun _ _ => rfl
  apply (completeSpace_iff_isComplete_range hIso.isUniformInducing).mpr
  rw [(weightSeries_surjective s).range_eq]
  exact isComplete_univ

private theorem coeff_causal_monomial (s n : ℕ) :
    Summable (normWeightedCoeff s ((PowerSeries.X : PowerSeries ℂ) ^ n)) := by
  apply summable_of_ne_finset_zero (s := {n})
  intro k hk
  have hk' : k ≠ n := by simpa only [Finset.mem_singleton] using hk
  simp [normWeightedCoeff, PowerSeries.coeff_X_pow, hk']

private def causalX (s : ℕ) : CausalSeries s :=
  ⟨PowerSeries.X, by
    change Summable (normWeightedCoeff s PowerSeries.X)
    simpa only [pow_one] using coeff_causal_monomial s 1⟩

private theorem causalX_pow_norm (s n : ℕ) :
    ‖causalX s ^ n‖ = causalWeight s n := by
  rw [causalNorm_def, tsum_eq_single n]
  · simp [normWeightedCoeff, causalX]
  · intro i hi
    simp [normWeightedCoeff, causalX, PowerSeries.coeff_X_pow, hi]

private instance causalNormOne (s : ℕ) : NormOneClass (CausalSeries s) :=
  ⟨by simpa [causalWeight] using causalX_pow_norm s 0⟩

private def causalCoeff (s n : ℕ) : CausalSeries s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => PowerSeries.coeff n f.1
      map_add' := fun f g => by simp
      map_smul' := fun a f => by simp }
    1 fun f => by
      rw [one_mul, causalNorm_def]
      change ‖PowerSeries.coeff n f.1‖ ≤ ∑' i, normWeightedCoeff s f.1 i
      calc
        _ ≤ normWeightedCoeff s f.1 n :=
          le_mul_of_one_le_left (norm_nonneg (PowerSeries.coeff n f.1)) (causalWeight_ge_one s n)
        _ ≤ _ := (show Summable (normWeightedCoeff s f.1) from f.2).le_tsum n
          (fun k _ => normWeightedCoeff_nonneg s f.1 k)

private theorem coefficient_monomials_summable (s : ℕ) (f : CausalSeries s) :
    Summable (fun n => PowerSeries.coeff n f.1 • causalX s ^ n) := by
  refine Summable.of_norm ?_
  have hf : Summable (normWeightedCoeff s f.1) := f.2
  exact hf.congr fun n => by rw [norm_smul, causalX_pow_norm, normWeightedCoeff, mul_comm]

private theorem causalSum_monomials (s : ℕ) (f : CausalSeries s) :
    (∑' n, PowerSeries.coeff n f.1 • causalX s ^ n) = f := by
  apply Subtype.ext
  ext k
  change causalCoeff s k (∑' n, PowerSeries.coeff n f.1 • causalX s ^ n) = _
  rw [ContinuousLinearMap.map_tsum _ (coefficient_monomials_summable s f)]
  rw [tsum_eq_single k]
  · simp [causalCoeff, causalX]
  · intro n hn
    have h : k ≠ n := Ne.symm hn
    simp [causalCoeff, causalX, PowerSeries.coeff_X_pow, h]

set_option maxHeartbeats 1600000 in
private theorem causal_character_X_norm (s : ℕ) (φ : CausalSeries s →ₐ[ℂ] ℂ) :
    ‖φ (causalX s)‖ ≤ 1 := by
  by_contra hn
  have hz : 1 < ‖φ (causalX s)‖ := lt_of_not_ge hn
  let d := ‖φ (causalX s)‖
  have hd : 0 < d := zero_lt_one.trans hz
  have hi : d⁻¹ < 1 := (inv_lt_one₀ hd).2 hz
  have hDecay := (tendsto_pow_const_mul_const_pow_of_lt_one s (inv_nonneg.mpr hd.le) hi).const_mul
    ((2 : ℝ) ^ s)
  simp only [mul_zero] at hDecay
  have hLower : (1 : ℝ) ≤ 0 := ge_of_tendsto hDecay (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hₙ
    have h := AlgHom.norm_apply_le_self φ (causalX s ^ n)
    rw [map_pow, norm_pow, causalX_pow_norm] at h
    change d ^ n ≤ causalWeight s n at h
    have hWeight : causalWeight s n ≤ ((2 : ℝ) ^ s) * (n : ℝ) ^ s := by
      rw [causalWeight, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ _
      have hₙ' : (1 : ℝ) ≤ n := by exact_mod_cast hₙ
      linarith
    have hLast := mul_le_mul_of_nonneg_right (h.trans hWeight) (pow_nonneg (inv_nonneg.mpr hd.le) n)
    rw [← mul_pow, mul_inv_cancel₀ hd.ne', one_pow, mul_assoc] at hLast
    exact hLast)
  norm_num at hLower

private theorem causal_character_eval (s : ℕ) (φ : CausalSeries s →ₐ[ℂ] ℂ)
    (b : CausalSeries s) :
    φ b = ∑' n, PowerSeries.coeff n b.1 * φ (causalX s) ^ n := by
  calc
    φ b = φ (∑' n, PowerSeries.coeff n b.1 • causalX s ^ n) := by rw [causalSum_monomials]
    _ = _ := by
      change φ.toContinuousLinearMap (∑' n, PowerSeries.coeff n b.1 • causalX s ^ n) = _
      rw [ContinuousLinearMap.map_tsum _ (coefficient_monomials_summable s b)]
      simp [map_smul, map_pow, smul_eq_mul]

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 14.19. In the polynomially weighted causal Wiener algebra,
a power series with no zero in the closed unit disk has a convolution inverse
with the same weighted absolute summability. -/
theorem exists_weighted_causal_inverse (s : ℕ) (b : ℕ → ℂ)
    (hb : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖b n‖))
    (hnz : ∀ z : ℂ, ‖z‖ ≤ 1 → (∑' n : ℕ, b n * z ^ n) ≠ 0) :
    ∃ a : ℕ → ℂ, Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖a n‖) ∧
      PowerSeries.mk a * PowerSeries.mk b = 1 := by
  let B : CausalSeries s := ⟨PowerSeries.mk b, by
    change Summable (fun n => normWeightedCoeff s (PowerSeries.mk b) n)
    simpa only [normWeightedCoeff, causalWeight, PowerSeries.coeff_mk] using hb⟩
  have hu : IsUnit B := by
    by_contra hn
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hn
    let φ : CausalSeries s →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom χ
    have he := causal_character_eval s φ B
    have hZero : φ B = 0 := hχ
    exact hnz (φ (causalX s)) (causal_character_X_norm s φ)
      (by simpa only [B, PowerSeries.coeff_mk] using he.symm.trans hZero)
  obtain ⟨u, hu⟩ := hu
  let A : CausalSeries s := ↑u⁻¹
  have hAB : A * B = 1 := by rw [← hu]; exact Units.inv_mul u
  let a := fun n => PowerSeries.coeff n A.1
  have ha : PowerSeries.mk a = A.1 := by ext n; simp [a]
  refine ⟨a, A.2, ?_⟩
  rw [ha]
  exact congrArg (fun f : CausalSeries s => f.1) hAB


private theorem summable_causal_eval_norm {s : ℕ} (f : CausalSeries s)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ => ‖PowerSeries.coeff n f.1 * z ^ n‖) := by
  have h := f.2
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simp only [norm_mul, norm_pow, normWeightedCoeff]
  calc
    _ ≤ ‖PowerSeries.coeff n f.1‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (causalWeight_ge_one _ _)

private def causalEval (s : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : CausalSeries s →+* ℂ where
  toFun f := ∑' n : ℕ, PowerSeries.coeff n f.1 * z ^ n
  map_zero' := by simp
  map_one' := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one, hn]
  map_add' f g := by
    simp only [Subalgebra.coe_add, map_add, add_mul]
    exact (summable_causal_eval_norm f hz).of_norm.tsum_add
      (summable_causal_eval_norm g hz).of_norm
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_causal_eval_norm f hz) (summable_causal_eval_norm g hz)]
    refine tsum_congr fun n => ?_
    rw [Subalgebra.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    ring

private theorem causalMatrix_eval {s : ℕ} {ι : Type*}
    (B : Matrix ι ι (CausalSeries s)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    B.map (causalEval s z hz) =
      ∑' n : ℕ, z ^ n • Matrix.of (fun i j => PowerSeries.coeff n (B i j).1) := by
  let f (n : ℕ) : Matrix ι ι ℂ := z ^ n • Matrix.of (fun i j => PowerSeries.coeff n (B i j).1)
  have hEntry (i j : ι) : Summable (fun n => f n i j) := by
    simpa only [f, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_comm] using
      (summable_causal_eval_norm (B i j) hz).of_norm
  have hf : Summable f := Pi.summable.mpr fun i => Pi.summable.mpr (hEntry i)
  ext i j
  change (∑' n : ℕ, PowerSeries.coeff n (B i j).1 * z ^ n) = (∑' n, f n) i j
  have hSum : HasSum (fun n => f n i j) ((∑' n, f n) i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum i) j
  rw [← hSum.tsum_eq]
  exact tsum_congr fun n => mul_comm _ _

set_option maxHeartbeats 1400000 in
/-- ECON Theorem 15.3. A matrix transfer function invertible on the closed
unit disk has a two-sided formal convolution inverse with the same polynomial
weights, and the inverse series evaluates to the pointwise matrix inverse. -/
theorem exists_weighted_matrix_causal_inverse (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Matrix ι ι ℂ)
    (hB : ∀ i j, Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖B n i j‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit ((∑' n : ℕ, z ^ n • B n).det)) :
    ∃ A : ℕ → Matrix ι ι ℂ,
      (∀ i j, Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖A n i j‖)) ∧
      (Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j)) *
        Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j)) = 1) ∧
      (Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j)) *
        Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j)) = 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → (∑' n : ℕ, z ^ n • A n) = (∑' n : ℕ, z ^ n • B n)⁻¹) := by
  let D : Matrix ι ι (CausalSeries s) :=
    fun i j => ⟨PowerSeries.mk (fun n => B n i j),
      by
        change Summable (fun n => normWeightedCoeff s (PowerSeries.mk (fun n => B n i j)) n)
        simpa only [normWeightedCoeff, causalWeight, PowerSeries.coeff_mk] using hB i j⟩
  have hCoeff (n : ℕ) :
      Matrix.of (fun i j => PowerSeries.coeff n (D i j).1) = B n := by
    ext i j
    simp [D]
  have hUnit : IsUnit D.det := by
    by_contra h
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero h
    let φ : CausalSeries s →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom χ
    let z := φ (causalX s)
    have hz : ‖z‖ ≤ 1 := causal_character_X_norm s φ
    have he : D.map φ = D.map (causalEval s z hz) := by
      ext i j
      exact causal_character_eval s φ (D i j)
    have hzD : D.map φ = ∑' n : ℕ, z ^ n • B n := by
      rw [he, causalMatrix_eval D hz]
      exact tsum_congr fun n => congrArg (fun M : Matrix ι ι ℂ => z ^ n • M) (hCoeff n)
    have hZero : φ D.det = 0 := hχ
    rw [φ.map_det] at hZero
    change (D.map φ).det = 0 at hZero
    rw [hzD] at hZero
    exact (IsUnit.ne_zero (hInv z hz)) hZero
  let C : Matrix ι ι (CausalSeries s) := D⁻¹
  have hCD : C * D = 1 := Matrix.nonsing_inv_mul D hUnit
  have hDC : D * C = 1 := Matrix.mul_nonsing_inv D hUnit
  let A (n : ℕ) : Matrix ι ι ℂ :=
    Matrix.of (fun i j => PowerSeries.coeff n (C i j).1)
  let inc := (weightedCausalAlgebra s).val.toRingHom
  have incA : C.map inc = Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j)) := by
    ext i j n
    simp [A, inc]
  have incB : D.map inc = Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j)) := rfl
  refine ⟨A, fun i j => (C i j).2, ?_, ?_, ?_⟩
  · have hm := congrArg (fun M : Matrix ι ι (CausalSeries s) => M.map inc) hCD
    rw [Matrix.map_mul,
      Matrix.map_one _ inc.map_zero inc.map_one, incA, incB] at hm
    exact hm
  · have hm := congrArg (fun M : Matrix ι ι (CausalSeries s) => M.map inc) hDC
    rw [Matrix.map_mul,
      Matrix.map_one _ inc.map_zero inc.map_one, incA, incB] at hm
    exact hm
  · intro z hz
    let ev := causalEval s z hz
    have hEvalD : D.map ev = ∑' n : ℕ, z ^ n • B n := by
      rw [causalMatrix_eval D hz]
      exact tsum_congr fun n => congrArg (fun M : Matrix ι ι ℂ => z ^ n • M) (hCoeff n)
    have hEvalC : C.map ev = ∑' n : ℕ, z ^ n • A n := causalMatrix_eval C hz
    have hm := congrArg (fun M : Matrix ι ι (CausalSeries s) => M.map ev) hCD
    rw [Matrix.map_mul,
      Matrix.map_one _ ev.map_zero ev.map_one, hEvalD, hEvalC] at hm
    exact (Matrix.inv_eq_left_inv hm).symm


set_option maxHeartbeats 1300000 in
/-- ECON Theorem 15.3. The inverse of a real transfer function has real
coefficients, with weighted summability and both convolution identities. -/
theorem exists_weighted_real_matrix_causal_inverse (s : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ → Matrix ι ι ℝ)
    (hB : ∀ i j, Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖B n i j‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 →
      IsUnit ((∑' n : ℕ, z ^ n • (B n).map Complex.ofReal).det)) :
    ∃ A : ℕ → Matrix ι ι ℝ,
      (∀ i j, Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖A n i j‖)) ∧
      (Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j)) *
        Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j)) = 1) ∧
      (Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j)) *
        Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j)) = 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (∑' n : ℕ, z ^ n • (A n).map Complex.ofReal) =
          (∑' n : ℕ, z ^ n • (B n).map Complex.ofReal)⁻¹) := by
  let D (n : ℕ) := (B n).map Complex.ofReal
  obtain ⟨C, hC, hCD, hDC, hVal⟩ := exists_weighted_matrix_causal_inverse s D
    (fun i j => by simpa only [D, Matrix.map_apply, Complex.norm_real] using hB i j) hInv
  let L : Matrix ι ι (PowerSeries ℂ) := Matrix.of (fun i j => PowerSeries.mk (fun n => C n i j))
  let M : Matrix ι ι (PowerSeries ℂ) := Matrix.of (fun i j => PowerSeries.mk (fun n => D n i j))
  change L * M = 1 at hCD
  change M * L = 1 at hDC
  let σ := PowerSeries.map (starRingEnd ℂ)
  have hM : M.map σ = M := by
    ext i j n
    simp [M, D, σ, PowerSeries.coeff_map]
  have hL : L.map σ = L := by
    have h := congrArg (fun N : Matrix ι ι (PowerSeries ℂ) => N.map σ) hCD
    rw [Matrix.map_mul, Matrix.map_one _ σ.map_zero σ.map_one, hM] at h
    exact Matrix.left_inv_eq_left_inv h hCD
  have hReal (n : ℕ) (i j : ι) : ((C n i j).re : ℂ) = C n i j := by
    have h := congrArg (fun N : Matrix ι ι (PowerSeries ℂ) => PowerSeries.coeff n (N i j)) hL
    have hs : (starRingEnd ℂ) (C n i j) = C n i j := by
      simpa only [L, σ, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_mk] using h
    have hi := congrArg Complex.im hs
    simp only [Complex.conj_im] at hi
    apply Complex.ext
    · simp
    · simp
      linarith
  let A (n : ℕ) : Matrix ι ι ℝ := Matrix.of (fun i j => (C n i j).re)
  have hAC (n : ℕ) : (A n).map Complex.ofReal = C n := Matrix.ext fun i j => hReal n i j
  let incl := PowerSeries.map Complex.ofRealHom
  have injectiveMap : Injective (fun N : Matrix ι ι (PowerSeries ℝ) => N.map incl) := by
    intro N Q h
    apply Matrix.ext
    intro i j
    apply PowerSeries.map_injective Complex.ofRealHom Complex.ofReal_injective
    exact congrArg (fun K : Matrix ι ι (PowerSeries ℂ) => K i j) h
  have hmapA : (Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j))).map incl = L := by
    ext i j n
    simp only [incl, L, A, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_mk]
    exact hReal n i j
  have hmapB : (Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j))).map incl = M := by
    ext i j n
    simp [incl, M, D, PowerSeries.coeff_map]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply (hC i j).congr
    intro n
    have hNorm : ‖A n i j‖ = ‖C n i j‖ := by
      rw [← congrArg (fun N : Matrix ι ι ℂ => N i j) (hAC n)]
      simp
    rw [hNorm]
  · apply injectiveMap
    change (Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j)) *
      Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j))).map incl = (1 : Matrix ι ι (PowerSeries ℝ)).map incl
    rw [Matrix.map_mul, Matrix.map_one _ incl.map_zero incl.map_one, hmapA, hmapB]
    exact hCD
  · apply injectiveMap
    change (Matrix.of (fun i j => PowerSeries.mk (fun n => B n i j)) *
      Matrix.of (fun i j => PowerSeries.mk (fun n => A n i j))).map incl = (1 : Matrix ι ι (PowerSeries ℝ)).map incl
    rw [Matrix.map_mul, Matrix.map_one _ incl.map_zero incl.map_one, hmapA, hmapB]
    exact hDC
  · intro z hz
    simp only [hAC]
    exact hVal z hz

end Hansen_METRICS.Ch14
