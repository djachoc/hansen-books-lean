import Hansen_METRICS.AppB.AlgebraicAndMomentInequalities
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Operator-norm moments of a real symmetric matrix Rademacher series.

The proof applies a mixed trace estimate in two orthonormal eigenbases and
averages over pairs of sign assignments that differ in one coordinate.
The resulting moment bound has the dimension dependence needed for
Rudelson's covariance argument. See Tropp, *An Introduction to Matrix
Concentration Inequalities*, Section 4.7.2. -/

noncomputable section

open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

private abbrev Square (d : Type*) := Matrix d d ℝ

section Trace
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem diagonal_nat_pow (f : d → ℝ) (n : ℕ) :
    (diagonal f)^n = diagonal (fun i => f i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, diagonal_mul_diagonal']; rfl

private theorem hermitian_pow_diagonalized {A : Square d} (hA : A.IsHermitian) (n : ℕ) :
    A^n = (hA.eigenvectorUnitary : Square d) *
      diagonal (fun i => hA.eigenvalues i ^ n) * star (hA.eigenvectorUnitary : Square d) := by
  let U := hA.eigenvectorUnitary
  let D := diagonal hA.eigenvalues
  let F := Unitary.conjStarAlgAut ℝ (Square d) U
  have h : A = F D := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  calc
    A^n = F (D^n) := by rw [map_pow, ← h]
    _ = _ := by rw [show D^n = diagonal (fun i => hA.eigenvalues i^n) from diagonal_nat_pow _ _]; rfl

/-- The operator norm of a real symmetric matrix is the sup norm of its eigenvalues. -/
theorem norm_hermitian_eq_norm_eigenvalues {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [← pow_one A, hermitian_pow_diagonalized hA 1]
  simp only [pow_one, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

/-- The real matrix operator norm is monotone on the positive semidefinite cone. -/
theorem realPSD_opNorm_mono {A B : Matrix d d ℝ} (hA : A.PosSemidef)
    (hAB : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  rw [norm_hermitian_eq_norm_eigenvalues hA.isHermitian]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2
  intro i
  let z : EuclideanSpace ℝ d := hA.isHermitian.eigenvectorBasis i
  let x : d → ℝ := z.ofLp
  have hxx : x ⬝ᵥ x = 1 := by
    have hz : ‖z‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hs := z.norm_sq_eq
    rw [hz, one_pow] at hs
    simpa only [dotProduct, sq, Real.norm_eq_abs, abs_mul_abs_self, x] using hs.symm
  have hEig : hA.isHermitian.eigenvalues i = x ⬝ᵥ (A *ᵥ x) := by
    simpa only [RCLike.re_to_real, star_trivial, x, z] using hA.isHermitian.eigenvalues_eq i
  have hle := hAB.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hle
  have hB := (Hansen_METRICS.AppB.result_quadratic_inequality_b_18 B x).1
  rw [hxx, mul_one] at hB
  rw [Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i), hEig]
  linarith only [hB,hle]
private theorem trace_diagonal_pair (B : Square d) (x y : d → ℝ) :
    (B * diagonal x * star B * diagonal y).trace =
      ∑ i : d, ∑ j : d, (B i j)^2 * (x j * y i) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  ring

private theorem trace_cross_in_eigenbases {A H K : Square d} (hA : A.IsHermitian)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (r s : ℕ) :
    (A * H^r * A * K^s).trace =
      let B := star (hK.eigenvectorUnitary : Square d) * A * (hH.eigenvectorUnitary : Square d)
      ∑ i : d, ∑ j : d, (B i j)^2 * (hH.eigenvalues j ^ r * hK.eigenvalues i ^ s) := by
  let U := hH.eigenvectorUnitary
  let V := hK.eigenvectorUnitary
  let B : Square d := star (V : Square d) * A * (U : Square d)
  let x : d → ℝ := fun j => hH.eigenvalues j ^ r
  let y : d → ℝ := fun i => hK.eigenvalues i ^ s
  change (A * H^r * A * K^s).trace = ∑ i : d, ∑ j : d, (B i j)^2 * (x j * y i)
  have hB : star B = star (U : Square d) * A * (V : Square d) := by
    simp only [B, star_mul, hA.star_eq, star_star]
    rw [mul_assoc]
  rw [← trace_diagonal_pair B x y, hB]
  rw [show H^r = (U : Square d) * diagonal x * star (U : Square d)
    from hermitian_pow_diagonalized hH r]
  rw [show K^s = (V : Square d) * diagonal y * star (V : Square d)
    from hermitian_pow_diagonalized hK s]
  let T : Square d := A * (U : Square d) * diagonal x * star (U : Square d) *
    A * (V : Square d) * diagonal y
  calc
    _ = (T * star (V : Square d)).trace := by simp only [T,mul_assoc]
    _ = (star (V : Square d) * T).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [T,B,mul_assoc]

private theorem weighted_power_le_even_powers (x y : ℝ) (r s : ℕ) (hev : Even (r+s)) :
    x^r * y^s ≤ x^(r+s) + y^(r+s) := by
  have hx : |x|^(r+s) = x^(r+s) := by rw [← abs_pow, abs_of_nonneg (hev.pow_nonneg x)]
  have hy : |y|^(r+s) = y^(r+s) := by rw [← abs_pow, abs_of_nonneg (hev.pow_nonneg y)]
  calc
    x^r * y^s ≤ |x|^r * |y|^s := by
      rw [← abs_pow, ← abs_pow, ← abs_mul]
      exact le_abs_self _
    _ ≤ _ := by
      rcases le_total |x| |y| with h | h
      · calc
          _ ≤ |y|^r * |y|^s := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
          _ = y^(r+s) := by rw [← pow_add, hy]
          _ ≤ _ := le_add_of_nonneg_left (hev.pow_nonneg x)
      · calc
          _ ≤ |x|^r * |x|^s := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)
          _ = x^(r+s) := by rw [← pow_add, hx]
          _ ≤ _ := le_add_of_nonneg_right (hev.pow_nonneg y)

/-- A two-basis trace estimate for mixed powers with even total exponent. -/
private theorem trace_mixed_symmetric_pow_le {A H K : Square d} (hA : A.IsHermitian)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (r s : ℕ) (hev : Even (r+s)) :
    (A * H^r * A * K^s).trace ≤ (A^2 * H^(r+s)).trace + (A^2 * K^(r+s)).trace := by
  rw [show (A^2 * H^(r+s)).trace = (A * H^(r+s) * A * K^0).trace by
        rw [pow_zero, mul_one, Matrix.trace_mul_comm (A * H^(r+s)) A, ← mul_assoc, ← pow_two],
      show (A^2 * K^(r+s)).trace = (A * H^0 * A * K^(r+s)).trace by
        rw [pow_zero, mul_one, pow_two]]
  rw [trace_cross_in_eigenbases hA hH hK r s,
    trace_cross_in_eigenbases hA hH hK (r+s) 0,
    trace_cross_in_eigenbases hA hH hK 0 (r+s)]
  simp only [pow_zero, mul_one, one_mul, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left
    (weighted_power_le_even_powers (hH.eigenvalues j) (hK.eigenvalues i) r s hev) (sq_nonneg _)

end Trace

section Rademacher
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

/-- The real sign encoded by a Boolean. -/
def booleanSign (b : Bool) : ℝ := if b then 1 else -1

private theorem booleanSign_mul_self (b : Bool) : booleanSign b * booleanSign b = 1 := by
  cases b <;> norm_num [booleanSign]

private theorem booleanSign_not (b : Bool) : booleanSign (!b) = -booleanSign b := by
  cases b <;> norm_num [booleanSign]

/-- The signed sum of a fixed family of real square matrices. -/
def matrixRademacherSeries (A : ι → Matrix d d ℝ) (s : ι → Bool) : Matrix d d ℝ :=
  ∑ i, booleanSign (s i) • A i

private def flipSign (i : ι) (s : ι → Bool) : ι → Bool :=
  Function.update s i (!(s i))

omit [Fintype ι] in
private theorem flipSign_involutive (i : ι) : Function.Involutive (flipSign i) := by
  intro s
  funext j
  by_cases h : j = i
  · subst j
    simp [flipSign]
  · simp [flipSign, Function.update_of_ne h]

private theorem sum_flipSign (i : ι) (f : (ι → Bool) → ℝ) :
    (∑ s, f (flipSign i s)) = ∑ s, f s :=
  Fintype.sum_equiv ((flipSign_involutive i).toPerm (flipSign i)) _ _ fun _ => rfl

omit [Fintype d] [DecidableEq d] [DecidableEq ι] in
private theorem matrixRademacherSeries_isHermitian {A : ι → Square d}
    (hA : ∀ i, (A i).IsHermitian) (s : ι → Bool) : (matrixRademacherSeries A s).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [star_trivial, matrixRademacherSeries, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg (booleanSign (s k) * ·) ((hA k).isSymm.apply i j)

omit [Fintype d] [DecidableEq d] in
private theorem matrixRademacherSeries_sub_flip (A : ι → Square d) (i : ι) (s : ι → Bool) :
    matrixRademacherSeries A s - matrixRademacherSeries A (flipSign i s) =
      (2 * booleanSign (s i)) • A i := by
  rw [matrixRademacherSeries, matrixRademacherSeries, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [← sub_smul, show flipSign i s i = !(s i) by simp [flipSign], booleanSign_not]
    congr 1
    ring
  · intro j _ h
    simp [flipSign, Function.update_of_ne h]
  · simp

private theorem matrix_pow_sub_pow (A B : Square d) (q : ℕ) :
    A^q - B^q = ∑ j ∈ Finset.range q, A^j * (A-B) * B^(q-1-j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      A^(q+1) - B^(q+1) = (A^q - B^q)*B + A^q*(A-B) := by
        rw [pow_succ A, pow_succ B]
        noncomm_ring
      _ = _ := by
        rw [ih, Finset.sum_mul, Finset.sum_range_succ]
        rw [show q + 1 - 1 - q = 0 by omega, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_assoc]
        have hi' : i < q := Finset.mem_range.1 hi
        rw [← pow_succ, show q-1-i+1 = q+1-1-i by omega]

private theorem posSemidef_even_pow {A : Square d} (hA : A.IsHermitian) (p : ℕ) :
    (A^(2*p)).PosSemidef := by
  rw [Nat.mul_comm, pow_mul, pow_two]
  nth_rw 1 [← (hA.pow p).eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem trace_series_recurrence {A : ι → Square d} (hA : ∀ i, (A i).IsHermitian)
    (p : ℕ) :
    (∑ s : ι → Bool, ((matrixRademacherSeries A s)^(2*(p+1))).trace) ≤
      (2 * (2*(p:ℝ)+1) * ‖∑ i, (A i)^2‖) *
        (∑ s : ι → Bool, ((matrixRademacherSeries A s)^(2*p)).trace) := by
  classical
  let q : ℕ := 2*p+1
  let S := matrixRademacherSeries A
  let f (i : ι) (s : ι → Bool) := booleanSign (s i) * (A i * (S s)^q).trace
  let W (i : ι) (s : ι → Bool) := ((A i)^2 * (S s)^(2*p)).trace
  have hsym (s : ι → Bool) : (S s).IsHermitian := matrixRademacherSeries_isHermitian hA s
  have hSplit (s : ι → Bool) : ((S s)^(2*(p+1))).trace = ∑ i, f i s := by
    rw [show 2*(p+1)=q+1 by dsimp [q]; omega, pow_succ']
    change ((∑ i, booleanSign (s i) • A i) * (S s)^q).trace = _
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, f]
  have hflip (i : ι) (s : ι → Bool) :
      f i s + f i (flipSign i s) =
        2 * ∑ j ∈ Finset.range q, (A i * (S s)^j * A i * (S (flipSign i s))^(q-1-j)).trace := by
    let r := booleanSign (s i)
    have hsign : booleanSign (flipSign i s i) = -r := by
      simpa only [flipSign, Function.update_self] using booleanSign_not (s i)
    have h := matrixRademacherSeries_sub_flip A i s
    change S s - S (flipSign i s) = (2*r) • A i at h
    calc
      _ = r * (A i * ((S s)^q - (S (flipSign i s))^q)).trace := by
        dsimp only [f]
        rw [hsign, mul_sub, Matrix.trace_sub]
        dsimp only [r]
        ring
      _ = r * (∑ j ∈ Finset.range q,
          (2*r) * (A i * (S s)^j * A i * (S (flipSign i s))^(q-1-j)).trace) := by
        rw [matrix_pow_sub_pow, h, Finset.mul_sum, Matrix.trace_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_assoc]
      _ = _ := by
        rw [← Finset.mul_sum, ← mul_assoc]
        have hr : r*r = 1 := booleanSign_mul_self (s i)
        rw [show r * (2*r) = 2 by linarith only [hr]]
  have hPair (i : ι) : (∑ s, f i s) ≤ (2 * (q:ℝ)) * ∑ s, W i s := by
    have hEq : (∑ s, f i s) = ∑ s : ι → Bool, ∑ j ∈ Finset.range q,
        (A i * (S s)^j * A i * (S (flipSign i s))^(q-1-j)).trace := by
      have hsum := Finset.sum_congr (s₁ := (univ : Finset (ι → Bool))) rfl (fun s _ => hflip i s)
      rw [Finset.sum_add_distrib, sum_flipSign, ← Finset.mul_sum] at hsum
      linarith only [hsum]
    rw [hEq]
    calc
      _ ≤ ∑ s : ι → Bool, ∑ _j ∈ Finset.range q, (W i s + W i (flipSign i s)) := by
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro j hj
        have he : j + (q-1-j) = 2*p := by
          have hh := Finset.mem_range.1 hj
          dsimp only [q] at *
          omega
        simpa only [he, W] using
          trace_mixed_symmetric_pow_le (hA i) (hsym s) (hsym (flipSign i s)) j (q-1-j)
            (by rw [he]; exact even_two_mul p)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_flipSign]
        ring
  rw [Finset.sum_congr rfl (fun s _ => hSplit s), Finset.sum_comm]
  calc
    _ ≤ ∑ i, (2*(q:ℝ)) * ∑ s, W i s := Finset.sum_le_sum fun i _ => hPair i
    _ = (2*(q:ℝ)) * ∑ s, ((∑ i, (A i)^2) * (S s)^(2*p)).trace := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      simp only [W, Finset.sum_mul, Matrix.trace_sum]
    _ ≤ (2*(q:ℝ)) * (‖∑ i, (A i)^2‖ * (∑ s : ι → Bool, ((S s)^(2*p)).trace)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      exact (Hansen_METRICS.AppB.result_trace_inequality_b_17 _ (posSemidef_even_pow (hsym s) p)).1
    _ = _ := by push_cast [q]; ring


variable [Nonempty d]

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_even_pow_le_trace {A : Square d} (hA : A.IsHermitian) (p : ℕ) :
    ‖A‖^(2*p) ≤ (A^(2*p)).trace := by
  let U := hA.eigenvectorUnitary
  let f := hA.eigenvalues
  have hNorm : ‖A‖ = ‖f‖ := norm_hermitian_eq_norm_eigenvalues hA
  have hTr : (A^(2*p)).trace = ∑ i, f i ^ (2*p) := by
    rw [hermitian_pow_diagonalized hA]
    rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  obtain ⟨j, hj, hMax⟩ := Finset.exists_mem_eq_sup (univ : Finset d) univ_nonempty
    (fun i => ‖f i‖₊)
  have hNormj : ‖f‖ = ‖f j‖ := by
    exact congrArg NNReal.toReal ((Pi.nnnorm_def f).trans hMax)
  rw [hNorm, hNormj, hTr, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg ((even_two_mul p).pow_nonneg _)]
  exact Finset.single_le_sum (fun i _ => (even_two_mul p).pow_nonneg (f i)) hj

/-- Uniform average over all sign assignments. -/
def matrixRademacherAverage (f : (ι → Bool) → ℝ) : ℝ :=
  (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ s, f s

private theorem trace_moment_bound {A : ι → Square d} (hA : ∀ i, (A i).IsHermitian) (p : ℕ) :
    (∑ s : ι → Bool, ((matrixRademacherSeries A s)^(2*p)).trace) ≤
      (Fintype.card (ι → Bool) : ℝ) * (Fintype.card d : ℝ) *
        (4 * (p:ℝ) * ‖∑ i, (A i)^2‖)^p := by
  let C : ℝ := (Fintype.card (ι → Bool) : ℝ) * (Fintype.card d : ℝ)
  let V : ℝ := ‖∑ i, (A i)^2‖
  change _ ≤ C * (4 * (p:ℝ) * V)^p
  induction p with
  | zero => simp [C, Matrix.trace_one, nsmul_eq_mul]
  | succ p ih =>
    have hV : 0 ≤ V := norm_nonneg _
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
    have hStep₀ : 2 * (2*(p:ℝ)+1) * V ≤ 4*((p:ℝ)+1)*V := by
      apply mul_le_mul_of_nonneg_right _ hV
      linarith
    have hStep₁ : (4*(p:ℝ)*V)^p ≤ (4*((p:ℝ)+1)*V)^p := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hV
      linarith
    rw [Nat.cast_succ, pow_succ]
    calc
      _ ≤ (2*(2*(p:ℝ)+1)*V) * (∑ s : ι → Bool, ((matrixRademacherSeries A s)^(2*p)).trace) :=
        trace_series_recurrence hA p
      _ ≤ (2*(2*(p:ℝ)+1)*V) * (C*(4*(p:ℝ)*V)^p) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (4*((p:ℝ)+1)*V) * (C*(4*((p:ℝ)+1)*V)^p) :=
        mul_le_mul hStep₀ (mul_le_mul_of_nonneg_left hStep₁ hC) (by positivity) (by positivity)
      _ = _ := by ring

/-- The even moment of the operator norm of a real symmetric Rademacher series. -/
theorem matrixRademacherSeries_even_moment {A : ι → Matrix d d ℝ}
    (hA : ∀ i, (A i).IsHermitian) (p : ℕ) :
    matrixRademacherAverage (fun s => ‖matrixRademacherSeries A s‖^(2*p)) ≤
      (Fintype.card d : ℝ) * (4 * (p:ℝ) * ‖∑ i, (A i)^2‖)^p := by
  let c : ℝ := Fintype.card (ι → Bool)
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  change c⁻¹ * _ ≤ _
  have hPow : (∑ s : ι → Bool, ‖matrixRademacherSeries A s‖^(2*p)) ≤
      c * (Fintype.card d : ℝ) * (4 * (p:ℝ) * ‖∑ i, (A i)^2‖)^p :=
    (Finset.sum_le_sum fun s _ => norm_even_pow_le_trace (matrixRademacherSeries_isHermitian hA s) p)
      |>.trans (trace_moment_bound hA p)
  calc
    _ ≤ c⁻¹ * (c * (Fintype.card d : ℝ) * (4 * (p:ℝ) * ‖∑ i, (A i)^2‖)^p) :=
      mul_le_mul_of_nonneg_left hPow (inv_nonneg.mpr hc.le)
    _ = _ := by field_simp [hc.ne']

/-- First-norm moment of a real symmetric Rademacher series. Choosing the
moment index of order the log dimension yields the logarithmic bound. -/
theorem matrixRademacherSeries_average_norm {A : ι → Matrix d d ℝ}
    (hA : ∀ i, (A i).IsHermitian) {p : ℕ} (hp : 0 < p) :
    matrixRademacherAverage (fun s => ‖matrixRademacherSeries A s‖) ≤
      (Fintype.card d : ℝ) ^ ((2*(p:ℝ))⁻¹) * Real.sqrt (4*(p:ℝ)*‖∑ i, (A i)^2‖) := by
  let x (s : ι → Bool) := ‖matrixRademacherSeries A s‖
  let z := matrixRademacherAverage x
  let c : ℝ := Fintype.card (ι → Bool)
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have hz : 0 ≤ z := mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hOne : (∑ _s : ι → Bool, c⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  have hJ : z^(2*p) ≤ matrixRademacherAverage (fun s => (x s)^(2*p)) := by
    have h := (strictConvexOn_pow (show 2 ≤ 2*p by omega)).convexOn.map_sum_le
      (t := (univ : Finset (ι → Bool))) (p := x) (w := fun _ => c⁻¹)
      (fun _ _ => inv_nonneg.mpr hc.le) hOne (fun s _ => norm_nonneg (matrixRademacherSeries A s))
    simpa only [smul_eq_mul, ← Finset.mul_sum, matrixRademacherAverage, z, c] using h
  let v : ℝ := 4*(p:ℝ)*‖∑ i, (A i)^2‖
  have hv : 0 ≤ v := by dsimp [v]; positivity
  let t : ℝ := (2 * (p:ℝ))⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp' : (p:ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ z^(2*p))
    (hJ.trans (matrixRademacherSeries_even_moment hA p)) ht
  change (z^(2*p)) ^ t ≤ ((Fintype.card d : ℝ)*v^p)^t at h
  rw [← Real.rpow_natCast_mul hz,
    show ((2*p:ℕ):ℝ)*t=1 by push_cast; dsimp [t]; field_simp [hp'],
    Real.rpow_one, Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hv _),
    ← Real.rpow_natCast_mul hv,
    show (p:ℝ)*t=1/2 by dsimp [t]; field_simp [hp'],
    ← Real.sqrt_eq_rpow] at h
  exact h

/-- Operator-norm bound for a symmetric matrix Rademacher series with the logarithmic dimension factor. -/
theorem matrixRademacherSeries_average_norm_log
    {A : ι → Matrix d d ℝ} (hA : ∀ i, (A i).IsHermitian)
    (hd : 1 ≤ Real.log (Fintype.card d : ℝ)) :
    matrixRademacherAverage (fun s => ‖matrixRademacherSeries A s‖) ≤
      (Real.exp (1/2) * Real.sqrt 8) *
        Real.sqrt (Real.log (Fintype.card d : ℝ) * ‖∑ i, (A i)^2‖) := by
  let L := Real.log (Fintype.card d : ℝ)
  let p := ⌈L⌉₊
  let V : ℝ := ‖∑ i, (A i)^2‖
  have hd₀ : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hL : 0 < L := zero_lt_one.trans_le hd
  have hp : 0 < p := Nat.ceil_pos.2 hL
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.2 hp
  have hpl : L ≤ (p:ℝ) := Nat.le_ceil L
  have hpu : (p:ℝ) ≤ 2*L := by
    have h := Nat.ceil_lt_add_one hL.le
    change (p:ℝ) < L+1 at h
    change 1 ≤ L at hd
    linarith only [h,hd]
  have hDim : (Fintype.card d : ℝ)^((2*(p:ℝ))⁻¹) ≤ Real.exp (1/2) := by
    rw [Real.rpow_def_of_pos hd₀, Real.exp_le_exp]
    change L*(2*(p:ℝ))⁻¹ ≤ 1/2
    rw [← div_eq_mul_inv, div_le_iff₀ (show 0 < 2*(p:ℝ) by positivity)]
    linarith only [hpl]
  have hV : 0 ≤ V := norm_nonneg _
  have hVar : 4*(p:ℝ)*V ≤ 8*(L*V) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpu (by norm_num : 0 ≤ (4:ℝ))) hV
    linarith only [h]
  calc
    _ ≤ (Fintype.card d : ℝ)^((2*(p:ℝ))⁻¹) * Real.sqrt (4*(p:ℝ)*V) :=
      matrixRademacherSeries_average_norm hA hp
    _ ≤ Real.exp (1/2) * Real.sqrt (8*(L*V)) :=
      mul_le_mul hDim (Real.sqrt_le_sqrt hVar) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (8:ℝ)), ← mul_assoc]

end Rademacher
end Hansen_METRICS.Ch20
