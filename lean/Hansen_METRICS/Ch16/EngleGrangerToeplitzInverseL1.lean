import Hansen_METRICS.Ch16.EngleGrangerWeightedPredictor
import Hansen_METRICS.Ch16.EngleGrangerToeplitzNorm
import Mathlib.Analysis.PSeries

noncomputable section

open Matrix WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. An inverse-distance weight centered at a lag index. -/
def engleGrangerLagColumnWeight (d : ℤ) : ℝ := (1+|(d:ℝ)|)⁻¹

private theorem engleGrangerLagColumnWeight_summable : Summable (fun d : ℤ => engleGrangerLagColumnWeight d ^ 2) := by
  have hp (n : ℕ) : engleGrangerLagColumnWeight (n:ℤ)^2 = 1 / ((n+1:ℕ):ℝ)^2 := by
    simp [engleGrangerLagColumnWeight, abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n), inv_pow, one_div, add_comm]
  have hn (n : ℕ) : engleGrangerLagColumnWeight (-(n:ℤ))^2 = engleGrangerLagColumnWeight (n:ℤ)^2 := by
    simp [engleGrangerLagColumnWeight]
  have h : Summable (fun n : ℕ => engleGrangerLagColumnWeight (n:ℤ)^2) := by
    simp_rw [hp]
    exact ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).comp_injective Nat.succ_injective
  exact Summable.of_nat_of_neg h (h.congr fun n => (hn n).symm)

/-- ECON Theorem 16.20. A uniform Euclidean inverse bound and a summable
first weighted lag moment bound the absolute column sums of each finite
Toeplitz inverse, independently of the dimension. -/
theorem engleGranger_toeplitz_inverse_l1_column_bound (γ : ℤ → ℝ)
    (hγ : Summable (fun d : ℤ => |(d:ℝ)*γ d|)) {q : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (A : Matrix (Fin q) (Fin q) ℝ) (hToep : ∀ i j, A i j = γ ((i.val:ℤ)-j.val))
    (hA : IsUnit A.det) (hNorm : ‖A⁻¹‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ C = (√(2 * (∑' d : ℤ, engleGrangerLagColumnWeight d ^ 2))) *
      (B+(B^2)*(∑' d : ℤ, |(d:ℝ)*γ d|)) ∧
      ∀ j, ∑ i, |A⁻¹ i j| ≤ C := by
  classical
  let K : ℝ := ∑' d : ℤ, |(d:ℝ)*γ d|
  let W : ℝ := ∑' d : ℤ, engleGrangerLagColumnWeight d ^ 2
  let C : ℝ := √(2*W) * (B+B^2*K)
  have hK : 0 ≤ K := tsum_nonneg fun _ => abs_nonneg _
  have hW : 0 ≤ W := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨C,by positivity,rfl,?_⟩
  intro j
  let D : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal fun i => (i.val:ℝ)-j.val
  let A₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let D₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  let L₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
  let ej := EuclideanSpace.single j (1:ℝ)
  let x := L₀ ej
  have hCom : D*A-A*D = (fun i k => (((i.val:ℤ)-k.val:ℤ):ℝ)*γ ((i.val:ℤ)-k.val)) := by
    ext i k
    simp only [Matrix.sub_apply]
    rw [Matrix.diagonal_mul _ A, Matrix.mul_diagonal _ A, hToep]
    push_cast
    ring
  have hComN : ‖D*A-A*D‖ ≤ K := by
    rw [hCom]
    exact engleGranger_toeplitz_operatorNorm_le (fun t => (t:ℝ)*γ t) hγ q
  have hXL : A₀ x = ej := by
    have hm : A₀*L₀ = 1 := by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ = _
      rw [← map_mul,Matrix.mul_nonsing_inv _ hA,map_one]
    exact DFunLike.congr_fun hm ej
  have hEj : ‖ej‖ = 1 := by simp [ej,PiLp.norm_single]
  have hDEj : D₀ ej = 0 := by
    apply WithLp.ofLp_injective
    funext i
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) D) ej).ofLp i = 0
    rw [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal]
    simp only [ej,PiLp.single_apply]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  have hWeighted := engleGranger_weighted_finite_predictor_bounds A D hA hB hNorm hComN
    (le_rfl : ‖D*(D*A-A*D)-(D*A-A*D)*D‖ ≤ _) x
  change ‖x‖ ≤ B*‖A₀ x‖ ∧ ‖D₀ x‖ ≤ B*(‖D₀ (A₀ x)‖+K*‖x‖) ∧ _ at hWeighted
  rw [hXL,hEj,hDEj,norm_zero,mul_one,zero_add] at hWeighted
  have hx := hWeighted.1
  have hy : ‖D₀ x‖ ≤ B^2*K := hWeighted.2.1.trans (by
    calc
      _ ≤ B*(K*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hK) hB
      _ = _ := by ring)
  have hxi (i : Fin q) : x.ofLp i = A⁻¹ i j := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) ej).ofLp i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [ej,Matrix.mulVec, dotProduct]
  have hyi (i : Fin q) : (D₀ x).ofLp i = ((i.val:ℝ)-j.val)*x.ofLp i := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) D) x).ofLp i = _
    rw [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal]
  let a (i : Fin q) := engleGrangerLagColumnWeight ((i.val:ℤ)-j.val)
  let b (i : Fin q) := (1+|((i.val:ℝ)-j.val)|)*|x.ofLp i|
  have hab (i : Fin q) : a i * b i = |x.ofLp i| := by
    simp only [a,b,engleGrangerLagColumnWeight,Int.cast_sub,Int.cast_natCast]
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have ha : ∑ i, a i ^ 2 ≤ W := by
    let e (i : Fin q) : ℤ := (i.val:ℤ)-j.val
    have he : Function.Injective e := by
      intro i k heq
      apply Fin.ext
      exact Nat.cast_injective (R := ℤ) (sub_left_injective heq)
    simpa only [W,a,e,Function.comp_def,tsum_fintype] using
      tsum_comp_le_tsum_of_inj engleGrangerLagColumnWeight_summable (fun _ => sq_nonneg _) he
  have hb (i : Fin q) : b i ^ 2 ≤ 2*((x.ofLp i)^2+((D₀ x).ofLp i)^2) := by
    have h : b i = |x.ofLp i| + |(D₀ x).ofLp i| := by rw [hyi,abs_mul]; dsimp [b]; ring
    rw [h]
    nlinarith only [sq_nonneg (|x.ofLp i|-|(D₀ x).ofLp i|),sq_abs (x.ofLp i),sq_abs ((D₀ x).ofLp i)]
  have hb' : ∑ i, b i ^ 2 ≤ 2*(B+B^2*K)^2 := calc
    _ ≤ ∑ i, 2*((x.ofLp i)^2+((D₀ x).ofLp i)^2) := Finset.sum_le_sum fun i _ => hb i
    _ = 2*(‖x‖^2+‖D₀ x‖^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs,sq_abs]
    _ ≤ 2*(B+B^2*K)^2 := by
      have hx₂ := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have hy₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
      nlinarith only [hx₂,hy₂,mul_nonneg hB (mul_nonneg (sq_nonneg B) hK)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp only [hab,hxi] at hCS
  have hSq : (∑ i, |A⁻¹ i j|)^2 ≤ C^2 := calc
    _ ≤ (∑ i, a i ^ 2) * ∑ i, b i ^ 2 := hCS
    _ ≤ W * (2*(B+B^2*K)^2) :=
      mul_le_mul ha hb' (Finset.sum_nonneg fun i _ => sq_nonneg _) hW
    _ = C^2 := by rw [show C^2 = (√(2*W))^2*(B+B^2*K)^2 by dsimp [C]; ring,
      Real.sq_sqrt (by positivity)]; ring
  exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) (by dsimp [C]; positivity)).mp hSq

end Hansen_METRICS.Ch16
