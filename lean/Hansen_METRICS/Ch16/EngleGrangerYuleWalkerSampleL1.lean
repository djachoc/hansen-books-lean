import Hansen_METRICS.Ch16.EngleGrangerGrowingGram

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Absolute column sums bound the matrix action in
coefficient ℓ¹, with a constant independent of the number of lags. -/
theorem engleGranger_mulVec_l1_le {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ)
    (x : Fin q → ℝ) {B : ℝ} (hB : ∀ j, ∑ i, |A i j| ≤ B) :
    ∑ i, |(A *ᵥ x) i| ≤ B*(∑ i, |x i|) := calc
  _ ≤ ∑ i, ∑ j, |A i j * x j| := Finset.sum_le_sum fun i _ =>
    Finset.abs_sum_le_sum_abs (fun j => A i j * x j) Finset.univ
  _ = ∑ j, (∑ i, |A i j|)*|x j| := by
    rw [Finset.sum_comm]
    simp only [abs_mul,Finset.sum_mul]
  _ ≤ ∑ j, B*|x j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hB j) (abs_nonneg _)
  _ = _ := by rw [Finset.mul_sum]

/-- ECON Theorem 16.20. If the population inverse is uniformly ℓ¹ bounded,
a small ℓ¹ matrix perturbation and lag-response perturbation give ℓ¹
consistency of the coefficients in the feasible finite normal equations. -/
theorem engleGranger_yuleWalker_sample_l1_error {q : ℕ} (A G : Matrix (Fin q) (Fin q) ℝ)
    (a b : Fin q → ℝ) {B δ C : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hG : IsUnit G.det) (hA : IsUnit A.det) (hInv : ∀ j, ∑ i, |G⁻¹ i j| ≤ B)
    (hD : ∀ j, ∑ i, |(G-A) i j| ≤ δ) (hSmall : B*δ ≤ 1/2)
    (hC : ∑ i, |(G⁻¹ *ᵥ b) i| ≤ C) :
    ∑ i, |(A⁻¹ *ᵥ a) i - (G⁻¹ *ᵥ b) i| ≤
      2*B*((∑ i, |a i-b i|) + δ*C) := by
  let x := A⁻¹ *ᵥ a
  let y := G⁻¹ *ᵥ b
  let u := x-y
  let z := (a-b)+(G-A)*ᵥ y
  have hx : A *ᵥ x = a := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hA,Matrix.one_mulVec]
  have hy : G *ᵥ y = b := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hU : G *ᵥ u = z + (G-A)*ᵥ u := by
    dsimp [z,u]
    simp only [Matrix.mulVec_sub,Matrix.sub_mulVec,hx,hy]
    abel
  have hWrite : u = G⁻¹ *ᵥ (z+(G-A)*ᵥ u) := by
    rw [← hU,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hG,Matrix.one_mulVec]
  let L (v : Fin q → ℝ) := ∑ i, |v i|
  have hL0 (v : Fin q → ℝ) : 0 ≤ L v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hTri (v w : Fin q → ℝ) : L (v+w) ≤ L v+L w := by
    dsimp [L]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (v i) (w i)
  have hz : L z ≤ L (a-b)+δ*C := (hTri (a-b) ((G-A)*ᵥ y)).trans (add_le_add_right
    ((engleGranger_mulVec_l1_le (G-A) y hD).trans (mul_le_mul_of_nonneg_left hC hδ)) _)
  have hu : L u ≤ B*(L z+δ*L u) := calc
    _ = L (G⁻¹ *ᵥ (z+(G-A)*ᵥ u)) := congrArg L hWrite
    _ ≤ B*L (z+(G-A)*ᵥ u) := engleGranger_mulVec_l1_le _ _ hInv
    _ ≤ B*(L z+δ*L u) := mul_le_mul_of_nonneg_left
      ((hTri z _).trans (add_le_add_right (engleGranger_mulVec_l1_le (G-A) u hD) _)) hB
  have H : (B*δ)*L u ≤ (1/2)*L u := mul_le_mul_of_nonneg_right hSmall (hL0 u)
  have hZ := mul_le_mul_of_nonneg_left hz hB
  change L u ≤ 2*B*(L (a-b)+δ*C)
  linarith only [show L u ≤ B*L z+(B*δ)*L u by convert hu using 1; ring,H,hZ]

/-- ECON Theorem 16.20. Comparing two nested finite Yule-Walker systems
costs at most the omitted absolute coefficient tail, multiplied by the
covariance column bound and the smaller system's inverse column bound. -/
theorem engleGranger_yuleWalker_restrict_l1_error {k q : ℕ} (e : Fin k ↪ Fin q)
    (A : Matrix (Fin q) (Fin q) ℝ) (x a : Fin q → ℝ) (hAx : A *ᵥ x = a)
    {M B : ℝ} (hB : 0 ≤ B) (hA : ∀ j, ∑ i, |A i j| ≤ M)
    (G : Matrix (Fin k) (Fin k) ℝ) (hEq : G = A.submatrix e e)
    (hG : IsUnit G.det) (hInv : ∀ j, ∑ i, |G⁻¹ i j| ≤ B) :
    ∑ i, |(G⁻¹ *ᵥ (a ∘ e)) i-x (e i)| ≤
      (B*M) * ∑ j ∈ Finset.univ \ (Finset.univ.map e), |x j| := by
  classical
  let s : Finset (Fin q) := Finset.univ.map e
  let t : Finset (Fin q) := Finset.univ \ s
  let tail (i : Fin k) : ℝ := ∑ j ∈ t, A (e i) j*x j
  have hMain : a ∘ e - G *ᵥ (x ∘ e) = tail := by
    funext i
    have hs : s ⊆ (Finset.univ : Finset (Fin q)) := Finset.subset_univ _
    have hS := Finset.sum_sdiff hs (f := fun j => A (e i) j*x j)
    change (a (e i))-(∑ j : Fin k, G i j*x (e j)) = _
    rw [hEq]
    have hXs : (∑ j : Fin k, (A.submatrix e e) i j*x (e j)) =
        ∑ j ∈ s, A (e i) j*x j := by rw [Finset.sum_map]; rfl
    rw [hXs,← hAx]
    change (∑ j : Fin q, A (e i) j*x j) - (∑ j ∈ s, A (e i) j*x j) = _
    rw [← hS]
    dsimp [tail,t]
    ring
  have hRead : G⁻¹ *ᵥ (a ∘ e) - x ∘ e = G⁻¹ *ᵥ tail := by
    rw [← hMain,Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hG,Matrix.one_mulVec]
  have hTail : ∑ i, |tail i| ≤ M * ∑ j ∈ t, |x j| := calc
    _ ≤ ∑ i : Fin k, ∑ j ∈ t, |A (e i) j*x j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ t, (∑ i, |A (e i) j|)*|x j| := by
      rw [Finset.sum_comm]
      simp only [abs_mul,Finset.sum_mul]
    _ ≤ ∑ j ∈ t, M*|x j| := by
      apply Finset.sum_le_sum
      intro j _
      have hb : ∑ i : Fin k, |A (e i) j| ≤ M := calc
        _ = ∑ i ∈ s, |A i j| := by rw [Finset.sum_map]
        _ ≤ ∑ i, |A i j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => abs_nonneg _
        _ ≤ M := hA j
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]
  change (∑ i, |(G⁻¹ *ᵥ (a ∘ e)-x ∘ e) i|) ≤ _
  rw [hRead, mul_assoc]
  exact (engleGranger_mulVec_l1_le G⁻¹ tail hInv).trans (mul_le_mul_of_nonneg_left hTail hB)

end Hansen_METRICS.Ch16
