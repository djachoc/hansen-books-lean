import Hansen_METRICS.Ch12.LIMLReadout

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Hansen_METRICS.Ch12

set_option maxHeartbeats 550000 in
/-- ECON Theorem 12.18. Joint reduced-form sample moments in the two
normalizations used by the weak-instrument LIML limit. -/
theorem weakIV_scaled_reduced_grams {n d ℓ : ℕ} (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ) (U : Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin ℓ) (Fin d) ℝ) :
    let s := Real.sqrt (n : ℝ)
    let c := (n : ℝ)⁻¹
    let F := s⁻¹ • (Z * L) + U
    let Q := c • (Zᵀ * Z)
    let Ξ := s⁻¹ • (Zᵀ * U)
    let V := Q * L + Ξ
    let A := Vᵀ * Q⁻¹ * V
    Fᵀ * projMat Z * F = A ∧
    c • (Fᵀ * annihMat Z * F) =
      c • (Uᵀ * U) + c • (Lᵀ * Q * L + Lᵀ * Ξ + Ξᵀ * L - A) := by
  intro s c F Q Ξ V A
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : c ≠ 0 := inv_ne_zero hnR.ne'
  have hs2 : s * s = (n : ℝ) := Real.mul_self_sqrt hnR.le
  have hsInv : s⁻¹ * s⁻¹ = c := by
    change _ = (n : ℝ)⁻¹
    rw [← hs2, _root_.mul_inv_rev]
  have hScale : s⁻¹ * (c⁻¹ * s⁻¹) = 1 := by
    rw [mul_left_comm, hsInv, inv_mul_cancel₀ hc]
  have hV : s⁻¹ • (Zᵀ * F) = V := by
    simp only [F, Q, Ξ, V, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_smul, hsInv, Matrix.mul_assoc]
  have hA : Fᵀ * projMat Z * F = A := by
    change _ = Vᵀ * (c • (Zᵀ * Z))⁻¹ * V
    rw [← hV, Ch07.matrix_smul_inv hc]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hScale, one_smul, Matrix.mul_assoc, projMat]
  have hFF : Fᵀ * F = Lᵀ * Q * L + Lᵀ * Ξ + Ξᵀ * L + Uᵀ * U := by
    dsimp only [F, Q, Ξ]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
      hsInv, Matrix.transpose_transpose, Matrix.mul_assoc]
    abel
  refine ⟨hA, ?_⟩
  rw [annihMat, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hA, hFF]
  simp only [smul_add, smul_sub]
  abel

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 12.18. The projected and residualized sample joint
moments expressed through the normalized reduced-form score and Gram matrices. -/
theorem weakIV_joint_sample_moments {Ω : Type*} {k ℓ : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k)))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (C : Matrix (Fin ℓ) (Fin k) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    let X (i : ℕ) (w : Ω) : EuclideanSpace ℝ (Fin k) :=
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i w).ofLp) +
        WithLp.toLp 2 (fun j => u i w (Fin.natAdd 1 j))
    let Y (i : ℕ) (w : Ω) : ℝ := ⟪X i w, β⟫ +
      (u i w (Fin.castAdd k (0 : Fin 1)) -
        ⟪(WithLp.toLp 2 (fun j => u i w (Fin.natAdd 1 j)) : EuclideanSpace ℝ (Fin k)), β⟫)
    let Xmat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => X i.1 ω j
    let Zmat : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i j => Z i.1 ω j
    let y : Fin n → ℝ := fun i => Y i.1 ω
    let E := endogMat y Xmat
    let R : Matrix (Fin k) (Fin (1+k)) ℝ := Matrix.of fun i =>
      Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
    let L := C * R
    let Q := sampleCrossMat Z Z n ω
    let T := sampleCrossMat u u n ω
    let Ξ := weakIVXi ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, weakIVScore (u i ω,Z i ω))
    let V := Q * L + Ξ
    let A := Vᵀ * Q⁻¹ * V
    let c := (n : ℝ)⁻¹
    Eᵀ * projMat Zmat * E = A ∧
    c • (Eᵀ * annihMat Zmat * E) =
      T + c • (Lᵀ * Q * L + Lᵀ * Ξ + Ξᵀ * L - A) := by
  intro X Y Xmat Zmat y E R L Q T Ξ V A c
  let U : Matrix (Fin n) (Fin (1+k)) ℝ := Matrix.of fun i j => u i.1 ω j
  let J : Fin k → Fin (1+k) := Fin.natAdd 1
  let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
  let s := Real.sqrt (n : ℝ)
  have hX : Xmat = s⁻¹ • (Zmat * C) + U.submatrix id J := by
    ext i j
    simp only [Xmat, X, J, Zmat, U, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, s,
      Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    congr 2
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hy : y = Xmat *ᵥ β.ofLp + U *ᵥ γ := by
    funext i
    simp [y,Y, Xmat,U, γ, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_add,
      Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm]
  have hE : E = s⁻¹ • (Zmat * L) + U := by
    change endogMat y Xmat = _
    rw [hy, hX]
    have h := ivEndog_eq_reduced_form (s⁻¹ • (Zmat * C)) U β.ofLp
    simpa only [Matrix.smul_mul, Matrix.mul_assoc, L] using h
  have hQ : Q = c • (Zmatᵀ * Zmat) := by
    ext a b
    simp only [Q, c, sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Zmat]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (Z i ω) a * (Z i ω) b)]
  have hT : T = c • (Uᵀ * U) := by
    ext a b
    simp only [T, c, sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply, U]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (u i ω) a * (u i ω) b)]
  have hΞ : Ξ = s⁻¹ • (Zmatᵀ * U) := by
    ext a b
    have hsum : (∑ i ∈ range n, weakIVScore (u i ω, Z i ω)).ofLp (b,a) =
        ∑ i ∈ range n, u i ω b * Z i ω a := by simp [weakIVScore]
    simp only [Ξ, weakIVXi, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Zmat, U, PiLp.smul_apply, s]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Z i ω a * u i ω b)]
    change (Real.sqrt n)⁻¹ * (∑ i ∈ range n, weakIVScore (u i ω, Z i ω)).ofLp (b,a) = _
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h := weakIV_scaled_reduced_grams hn Zmat U L
  simpa only [hE, V, A, hQ, hT, hΞ, c, s] using h

/-- ECON Theorem 12.18. The finite-sample LIML coefficient uses the adjusted
projected moment with the residual moment and eigenvalue in matching units. -/
theorem weakIV_liml_sample_readout {Ω : Type*} {k ℓ : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k)))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (C : Matrix (Fin ℓ) (Fin k) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    let X (i : ℕ) (w : Ω) : EuclideanSpace ℝ (Fin k) :=
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i w).ofLp) +
        WithLp.toLp 2 (fun j => u i w (Fin.natAdd 1 j))
    let Y (i : ℕ) (w : Ω) : ℝ := ⟪X i w, β⟫ +
      (u i w (Fin.castAdd k (0 : Fin 1)) -
        ⟪(WithLp.toLp 2 (fun j => u i w (Fin.natAdd 1 j)) : EuclideanSpace ℝ (Fin k)), β⟫)
    let Xmat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => X i.1 ω j
    let Zmat : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i j => Z i.1 ω j
    let y : Fin n → ℝ := fun i => Y i.1 ω
    let R : Matrix (Fin k) (Fin (1+k)) ℝ := Matrix.of fun i =>
      Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
    let L := C * R
    let Q := sampleCrossMat Z Z n ω
    let T := sampleCrossMat u u n ω
    let Ξ := weakIVXi ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, weakIVScore (u i ω,Z i ω))
    let V := Q * L + Ξ
    let A := Vᵀ * Q⁻¹ * V
    let c := (n : ℝ)⁻¹
    let B := T + c • (Lᵀ * Q * L + Lᵀ * Ξ + Ξᵀ * L - A)
    kClassMat (limlKappaMat y (0 : Matrix (Fin n) (Fin 0) ℝ) Xmat Zmat) Xmat Zmat y =
      ivCoefficientFromMoments (A - positiveIVRayleigh A B • B) := by
  intro X Y Xm Zm y R L Q T Ξ V A c B
  let D := endogMat y Xm
  by_cases hn : 0 < n
  · have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr hn)
    have h := weakIV_joint_sample_moments u Z C β n hn ω
    have hA : Dᵀ * projMat Zm * D = A := h.1
    have hB : c • (Dᵀ * annihMat Zm * D) = B := h.2
    have hμ : limlMuMat y (0 : Matrix (Fin n) (Fin 0) ℝ) Xm Zm =
        c * positiveIVRayleigh A B := by
      rw [limlMuMat_eq_joint_moments Xm Zm y hc]
      change positiveIVRayleigh (c • (Dᵀ * projMat Zm * D)) (c • (Dᵀ * annihMat Zm * D)) = _
      rw [hA, hB, positiveIVRayleigh_num_smul _ _ hc]
    unfold limlKappaMat
    rw [hμ, kClassMat_eq_joint_moments _ _ _ _ (c := 1) one_ne_zero, one_smul, one_smul]
    change ivCoefficientFromMoments (Dᵀ * projMat Zm * D -
      (c * positiveIVRayleigh A B) • (Dᵀ * annihMat Zm * D)) = _
    rw [hA, mul_comm c, ← smul_smul, hB]
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hGram (M : Matrix (Fin 0) (Fin 0) ℝ) : Dᵀ * M * D = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    have hA : A = 0 := by
      have hQ : Q = 0 := by simp [Q, sampleCrossMat]
      have hΞ : Ξ = 0 := by ext i j; simp [Ξ, weakIVXi, PiLp.zero_apply]
      simp [A, V, hQ, hΞ]
    have hB : B = 0 := by simp [B, T, c, sampleCrossMat]
    unfold limlKappaMat
    rw [kClassMat_eq_joint_moments _ _ _ _ (c := 1) one_ne_zero, one_smul, one_smul]
    change ivCoefficientFromMoments (Dᵀ * projMat Zm * D -
      limlMuMat y (0 : Matrix (Fin 0) (Fin 0) ℝ) Xm Zm • (Dᵀ * annihMat Zm * D)) = _
    rw [hGram, hGram, hA, hB]
    simp only [smul_zero]

end Hansen_METRICS.Ch12
