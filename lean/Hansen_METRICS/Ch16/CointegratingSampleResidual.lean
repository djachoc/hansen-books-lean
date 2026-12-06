import Hansen_METRICS.Ch16.CointegratingGridMoments
import Hansen_METRICS.Ch16.CointegratingModelSample

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

private theorem cointegrating_deterministic_posDef {n : ℕ} (hn : 2 ≤ n) (trend : Bool) :
    let D := cointegratingDeterministicDesign n trend
    (Dᵀ*D).PosDef := by
  cases trend
  · apply (Ch03.posDef_transpose_mul_self_iff _).2
    intro x y hxy
    ext i
    have h := congrFun hxy (⟨0,by omega⟩ : Fin n)
    fin_cases i
    simpa [mulVec,dotProduct,cointegratingDeterministicDesign] using h
  · apply (Ch03.posDef_transpose_mul_self_iff _).2
    intro x y hxy
    have h0 := congrFun hxy (⟨0,by omega⟩ : Fin n)
    have h1 := congrFun hxy (⟨1,by omega⟩ : Fin n)
    change (∑ i : Fin 2, cointegratingDeterministicDesign n true ⟨0,by omega⟩ i * x i) =
      (∑ i : Fin 2, cointegratingDeterministicDesign n true ⟨0,by omega⟩ i * y i) at h0
    change (∑ i : Fin 2, cointegratingDeterministicDesign n true ⟨1,by omega⟩ i * x i) =
      (∑ i : Fin 2, cointegratingDeterministicDesign n true ⟨1,by omega⟩ i * y i) at h1
    norm_num [cointegratingDeterministicDesign,Fin.sum_univ_two] at h0 h1
    have hx0 : x 0 = y 0 := by linarith only [h0,h1]
    have hx1 : x 1 = y 1 := by linarith only [h0,h1]
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
private theorem annih_preserves_normal_residual {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    (hD : (Dᵀ*D).PosDef) (w r : Fin n → ℝ) (b : Fin k → ℝ)
    (hr : w = D *ᵥ b + r) (hN : Dᵀ *ᵥ r = 0) :
    Ch03.annih D *ᵥ w = r := by
  rw [hr,Matrix.mulVec_add,Matrix.mulVec_mulVec,Ch03.annih_mul_self_design hD,
    Matrix.zero_mulVec,zero_add,Ch03.annih,Matrix.sub_mulVec,Matrix.one_mulVec,Ch03.hat]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

private theorem cointegrating_sample_grid_projection {m n : ℕ} (hn : 2 ≤ n)
    (trend : Bool) (p : UnitPath (m+1)) (j : Fin m) :
    Ch03.annih (cointegratingDeterministicDesign n trend) *ᵥ
      (fun t => p (cointegratingGridTime n t,j.succ)) =
        (fun t => cointegratingGridPath n trend p (cointegratingGridTime n t,j)) := by
  let D := cointegratingDeterministicDesign n trend
  let b : Fin (if trend then 2 else 1) → ℝ := fun i => if i.val = 0
    then cointegratingGridAffine n trend p 0 j.succ
    else (n:ℝ)⁻¹ * cointegratingGridAffine n trend p 1 j.succ
  let w : Fin n → ℝ := fun t => p (cointegratingGridTime n t,j.succ)
  let x : Fin n → ℝ := fun t => cointegratingGridPath n trend p (cointegratingGridTime n t,j)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX : ∀ t : Fin n, x t = w t - cointegratingGridAffine n trend p 0 j.succ -
      (cointegratingGridTime n t : ℝ) * cointegratingGridAffine n trend p 1 j.succ := fun _ => rfl
  have hb : ∀ t : Fin n, (D *ᵥ b) t = cointegratingGridAffine n trend p 0 j.succ +
      (cointegratingGridTime n t : ℝ) * cointegratingGridAffine n trend p 1 j.succ := by
    intro t
    cases trend with
    | false =>
      simp [D,b,cointegratingDeterministicDesign,mulVec,dotProduct,cointegratingGridAffine,cointegratingCoefRows]
    | true =>
      rw [cointegratingGridTime_val]
      change (∑ i : Fin 2, D t i*b i) = _
      simp only [Fin.sum_univ_two,D,b,cointegratingDeterministicDesign]
      norm_num
      ring
  have hf : w = D *ᵥ b+x := by
    funext t
    rw [Pi.add_apply,hb,hX]
    ring
  apply annih_preserves_normal_residual D (cointegrating_deterministic_posDef hn trend) _ _ b hf
  cases trend with
  | false =>
    have hx (t : Fin n) : x t = w t - (n:ℝ)⁻¹ * ∑ i : Fin n, w i := by
      rw [hX]
      simp [cointegratingGridAffine,cointegratingCoefRows,weightedLevelGridReadout,
        cointegratingGridTime,w]
    ext i
    fin_cases i
    simp only [D,cointegratingDeterministicDesign,mulVec,dotProduct,transpose_apply,ite_true,
      one_mul,Pi.zero_apply,hx,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ hnR,one_mul,sub_self]
  | true =>
    let E := trendDesignMatrix n
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,(n:ℝ)]
    let a : Fin 2 → ℝ := fun i => cointegratingGridAffine n true p i j.succ
    have hE (t : Fin n) (l : Fin 2) : E t l = if l = 0 then 1 else (cointegratingGridTime n t : ℝ) := by
      rw [cointegratingGridTime_val]
      fin_cases l <;> simp [E,trendDesignMatrix,linearTrendDesign]
    have hDE : D = E*S := by
      ext t l
      rw [Matrix.mul_diagonal,hE]
      rw [cointegratingGridTime_val]
      fin_cases l
      · simp [D,cointegratingDeterministicDesign]
      · simp [D,cointegratingDeterministicDesign,div_mul_cancel₀ _ hnR]
    have hEA : x = w-E *ᵥ a := by
      funext t
      rw [Pi.sub_apply,hX]
      simp only [mulVec,dotProduct,Fin.sum_univ_two,hE,ite_true,one_mul,Fin.one_eq_zero_iff,
        Fin.isValue, a]
      norm_num
      ring
    have hUs (B : Matrix (Fin 2) (Fin 2) ℝ) : IsUnit ((n:ℝ)⁻¹ • B) ↔ IsUnit B :=
      isUnit_smul_iff (Units.mk0 _ (inv_ne_zero hnR)) B
    have hDU : IsUnit (Dᵀ*D) := (cointegrating_deterministic_posDef hn true).isUnit
    have hEU : IsUnit (Eᵀ*E) := by
      rw [hDE,Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Sᵀ Eᵀ E] at hDU
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hDU)
    have hMU : IsUnit (trendGram n) := (hUs _).2 hEU
    have hRows (i : Fin 2) :
        cointegratingCoefRows (weightedLevelGridReadout (fun _ => 1) n 0 n n p)
          (weightedLevelGridReadout id n 0 n n p) i j.succ =
          (n:ℝ)⁻¹ * (Eᵀ *ᵥ w) i := by
      unfold cointegratingCoefRows
      simp only [mulVec,dotProduct,Matrix.transpose_apply,hE]
      fin_cases i <;> simp [weightedLevelGridReadout,cointegratingGridTime,w]
    have ha : a = (trendGram n)⁻¹ *ᵥ ((n:ℝ)⁻¹ • (Eᵀ *ᵥ w)) := by
      funext i
      simp only [a,cointegratingGridAffine,ite_true,Matrix.mul_apply,mulVec,dotProduct,
        Pi.smul_apply,smul_eq_mul,hRows]
    have hN : Eᵀ *ᵥ x = 0 := by
      rw [hEA,Matrix.mulVec_sub,Matrix.mulVec_mulVec,ha,Matrix.mulVec_mulVec]
      have hh : (Eᵀ * E) * (trendGram n)⁻¹ = (n:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc
          _ = ((n:ℝ) • trendGram n) * (trendGram n)⁻¹ := by
            simp only [trendGram,E,smul_smul,mul_inv_cancel₀ hnR,one_smul]
          _ = _ := by rw [Matrix.smul_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMU)]
      rw [hh,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,mul_inv_cancel₀ hnR,one_smul,sub_self]
    rw [hDE,Matrix.transpose_mul,← Matrix.mulVec_mulVec,hN,Matrix.mulVec_zero]

private theorem cointegrating_sample_gridtime_partialSum {Ω : Type*} {m n : ℕ}
    (u : VectorSeries Ω m) (ω : Ω) (t : Fin n) (j : Fin m) :
    normalizedPartialSumPath u n ω (cointegratingGridTime n t,j) =
      (Real.sqrt n)⁻¹*(vectorPartialSum u (t.val+1) ω).ofLp j := by
  change (Real.sqrt n)⁻¹*(vectorPartialSum u (seriesGridIndex n (levelGridTime n (t.val+1))).val ω).ofLp j = _
  rw [seriesGridIndex_levelGridTime n (t.val+1),min_eq_right (Nat.succ_le_of_lt t.isLt)]

/-- ECON Theorem 16.19. The residualized raw common trends are exactly
the residualized normalized partial-sum path multiplied by the square root of n. -/
theorem cointegrating_sample_residual_eq {Ω : Type*} {m n : ℕ} (hn : 2 ≤ n) (trend : Bool)
    (Y u : VectorSeries Ω (m+1)) (drift2 : Fin m → ℝ) (ω : Ω)
    (hDrift : trend = false → drift2 = 0)
    (hCommon : ∀ (t : ℕ) (j : Fin m),
      (Y (t:ℤ) ω).ofLp j.succ = (Y 0 ω).ofLp j.succ + (t:ℝ)*drift2 j +
        (vectorPartialSum u t ω).ofLp j.succ) :
    let D := cointegratingDeterministicDesign n trend
    let X := cointegratingStochasticDesign n (fun t => Y t ω)
    Ch03.annih D * X = (Real.sqrt n) • (fun t j =>
      cointegratingGridPath n trend (normalizedPartialSumPath u n ω) (cointegratingGridTime n t,j) :
        Matrix (Fin n) (Fin m) ℝ) := by
  intro D X
  ext t j
  let b : Fin (if trend then 2 else 1) → ℝ := fun i => if i.val = 0
    then (Y 0 ω).ofLp j.succ else drift2 j
  let p := normalizedPartialSumPath u n ω
  let w (s : Fin n) : ℝ := p (cointegratingGridTime n s,j.succ)
  have hS : Real.sqrt (n:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < n by omega)))
  have hX : (fun s => X s j) = D *ᵥ b + (Real.sqrt n) • w := by
    funext s
    change (Y ((s.val:ℤ)+1) ω).ofLp j.succ = (D *ᵥ b) s + Real.sqrt n * w s
    rw [show (s.val:ℤ)+1 = ((s.val+1:ℕ):ℤ) by simp, hCommon]
    rw [show w s = p (cointegratingGridTime n s,j.succ) from rfl,
      cointegrating_sample_gridtime_partialSum, ← mul_assoc, mul_inv_cancel₀ hS, one_mul]
    have hb : (D *ᵥ b) s = (Y 0 ω).ofLp j.succ + ((s.val+1:ℕ):ℝ)*drift2 j := by
      cases trend with
      | false => simp [D,b,cointegratingDeterministicDesign,mulVec,dotProduct,hDrift rfl]
      | true =>
        change (∑ i : Fin 2, D s i*b i) = _
        simp only [Fin.sum_univ_two,D,b,cointegratingDeterministicDesign]
        norm_num
    rw [hb]
  change (Ch03.annih D *ᵥ (fun s => X s j)) t = _
  rw [hX,Matrix.mulVec_add,Matrix.mulVec_mulVec,Ch03.annih_mul_self_design
    (cointegrating_deterministic_posDef hn trend),Matrix.zero_mulVec,zero_add, Matrix.mulVec_smul]
  rw [cointegrating_sample_grid_projection hn trend p j]
  rfl

/-- ECON Theorem 16.19. The residualized raw Gram agrees with its normalized grid readout. -/
theorem cointegrating_sample_gram_eq {Ω : Type*} {m n : ℕ} (hn : 2 ≤ n) (trend : Bool)
    (Y u : VectorSeries Ω (m+1)) (drift2 : Fin m → ℝ) (ω : Ω)
    (hDrift : trend = false → drift2 = 0)
    (hCommon : ∀ (t : ℕ) (j : Fin m),
      (Y (t:ℤ) ω).ofLp j.succ = (Y 0 ω).ofLp j.succ + (t:ℝ)*drift2 j +
        (vectorPartialSum u t ω).ofLp j.succ) :
    let D := cointegratingDeterministicDesign n trend
    let X := cointegratingStochasticDesign n (fun t => Y t ω)
    let R := Ch03.annih D * X
    ((n:ℝ)^2)⁻¹ • (Rᵀ * R) =
      cointegratingGridGram n trend (normalizedPartialSumPath u n ω) := by
  intro D X R
  have hz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : R = (Real.sqrt n) • (fun t j =>
      cointegratingGridPath n trend (normalizedPartialSumPath u n ω) (cointegratingGridTime n t,j) :
        Matrix (Fin n) (Fin m) ℝ) :=
    cointegrating_sample_residual_eq hn trend Y u drift2 ω hDrift hCommon
  let W : Matrix (Fin n) (Fin m) ℝ := fun t j =>
    cointegratingGridPath n trend (normalizedPartialSumPath u n ω) (cointegratingGridTime n t,j)
  ext i j
  rw [hr]
  change ((n:ℝ)^2)⁻¹ * (∑ t : Fin n, (Real.sqrt n*W t i)*(Real.sqrt n*W t j)) =
    (n:ℝ)⁻¹ * ∑ t : Fin n, W t i* W t j
  have hp (t : Fin n) : (Real.sqrt n*W t i)*(Real.sqrt n*W t j) = (n:ℝ)*(W t i*W t j) := by
    calc
      _ = (Real.sqrt n)^2*(W t i*W t j) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  simp_rw [hp,← Finset.mul_sum,← mul_assoc]
  have he : ((n:ℝ)^2)⁻¹*(n:ℝ) = (n:ℝ)⁻¹ := by field_simp
  rw [he]
/-- ECON Theorem 16.19. Nonsingularity of the normalized residual Gram
and full rank of the deterministic columns imply full rank of the original design. -/
theorem cointegrating_sample_full_rank {n m : ℕ} (hn : 2 ≤ n) (trend : Bool)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) :
    let D := cointegratingDeterministicDesign n trend
    let X := cointegratingStochasticDesign n Y
    let R := Ch03.annih D * X
    IsUnit (((n:ℝ)^2)⁻¹ • (Rᵀ*R)) → ((Matrix.fromCols D X)ᵀ * Matrix.fromCols D X).PosDef := by
  intro D X R hG
  have hD : (Dᵀ*D).PosDef := cointegrating_deterministic_posDef hn trend
  have hU : IsUnit (Rᵀ*R) :=
    (isUnit_smul_iff (Units.mk0 ((n:ℝ)^2)⁻¹
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))) (Rᵀ*R)).mp hG
  have hR : (Rᵀ*R).PosDef := ((Matrix.posSemidef_conjTranspose_mul_self R).posDef_iff_isUnit).mpr
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)
  apply (Ch03.posDef_fromCols_iff D X).mpr
  refine ⟨hD,?_⟩
  have he : Rᵀ*R = Xᵀ * Ch03.annih D * X := by
    unfold R
    rw [Matrix.transpose_mul,Ch03.annih_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (Ch03.annih D),
      Ch03.annih_idempotent hD,Matrix.mul_assoc]
  rw [← he]
  exact hR

end Hansen_METRICS.Ch16
