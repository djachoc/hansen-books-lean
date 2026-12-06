import Hansen_METRICS.Ch16.JohansenAffineVECM

/-! Removing the admissible deterministic terms of a finite VECM. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 700000 in
/-- ECON Theorem 16.22. Under the non-I(2) condition, each admissible affine deterministic
VECM term is absorbed by an affine shift of the observed levels.
For a constant intercept, the slope of that shift is determined in
the permanent coordinates by the complementary intercept. -/
theorem johansen_remove_affine_deterministic_terms_with_loading {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (G : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hC : IsUnit (Apᵀ*(1-∑ j,G j)*Bp))
    (Y E : ℤ → TimeSeriesL2 P m) (a b : EuclideanSpace ℝ (Fin m))
    (hb : b.ofLp ∈ Set.range A.mulVec)
    (hRec : ∀ t : ℤ, Y t-Y (t-1) =
      woldApply (A*Bᵀ) (Y (t-1)) + constantTimeSeriesL2 P (a+(t:ℝ) • b) + E t +
        ∑ j : Fin p, woldApply (G j) (Y (t-j.val-1)-Y (t-j.val-2))) :
    ∃ v w : EuclideanSpace ℝ (Fin m),
      (Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ)) w = b ∧
      (b = 0 → (Apᵀ*(1-∑ j,G j)) *ᵥ w.ofLp = -(Apᵀ *ᵥ a.ofLp) ∧
        (Apᵀ *ᵥ a.ofLp = 0 → w = 0)) ∧
      let X (t : ℤ) := Y t + constantTimeSeriesL2 P (v+(t:ℝ) • w)
      ∀ t : ℤ, X t-X (t-1) =
        woldApply (A*Bᵀ) (X (t-1)) + E t +
          ∑ j : Fin p, woldApply (G j) (X (t-j.val-1)-X (t-j.val-2)) := by
  let K := Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ)
  let H : Matrix (Fin m) (Fin m) ℝ := 1-∑ j,G j
  let J := Matrix.toEuclideanCLM (𝕜:=ℝ) H
  obtain ⟨w₁,hw₁⟩ : ∃ z, K z = b := johansen_loading_range_lift A B hB b hb
  let z₁ := if b=0 then 0 else w₁
  have hz₁ : K z₁ = b := by
    by_cases h : b=0 <;> simp [z₁,h,hw₁]
  let a₁ := a+b+J z₁
  let M := Apᵀ*H*Bp
  let z₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Bp *ᵥ (M⁻¹ *ᵥ (Apᵀ *ᵥ a₁.ofLp)))
  let w := z₁-z₂
  have hz₂ : K z₂ = 0 := by
    apply WithLp.ofLp_injective 2
    change (A*Bᵀ) *ᵥ (Bp *ᵥ (M⁻¹ *ᵥ (Apᵀ *ᵥ a₁.ofLp))) = 0
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hOB,Matrix.mul_zero,Matrix.zero_mulVec]
  have hw : K w = b := by rw [map_sub,hz₁,hz₂,sub_zero]
  have hz₂' : (Apᵀ*H) *ᵥ z₂.ofLp = Apᵀ *ᵥ a₁.ofLp := by
    change (Apᵀ*H) *ᵥ (Bp *ᵥ (M⁻¹ *ᵥ (Apᵀ *ᵥ a₁.ofLp))) = _
    rw [Matrix.mulVec_mulVec,show Apᵀ*H*Bp = M from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC),Matrix.one_mulVec]
  let a₂ := a+b+J w
  have ha₂ : a₂ = a₁-J z₂ := by
    simp only [a₂,a₁,w,map_sub,add_sub_assoc]
  have hJ (x : EuclideanSpace ℝ (Fin m)) : Apᵀ *ᵥ (J x).ofLp = (Apᵀ*H) *ᵥ x.ofLp := by
    simp only [J,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_mulVec]
  have hZero : Apᵀ *ᵥ a₂.ofLp = 0 := by
    rw [ha₂,WithLp.ofLp_sub,Matrix.mulVec_sub,hJ,hz₂',sub_self]
  have hSpan : a₂.ofLp ∈ Set.range A.mulVec := by
    refine ⟨grangerDual A *ᵥ a₂.ofLp,?_⟩
    have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M *ᵥ a₂.ofLp)
      (granger_complement_resolution hr A Ap hA hAp (granger_transpose_orthogonal _ _ hOA))
    have h2 : grangerDual Ap *ᵥ a₂.ofLp = 0 := by
      rw [grangerDual,← Matrix.mulVec_mulVec,hZero,Matrix.mulVec_zero]
    simpa only [Matrix.add_mulVec,← Matrix.mulVec_mulVec,h2,Matrix.mulVec_zero,add_zero,Matrix.one_mulVec] using h1
  obtain ⟨v,hv⟩ : ∃ z, K z = a₂ := johansen_loading_range_lift A B hB a₂ hSpan
  refine ⟨v,w,hw,?_,?_⟩
  · intro h
    have h₁ : z₁ = 0 := ite_eq_left h
    have ha' : a₁ = a := by simp only [a₁,h,h₁,map_zero,add_zero]
    constructor
    · rw [show w = z₁-z₂ from rfl,h₁,zero_sub,WithLp.ofLp_neg,Matrix.mulVec_neg,hz₂',ha']
    · intro hzero
      simp only [w,z₂,h₁,ha',hzero,Matrix.mulVec_zero,WithLp.toLp_zero,sub_zero]
  · have hJw : J w = w-∑ j, Matrix.toEuclideanCLM (𝕜:=ℝ) (G j) w := by
      simp only [J,H,map_sub,map_one,map_sum,_root_.sub_apply,_root_.sum_apply,
        one_apply_eq_self]
    have ha : a-K v+K w+w-(∑ j, Matrix.toEuclideanCLM (𝕜:=ℝ) (G j) w) = 0 := by
      rw [hv,hw,show a₂ = a+b+J w from rfl,hJw]
      abel_nf
    intro X t
    have h : X t-X (t-1) =
        woldApply (A*Bᵀ) (X (t-1)) +
        constantTimeSeriesL2 P
          ((a-K v+K w+w-(∑ j, Matrix.toEuclideanCLM (𝕜:=ℝ) (G j) w))+(t:ℝ) • (b-K w)) +
        E t+∑ j, woldApply (G j) (X (t-j.val-1)-X (t-j.val-2)) :=
      johansen_affine_vecm_change A B G Y E a b v w hRec t
    rw [ha,hw] at h
    simpa only [sub_self,smul_zero,add_zero,granger_constant_zero] using h

/-- ECON Theorem 16.22. Under the non-I(2) condition, each admissible affine deterministic
VECM term is absorbed by an affine shift of the observed levels.
For a constant intercept, the slope of that shift is determined in
the permanent coordinates by the complementary intercept. -/
theorem johansen_remove_affine_deterministic_terms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (G : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hC : IsUnit (Apᵀ*(1-∑ j,G j)*Bp))
    (Y E : ℤ → TimeSeriesL2 P m) (a b : EuclideanSpace ℝ (Fin m))
    (hb : b.ofLp ∈ Set.range A.mulVec)
    (hRec : ∀ t : ℤ, Y t-Y (t-1) =
      woldApply (A*Bᵀ) (Y (t-1)) + constantTimeSeriesL2 P (a+(t:ℝ) • b) + E t +
        ∑ j : Fin p, woldApply (G j) (Y (t-j.val-1)-Y (t-j.val-2))) :
    ∃ v w : EuclideanSpace ℝ (Fin m),
      (b = 0 → (Apᵀ*(1-∑ j,G j)) *ᵥ w.ofLp = -(Apᵀ *ᵥ a.ofLp) ∧
        (Apᵀ *ᵥ a.ofLp = 0 → w = 0)) ∧
      let X (t : ℤ) := Y t + constantTimeSeriesL2 P (v+(t:ℝ) • w)
      ∀ t : ℤ, X t-X (t-1) =
        woldApply (A*Bᵀ) (X (t-1)) + E t +
          ∑ j : Fin p, woldApply (G j) (X (t-j.val-1)-X (t-j.val-2)) := by
  obtain ⟨v,w,_,hs,hRec₀⟩ := johansen_remove_affine_deterministic_terms_with_loading hr A B Ap Bp
    hA hB hAp hOA hOB G hC Y E a b hb hRec
  exact ⟨v,w,hs,hRec₀⟩

end Hansen_METRICS.Ch16
