import Hansen_METRICS.Ch20.SeriesJacksonApproximation
import Hansen_METRICS.Ch20.SeriesSplinePrimitives

noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped Topology Polynomial Interval ContDiff

namespace Hansen_METRICS.Ch20

private theorem series_polynomial_scaled_rate {a b : ℝ} (hab : a < b) (m : ℝ → ℝ) :
    ∀ α : ℕ, ContDiffOn ℝ α m (Icc a b) → ∀ ε > (0 : ℝ),
      ∀ᶠ K : ℕ in atTop, ∃ p : ℝ[X], p.natDegree < K ∧
        ∀ x ∈ Icc a b, (K : ℝ)^α * |m x - p.eval x| ≤ ε := by
  intro α
  induction α generalizing m with
  | zero =>
    intro hm ε hε
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn a b m hm.continuousOn ε hε
    filter_upwards [eventually_ge_atTop (p.natDegree+1)] with K hK
    refine ⟨p,by omega,fun x hx => ?_⟩
    simpa only [pow_zero, one_mul, abs_sub_comm] using (hp x hx).le
  | succ α ih =>
    intro hm ε hε
    let A := seriesJacksonConstant a b
    have hA : 0 < A := by dsimp only [A, seriesJacksonConstant]; positivity
    let M := A * (2 : ℝ)^α
    have hM : 0 < M := mul_pos hA (by positivity)
    let η := ε/M
    have hη : 0 < η := div_pos hε hM
    let D := derivWithin m (Icc a b)
    have hD : ContDiffOn ℝ α D (Icc a b) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp (by exact hm)).2.2
    have hm₁ : ContDiffOn ℝ 1 m (Icc a b) := hm.of_le (by exact_mod_cast (show 1 ≤ α+1 by omega))
    obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (ih D hD η hη)
    filter_upwards [eventually_ge_atTop (max (J₀+1) 2)] with K hK
    let J := K-1
    have hK2 : 2 ≤ K := (le_max_right _ _).trans hK
    have hJ₀K : J₀+1 ≤ K := (le_max_left _ _).trans hK
    have hKpos : 0 < K := by omega
    have hJpos : 0 < J := by dsimp only [J]; omega
    have hJK : K ≤ 2*J := by dsimp only [J]; omega
    have hJ : J₀ ≤ J := by dsimp only [J]; omega
    have hJlt : J < K := by dsimp only [J]; omega
    obtain ⟨p,hp,hE⟩ := hJ₀ J hJ
    have hJR : 0 < (J : ℝ) := Nat.cast_pos.mpr hJpos
    have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hKpos
    let L := η / (J : ℝ)^α
    have hL : 0 ≤ L := div_nonneg hη.le (pow_nonneg hJR.le _)
    have hE' : ∀ x ∈ Icc a b, |D x-p.eval x| ≤ L := by
      intro x hx
      exact (le_div_iff₀ (pow_pos hJR _)).mpr (by simpa only [mul_comm] using hE x hx)
    let r (x : ℝ) := m x - (∫ t in a..x, p.eval t)
    have hR : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |r x-r y| ≤ L*|x-y| :=
      series_primitive_residual_bound hab hm₁ (fun x _ y _ => p.continuous.intervalIntegrable x y) hE'
    obtain ⟨q,hq,hqE⟩ := series_polynomial_jackson hab r hL hR hKpos
    let P := seriesPolynomialPrimitive p
    let F := P - C (P.eval a)
    let R := q+F
    have hF : F.natDegree < K := by
      dsimp only [F]
      apply (Polynomial.natDegree_sub_le _ _).trans_lt
      simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
      exact (seriesPolynomialPrimitive_spec p).2.trans_lt (by omega)
    have hRdeg : R.natDegree < K := (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hq hF)
    have hEval (x : ℝ) : F.eval x = ∫ t in a..x, p.eval t := by
      simp only [F, Polynomial.eval_sub, Polynomial.eval_C]
      exact (seriesPolynomialPrimitive_interval p a x).symm
    refine ⟨R,hRdeg,fun x hx => ?_⟩
    have hEq : m x - R.eval x = r x - q.eval x := by
      simp only [R, Polynomial.eval_add, hEval, r]
      ring
    have hRatio : (K : ℝ)^α / (J : ℝ)^α ≤ (2 : ℝ)^α := by
      apply (div_le_iff₀ (pow_pos hJR _)).mpr
      rw [← mul_pow]
      exact pow_le_pow_left₀ hKR.le (by exact_mod_cast hJK) _
    rw [hEq]
    calc
      _ ≤ (K : ℝ)^(α+1) * (A * L/(K : ℝ)) :=
        mul_le_mul_of_nonneg_left (hqE x hx) (pow_nonneg hKR.le _)
      _ = (A*η)*((K : ℝ)^α/(J : ℝ)^α) := by
        dsimp only [L]
        rw [pow_succ]
        field_simp [hKR.ne', hJR.ne']
      _ ≤ (A*η)*(2 : ℝ)^α := mul_le_mul_of_nonneg_left hRatio (mul_nonneg hA.le hη.le)
      _ = ε := by
        dsimp only [η]
        rw [mul_comm A, mul_assoc, show A * (2 : ℝ)^α = M from rfl, div_mul_cancel₀ _ hM.ne']

/-- ECON Theorem 20.1. The first-order Jackson estimate lifts by integration
to the little-o polynomial approximation rate at every derivative order. -/
theorem series_polynomial_littleO {a b : ℝ} (hab : a < b) (m : ℝ → ℝ) (α : ℕ)
    (hm : ContDiffOn ℝ α m (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ p : ℝ[X], p.degree < K ∧
      ∀ x ∈ Icc a b, (K : ℝ)^α * |m x - p.eval x| ≤ ε := by
  filter_upwards [series_polynomial_scaled_rate hab m α hm ε hε] with K hK
  obtain ⟨p,hp,hE⟩ := hK
  exact ⟨p, p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp), hE⟩

end Hansen_METRICS.Ch20
