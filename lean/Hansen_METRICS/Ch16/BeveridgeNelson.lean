import Hansen_METRICS.Ch16.WoldRepresentation

noncomputable section

open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- Applying a moving-average matrix is additive in the coefficients. -/
theorem woldApply_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (X : TimeSeriesL2 P m) :
    woldApply (A+B) X = woldApply A X + woldApply B X := by
  apply Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (A+B)).coeFn_compLp X,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp X,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B).coeFn_compLp X,
    Lp.coeFn_add (woldApply A X) (woldApply B X)] with ω h1 h2 h3 h4
  change (woldApply (A+B) X) ω = (woldApply A X + woldApply B X) ω
  change (woldApply (A+B) X) ω = _ at h1
  change (woldApply A X) ω = _ at h2
  change (woldApply B X) ω = _ at h3
  rw [h1, h4]
  change _ = (woldApply A X) ω + (woldApply B X) ω
  rw [h2, h3, map_add, add_apply]

/-- Subtracting coefficient matrices subtracts their filtered values. -/
theorem woldApply_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (X : TimeSeriesL2 P m) :
    woldApply (A-B) X = woldApply A X - woldApply B X := by
  have h := woldApply_add (A-B) B X
  rw [sub_add_cancel] at h
  exact (eq_sub_iff_add_eq).2 h.symm

/-- ECON Theorem 16.2. The transitory filter is an absolutely convergent L²
sum and satisfies the Beveridge-Nelson difference identity. -/
theorem beveridgeNelson_transitory_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (D e : ℤ → TimeSeriesL2 P m)
    {θ : ℕ → Matrix (Fin m) (Fin m) ℝ} (h : Assumption16_1 D e θ)
    {C : ℝ} (hC : ∀ t, ‖e t‖ ≤ C) :
    let T := ∑' j, θ j
    let theta := beveridgeNelsonCoefficient θ
    ∃ U : ℤ → TimeSeriesL2 P m,
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (theta j) (e (t-j))) (U t)) ∧
      ∀ t : ℤ, D t = woldApply T (e t) + U t - U (t-1) := by
  have hs := beveridgeNelson_coefficient_summable h.tail_norm_series
  let a := beveridgeNelsonCoefficient θ
  let u (t : ℤ) (j : ℕ) := woldApply (a j) (e (t-j))
  let U (t : ℤ) := ∑' j : ℕ, u t j
  have hSummable (t : ℤ) : Summable (u t) := by
    apply (hs.mul_right C).of_norm_bounded
    intro j
    refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (a j)).norm_compLp_le (e (t-j))).trans ?_
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine ⟨U, fun t => (hSummable t).hasSum, ?_⟩
  intro t
  have ht := (h.wold_representation t).summable
  have hcoef := beveridgeNelson_coefficient_identity h.coefficient_series
  have hshift (j : ℕ) : t - ((j : ℤ)+1) = t-1-j := by ring
  have hTail : (∑' j : ℕ, woldApply (θ (j+1)) (e (t-(j+1 : ℕ)))) =
      (∑' j : ℕ, u t (j+1)) - U (t-1) := by
    have hp (j : ℕ) :
        woldApply (θ (j+1)) (e (t-(j+1 : ℕ))) = u t (j+1) - u (t-1) j := by
      dsimp [u, a]
      rw [hcoef.2 j, woldApply_sub, hshift]
    simp_rw [hp]
    exact (((summable_nat_add_iff (k := 1)).2 (hSummable t)).tsum_sub (hSummable (t-1)))
  have hrep := (h.wold_representation t).tsum_eq
  rw [ht.tsum_eq_zero_add] at hrep
  have hU : U t = u t 0 + ∑' j : ℕ, u t (j+1) := (hSummable t).tsum_eq_zero_add
  change woldApply (θ 0) (e (t-(0 : ℕ))) +
    (∑' j : ℕ, woldApply (θ (j+1)) (e (t-(j+1 : ℕ)))) = D t at hrep
  rw [hTail, hcoef.1, woldApply_add] at hrep
  have h0 : u t 0 = woldApply (a 0) (e t) := by simp [u]
  rw [h0] at hU
  simp only [Nat.cast_zero, sub_zero] at hrep
  rw [← hrep, hU]
  abel

end Hansen_METRICS.Ch16
