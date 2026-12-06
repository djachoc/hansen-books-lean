import Hansen_METRICS.Ch07.DeltaWaldAndLeverage
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Raw sample moments used in the HC0 smooth-function formulation. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix InnerProductSpace RealInnerProductSpace Classical

namespace Hansen_METRICS.Ch07

/-- ECON Theorem 7.15.
Index type for all upper-triangular monomials up to degree `4` in `(e, X)` that enter the `HC0`
studentized `t`-statistic `(Q̂_{XX}, Q̂_{Xe}, Ω̂)`:
`X_a e`, `X_a X_b` (`a ≤ b`), `X_a X_b e²` (`a ≤ b`), `X_a X_b X_c e` (`a ≤ b ≤ c`), and
`X_a X_b X_c X_d` (`a ≤ b ≤ c ≤ d`). -/
abbrev OLSRawMomentIdx (k : ℕ) : Type :=
  Fin k ⊕
    {p : Fin k × Fin k // p.1 ≤ p.2} ⊕
    {p : Fin k × Fin k // p.1 ≤ p.2} ⊕
    {t : Fin k × Fin k × Fin k // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} ⊕
    {q : Fin k × Fin k × Fin k × Fin k // q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2}

/-- ECON Theorem 7.15.
Raw moment map stacking the monomials indexed by `OLSRawMomentIdx k` at `(e, x)`. -/
def olsRawMoments {k : ℕ} (e : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (OLSRawMomentIdx k) :=
  WithLp.toLp 2 fun idx =>
    match idx with
    | Sum.inl a => x a * e
    | Sum.inr (Sum.inl ⟨(a, b), _⟩) => x a * x b
    | Sum.inr (Sum.inr (Sum.inl ⟨(a, b), _⟩)) => x a * x b * e ^ 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(a, b, c), _⟩))) => x a * x b * x c * e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(a, b, c, d), _⟩))) => x a * x b * x c * x d

/-- ECON Theorem 7.15.
Multivariate Cramér condition on the non-redundant support subspace
`K_perp = (ker Var[W])ᗮ` of a random vector `W`: `‖charFun (P.map W) t‖ ≤ c < 1` for cocompactly
large `t ∈ K_perp` (eliminating collinear or deterministic coordinates such as intercept powers
`1² = 1⁴ = 1`). -/
def NonRedundantCramerCondition {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → EuclideanSpace ℝ ι) : Prop :=
  let V : Matrix ι ι ℝ := Matrix.of fun i j =>
    ProbabilityTheory.covariance (fun ω => W ω i) (fun ω => W ω j) P
  let K_perp : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (LinearMap.ker (Matrix.toEuclideanLin V))ᗮ
  ∃ c : ℝ, c < 1 ∧
    ∀ᶠ t : K_perp in Filter.cocompact K_perp,
      ‖charFun (P.map W) (t : EuclideanSpace ℝ ι)‖ ≤ c

private theorem four_factor_bound {M a b c d : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖a*b*c*d‖ ≤ M^4 := by
  have hM := (norm_nonneg a).trans ha
  calc
    _ = ‖a‖*‖b‖*‖c‖*‖d‖ := by simp [norm_mul]
    _ ≤ M*M*M*M := by gcongr
    _ = _ := by ring

/-- Sixteenth moments of the regressors and errors imply fourth moments
of the finite-dimensional HC0 raw moment vector. -/
theorem olsRawMoments_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} {e : Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin k)}
    (he : MemLp e 16 P) (hX : MemLp X 16 P) :
    MemLp (fun ω => olsRawMoments (e ω) (X ω)) 4 P := by
  let M : Ω → ℝ := fun ω => 1 + ‖e ω‖ + ‖X ω‖
  have hM : MemLp M 16 P := ((memLp_const (1 : ℝ)).add he.norm).add hX.norm
  have hM₄ : MemLp (fun ω => M ω ^ (4 : ℕ)) 4 P := by
    have h := hM.norm_rpow_div (4 : ℝ≥0∞)
    have hp : (16 : ℝ≥0∞) / 4 = 4 := by
      symm
      apply (ENNReal.eq_div_iff (by norm_num) (by simp)).2
      norm_num
    rw [hp] at h
    convert h using 1
    funext ω
    rw [Real.norm_of_nonneg (show 0 ≤ M ω by dsimp [M]; positivity)]
    norm_num
  have hOne (ω : Ω) : ‖(1 : ℝ)‖ ≤ M ω := by
    rw [norm_one]
    exact (le_add_of_nonneg_right (norm_nonneg (e ω))).trans
      (le_add_of_nonneg_right (norm_nonneg (X ω)))
  have hErr (ω : Ω) : ‖e ω‖ ≤ M ω :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (norm_nonneg (X ω)))
  have hCoord (ω : Ω) (i : Fin k) : ‖X ω i‖ ≤ M ω :=
    (PiLp.norm_apply_le (X ω) i).trans (le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _)))
  have hXm (i : Fin k) := (hX.eval_piLp i).aestronglyMeasurable
  have hem := he.aestronglyMeasurable
  apply MemLp.of_eval_piLp
  intro i
  apply hM₄.mono'
  · rcases i with i | ⟨⟨i,j⟩, _⟩ | ⟨⟨i,j⟩, _⟩ | ⟨⟨i,j,l⟩, _⟩ | ⟨⟨i,j,l,c⟩, _⟩
    · exact (hXm i).mul hem
    · exact (hXm i).mul (hXm j)
    · exact ((hXm i).mul (hXm j)).mul (hem.pow 2)
    · exact (((hXm i).mul (hXm j)).mul (hXm l)).mul hem
    · exact (((hXm i).mul (hXm j)).mul (hXm l)).mul (hXm c)
  · exact ae_of_all P fun ω => by
      rcases i with i | ⟨⟨i,j⟩, _⟩ | ⟨⟨i,j⟩, _⟩ | ⟨⟨i,j,l⟩, _⟩ | ⟨⟨i,j,l,c⟩, _⟩
      · simpa only [olsRawMoments, WithLp.ofLp_toLp, mul_one] using
          four_factor_bound (hCoord ω i) (hErr ω) (hOne ω) (hOne ω)
      · simpa only [olsRawMoments, WithLp.ofLp_toLp, mul_one] using
          four_factor_bound (hCoord ω i) (hCoord ω j) (hOne ω) (hOne ω)
      · simpa only [olsRawMoments, WithLp.ofLp_toLp, mul_assoc, pow_two] using
          four_factor_bound (hCoord ω i) (hCoord ω j) (hErr ω) (hErr ω)
      · exact four_factor_bound (hCoord ω i) (hCoord ω j) (hCoord ω l) (hErr ω)
      · exact four_factor_bound (hCoord ω i) (hCoord ω j) (hCoord ω l) (hCoord ω c)

/-- Conditional on the coefficient error, the HC0 score covariance is
an exact polynomial in empirical monomials of degrees two through four. -/
theorem omegaHat_eq_raw_moment_polynomial {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (P : Measure Ω) (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) (a b : Fin k) :
    let δ := olsEstimator Y X n ω - projCoef P (Y 0) (X 0)
    let q := fun i => X i ω a * X i ω b
    let e := fun i => obsError P Y X i ω
    omegaHat Y X n ω a b = (n : ℝ)⁻¹ * (
      (∑ i ∈ Finset.range n, q i * (e i)^2) -
      2 * (∑ c : Fin k, δ c * ∑ i ∈ Finset.range n, q i * X i ω c * e i) +
      ∑ c : Fin k, ∑ d : Fin k, δ c * δ d *
        ∑ i ∈ Finset.range n, q i * X i ω c * X i ω d) := by
  intro δ q e
  have hResidual (i : ℕ) : olsResidual Y X n i ω = e i - ∑ c : Fin k, δ c * X i ω c := by
    have hsum : (∑ c : Fin k, δ c * X i ω c) = ⟪X i ω, δ⟫_ℝ := by
      simp [PiLp.inner_apply]
    rw [hsum, inner_sub_right]
    dsimp [olsResidual, e, obsError]
    ring
  simp only [omegaHat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sum_apply, hResidual]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range n,
        (q i * (e i)^2 - 2 * (∑ c : Fin k, δ c * (q i * X i ω c * e i)) +
          ∑ c : Fin k, ∑ d : Fin k, (δ c * δ d) * (q i * X i ω c * X i ω d)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hL : (∑ c : Fin k, δ c * (q i * X i ω c * e i)) =
          (∑ c : Fin k, δ c * X i ω c) * (q i * e i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      have hQ : (∑ c : Fin k, ∑ d : Fin k, (δ c * δ d) * (q i * X i ω c * X i ω d)) =
          ((∑ c : Fin k, δ c * X i ω c) * (∑ d : Fin k, δ d * X i ω d)) * q i := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [hL, hQ]
      change (e i - ∑ c : Fin k, δ c * X i ω c)^2 * q i = _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm

end Hansen_METRICS.Ch07
