import Hansen_METRICS.Ch20.SeriesSampling
import Hansen_METRICS.Ch20.GramRademacher

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Hansen_METRICS.Ch20

abbrev OuterMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

local instance gramMatrixMeasurable (d : ℕ) : MeasurableSpace (OuterMatrix d) := borel _
local instance gramMatrixBorel (d : ℕ) : BorelSpace (OuterMatrix d) := ⟨rfl⟩

/-- ECON Theorem 20.4. The rank-one outer product of a whitened observation. -/
def gramRankOne {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : OuterMatrix d :=
  Matrix.vecMulVec z.ofLp z.ofLp

/-- ECON Theorem 20.4. The population outer-product integrals can be read
entrywise through continuous linear maps. -/
theorem integral_gramRankOne_eq_identity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hInt : Integrable (fun x => gramRankOne (z x)) μ)
    (hGram : ∀ j l, (∫ x, (z x).ofLp j * (z x).ofLp l ∂μ) = (1 : OuterMatrix d) j l) :
    (∫ x, gramRankOne (z x) ∂μ) = 1 := by
  ext j l
  let evalₗ : OuterMatrix d →ₗ[ℝ] ℝ :=
    { toFun := fun A => A j l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eval := evalₗ.toContinuousLinearMap
  change eval (∫ x, gramRankOne (z x) ∂μ) = _
  rw [← eval.integral_comp_comm hInt]
  exact hGram j l

/-- ECON Theorem 20.4. The rank-one Gram map is continuous. -/
theorem continuous_gramRankOne {d : ℕ} :
    Continuous (gramRankOne (d := d)) := by
  apply continuous_matrix
  intro i j
  exact (EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous

/-- ECON Theorem 20.4. The operator norm of a real outer product is
bounded by the squared Euclidean norm of its generating vector. -/
theorem norm_gramRankOne_le {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖gramRankOne z‖ ≤ ‖z‖^2 := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (gramRankOne z)
  change ‖A‖ ≤ ‖z‖^2
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro w
  have hw : A w = ⟪z, w⟫ • z := by
    apply PiLp.ext
    intro i
    dsimp only [A]
    rw [Matrix.ofLp_toEuclideanCLM, gramRankOne, Matrix.vecMulVec_mulVec]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Pi.smul_apply, PiLp.smul_apply]
    change z.ofLp i * (z.ofLp ⬝ᵥ w.ofLp) = (w.ofLp ⬝ᵥ z.ofLp) * z.ofLp i
    rw [dotProduct_comm w.ofLp z.ofLp, mul_comm]
  rw [hw, norm_smul]
  calc
    _ ≤ (‖z‖ * ‖w‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- ECON Theorem 20.4. A whitened outer product is positive semidefinite. -/
theorem gramRankOne_posSemidef {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (gramRankOne z).PosSemidef := by
  simpa only [gramRankOne, star_trivial] using Matrix.posSemidef_vecMulVec_self_star z.ofLp

/-- ECON Theorem 20.4. The sum of squared observation matrices is controlled
by the leverage bound times the norm of their sum. -/
theorem norm_sum_gramRankOne_sq_le {n d : ℕ} [Nonempty (Fin d)]
    (z : Fin n → EuclideanSpace ℝ (Fin d)) {b : ℝ}
    (hzb : ∀ i, ‖z i‖ ≤ b) :
    ‖∑ i, gramRankOne (z i)^2‖ ≤ b^2 * ‖∑ i, gramRankOne (z i)‖ := by
  have hSquare (w : EuclideanSpace ℝ (Fin d)) : gramRankOne w ^ 2 = ‖w‖^2 • gramRankOne w := by
    rw [pow_two, gramRankOne, Matrix.vecMulVec_mul_vecMulVec]
    have hDot : w.ofLp ⬝ᵥ w.ofLp = ‖w‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hDot]
    ext j l
    simp [Matrix.vecMulVec_apply, mul_left_comm]
  have hcomp (i : Fin n) : gramRankOne (z i)^2 ≤ b^2 • gramRankOne (z i) := by
    apply Matrix.le_iff.2
    rw [hSquare, ← sub_smul]
    exact (gramRankOne_posSemidef (z i)).smul (sub_nonneg.mpr
      ((pow_le_pow_left₀ (norm_nonneg _) (hzb i)) 2))
  have h0 : 0 ≤ ∑ i, gramRankOne (z i)^2 := by
    apply Finset.sum_nonneg
    intro i _
    rw [hSquare]
    exact Matrix.nonneg_iff_posSemidef.2 ((gramRankOne_posSemidef (z i)).smul (sq_nonneg _))
  have hsm : (∑ i, b^2 • gramRankOne (z i)) = b^2 • (∑ i, gramRankOne (z i)) :=
    by rw [Finset.smul_sum]
  calc
    _ ≤ ‖∑ i, b^2 • gramRankOne (z i)‖ :=
      realPSD_opNorm_mono (Matrix.nonneg_iff_posSemidef.1 h0)
        (Matrix.le_iff.1 (Finset.sum_le_sum fun i _ => hcomp i))
    _ = _ := by rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

end Hansen_METRICS.Ch20



