import Hansen_METRICS.Ch16.ScalarUnitRootTransfer

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.15. Standardize the Brownian variance without changing
the partial-sum path's normalization by sample size. -/
theorem kpss_standardizedBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ}
    {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw (seriesLongRunCovariance P (scalarAsVector e)) ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath (scalarAsVector e)) ν)
    (hVar : 0 < (seriesLongRunCovariance P (scalarAsVector e)) 0 0) :
    let v := (seriesLongRunCovariance P (scalarAsVector e)) 0 0
    ∃ ν₁ : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν₁ ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => (Real.sqrt v)⁻¹ • normalizedPartialSumPath (scalarAsVector e) n ω) ν₁ := by
  let S := seriesLongRunCovariance P (scalarAsVector e)
  let v := S 0 0
  let c := (Real.sqrt v)⁻¹
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => c
  let g := brownianSpatialMap A
  have hv (i j : Fin 1) : S i j = v := by
    rw [show i = 0 from Subsingleton.elim _ _, show j = 0 from Subsingleton.elim _ _]
  have hSpos : S.PosSemidef := by
    have hEq : S = v • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      simp [hv, Subsingleton.elim i j]
    rw [hEq]
    exact Matrix.PosSemidef.one.smul hVar.le
  have hA : A * S * Aᵀ = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    have hRoot : (Real.sqrt v)^2 = v := Real.sq_sqrt hVar.le
    have hσ : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
    calc
      (A * S * Aᵀ) i j = (A * S) i 0 * A j 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
      _ = A i 0 * S 0 0 * A j 0 := by rw [Matrix.mul_apply, Fin.sum_univ_one]
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
        change c * v * c = _
        rw [Matrix.one_apply, ite_eq_left hij, ← hRoot]
        dsimp only [c]
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul, mul_inv_cancel₀ hσ]
  have hg (p : UnitPath 1) : g p = c • p := by
    apply lp.ext
    funext z
    have hz : z.2 = 0 := Subsingleton.elim _ _
    change (∑ j : Fin 1, c * p (z.1,j)) = c * p z
    rw [Fin.sum_univ_one]
    obtain ⟨t,i⟩ := z
    rw [show i = 0 from hz]
  have hν := vectorBrownianPathLaw_map_matrix hSpos hB A
  let _ : IsProbabilityMeasure ν := hB.probability
  refine ⟨ν.map g, hA ▸ hν, ?_⟩
  simpa only [hg] using hF.map g g.continuous g.continuous.measurable.aemeasurable

end Hansen_METRICS.Ch16
