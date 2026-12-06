import Hansen_METRICS.Ch16.BrownianAffineRank
import Hansen_METRICS.Ch16.BrownianSpatialTransform
import Hansen_METRICS.Ch16.PathGramRank

noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch16

private def brownianCoordinateSelector {m k : ℕ} (f : Fin k → Fin m) :
    Matrix (Fin k) (Fin m) ℝ :=
  fun i j => if j = f i then 1 else 0

/-- ECON Theorem 16.19. Selecting Brownian coordinates selects the
corresponding principal submatrix of the covariance. -/
theorem vectorBrownianPathLaw_select_coordinates {m k : ℕ}
    {ν : Measure (UnitPath m)} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) (hB : IsVectorBrownianPathLaw S ν)
    (f : Fin k → Fin m) :
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j => S (f i) (f j))
    IsVectorBrownianPathLaw A (ν.map (selectPathCoordinates f)) ∧
      Continuous (selectPathCoordinates f) := by
  intro A
  let F := brownianCoordinateSelector f
  let g := brownianSpatialMap F
  have hg : selectPathCoordinates f = g := by
    funext p
    apply lp.ext
    funext z
    change p (z.1,f z.2) = ∑ j, F z.2 j * p (z.1,j)
    simp [F,brownianCoordinateSelector,ite_mul,Finset.sum_ite_eq']
  have hA : F*S*Fᵀ = A := by
    ext i j
    simp [A,F,brownianCoordinateSelector,Matrix.mul_apply,Matrix.transpose_apply,ite_mul,mul_ite,
      Finset.sum_ite_eq']
  rw [hg]
  exact ⟨hA ▸ vectorBrownianPathLaw_map_matrix hS hB F, g.continuous⟩

/-- ECON Theorem 16.19. The time-integrated Gram remains positive definite
after subtracting any affine function from each selected coordinate. -/
theorem selectBrownian_affine_gram_posDef_ae {m k : ℕ}
    {ν : Measure (UnitPath m)} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) (hB : IsVectorBrownianPathLaw S ν) (f : Fin k → Fin m)
    (hSub : (Matrix.of (fun i j : Fin k => S (f i) (f j))).PosDef) :
    ∀ᵐ p ∂ν, ∀ a b : Fin k → ℝ,
      let x := removeAffinePath (selectPathCoordinates f p) a b
      (unitPathCrossMoment x x).PosDef := by
  obtain ⟨hLaw,hC⟩ := vectorBrownianPathLaw_select_coordinates hS hB f
  have hPres : MeasurePreserving (selectPathCoordinates f) ν (ν.map (selectPathCoordinates f)) :=
    ⟨hC.measurable,rfl⟩
  have hR := hPres.quasiMeasurePreserving.ae (brownian_ae_no_nonzero_affine_combination hLaw hSub)
  filter_upwards [hR,hB.continuous_paths] with p hp hc a b
  let x := removeAffinePath (selectPathCoordinates f p) a b
  apply unitPathCrossMoment_posDef_of_no_linear_combination
  · intro i
    change Continuous (fun t : UnitTime => p (t,f i)-a i-(t : ℝ)*b i)
    exact ((hc (f i)).sub continuous_const).sub (continuous_subtype_val.mul continuous_const)
  · intro c hd
    apply hp c
    refine ⟨∑ i, c i*a i,∑ i, c i*b i,fun t => ?_⟩
    have he := hd t
    change (∑ i, c i*(p (t,f i)-a i-(t:ℝ)*b i)) = 0 at he
    change (∑ i, c i*p (t,f i)) = _
    have ht : (∑ i, c i*((t:ℝ)*b i)) = (t:ℝ)*∑ i, c i*b i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [mul_sub,Finset.sum_sub_distrib] at he
    rw [ht] at he
    linarith

private theorem selectPathCoordinates_removeAffinePath {m k : ℕ} (f : Fin k → Fin m)
    (p : UnitPath m) (a b : Fin m → ℝ) :
    selectPathCoordinates f (removeAffinePath p a b) =
      removeAffinePath (selectPathCoordinates f p) (a ∘ f) (b ∘ f) :=
  lp.ext (funext fun _ => rfl)

/-- ECON Theorem 16.19. The Brownian regressor moment is invertible for
both intercept-only and intercept-plus-trend specifications. -/
theorem cointegratingBrownian_gram_isUnit_ae {m : ℕ}
    {ν : Measure (UnitPath (m+1))} {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hS : S.PosSemidef) (hB : IsVectorBrownianPathLaw S ν)
    (hSub : (Matrix.of (fun i j : Fin m => S i.succ j.succ)).PosDef) (trend : Bool) :
    ∀ᵐ p ∂ν,
      let x := selectPathCoordinates Fin.succ (if trend then detrendedBrownianPath p else demeanedBrownianPath p)
      IsUnit (unitPathCrossMoment x x) := by
  filter_upwards [selectBrownian_affine_gram_posDef_ae hS hB Fin.succ hSub] with p hp
  cases trend
  · change IsUnit (unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
      (selectPathCoordinates Fin.succ (demeanedBrownianPath p)))
    rw [demeanedBrownianPath,selectPathCoordinates_removeAffinePath]
    apply Matrix.PosDef.isUnit
    exact hp _ _
  · change IsUnit (unitPathCrossMoment (selectPathCoordinates Fin.succ (detrendedBrownianPath p))
      (selectPathCoordinates Fin.succ (detrendedBrownianPath p)))
    rw [detrendedBrownianPath,selectPathCoordinates_removeAffinePath]
    apply Matrix.PosDef.isUnit
    exact hp _ _

end Hansen_METRICS.Ch16
