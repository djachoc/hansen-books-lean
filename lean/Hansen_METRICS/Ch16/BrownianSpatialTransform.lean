import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Hansen_METRICS.Ch16.VaryingPathReadout
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Matrix Kronecker

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.1. Covariance kernel of standard Wiener evaluations. -/
def brownianTimeCovariance {k : ℕ} (t : Fin k → UnitTime) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => min (t i : ℝ) (t j : ℝ)

/-- ECON Theorem 16.1. The minimum-time covariance kernel is positive semidefinite. -/
theorem brownianTimeCovariance_posSemidef {k : ℕ} (t : Fin k → UnitTime) :
    (brownianTimeCovariance t).PosSemidef := by
  let u (i : Fin k) : ℝ≥0 := ⟨t i, (t i).2.1⟩
  let I : Finset ℝ≥0 := Finset.univ.image u
  let label (i : Fin k) : I := ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have h := (BrownianReal.posSemidef_covMatrix I).submatrix label
  convert h using 1
  ext i j
  change min (t i : ℝ) (t j : ℝ) = ((min (u i) (u j) : ℝ≥0) : ℝ)
  rw [NNReal.coe_min]
  rfl

private def pathSpatialValue {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (p : UnitPath m) (z : UnitTime × Fin d) : ℝ :=
  ∑ j : Fin m, A z.2 j * p (z.1,j)

private theorem norm_pathSpatialValue_le {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (p : UnitPath m) (z : UnitTime × Fin d) :
    ‖pathSpatialValue A p z‖ ≤ (∑ i : Fin d, ∑ j : Fin m, ‖A i j‖) * ‖p‖ := by
  calc
    _ ≤ ∑ j : Fin m, ‖A z.2 j * p (z.1,j)‖ := norm_sum_le _ _
    _ ≤ (∑ j : Fin m, ‖A z.2 j‖) * ‖p‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero p (z.1,j)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        (Finset.mem_univ z.2)) (norm_nonneg _)

/-- ECON Theorem 16.3. Apply a finite matrix to every time coordinate of
a bounded path. The map is continuous in the uniform path norm. -/
def brownianSpatialMap {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    UnitPath m →L[ℝ] UnitPath d := by
  let c := ∑ i : Fin d, ∑ j : Fin m, ‖A i j‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let path (p : UnitPath m) : UnitPath d := ⟨pathSpatialValue A p, memℓp_infty
    ⟨c * ‖p‖, by rintro _ ⟨z,rfl⟩; exact norm_pathSpatialValue_le A p z⟩⟩
  exact LinearMap.mkContinuous
    { toFun := path
      map_add' := fun p q => by
        apply lp.ext
        funext z
        change (∑ j : Fin m, A z.2 j * (p (z.1,j) + q (z.1,j))) =
          (∑ j : Fin m, A z.2 j * p (z.1,j)) + (∑ j : Fin m, A z.2 j * q (z.1,j))
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c' p => by
        apply lp.ext
        funext z
        change (∑ j : Fin m, A z.2 j * (c' * p (z.1,j))) =
          c' * (∑ j : Fin m, A z.2 j * p (z.1,j))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
    c (fun p => lp.norm_le_of_forall_le (mul_nonneg hc (norm_nonneg _))
      (norm_pathSpatialValue_le A p))

private theorem brownianSpatialMap_apply {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (p : UnitPath m) (t : UnitTime) (i : Fin d) :
    brownianSpatialMap A p (t,i) = ∑ j : Fin m, A i j * p (t,j) := rfl

private def spatialBlocks {k m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin k × Fin d) (Fin k × Fin m) ℝ :=
  fun i j => if i.1 = j.1 then A i.2 j.2 else 0

private theorem spatialBlocks_mulVec {k m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : Fin k × Fin m → ℝ) (i : Fin k × Fin d) :
    (spatialBlocks A *ᵥ v) i = ∑ j : Fin m, A i.2 j * v (i.1,j) := by
  simp [spatialBlocks, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_irrel]

private theorem spatialBlocks_covariance {k m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (t : Fin k → UnitTime) :
    spatialBlocks A * (brownianTimeCovariance t ⊗ₖ S) * (spatialBlocks A)ᵀ =
      brownianTimeCovariance t ⊗ₖ (A * S * Aᵀ) := by
  have hBlock : spatialBlocks (k := k) A = (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A := by
    ext i j
    by_cases h : i.1 = j.1 <;> simp [spatialBlocks, Matrix.one_apply, h]
  rw [hBlock, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.3. A fixed spatial matrix sends a continuous Brownian
path law to the Brownian law with the corresponding transformed covariance. -/
theorem vectorBrownianPathLaw_map_matrix {m d : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef)
    {ν : Measure (UnitPath m)} (hB : IsVectorBrownianPathLaw S ν)
    (A : Matrix (Fin d) (Fin m) ℝ) :
    IsVectorBrownianPathLaw (A * S * Aᵀ) (ν.map (brownianSpatialMap A)) := by
  have := hB.probability
  let F := brownianSpatialMap A
  have hf : Continuous F := F.continuous
  have hm := hf.measurable
  refine ⟨⟨by simp⟩, ?_, ?_, ?_⟩
  · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨K, hK, hk⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hB.tight ε hε
    have hc := hK.image hf
    refine ⟨F '' K, hc, fun Q hQ => ?_⟩
    have he := Set.mem_singleton_iff.mp hQ
    subst Q
    rw [Measure.map_apply hm hc.isClosed.measurableSet.compl]
    exact (measure_mono (show F ⁻¹' (F '' K)ᶜ ⊆ Kᶜ from
      fun x hx hxK => hx ⟨x,hxK,rfl⟩)).trans (hk ν (Set.mem_singleton ν))
  · have hMeas : MeasurableSet {p : UnitPath d |
        ∀ j : Fin d, Continuous (fun t : UnitTime => p (t,j))} :=
      (isClosed_continuousUnitPaths d).measurableSet
    apply (ae_map_iff hm.aemeasurable hMeas).2
    filter_upwards [hB.continuous_paths] with p hp i
    simp only [F, brownianSpatialMap_apply]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hp j)
  · intro k t
    let project (e : ℕ) (p : UnitPath e) : EuclideanSpace ℝ (Fin k × Fin e) :=
      WithLp.toLp 2 (fun ij => p (t ij.1,ij.2))
    have hProject (e : ℕ) : Continuous (project e) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k × Fin e => ℝ)).symm.continuous.comp
        (continuous_pi fun ij => (lp.evalCLM ℝ (fun _ : UnitTime × Fin e => ℝ) ∞
          (t ij.1,ij.2)).continuous)
    let L := (Matrix.toEuclideanLin (spatialBlocks (k := k) A)).toContinuousLinearMap
    have heq : project d ∘ F = L ∘ project m := by
      funext p
      apply PiLp.ext
      intro i
      exact (brownianSpatialMap_apply A p (t i.1) i.2).trans
        (spatialBlocks_mulVec A (fun ij : Fin k × Fin m => p (t ij.1,ij.2)) i).symm
    change (ν.map F).map (project d) =
      multivariateGaussian 0 (brownianTimeCovariance t ⊗ₖ (A * S * Aᵀ))
    calc
      _ = (ν.map (project m)).map L := by
        rw [Measure.map_map (hProject d).measurable hm,
          Measure.map_map L.continuous.measurable (hProject m).measurable, heq]
      _ = _ := by
        have hMarg : ν.map (project m) = multivariateGaussian 0 (brownianTimeCovariance t ⊗ₖ S) :=
          hB.gaussian_marginals t
        rw [hMarg]
        rw [multivariateGaussian_zero_map_matrix
          ((brownianTimeCovariance_posSemidef t).kronecker hS), spatialBlocks_covariance]

end Hansen_METRICS.Ch16
