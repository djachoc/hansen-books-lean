import Hansen_METRICS.Ch16.BrownianGridCovariance
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Hansen_METRICS.Ch12.WeakIVGaussianRank
import Mathlib.Analysis.Matrix.Order

noncomputable section

open Function Filter Set MeasureTheory ProbabilityTheory Matrix AsymptoticStatistics
open scoped ENNReal Topology Matrix Kronecker

namespace Hansen_METRICS.Ch16

private theorem gridWeightTail_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    ∃ k, gridWeightTail w k ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  let F := Finset.univ.filter fun i : Fin n => w i ≠ 0
  have hF : F.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k := F.max' hF
  have hk : w k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem F hF)).2
  refine ⟨k,?_⟩
  have hEq : gridWeightTail w k = w k := by
    unfold gridWeightTail
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      split
      · rename_i hki
        by_contra hwi
        have hi' : i ≤ k := Finset.le_max' F i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwi⟩)
        exact hi (le_antisymm hi' hki)
      · rfl
    · simp
  rw [hEq]
  exact hk

private def rightGridTimeGram (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => min (levelGridTime n (i.val+1)).val (levelGridTime n (j.val+1)).val

private theorem rightGridTimeGram_posDef (n : ℕ) : (rightGridTimeGram n).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [rightGridTimeGram,min_comm]
  · intro w hw
    obtain ⟨k,hk⟩ := gridWeightTail_ne_zero hw
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A := gridWeightMatrix (m := 1) w
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0)
      (brownianRightGridCovariance_weighted S w)
    have hSq : 0 < ∑ l : Fin n, (gridWeightTail w l)^2 :=
      (sq_pos_of_ne_zero hk).trans_le
        (Finset.single_le_sum (fun l _ => sq_nonneg (gridWeightTail w l)) (Finset.mem_univ k))
    have hL : (A * brownianRightGridCovariance n S * Aᵀ) 0 0 =
        star w ⬝ᵥ (rightGridTimeGram n *ᵥ w) := by
      simp only [A,S,gridWeightMatrix,Matrix.mul_apply,Matrix.transpose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_one,ite_true,brownianRightGridCovariance,
        Matrix.one_apply, mul_one,rightGridTimeGram,Matrix.mulVec,dotProduct,
        Pi.star_apply,star_trivial]
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [← hL]
    exact (show 0 < (n:ℝ)⁻¹ * ∑ l : Fin n, (gridWeightTail w l)^2 by positivity).trans_eq
      (by simpa only [A,S,Matrix.smul_apply, smul_eq_mul,Matrix.one_apply,ite_true,mul_one] using h.symm)

/-- ECON Theorem 16.19. Right-grid Brownian evaluations at positive times
have a nondegenerate joint Gaussian distribution when the spatial covariance is positive definite. -/
theorem brownianRightGridCovariance_posDef {m : ℕ} (n : ℕ) {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) : (brownianRightGridCovariance n S).PosDef := by
  have he : brownianRightGridCovariance n S = rightGridTimeGram n ⊗ₖ S := by
    ext i j
    rfl
  rw [he]
  exact (rightGridTimeGram_posDef n).kronecker hS

private def affineGridIndex {m : ℕ} (j : Fin m) (k : Fin 3) : Fin (3*m) :=
  ⟨3*j.val+k.val, by have := j.isLt; have := k.isLt; omega⟩

private theorem affineGridIndex_inj {m : ℕ} {j j' : Fin m} {i i' : Fin 3}
    (h : affineGridIndex j i = affineGridIndex j' i') :
    j = j' ∧ i = i' := by
  have he := congrArg Fin.val h
  change 3*j.val+i.val=3*j'.val+i'.val at he
  have h₁ := i.isLt
  have h₂ := i'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private def affineGridContrast (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin (3*m) × Fin m) ℝ :=
  fun k j => if j.2=k.2 then
    (if j.1=affineGridIndex k.1 0 then 1 else 0) -
    (if j.1=affineGridIndex k.1 1 then 2 else 0) +
    (if j.1=affineGridIndex k.1 2 then 1 else 0)
  else 0

private def affineGridInsert (m : ℕ) :
    Matrix (Fin (3*m) × Fin m) (Fin m × Fin m) ℝ :=
  fun j k => if j=(affineGridIndex k.1 2,k.2) then 1 else 0

private theorem affineGridContrast_mul_insert (m : ℕ) :
    affineGridContrast m * affineGridInsert m = 1 := by
  classical
  ext ij ab
  rw [Matrix.mul_apply]
  simp only [affineGridInsert, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h0 : affineGridIndex ab.1 2 ≠ affineGridIndex ij.1 0 :=
    fun h => (by decide : (2 : Fin 3) ≠ 0) (affineGridIndex_inj h).2
  have h1 : affineGridIndex ab.1 2 ≠ affineGridIndex ij.1 1 :=
    fun h => (by decide : (2 : Fin 3) ≠ 1) (affineGridIndex_inj h).2
  have h2 : affineGridIndex ab.1 2 = affineGridIndex ij.1 2 ↔ ab.1=ij.1 :=
    ⟨fun h => (affineGridIndex_inj h).1, fun h => by rw [h]⟩
  rw [Matrix.one_apply]
  by_cases hj : ab.2=ij.2
  · by_cases hi : ab.1=ij.1
    · have hab : ij = ab := Prod.ext hi.symm hj.symm
      subst ab
      simp [affineGridContrast,h0,h1]
    · have hab : ij ≠ ab := fun h => hi (congrArg Prod.fst h).symm
      simp [affineGridContrast,hj,h0,h1,h2,hi,hab]
  · have hab : ij ≠ ab := fun h => hj (congrArg Prod.snd h).symm
    simp [affineGridContrast,hj,hab]

private theorem affineGridContrast_cov_posDef {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) :
    (affineGridContrast m * brownianRightGridCovariance (3*m) S * (affineGridContrast m)ᵀ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply (brownianRightGridCovariance_posDef (3*m) hS).mul_mul_conjTranspose_same
  intro x y h
  apply_fun fun f => f ᵥ* affineGridInsert m at h
  simpa only [Matrix.vecMul_vecMul, affineGridContrast_mul_insert, Matrix.vecMul_one] using h

private def unstackMatrixEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin m) ≃L[ℝ] (Fin m → Fin m → ℝ) :=
  (show EuclideanSpace ℝ (Fin m × Fin m) ≃ₗ[ℝ] (Fin m → Fin m → ℝ) from
    { toFun := fun x i j => x.ofLp (i,j)
      invFun := fun A => WithLp.toLp 2 (fun ij => A ij.1 ij.2)
      left_inv := fun x => by apply PiLp.ext; intro ⟨i,j⟩; rfl
      right_inv := fun A => by ext i j; rfl
      map_add' := fun x y => by ext i j; rfl
      map_smul' := fun c x => by ext i j; rfl }).toContinuousLinearEquiv

private theorem ae_unstackMatrix_isUnit {m : ℕ} {S : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ}
    (hS : S.PosDef) : ∀ᵐ x ∂(multivariateGaussian 0 S), IsUnit (Matrix.of (unstackMatrixEquiv m x)) := by
  let e := unstackMatrixEquiv m
  let ρ := (volume : Measure (EuclideanSpace ℝ (Fin m × Fin m))).map e
  let _ : ρ.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  let _ : (volume : Measure (Fin m → Fin m → ℝ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (Fin m → ℝ)))
  have hVol : ρ.AbsolutelyContinuous (volume : Measure (Fin m → Fin m → ℝ)) := by
    exact Measure.absolutelyContinuous_isAddHaarMeasure ρ _
  have hA := (multivariateGaussian_absolutelyContinuous_volume_of_posDef hS).map e.continuous.measurable
  have hRel : ((multivariateGaussian 0 S).map e).AbsolutelyContinuous volume := hA.trans hVol
  have h0 := hRel.ae_le (Ch12.ae_linearIndependent_volume_fin (k := m) (ℓ := m) le_rfl)
  have hP : MeasurableSet {a : Fin m → Fin m → ℝ | IsUnit (Matrix.of a)} := by
    have hE : {a : Fin m → Fin m → ℝ | IsUnit (Matrix.of a)} = {a | (Matrix.of a).det ≠ 0} := by
      ext A
      simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [hE]
    exact ((show Continuous (fun a : Fin m → Fin m → ℝ => (Matrix.of a).det) by fun_prop).measurable
      (measurableSet_singleton 0)).compl
  apply (ae_map_iff e.continuous.measurable.aemeasurable hP).mp
  filter_upwards [h0] with A h
  exact Matrix.linearIndependent_rows_iff_isUnit.mp h

private def affineContrastPath {m : ℕ} (p : UnitPath m) :
    EuclideanSpace ℝ (Fin m × Fin m) :=
  WithLp.toLp 2 (fun ij =>
      p (levelGridTime (3*m) ((affineGridIndex ij.1 0).val+1),ij.2) -
      2 * p (levelGridTime (3*m) ((affineGridIndex ij.1 1).val+1),ij.2) +
      p (levelGridTime (3*m) ((affineGridIndex ij.1 2).val+1),ij.2))

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.19. On a single full-probability set, no nonzero
linear combination of the Brownian coordinates is an affine function of time. -/
theorem brownian_ae_no_nonzero_affine_combination {m : ℕ} {ν : Measure (UnitPath m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef) :
    ∀ᵐ p ∂ν, ∀ c : Fin m → ℝ,
      (∃ a b : ℝ, ∀ t : UnitTime, (∑ i, c i * p (t,i)) = a + (t : ℝ)*b) → c = 0 := by
  classical
  let τ (i : Fin (3*m)) := levelGridTime (3*m) (i.val+1)
  let V : Matrix (Fin (3*m) × Fin m) (Fin (3*m) × Fin m) ℝ :=
    brownianRightGridCovariance (3*m) S
  let A := affineGridContrast m
  let G (p : UnitPath m) : EuclideanSpace ℝ (Fin (3*m) × Fin m) :=
    WithLp.toLp 2 (fun ij => p (τ ij.1,ij.2))
  have hG : Measurable G := by
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    exact measurable_pi_iff.mpr fun ij =>
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (τ ij.1,ij.2)).continuous.measurable
  let f (x : EuclideanSpace ℝ (Fin (3*m) × Fin m)) :
      EuclideanSpace ℝ (Fin m × Fin m) := WithLp.toLp 2 (A *ᵥ x.ofLp)
  have hf : Measurable f := by
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    exact measurable_pi_iff.mpr fun ij => Finset.measurable_fun_sum _ fun k _ =>
      ((EuclideanSpace.proj k).continuous.measurable).const_mul (A ij k)
  have he (p : UnitPath m) : f (G p) = affineContrastPath p := by
    apply PiLp.ext
    intro ij
    change (A *ᵥ (fun ab => p (τ ab.1,ab.2))) ij = _
    simp only [A,affineGridContrast,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,
      zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_mul,add_mul,
      one_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,affineContrastPath,WithLp.ofLp_toLp,τ]
  have hLaw : ν.map affineContrastPath = multivariateGaussian 0 (A*V*Aᵀ) := by
    have hRead : affineContrastPath = f ∘ G := funext fun p => (he p).symm
    rw [hRead, ← Measure.map_map hf hG]
    have hk : ν.map G = multivariateGaussian 0 V := hB.gaussian_marginals τ
    rw [hk]
    exact multivariateGaussian_zero_map_matrix (brownianRightGridCovariance_posSemidef _ hS.posSemidef) A
  have hUnit : ∀ᵐ p ∂ν, IsUnit (Matrix.of (unstackMatrixEquiv m (affineContrastPath p))) := by
    have hM : Measurable (affineContrastPath (m := m)) := by
      have hRead : affineContrastPath = f ∘ G := funext fun p => (he p).symm
      exact hRead ▸ hf.comp hG
    have hP : MeasurableSet {x : EuclideanSpace ℝ (Fin m × Fin m) |
        IsUnit (Matrix.of (unstackMatrixEquiv m x))} := by
      have hE : {x : EuclideanSpace ℝ (Fin m × Fin m) | IsUnit (Matrix.of (unstackMatrixEquiv m x))} =
          {x | (Matrix.of (unstackMatrixEquiv m x)).det ≠ 0} := by
        ext x
        simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [hE]
      exact ((show Continuous (fun x => (Matrix.of (unstackMatrixEquiv m x)).det) by fun_prop).measurable
        (measurableSet_singleton 0)).compl
    have hU := ae_unstackMatrix_isUnit (affineGridContrast_cov_posDef hS)
    rw [← hLaw] at hU
    exact (ae_map_iff hM.aemeasurable hP).mp hU
  filter_upwards [hUnit] with p hp c hc
  obtain ⟨a,b,h⟩ := hc
  let M := Matrix.of (unstackMatrixEquiv m (affineContrastPath p))
  have hC : M *ᵥ c = 0 := by
    funext j
    change (∑ i, (p (τ (affineGridIndex j 0),i) - 2*p (τ (affineGridIndex j 1),i) +
      p (τ (affineGridIndex j 2),i))*c i) = 0
    simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    simp_rw [mul_comm (p (_,_)) (c _)]
    rw [h _,h _,h _]
    have ht (k : Fin 3) : (τ (affineGridIndex j k) : ℝ) =
        (3*(j.val : ℝ)+k.val+1)/(3*m : ℕ) := by
      dsimp [τ,levelGridTime]
      rw [min_eq_right (affineGridIndex j k).isLt]
      simp [affineGridIndex]
    rw [ht 0,ht 1,ht 2]
    norm_num
    ring
  exact (Matrix.mulVec_injective_of_isUnit hp) (hC.trans (Matrix.mulVec_zero _).symm)

end Hansen_METRICS.Ch16
