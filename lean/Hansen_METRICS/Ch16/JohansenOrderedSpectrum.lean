import Hansen_METRICS.Ch16.JohansenTraceApproximation
import Mathlib.Data.List.Sort
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Ordered roots in a compact spectral interval have a continuous readout
from finitely many determinant evaluations. -/

noncomputable section
open Set Finset Filter Matrix Polynomial Topology
open scoped Polynomial Matrix Topology List
namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Nondecreasing tuples of roots in the unit interval. -/
def orderedUnitRoots (k : ℕ) : Set (Fin k → ℝ) :=
  {u | Monotone u ∧ ∀ j, u j ∈ Set.Icc 0 1}

private theorem isCompact_orderedUnitRoots (k : ℕ) : IsCompact (orderedUnitRoots k) := by
  let C : Set (Fin k → ℝ) := {u | Monotone u}
  let D : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k => Set.Icc (0:ℝ) 1)
  have hC : IsClosed C := by
    have hE : C = ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j), {u | u i ≤ u j} := by
      ext u
      simp [C, Monotone]
    rw [hE]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_Icc
  have hE : orderedUnitRoots k = D ∩ C := by
    ext u
    change (Monotone u ∧ ∀ j, u j ∈ Set.Icc 0 1) ↔ u ∈ D ∧ Monotone u
    exact ⟨fun h => ⟨Set.mem_pi.2 (fun j _ => h.2 j),h.1⟩,
      fun h => ⟨h.2,fun j => Set.mem_pi.1 h.1 j (mem_univ j)⟩⟩
  rw [hE]
  exact hD.inter_right hC

/-- ECON Theorem 16.22. Determinant-polynomial samples of an ordered root tuple at the distinct
real points 0 through k. -/
def rootDetSamples {k : ℕ} (u : Fin k → ℝ) (s : Fin (k+1)) : ℝ :=
  ∏ j, ((s.val:ℝ) - u j)

/-- ECON Theorem 16.22. The finitely many root-determinant evaluations depend continuously on the roots. -/
theorem continuous_rootDetSamples (k : ℕ) :
    Continuous (rootDetSamples (k := k)) := by
  apply continuous_pi
  intro s
  exact continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_apply j)

private theorem root_polynomial_roots {k : ℕ} (u : Fin k → ℝ) :
    (∏ j, (X - C (u j))).roots = ↑(List.ofFn u) := by
  change ((Finset.univ.val.map (fun j => X - C (u j))).prod).roots = _
  rw [Fin.univ_val_map]
  have hList : List.ofFn (fun j => X-C (u j)) =
      (List.ofFn u).map (fun x => X-C x) := by rw [List.map_ofFn]; rfl
  rw [hList, ← Multiset.map_coe, roots_multiset_prod_X_sub_C]

private theorem root_polynomial_natDegree {k : ℕ} (u : Fin k → ℝ) :
    (∏ j, (X - C (u j))).natDegree = k := by
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem rootDetSamples_injOn (k : ℕ) : Set.InjOn rootDetSamples (orderedUnitRoots k) := by
  intro u hu v hv h
  have hp : (∏ j, (X - C (u j))) = ∏ j, (X - C (v j)) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun j : Fin (k+1) => (j.val : ℝ))
    · intro j l hj
      exact Fin.ext (Nat.cast_inj.mp hj)
    · intro j
      simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        rootDetSamples] using congrFun h j
    · rw [root_polynomial_natDegree,root_polynomial_natDegree,max_self,Fintype.card_fin]
      omega
  have hroots := congrArg Polynomial.roots hp
  rw [root_polynomial_roots,root_polynomial_roots] at hroots
  have hperm : List.Perm (List.ofFn u) (List.ofFn v) := Quotient.exact hroots
  exact List.ofFn_injective (List.Perm.eq_of_sortedLE hu.1.sortedLE_ofFn hv.1.sortedLE_ofFn hperm)

/-- ECON Theorem 16.22. A continuous extension of the inverse determinant readout for all ordered
unit-interval root tuples. The extension is arbitrary outside the image. -/
theorem exists_continuous_orderedRootReadout (k : ℕ) :
    ∃ read : C(Fin (k+1) → ℝ, Fin k → ℝ),
      ∀ u ∈ orderedUnitRoots k, read (rootDetSamples u) = u := by
  let K := orderedUnitRoots k
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_orderedUnitRoots k)
  let f : C(K, Fin (k+1) → ℝ) :=
    ⟨fun x => rootDetSamples x.val, (continuous_rootDetSamples k).comp continuous_subtype_val⟩
  have hfI : Function.Injective f := fun u v heq =>
    Subtype.ext (rootDetSamples_injOn k u.property v.property heq)
  have hEmb := IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous hfI
    f.continuous.isClosedMap
  let g : C(K, Fin k → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨read,hread⟩ := ContinuousMap.exists_extension hEmb g
  exact ⟨read, fun u hu => congrFun (congrArg DFunLike.coe hread) (⟨u,hu⟩ : K)⟩

/-- ECON Theorem 16.22. Characteristic-determinant samples of a square matrix. -/
def matrixDetSamples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι ℝ) (s : Fin (k+1)) : ℝ :=
  (Matrix.scalar ι (s.val:ℝ) - A).det

/-- ECON Theorem 16.22. The finitely many characteristic-determinant evaluations depend continuously on the matrix. -/
theorem continuous_matrixDetSamples {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (matrixDetSamples (ι := ι) k) := by
  apply continuous_pi
  intro s
  exact (continuous_const.sub continuous_id).matrix_det

/-- ECON Theorem 16.22. A matrix similar to a diagonal matrix has that tuple of roots in its
determinant readout, after reindexing the diagonal. -/
theorem matrixDetSamples_of_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (e : Fin k ≃ ι) (A V : Matrix ι ι ℝ) (hV : IsUnit V)
    (u : Fin k → ℝ) (hA : A * V = V * Matrix.diagonal (u ∘ e.symm)) :
    matrixDetSamples k A = rootDetSamples u := by
  let U := hV.unit
  have hUV : (U : Matrix ι ι ℝ) = V := hV.unit_spec
  have he : A = (U : Matrix ι ι ℝ) * Matrix.diagonal (u ∘ e.symm) * (↑U⁻¹ : Matrix ι ι ℝ) := by
    calc
      _ = (A * (U : Matrix ι ι ℝ)) * (↑U⁻¹ : Matrix ι ι ℝ) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hUV, hA]
  funext s
  rw [matrixDetSamples, ← Matrix.eval_charpoly]
  have hChar : A.charpoly = (Matrix.diagonal (u ∘ e.symm)).charpoly := by
    conv_lhs => rw [he]
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hChar, Matrix.charpoly_diagonal]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    rootDetSamples, Function.comp_apply]
  exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)

end Hansen_METRICS.Ch16
