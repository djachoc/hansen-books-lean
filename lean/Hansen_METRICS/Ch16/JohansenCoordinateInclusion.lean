import Hansen_METRICS.Ch16.JohansenSchurProjection
import Hansen_METRICS.Ch16.JohansenTrailingDeterministic

/-! Matrix representatives of the selected Brownian coordinates. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The embedded coordinate vectors select an innovation subblock. -/
def johansenCoordinateInclusion {m d : ℕ} (f : Fin d → Fin m) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => if f j=i then 1 else 0

theorem johansen_coordinate_inclusion_right {m d k : ℕ} (f : Fin d → Fin m)
    (X : Matrix (Fin k) (Fin m) ℝ) :
    X*johansenCoordinateInclusion f = X.submatrix id f := by
  funext i j
  change (∑ l : Fin m,X i l*(if f j=l then 1 else 0)) = X i (f j)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem johansen_coordinate_inclusion_left {m d k : ℕ} (f : Fin d → Fin m)
    (X : Matrix (Fin m) (Fin k) ℝ) :
    (johansenCoordinateInclusion f)ᵀ*X = X.submatrix f id := by
  funext i j
  change (∑ l : Fin m,(if f i=l then 1 else 0)*X l j) = X (f i) j
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem johansen_coordinate_inclusion_rank {m d : ℕ} (f : Fin d → Fin m) (hf : Function.Injective f) :
    (johansenCoordinateInclusion f).rank = d := by
  apply (Ch07.matrix_rank_eq_iff_injective_mulVec _).mpr
  intro x y h
  funext j
  have he (z : Fin d → ℝ) : (johansenCoordinateInclusion f *ᵥ z) (f j) = z j := by
    change (∑ i : Fin d,(if f i=f j then 1 else 0)*z i) = z j
    simp only [hf.eq_iff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact (he x).symm.trans ((congrFun h (f j)).trans (he y))

end Hansen_METRICS.Ch16
