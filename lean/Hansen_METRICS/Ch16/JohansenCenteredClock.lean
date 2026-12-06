import Hansen_METRICS.Ch16.JohansenAffineInterceptGeometry
import Hansen_METRICS.Ch16.ForwardSums

/-! Exact normalization of the sample clock after intercept projection. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Centering the clock at one half and scaling it with the integrated
regressors gives the same projected trend as rescaling the observed
clock. The short intercept removes the fixed offset exactly. -/
theorem johansen_short_centered_grid_clock {n m p : ℕ} (model : JohansenDeterministic)
    (hModel : 0 < model.shortColumns) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (hZ : IsUnit ((johansenShortDesign n p model Y)ᵀ*johansenShortDesign n p model Y)) :
    let M := johansenResidualizer (johansenShortDesign n p model Y)
    let G : Matrix (Fin n) (Fin 1) ℝ := fun i _ =>
      Real.sqrt (n:ℝ)*((unitTimeGrid n i.castSucc : ℝ)-1/2)
    let X : Matrix (Fin n) (Fin 1) ℝ := fun i _ => ((i.val:ℤ)+p:ℤ)
    M*G = (Real.sqrt (n:ℝ)/(n:ℝ)) • (M*X) := by
  intro M G X
  let c := Real.sqrt (n:ℝ)/(n:ℝ)
  let v : Fin 1 → ℝ := fun _ => -(c*(p:ℝ))-Real.sqrt (n:ℝ)/2
  have he : G = c • X+Matrix.vecMulVec (1 : Fin n → ℝ) v := by
    funext i j
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.one_apply,one_mul]
    change Real.sqrt (n:ℝ)*((unitTimeGrid n i.castSucc : ℝ)-1/2) =
      c*((((i.val:ℤ)+p):ℤ):ℝ)+v j
    simp only [unitTimeGrid,Fin.val_castSucc,Int.cast_add,Int.cast_natCast,v,c]
    ring
  have hM : M*Matrix.vecMulVec (1 : Fin n → ℝ) v = 0 :=
    johansen_short_intercept_annihilates hModel Y hZ v
  rw [he,Matrix.mul_add,Matrix.mul_smul,hM,add_zero]

end Hansen_METRICS.Ch16
