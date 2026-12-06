import Hansen_METRICS.Ch16.JohansenCenteredClock
import Hansen_METRICS.Ch16.JohansenAffineMixedTightness

/-! Observed clock alignment at the stronger rate of the drift coordinate. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Normalizing the clock coefficient and the lower-scale stochastic
component together gives the actual projected drift column exactly. -/
theorem johansen_aligned_projected_drift {n d : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin d) ℝ) (hX : M*X=M*Y)
    (a : Fin d → Bool) (rho : ℝ) (hrho : rho ≠ 0)
    (clock trend : Matrix (Fin n) (Fin 1) ℝ)
    (hClock : M*trend = (Real.sqrt (n:ℝ)/(n:ℝ)) • (M*clock))
    (x₀ : Fin d → ℝ) (hOff : M*Matrix.vecMulVec (1 : Fin n → ℝ) x₀ = 0) :
    let c := (rho*Real.sqrt (n:ℝ))⁻¹
    let R := diagonal (fun i => if a i then c else 1)
    let K := Matrix.vecMulVec (fun t => clock t 0) (fun j => if a j then rho else 0)
    let Xobs := (X+Matrix.vecMulVec (1 : Fin n → ℝ) x₀+K)*R
    let Xref : Matrix (Fin n) (Fin d) ℝ := fun t i => if a i then trend t 0 else Y t i
    let Z : Matrix (Fin n) (Fin d) ℝ := fun t i => if a i then Y t i else 0
    M*Xobs = M*(Xref+c • Z) := by
  intro c R K Xobs Xref Z
  let s := Real.sqrt (n:ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
  have hscale : rho*c = (Real.sqrt (n:ℝ)/(n:ℝ)) := by
    change rho*(rho*s)⁻¹=s/(n:ℝ)
    calc
      rho*(rho*s)⁻¹ = s⁻¹ := by field_simp [hs,hrho]
      _ = s/(n:ℝ) := by simpa only [div_eq_mul_inv,mul_comm] using (johansen_sqrt_scale n).symm
  let Z₀ : Matrix (Fin n) (Fin d) ℝ := fun t j => if a j then (Real.sqrt (n:ℝ)/(n:ℝ))*clock t 0 else Y t j
  have hDiag : Y*R+K*R = Z₀+c • Z := by
    funext t j
    simp only [R,Matrix.add_apply,Matrix.mul_diagonal]
    change Y t j*(if a j then c else 1)+clock t 0*(if a j then rho else 0)*(if a j then c else 1) =
      (if a j then (Real.sqrt (n:ℝ)/(n:ℝ))*clock t 0 else Y t j)+c*(if a j then Y t j else 0)
    cases a j
    · simp only [Bool.false_eq_true,ite_false,mul_one,mul_zero,add_zero]
    · simp only [ite_true]
      rw [mul_assoc,hscale]
      ring
  have hZ : M*Z₀ = M*Xref := by
    funext t j
    change (∑ i : Fin n, M t i*Z₀ i j) = ∑ i : Fin n,M t i*Xref i j
    cases hj : a j
    · simp only [Z₀,Xref,hj,Bool.false_eq_true,ite_false]
    · simp only [Z₀,Xref,hj,ite_true,← mul_assoc]
      calc
        _ = (Real.sqrt (n:ℝ)/(n:ℝ)) * (∑ i : Fin n,M t i*clock i 0) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        _ = _ := by
          have h := congrFun (congrFun hClock t) 0
          change (∑ i : Fin n,M t i*trend i 0) =
            (Real.sqrt (n:ℝ)/(n:ℝ))*(∑ i : Fin n,M t i*clock i 0) at h
          exact h.symm
  change M*((X+Matrix.vecMulVec (1 : Fin n → ℝ) x₀+K)*R) = _
  rw [← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_add,hX,hOff,add_zero,
    Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_add,hDiag]
  simp only [Matrix.mul_add,hZ]

end Hansen_METRICS.Ch16
