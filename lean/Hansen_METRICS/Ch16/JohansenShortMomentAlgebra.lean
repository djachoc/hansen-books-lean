import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.JohansenShortFWL

/-! The joint raw moment transformation for the observed lag controls. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Read all six raw blocks after short-run residualization. The stationary
and nuisance columns can be arbitrary linear selections of one larger
stationary state. -/
def johansenRemoveShortMoments {s q r d m : ℕ}
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ)
    (c : ℝ) (z : JohansenRawMomentBlocks s d m) (D : Matrix (Fin q) (Fin q) ℝ) :
    JohansenRawMomentBlocks r d m :=
  let W := z.1.1.1.1
  let Q := z.1.1.1.2
  let F := z.1.1.2.1
  let J := z.1.1.2.2
  let V := z.1.2
  let K := z.2
  let sZ := Sᵀ*W*Z
  let zS := Zᵀ*W*S
  let xZ := K*Z
  let zE := Zᵀ*F
  ((((Sᵀ*W*S-sZ*D*zS,Q-c • (xZ*D*xZᵀ)),
      (Sᵀ*F-sZ*D*zE,J-xZ*D*zE)),V-zEᵀ*D*zE),K*S-xZ*D*zS)

/-- ECON Theorem 16.22. The inverse population lag Gram enters the short-run moment readout. -/
def johansenRemoveShortReadout {s q r d m : ℕ}
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ)
    (c : ℝ) (z : JohansenRawMomentBlocks s d m) : JohansenRawMomentBlocks r d m :=
  johansenRemoveShortMoments Z S c z (Zᵀ*z.1.1.1.1*Z)⁻¹

set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.22. The observed short-run FWL updates are exact at the six sample scales. -/
theorem johansen_sample_remove_short_moments {n s q r d m : ℕ} (hn : 0 < n)
    (E : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ) :
    let M := johansenResidualizer (W*Z)
    johansenRawSampleMoments (M*E) (M*(W*S)) (M*X) =
      johansenRemoveShortReadout Z S (n:ℝ)⁻¹ (johansenRawSampleMoments E W X) := by
  intro M
  let c : ℝ := (n:ℝ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have he {a b : ℕ} (A : Matrix (Fin n) (Fin a) ℝ) (B : Matrix (Fin n) (Fin b) ℝ) :
      c • ((M*A)ᵀ*(M*B)) =
        c • (Aᵀ*B) - (c • (Aᵀ*(W*Z)))*(c • ((W*Z)ᵀ*(W*Z)))⁻¹*(c • ((W*Z)ᵀ*B)) :=
    johansen_short_fwl_sample_cross (W*Z) A B hc
  have hx := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => c • A) (he X X)
  simp only [smul_sub,smul_smul,← pow_two] at hx
  have hZZ : (c • ((W*Z)ᵀ*(W*Z))) = Zᵀ*(c • (Wᵀ*W))*Z := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]
  have hXZ : c • (Xᵀ*(W*Z)) = (c • (Xᵀ*W))*Z := by simp only [Matrix.smul_mul,Matrix.mul_assoc]
  have hZX : c • ((W*Z)ᵀ*X) = ((c • (Xᵀ*W))*Z)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_transpose, Matrix.mul_smul,Matrix.mul_assoc]
  have hZE : c • ((W*Z)ᵀ*E) = Zᵀ*(c • (Wᵀ*E)) := by
    simp only [Matrix.transpose_mul,Matrix.mul_smul,Matrix.mul_assoc]
  have hEZ : c • (Eᵀ*(W*Z)) = (Zᵀ*(c • (Wᵀ*E)))ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_assoc]
  have hZS : c • ((W*Z)ᵀ*(W*S)) = Zᵀ*(c • (Wᵀ*W))*S := by
    simp only [Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have hSZ : c • ((W*S)ᵀ*(W*Z)) = Sᵀ*(c • (Wᵀ*W))*Z := by
    simp only [Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have hSS : c • ((W*S)ᵀ*(W*S)) = Sᵀ*(c • (Wᵀ*W))*S := by
    simp only [Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have hSE : c • ((W*S)ᵀ*E) = Sᵀ*(c • (Wᵀ*E)) := by
    simp only [Matrix.transpose_mul,Matrix.mul_smul,Matrix.mul_assoc]
  have hXS : c • (Xᵀ*(W*S)) = (c • (Xᵀ*W))*S := by simp only [Matrix.smul_mul,Matrix.mul_assoc]
  change ((((c • ((M*(W*S))ᵀ*(M*(W*S))),c^2 • ((M*X)ᵀ*(M*X))),
    (c • ((M*(W*S))ᵀ*(M*E)),c • ((M*X)ᵀ*(M*E)))),c • ((M*E)ᵀ*(M*E))),
      c • ((M*X)ᵀ*(M*(W*S)))) = _
  dsimp only [johansenRemoveShortReadout,johansenRemoveShortMoments,johansenRawSampleMoments]
  rw [he (W*S) (W*S),hx,he (W*S) E,he X E,he E E,he X (W*S)]
  rw [hZZ,hXZ,hZX,hZE,hEZ,hZS,hSZ,hSS,hSE,hXS]

end Hansen_METRICS.Ch16
