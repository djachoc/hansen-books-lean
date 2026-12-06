import Hansen_METRICS.Ch16.EngleGrangerFittedLagRank
import Hansen_METRICS.Ch16.EngleGrangerIntegratedScoreColumn
import Hansen_METRICS.Ch16.EngleGrangerSchurScoreReadout

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The actual residualized ADF moments have the
trimmed level energy, integrated lag scores, and finite predictor
normal-equation readout at a common sample normalization. -/
theorem engleGranger_schur_integrated_score_readout {q N : ℕ} (R : ℤ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    let X := adfLagMatrix q N R
    let y := adfResponse q N R
    let H := (Xᵀ*X)⁻¹
    let d := Xᵀ *ᵥ y
    let a := H *ᵥ d
    let v (j : Fin q) := engleGrangerIntegratedScore q N s R (j.val+1)
    engleGrangerScalarMoments (n := N) (q := q) R s =
      (s^2*(∑ t ∈ Finset.range N, (R ((q:ℤ)+t))^2)-v ⬝ᵥ (H *ᵥ v),
        engleGrangerIntegratedScore q N s R 0-∑ j, a j*v j,
        ((N:ℝ)⁻¹*s⁻¹)*(s*(y ⬝ᵥ y)-s*(d ⬝ᵥ a))) := by
  intro X y H d a v
  let z (i : Fin N) := s*R ((i.val:ℤ)+q)
  have he (j : Fin q) : (Xᵀ *ᵥ z) j = v j := by
    have hx (t : Fin N) : X t j =
        R ((q:ℤ)+t.val-(j.val+1:ℕ)+1)-R ((q:ℤ)+t.val-(j.val+1:ℕ)) := by
      simp only [X,adfLagMatrix,Nat.cast_add,Nat.cast_one]
      congr 2 <;> ring
    unfold v engleGrangerIntegratedScore
    change (∑ t : Fin N, X t j*z t) = _
    rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range (fun t : ℕ =>
      s*(R ((q:ℤ)+t)*(R ((q:ℤ)+t-(j.val+1:ℕ)+1)-R ((q:ℤ)+t-(j.val+1:ℕ)))))]
    apply Finset.sum_congr rfl
    intro t _
    rw [hx]
    unfold z
    rw [add_comm (t.val:ℤ) q]
    ring
  have h0 : z ⬝ᵥ y = engleGrangerIntegratedScore q N s R 0 := by
    unfold engleGrangerIntegratedScore
    simp only [Nat.cast_zero,sub_zero]
    rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range (fun t : ℕ =>
      s*(R ((q:ℤ)+t)*(R ((q:ℤ)+t+1)-R ((q:ℤ)+t))))]
    apply Finset.sum_congr rfl
    intro t _
    simp only [z,y,adfResponse,add_comm (t.val:ℤ) q]
    ring
  have hG : z ⬝ᵥ z = s^2*(∑ t ∈ Finset.range N, (R ((q:ℤ)+t))^2) := by
    rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range (fun t : ℕ => s^2*(R ((q:ℤ)+t))^2)]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [z]
    rw [add_comm (t.val:ℤ) q]
    ring
  have hD : (N:ℝ)⁻¹*(y ⬝ᵥ y)-(N:ℝ)⁻¹*(d ⬝ᵥ a) =
      ((N:ℝ)⁻¹*s⁻¹)*(s*(y ⬝ᵥ y)-s*(d ⬝ᵥ a)) := by
    rw [← mul_sub s,← mul_assoc, mul_assoc (N:ℝ)⁻¹,inv_mul_cancel₀ hs,mul_one,mul_sub]
  have hV : Xᵀ *ᵥ z = v := funext he
  have hDot : v ⬝ᵥ a = ∑ j, a j*v j := dotProduct_comm _ _
  have h := engleGranger_scalar_moments_score_readout (q := q) (N := N) R s
  rw [engleGranger_lagDesign_eq_adfLagMatrix] at h
  change engleGrangerScalarMoments (n := N) (q := q) R s =
    (z ⬝ᵥ z-(Xᵀ *ᵥ z) ⬝ᵥ (H *ᵥ (Xᵀ *ᵥ z)),z ⬝ᵥ y-(Xᵀ *ᵥ z) ⬝ᵥ a,
      (N:ℝ)⁻¹*(y ⬝ᵥ y)-(N:ℝ)⁻¹*(d ⬝ᵥ a)) at h
  rw [h,hV,h0,hG,hD,hDot]

end Hansen_METRICS.Ch16
