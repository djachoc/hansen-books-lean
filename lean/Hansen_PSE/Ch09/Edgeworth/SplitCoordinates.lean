import Hansen_PSE.Ch09.Edgeworth.JointCurvedIntegral
import Hansen_PSE.Ch09.Edgeworth.HermiteMarginal
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

noncomputable section

open Set MeasureTheory Polynomial ProbabilityTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Separate the leading scalar from the remaining Euclidean coordinates
using the usual product Lebesgue measures. -/
def edgeworthJoinCoordinates (d : ℕ) :
    ((Fin d → ℝ) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d+1)) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 _))

theorem edgeworth_join_coordinates_preserves_volume (d : ℕ) :
    MeasurePreserving (edgeworthJoinCoordinates d)
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)) volume := by
  exact (PiLp.volume_preserving_toLp (Fin (d+1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.comp
      Measure.measurePreserving_swap)

@[simp]
theorem edgeworth_join_coordinates_zero {d : ℕ} (y : Fin d → ℝ) (t : ℝ) :
    edgeworthJoinCoordinates d (y,t) 0 = t := by
  change (Fin.insertNth 0 t y : Fin (d+1) → ℝ) 0 = t
  simp

@[simp]
theorem edgeworth_join_coordinates_succ {d : ℕ} (y : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    edgeworthJoinCoordinates d (y,t) i.succ = y i := by
  change (Fin.insertNth 0 t y : Fin (d+1) → ℝ) ((0 : Fin (d+1)).succAbove i) = y i
  exact Fin.insertNth_apply_succAbove _ _ _ _

/-- PSE Theorem 9.11. The scalar marginal of a tensor Gaussian-Hermite term retains only
the terms whose orthogonal coordinates all have degree zero. -/
theorem edgeworth_tensor_hermite_scalar_sublevel
    {d : ℕ} (k : Fin (d+1) → ℕ) (x : ℝ) :
    (∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x},
      ∏ i, aeval (z i) (hermite (k i)) * gaussianPDFReal 0 1 (z i)) =
      (if ∀ i : Fin d, k i.succ = 0 then 1 else 0) *
        ∫ t in Iic x, aeval t (hermite (k 0)) * gaussianPDFReal 0 1 t := by
  classical
  let g (j : ℕ) (t : ℝ) := aeval t (hermite j) * gaussianPDFReal 0 1 t
  let G (y : Fin d → ℝ) := ∏ i, g (k i.succ) (y i)
  let J := edgeworthJoinCoordinates d
  let f (z : EuclideanSpace ℝ (Fin (d+1))) := ∏ i, g (k i) (z i)
  let S := {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x}
  let T := {z : (Fin d → ℝ) × ℝ | z.2 ≤ x}
  have hProj : Measurable (fun z : EuclideanSpace ℝ (Fin (d+1)) => z 0) := by fun_prop
  have hS : MeasurableSet S := measurableSet_le hProj measurable_const
  have hT : MeasurableSet T := measurableSet_le measurable_snd measurable_const
  change (∫ z in S, f z) = _
  have hf (y : Fin d → ℝ) (t : ℝ) : f (J (y,t)) = g (k 0) t * G y := by
    dsimp [f]
    rw [Fin.prod_univ_succ]
    simp [J,G]
  have hG (j : ℕ) : Integrable (g j) := by
    simpa [g,Polynomial.aeval_def,Polynomial.eval_map] using
      (edgeworth_polynomial_stdGaussian_envelope ((hermite j).map (Int.castRingHom ℝ))).1
  have hGi : Integrable G := Integrable.fintype_prod (fun i : Fin d => hG (k i.succ))
  have hComposed : Integrable (fun p : (Fin d → ℝ) × ℝ => f (J p))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)) := by
    have hh := hGi.mul_prod (hG (k 0))
    apply hh.congr
    exact Filter.Eventually.of_forall fun p => by
      rcases p with ⟨y,t⟩
      change G y * g (k 0) t = f (J (y,t))
      rw [hf,mul_comm]
  rw [← integral_indicator hS, ← (edgeworth_join_coordinates_preserves_volume d).integral_comp
    J.measurableEmbedding]
  have hFun : (fun p : (Fin d → ℝ) × ℝ => S.indicator f (J p)) =
      T.indicator (fun p => f (J p)) := by
    funext p
    rcases p with ⟨y,t⟩
    have hMem : J (y,t) ∈ S ↔ (y,t) ∈ T := by
      change J (y,t) 0 ≤ x ↔ t ≤ x
      simp [J]
    by_cases ht : (y,t) ∈ T
    · rw [indicator_of_mem (hMem.2 ht),indicator_of_mem ht]
    · rw [indicator_of_notMem (fun hs => ht (hMem.1 hs)),indicator_of_notMem ht]
  rw [hFun,integral_indicator hT]
  rw [edgeworth_joint_curved_sublevel_fubini (c := fun _ => x) measurable_const hComposed]
  simp_rw [hf,integral_mul_const]
  rw [integral_const_mul]
  have hI : (∫ y : Fin d → ℝ, G y) = if ∀ i : Fin d, k i.succ = 0 then 1 else 0 := by
    dsimp [G]
    rw [integral_fintype_prod_volume_eq_prod (f := fun i : Fin d => g (k i.succ))]
    simp_rw [g,edgeworth_integral_hermite_gaussian]
    split_ifs with h
    · simp [h]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hI]
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
