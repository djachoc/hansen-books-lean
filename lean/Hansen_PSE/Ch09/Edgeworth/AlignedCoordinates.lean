import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Set
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Rotate any unit leading direction to the first standard Euclidean
coordinate, with the remaining coordinates spanning its orthogonal
complement. -/
theorem edgeworth_exists_aligned_coordinates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E} (hu : ‖u‖ = 1) :
    ∃ (d : ℕ) (A : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1))),
      ∀ z : E, A z 0 = ⟪u,z⟫_ℝ := by
  classical
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hr : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.2 ⟨u, hu0⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let S : Set (Fin (d+1)) := {0}
  let v : Fin (d+1) → E := fun _ => u
  have : Subsingleton S := ⟨fun a b => Subtype.ext (by
    have ha : a.1 = 0 := a.2
    have hb : b.1 = 0 := b.2
    exact ha.trans hb.symm)⟩
  have hS : Orthonormal ℝ (S.domRestrict v) :=
    orthonormal_subsingleton_iff.2 (fun _ => hu)
  obtain ⟨b,hb⟩ := hS.exists_orthonormalBasis_extension_of_card_eq (by simpa using hd)
  refine ⟨d,b.repr,fun z => ?_⟩
  rw [b.repr_apply_apply, hb 0 (by simp [S])]
  
end Hansen_PSE.Ch09.SmoothEdgeworth
