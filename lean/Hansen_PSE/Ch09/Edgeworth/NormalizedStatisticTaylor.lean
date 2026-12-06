import Hansen_PSE.Ch09.Edgeworth.LocalSmoothTaylor

noncomputable section

open scoped ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. After the sample normalization, the quadratic and cubic terms have
the two Edgeworth powers and the quartic Taylor error is cubic in the
inverse square root of the sample size. -/
theorem edgeworth_normalized_smooth_statistic_taylor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiffAt ℝ 4 F 0) (h₀ : F 0 = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ (h : ℝ) (z : E), 0 < h → h*‖z‖ < r →
        |F (h • z)/h - (fderiv ℝ F 0 z +
          h*(iteratedFDeriv ℝ 2 F 0 (fun _ => z)/2) +
          h^2*(iteratedFDeriv ℝ 3 F 0 (fun _ => z)/6))| ≤ C*h^3*‖z‖^4 := by
  obtain ⟨r,C,hr,hC,hBound⟩ := edgeworth_local_cubic_frechet_taylor hF
  refine ⟨r,C,hr,hC,?_⟩
  intro h z hh hz
  have hn : ‖h • z‖ = h*‖z‖ := by rw [norm_smul,Real.norm_of_nonneg hh.le]
  have hBound' := hBound (h • z) (hn.trans_lt hz)
  have hScale (j : ℕ) :
      iteratedFDeriv ℝ j F 0 (fun _ => h • z) =
        h^j * iteratedFDeriv ℝ j F 0 (fun _ => z) := by
    let D := iteratedFDeriv ℝ j F 0
    simpa [D,Finset.prod_const,smul_eq_mul] using
      D.toMultilinearMap.map_smul_univ (fun _ => h) (fun _ => z)
  rw [hn,h₀,zero_add,map_smul,smul_eq_mul,hScale 2,hScale 3] at hBound'
  rw [show F (h • z)/h - (fderiv ℝ F 0 z +
      h*(iteratedFDeriv ℝ 2 F 0 (fun _ => z)/2) +
      h^2*(iteratedFDeriv ℝ 3 F 0 (fun _ => z)/6)) =
      (F (h • z) - (h*fderiv ℝ F 0 z + h^2*iteratedFDeriv ℝ 2 F 0 (fun _ => z)/2 +
        h^3*iteratedFDeriv ℝ 3 F 0 (fun _ => z)/6))/h by field_simp [hh.ne'],
    abs_div,abs_of_nonneg hh.le,div_le_iff₀ hh]
  convert hBound' using 1
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
