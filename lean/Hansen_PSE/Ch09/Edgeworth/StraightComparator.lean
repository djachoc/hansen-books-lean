import Hansen_PSE.Ch09.Edgeworth.HermiteLinearCutoff

noncomputable section

open Set MeasureTheory ProbabilityTheory Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The exact Fourier comparator integrated over a straight cutoff
gives the uncurved two-term normal CDF, with the required degrees and
parities. The curved-statistic proof adds the cutoff-motion terms. -/
theorem edgeworth_hermite_comparator_straight_cdf
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x, p₂.eval (-x) = -p₂.eval x) ∧
      ∀ h x : ℝ,
        (∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x},
          edgeworthHermiteComparator μ h z) =
          cdf (gaussianReal 0 1) x+h*p₁.eval x*gaussianPDFReal 0 1 x+
            h^2*p₂.eval x*gaussianPDFReal 0 1 x := by
  obtain ⟨k₃,c₃,k₄,c₄,k₆,c₆,hD₃,hD₄,hD₆,hSplit⟩ :=
    edgeworth_hermite_comparator_split_degrees μ
  obtain ⟨p₃,hN₃,hP₃,hQ₃⟩ := edgeworth_finite_hermite_straight_sublevel (j := 2) k₃ c₃ hD₃
  obtain ⟨p₄,hN₄,hP₄,hQ₄⟩ := edgeworth_finite_hermite_straight_sublevel (j := 3) k₄ c₄ hD₄
  obtain ⟨p₆,hN₆,hP₆,hQ₆⟩ := edgeworth_finite_hermite_straight_sublevel (j := 5) k₆ c₆ hD₆
  refine ⟨p₃,p₄+p₆,hN₃,?_,?_,?_,?_⟩
  · intro x
    simpa using hP₃ x
  · simpa only [max_self] using natDegree_add_le_of_le (hN₄.trans (by decide : 3 ≤ 5)) hN₆
  · intro x
    simp [Polynomial.eval_add,hP₄,hP₆]
    ring
  · intro h x
    let S := {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x}
    let G₀ := edgeworthHermiteDensity (0 : Fin (d+1) → ℕ)
    let G₃ := fun z => ∑ a, c₃ a*edgeworthHermiteDensity (k₃ a) z
    let G₄ := fun z => ∑ a, c₄ a*edgeworthHermiteDensity (k₄ a) z
    let G₆ := fun z => ∑ a, c₆ a*edgeworthHermiteDensity (k₆ a) z
    have hI {α : Type} [Fintype α] (k : α → Fin (d+1) → ℕ) (c : α → ℝ) :
        Integrable (fun z => ∑ a, c a*edgeworthHermiteDensity (k a) z) :=
      integrable_finsetSum _ (fun a _ => (edgeworth_hermite_density_integrable (k a)).const_mul (c a))
    have hI₀ : Integrable G₀ := edgeworth_hermite_density_integrable _
    have hI₃ : Integrable G₃ := hI k₃ c₃
    have hI₄ : Integrable G₄ := hI k₄ c₄
    have hI₆ : Integrable G₆ := hI k₆ c₆
    have hFun : edgeworthHermiteComparator μ h =
        fun z => G₀ z+h*G₃ z+h^2*(G₄ z+G₆ z) := by
      funext z
      exact hSplit h z
    have hAdd := integral_add (μ := volume.restrict S)
      (hI₀.add (hI₃.const_mul h)).integrableOn
      ((hI₄.add hI₆).const_mul (h^2)).integrableOn
    have hAdd₀ := integral_add (μ := volume.restrict S)
      hI₀.integrableOn (hI₃.const_mul h).integrableOn
    have hAdd₁ := integral_add (μ := volume.restrict S) hI₄.integrableOn hI₆.integrableOn
    simp only [Pi.add_apply] at hAdd hAdd₀ hAdd₁
    rw [hFun,hAdd,hAdd₀,integral_const_mul,integral_const_mul,hAdd₁]
    change (∫ z in S, G₀ z)+h*(∫ z in S, G₃ z)+h^2*((∫ z in S, G₄ z)+(∫ z in S, G₆ z)) = _
    rw [show (∫ z in S, G₀ z) = cdf (gaussianReal 0 1) x from
        edgeworth_zero_degree_hermite_scalar_sublevel x,
      show (∫ z in S, G₃ z) = _ from hQ₃ x,
      show (∫ z in S, G₄ z) = _ from hQ₄ x,
      show (∫ z in S, G₆ z) = _ from hQ₆ x,
      Polynomial.eval_add]
    ring

end Hansen_PSE.Ch09.SmoothEdgeworth
