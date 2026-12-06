import Hansen_PSE.Ch09.Edgeworth.ActualSignedEvents
import Hansen_PSE.Ch09.Edgeworth.CDFLipschitz

noncomputable section

open Set MeasureTheory ProbabilityTheory Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The tensor term of total degree j+1 integrates below a straight
cutoff to its scalar degree-j Hermite boundary polynomial. -/
theorem edgeworth_positive_degree_hermite_scalar_sublevel
    {d j : ℕ} (k : Fin (d+1) → ℕ) (hDegree : (∑ i, k i) = j+1) (x : ℝ) :
    (∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x}, edgeworthHermiteDensity k z) =
      (if ∀ i : Fin d, k i.succ = 0 then -1 else 0) *
        aeval x (hermite j) * gaussianPDFReal 0 1 x := by
  classical
  simp only [edgeworthHermiteDensity]
  rw [edgeworth_tensor_hermite_scalar_sublevel]
  by_cases h : ∀ i : Fin d, k i.succ = 0
  · have h₀ : k 0 = j+1 := by
      rw [Fin.sum_univ_succ] at hDegree
      simpa [h] using hDegree
    simp only [if_pos h,h₀,one_mul]
    rw [edgeworth_integral_hermite_gaussian_sublevel]
    ring
  · simp [h]

/-- PSE Theorem 9.11. A finite collection of fixed-degree tensor terms contributes a
single Hermite polynomial to the scalar straight-cutoff expansion. -/
theorem edgeworth_finite_hermite_straight_sublevel
    {d j : ℕ} {α : Type*} [Fintype α]
    (k : α → Fin (d+1) → ℕ) (c : α → ℝ)
    (hDegree : ∀ a, (∑ i, k a i) = j+1) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ j ∧
      (∀ x, p.eval (-x) = (-1 : ℝ)^j*p.eval x) ∧
      ∀ x : ℝ,
        (∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x},
          ∑ a, c a * edgeworthHermiteDensity (k a) z) =
            p.eval x*gaussianPDFReal 0 1 x := by
  classical
  let C := ∑ a, c a * (if ∀ i : Fin d, k a i.succ = 0 then -1 else (0 : ℝ))
  let p := Polynomial.C C * (hermite j).map (Int.castRingHom ℝ)
  have hdeg : ((hermite j).map (Int.castRingHom ℝ)).natDegree ≤ j :=
    Polynomial.natDegree_map_le.trans_eq Polynomial.natDegree_hermite
  refine ⟨p,?_,?_,?_⟩
  · dsimp [p]
    apply natDegree_mul_le.trans
    simpa only [natDegree_C,zero_add] using hdeg
  · intro x
    have hp (x : ℝ) : ((hermite j).map (Int.castRingHom ℝ)).eval x = aeval x (hermite j) := by
      simp [Polynomial.aeval_def,Polynomial.eval_map]
    simp only [p,Polynomial.eval_mul,Polynomial.eval_C,hp,edgeworth_hermite_eval_parity]
    ring
  · intro x
    rw [integral_finsetSum Finset.univ
      (fun a _ => ((edgeworth_hermite_density_integrable (k a)).const_mul (c a)).integrableOn)]
    simp_rw [integral_const_mul,edgeworth_positive_degree_hermite_scalar_sublevel _ (hDegree _)]
    have hp : ((hermite j).map (Int.castRingHom ℝ)).eval x = aeval x (hermite j) := by
      simp [Polynomial.aeval_def,Polynomial.eval_map]
    simp only [p,Polynomial.eval_mul,Polynomial.eval_C,hp,C,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by ring)

theorem edgeworth_zero_degree_hermite_scalar_sublevel {d : ℕ} (x : ℝ) :
    (∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x},
      edgeworthHermiteDensity (0 : Fin (d+1) → ℕ) z) = cdf (gaussianReal 0 1) x := by
  simp only [edgeworthHermiteDensity]
  rw [edgeworth_tensor_hermite_scalar_sublevel,
    edgeworth_gaussian_cdf_as_integral]
  simp

end Hansen_PSE.Ch09.SmoothEdgeworth
