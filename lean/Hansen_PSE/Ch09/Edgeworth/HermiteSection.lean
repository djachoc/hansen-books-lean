import Hansen_PSE.Ch09.Edgeworth.FiniteHermiteInversion
import Hansen_PSE.Ch09.Edgeworth.SplitCoordinates

noncomputable section

open ProbabilityTheory Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The polynomial multiplying the scalar Gaussian density in a tensor
Gaussian-Hermite term conditional on the orthogonal coordinates. -/
def edgeworthHermiteSection {d : ℕ} (k : Fin (d+1) → ℕ) (y : Fin d → ℝ) : Polynomial ℝ :=
  Polynomial.C (∏ i : Fin d, aeval (y i) (hermite (k i.succ))) *
    (hermite (k 0)).map (Int.castRingHom ℝ)

def edgeworthOrthogonalGaussianDensity {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (y i)

theorem edgeworth_hermite_section_natDegree {d : ℕ} (k : Fin (d+1) → ℕ) (y : Fin d → ℝ) :
    (edgeworthHermiteSection k y).natDegree ≤ k 0 := by
  unfold edgeworthHermiteSection
  refine natDegree_mul_le.trans ?_
  have h : ((hermite (k 0)).map (Int.castRingHom ℝ)).natDegree ≤
      (hermite (k 0)).natDegree := Polynomial.natDegree_map_le
  simpa only [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_hermite] using h

theorem edgeworth_hermite_section_eval {d : ℕ} (k : Fin (d+1) → ℕ) (y : Fin d → ℝ) (x : ℝ) :
    (edgeworthHermiteSection k y).eval x =
      aeval x (hermite (k 0)) * ∏ i : Fin d, aeval (y i) (hermite (k i.succ)) := by
  rw [edgeworthHermiteSection,Polynomial.eval_mul,Polynomial.eval_C,mul_comm]
  congr 1
  simp [Polynomial.aeval_def,Polynomial.eval_map]

theorem edgeworth_hermite_density_coordinate_section {d : ℕ} (k : Fin (d+1) → ℕ)
    (y : Fin d → ℝ) (x : ℝ) :
    edgeworthHermiteDensity k (edgeworthJoinCoordinates d (y,x)) =
      edgeworthOrthogonalGaussianDensity y * gaussianPDFReal 0 1 x *
        (edgeworthHermiteSection k y).eval x := by
  rw [edgeworthHermiteDensity,Fin.prod_univ_succ,edgeworth_hermite_section_eval]
  simp only [edgeworth_join_coordinates_zero,edgeworth_join_coordinates_succ,Finset.prod_mul_distrib]
  unfold edgeworthOrthogonalGaussianDensity
  ring

theorem edgeworth_hermite_section_eval_parity {d : ℕ} (k : Fin (d+1) → ℕ)
    (y : Fin d → ℝ) (x : ℝ) :
    (edgeworthHermiteSection k (-y)).eval (-x) =
      (-1 : ℝ)^(∑ i, k i) * (edgeworthHermiteSection k y).eval x := by
  rw [edgeworth_hermite_section_eval,edgeworth_hermite_section_eval,Fin.sum_univ_succ,pow_add]
  simp only [Pi.neg_apply,edgeworth_hermite_eval_parity,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
