import Hansen_PSE.Ch09.Edgeworth.ComparatorHermiteDensity
import Hansen_PSE.Ch09.Edgeworth.HermiteCoefficientGrowth
import Hansen_PSE.Ch09.Edgeworth.BoundaryCoefficientGrowth

noncomputable section

open Polynomial MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_finite_hermite_growth
    {d : ℕ} {α : Type*} [Fintype α]
    (k : α → Fin (d+1) → ℕ) (c : α → ℝ) (j : ℕ) :
    edgeworthCoefficientGrowth (fun y : Fin d → ℝ =>
      (∑ a, Polynomial.C (c a)*edgeworthHermiteSection (k a) y).coeff j) := by
  have h := edgeworth_finite_hermite_section_coeff_growth k c j
  exact ⟨h.1.measurable,h.2⟩

theorem edgeworth_hermite_first_section_growth {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (j : ℕ) :
    edgeworthCoefficientGrowth (fun y => (edgeworthHermiteFirstSection μ y).coeff j) := by
  unfold edgeworthHermiteFirstSection
  exact edgeworth_finite_hermite_growth (α := Fin 3 → Fin (d+1)) edgeworthTupleMultiplicity _ j

theorem edgeworth_hermite_second_section_growth {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (j : ℕ) :
    edgeworthCoefficientGrowth (fun y => (edgeworthHermiteSecondSection μ y).coeff j) := by
  simp only [edgeworthHermiteSecondSection,Polynomial.coeff_add,Polynomial.coeff_sub,sub_eq_add_neg]
  exact edgeworth_coefficient_growth_add
    (edgeworth_coefficient_growth_add
      (edgeworth_finite_hermite_growth (α := Fin 4 → Fin (d+1)) edgeworthTupleMultiplicity _ j)
      (edgeworth_coefficient_growth_neg
        (edgeworth_finite_hermite_growth (α := Fin (d+1) × Fin (d+1)) _ _ j)))
    (edgeworth_finite_hermite_growth (α := (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1))) _ _ j)


theorem edgeworth_hermite_second_section_degree {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (y : Fin d → ℝ) :
    (edgeworthHermiteSecondSection μ y).natDegree ≤ 6 := by
  have hBound {α : Type} [Fintype α] (k : α → Fin (d+1) → ℕ) (c : α → ℝ)
      (hk : ∀ a, k a 0 ≤ 6) :
      (∑ a, Polynomial.C (c a)*edgeworthHermiteSection (k a) y).natDegree ≤ 6 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun a _ => natDegree_mul_le.trans ?_)
    simp only [Polynomial.natDegree_C,zero_add]
    exact (edgeworth_hermite_section_natDegree _ _).trans (hk a)
  have ht {m : ℕ} (u : Fin m → Fin (d+1)) : edgeworthTupleMultiplicity u 0 ≤ m :=
    (Finset.single_le_sum (f := edgeworthTupleMultiplicity u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)).trans_eq (edgeworth_tuple_multiplicity_total u)
  have h4 (u : Fin 4 → Fin (d+1)) : edgeworthTupleMultiplicity u 0 ≤ 6 :=
    (ht u).trans (by decide)
  have h6 (p : (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1))) :
      (edgeworthTupleMultiplicity p.1+edgeworthTupleMultiplicity p.2) 0 ≤ 6 :=
    Nat.add_le_add (ht p.1) (ht p.2)
  have hV (p : Fin (d+1) × Fin (d+1)) :
      (if (0 : Fin (d+1)) = p.1 then 2 else 0) +
        (if (0 : Fin (d+1)) = p.2 then 2 else 0) ≤ 6 := by
    split <;> split <;> decide
  unfold edgeworthHermiteSecondSection
  have hV' := hBound (α := Fin (d+1) × Fin (d+1))
    (fun p i => (if i = p.1 then 2 else 0)+(if i = p.2 then 2 else 0)) (fun _ => (1/8 : ℝ)) hV
  -- The functions given to the three finite-sum bounds are fixed by their weights.
  refine (natDegree_add_le_of_le
    ((natDegree_sub_le_of_le
      (hBound (α := Fin 4 → Fin (d+1)) edgeworthTupleMultiplicity _ h4)
      hV').trans_eq (by rfl))
    (hBound (α := (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1))) _ _ h6)).trans_eq (by rfl)

end Hansen_PSE.Ch09.SmoothEdgeworth
