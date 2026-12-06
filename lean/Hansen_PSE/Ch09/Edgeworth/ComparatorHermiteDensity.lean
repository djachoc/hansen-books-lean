import Hansen_PSE.Ch09.Edgeworth.ComparatorCenter
import Hansen_PSE.Ch09.Edgeworth.ProjectionHermiteInversion
import Hansen_PSE.Ch09.Edgeworth.FiniteHermiteInversion
import Hansen_PSE.Ch09.Edgeworth.HermiteSection
import Hansen_PSE.Ch09.Edgeworth.HermiteEnvelope

noncomputable section

open Complex MeasureTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private abbrev EdgeworthComparatorTerms (ι : Type*) :=
  Unit ⊕ ((Fin 3 → ι) ⊕ ((Fin 4 → ι) ⊕ ((ι × ι) ⊕ ((Fin 3 → ι) × (Fin 3 → ι)))))

private def edgeworthTupleMoment {ι : Type*} [Fintype ι] {j : ℕ}
    (μ : Measure (EuclideanSpace ℝ ι)) (u : Fin j → ι) : ℝ :=
  ∫ y, ∏ l, y (u l) ∂μ

private def edgeworthTwiceAt {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℕ :=
  fun a => if a = i then 2 else 0

private def edgeworthComparatorPowers {ι : Type*} [DecidableEq ι] :
    EdgeworthComparatorTerms ι → ι → ℕ
  | .inl () => 0
  | .inr (.inl u) => edgeworthTupleMultiplicity u
  | .inr (.inr (.inl u)) => edgeworthTupleMultiplicity u
  | .inr (.inr (.inr (.inl (i,j)))) => edgeworthTwiceAt i + edgeworthTwiceAt j
  | .inr (.inr (.inr (.inr (u,v)))) => edgeworthTupleMultiplicity u + edgeworthTupleMultiplicity v

private def edgeworthComparatorWeights {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (h : ℝ) : EdgeworthComparatorTerms ι → ℝ
  | .inl () => 1
  | .inr (.inl u) => h * edgeworthTupleMoment μ u / 6
  | .inr (.inr (.inl u)) => h^2 * edgeworthTupleMoment μ u / 24
  | .inr (.inr (.inr (.inl _))) => -h^2 / 8
  | .inr (.inr (.inr (.inr (u,v)))) =>
      h^2 * edgeworthTupleMoment μ u * edgeworthTupleMoment μ v / 72

private theorem edgeworth_frequency_tuple_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (j : ℕ)
    (hI : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖^j) μ)
    (t : EuclideanSpace ℝ ι) :
    edgeworthDirectedMoment μ j t =
      ∑ u : Fin j → ι, (edgeworthTupleMoment μ u : ℂ) *
        edgeworthFrequencyMonomial (edgeworthTupleMultiplicity u) t := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hDot (i : ι) : ⟪t,b i⟫_ℝ = t i := by
    rw [show ⟪t,b i⟫_ℝ = ⟪b i,t⟫_ℝ from real_inner_comm _ _]
    exact EuclideanSpace.basisFun_inner ι ℝ t i
  simp only [edgeworthDirectedMoment,edgeworthTupleMoment,edgeworthFrequencyMonomial]
  rw [edgeworth_projection_moment_coordinate_expansion b j hI]
  simp only [hDot,b,EuclideanSpace.basisFun_inner,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_prod,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hProd : (∏ l, I*(t (u l) : ℂ)) =
      ∏ i, (I*(t i : ℂ))^(edgeworthTupleMultiplicity u i) := by
    simpa [edgeworthTupleMultiplicity] using
      (Fintype.prod_fiberwise' u (fun i => I*(t i : ℂ))).symm
  rw [← hProd,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

private theorem edgeworth_frequency_twiceAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (t : EuclideanSpace ℝ ι) :
    edgeworthFrequencyMonomial (edgeworthTwiceAt i) t = -(t i : ℂ)^2 := by
  simp only [edgeworthFrequencyMonomial,edgeworthTwiceAt,pow_ite,pow_zero,Finset.prod_ite_eq',
    Finset.mem_univ,ite_true,mul_pow,Complex.I_sq,neg_one_mul]

private theorem edgeworth_frequency_twiceAt_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : EuclideanSpace ℝ ι) :
    (∑ i, edgeworthFrequencyMonomial (edgeworthTwiceAt i) t) = -((‖t‖^2 : ℝ) : ℂ) := by
  simp only [edgeworth_frequency_twiceAt,Finset.sum_neg_distrib,EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

set_option maxHeartbeats 900000 in
private theorem edgeworth_comparator_frequency_polynomial
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (hInt : ∀ t v : EuclideanSpace ℝ ι, Integrable (fun y => ⟪t,y⟫_ℝ * ⟪v,y⟫_ℝ) μ)
    (hIso : ∀ t v : EuclideanSpace ℝ ι, (∫ y, ⟪t,y⟫_ℝ * ⟪v,y⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    (hI₃ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖^3) μ)
    (hI₄ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖^4) μ)
    {n : ℕ} (hn : 0 < n) (t : EuclideanSpace ℝ ι) :
    edgeworthComplexTwoTerms μ id n t 0 0 =
      (∑ a : EdgeworthComparatorTerms ι,
        (edgeworthComparatorWeights μ (Real.sqrt (n : ℝ))⁻¹ a : ℂ) *
          edgeworthFrequencyMonomial (edgeworthComparatorPowers a) t) *
        exp ((-(‖t‖^2/2) : ℝ) : ℂ) := by
  let h := (Real.sqrt (n : ℝ))⁻¹
  rw [edgeworth_complex_two_terms_center_explicit hInt hIso hn, mul_comm]
  congr 1
  have h0 : edgeworthFrequencyMonomial (0 : ι → ℕ) t = 1 := by
    simp [edgeworthFrequencyMonomial]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,edgeworthComparatorWeights,
    edgeworthComparatorPowers,h0,Complex.ofReal_one,mul_one]
  rw [edgeworth_frequency_tuple_sum 3 hI₃,edgeworth_frequency_tuple_sum 4 hI₄]
  push_cast
  simp_rw [edgeworth_frequency_monomial_add]
  let C₃ := fun u : Fin 3 → ι => (edgeworthTupleMoment μ u : ℂ) *
    edgeworthFrequencyMonomial (edgeworthTupleMultiplicity u) t
  let C₄ := fun u : Fin 4 → ι => (edgeworthTupleMoment μ u : ℂ) *
    edgeworthFrequencyMonomial (edgeworthTupleMultiplicity u) t
  let V := fun i : ι => edgeworthFrequencyMonomial (edgeworthTwiceAt i) t
  have h3 : (∑ u : Fin 3 → ι, ((h : ℂ)*edgeworthTupleMoment μ u/6) *
      edgeworthFrequencyMonomial (edgeworthTupleMultiplicity u) t) =
      ((h : ℂ)/6)*(∑ u, C₃ u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    dsimp [C₃]
    ring
  have h4 : (∑ u : Fin 4 → ι, ((h : ℂ)^2*edgeworthTupleMoment μ u/24) *
      edgeworthFrequencyMonomial (edgeworthTupleMultiplicity u) t) =
      ((h : ℂ)^2/24)*(∑ u, C₄ u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    dsimp [C₄]
    ring
  have hV : (∑ p : ι × ι, -(h : ℂ)^2/8 * (V p.1 * V p.2)) =
      (-(h : ℂ)^2/8)*(∑ i, V i)^2 := by
    simp only [pow_two,Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
  have h6 : (∑ p : (Fin 3 → ι) × (Fin 3 → ι),
      ((h : ℂ)^2*edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72) *
        (edgeworthFrequencyMonomial (edgeworthTupleMultiplicity p.1) t *
          edgeworthFrequencyMonomial (edgeworthTupleMultiplicity p.2) t)) =
      ((h : ℂ)^2/72)*(∑ u, C₃ u)^2 := by
    simp only [pow_two,Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    dsimp [C₃]
    ring
  have hVSum : (∑ i, V i) = -((‖t‖^2 : ℝ) : ℂ) :=
    edgeworth_frequency_twiceAt_sum t
  simp only [h,Complex.ofReal_inv] at h3 h4 hV h6
  rw [h3,h4,hV,h6,hVSum]
  push_cast
  ring

/-- PSE Theorem 9.11. Physical-space comparator for the two-term isotropic Edgeworth expansion. -/
def edgeworthHermiteComparator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (h : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ a : EdgeworthComparatorTerms ι,
    edgeworthComparatorWeights μ h a * edgeworthHermiteDensity (edgeworthComparatorPowers a) x

/-- PSE Theorem 9.11. The comparator used in the density bound has exactly the expected
Gaussian-Hermite form in physical space. -/
theorem edgeworth_comparator_hermite_density
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (hInt : ∀ t v : EuclideanSpace ℝ ι, Integrable (fun y => ⟪t,y⟫_ℝ * ⟪v,y⟫_ℝ) μ)
    (hIso : ∀ t v : EuclideanSpace ℝ ι, (∫ y, ⟪t,y⟫_ℝ * ⟪v,y⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    (hI₃ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖^3) μ)
    (hI₄ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖^4) μ)
    {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ ι) :
    edgeworthCharacteristicInversion (fun t => edgeworthComplexTwoTerms μ id n t 0 0) x =
      (edgeworthHermiteComparator μ (Real.sqrt (n : ℝ))⁻¹ x : ℂ) := by
  simp_rw [edgeworth_comparator_frequency_polynomial hInt hIso hI₃ hI₄ hn]
  exact edgeworth_finite_monomials_hermite_inversion _ _ _


/-- PSE Theorem 9.11. The cubic comparator contribution along the leading Gaussian
coordinate, before multiplication by the first-order sample factor. -/
def edgeworthHermiteFirstSection {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (y : Fin d → ℝ) : Polynomial ℝ :=
  ∑ u : Fin 3 → Fin (d+1), Polynomial.C (edgeworthTupleMoment μ u/6) *
    edgeworthHermiteSection (edgeworthTupleMultiplicity u) y

/-- PSE Theorem 9.11. The two even-degree contributions along the leading Gaussian
coordinate, before multiplication by the second-order sample factor. -/
def edgeworthHermiteSecondSection {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (y : Fin d → ℝ) : Polynomial ℝ :=
  (∑ u : Fin 4 → Fin (d+1), Polynomial.C (edgeworthTupleMoment μ u/24) *
    edgeworthHermiteSection (edgeworthTupleMultiplicity u) y) -
  (∑ p : Fin (d+1) × Fin (d+1), Polynomial.C (1/8 : ℝ) *
    edgeworthHermiteSection (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) y) +
  (∑ p : (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1)),
    Polynomial.C (edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72) *
    edgeworthHermiteSection (edgeworthTupleMultiplicity p.1+edgeworthTupleMultiplicity p.2) y)

theorem edgeworth_hermite_first_section_degree
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (y : Fin d → ℝ) :
    (edgeworthHermiteFirstSection μ y).natDegree ≤ 3 := by
  unfold edgeworthHermiteFirstSection
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro u _
  refine natDegree_mul_le.trans ?_
  simp only [Polynomial.natDegree_C,zero_add]
  exact (edgeworth_hermite_section_natDegree _ _).trans
    ((Finset.single_le_sum (f := edgeworthTupleMultiplicity u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)).trans_eq (edgeworth_tuple_multiplicity_total u))

theorem edgeworth_hermite_first_section_parity
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (y : Fin d → ℝ) (x : ℝ) :
    (edgeworthHermiteFirstSection μ (-y)).eval (-x) = -(edgeworthHermiteFirstSection μ y).eval x := by
  simp only [edgeworthHermiteFirstSection,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,edgeworth_hermite_section_eval_parity,edgeworth_tuple_multiplicity_total]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- PSE Theorem 9.11. The exact signed Gaussian-Hermite comparator in conditional
polynomial form along the leading coordinate. -/
theorem edgeworth_hermite_comparator_by_section
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1))))
    (h : ℝ) (y : Fin d → ℝ) (x : ℝ) :
    edgeworthHermiteComparator μ h (edgeworthJoinCoordinates d (y,x)) =
      edgeworthOrthogonalGaussianDensity y * gaussianPDFReal 0 1 x *
        (1 + h*(edgeworthHermiteFirstSection μ y).eval x +
          h^2*(edgeworthHermiteSecondSection μ y).eval x) := by
  let C := edgeworthOrthogonalGaussianDensity y * gaussianPDFReal 0 1 x
  have h0 : (edgeworthHermiteSection (0 : Fin (d+1) → ℕ) y).eval x = 1 := by
    simp [edgeworth_hermite_section_eval]
  simp only [edgeworthHermiteComparator,Fintype.sum_sum_type,Fintype.sum_unique,
    edgeworthComparatorWeights,edgeworthComparatorPowers,
    edgeworth_hermite_density_coordinate_section,h0,mul_one,one_mul,
    edgeworthHermiteFirstSection,edgeworthHermiteSecondSection,
    Polynomial.eval_finsetSum,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_C]
  have hPull {α : Type} [Fintype α] (c : ℝ) (a b : α → ℝ) :
      (∑ i, (c*a i)*(C*b i)) = C*c*(∑ i, a i*b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h₃ : (∑ u : Fin 3 → Fin (d+1), (h*edgeworthTupleMoment μ u/6) *
      (C*(edgeworthHermiteSection (edgeworthTupleMultiplicity u) y).eval x)) =
      C*h*(∑ u : Fin 3 → Fin (d+1), (edgeworthTupleMoment μ u/6) *
        (edgeworthHermiteSection (edgeworthTupleMultiplicity u) y).eval x) := by
    convert hPull h (fun u : Fin 3 → Fin (d+1) => edgeworthTupleMoment μ u/6)
      (fun u : Fin 3 → Fin (d+1) => (edgeworthHermiteSection (edgeworthTupleMultiplicity u) y).eval x) using 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  have h₄ : (∑ u : Fin 4 → Fin (d+1), (h^2*edgeworthTupleMoment μ u/24) *
      (C*(edgeworthHermiteSection (edgeworthTupleMultiplicity u) y).eval x)) =
      C*h^2*(∑ u : Fin 4 → Fin (d+1), (edgeworthTupleMoment μ u/24) *
        (edgeworthHermiteSection (edgeworthTupleMultiplicity u) y).eval x) := by
    convert hPull (h^2) (fun u : Fin 4 → Fin (d+1) => edgeworthTupleMoment μ u/24)
      (fun u : Fin 4 → Fin (d+1) => (edgeworthHermiteSection (edgeworthTupleMultiplicity u) y).eval x) using 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hV : (∑ p : Fin (d+1) × Fin (d+1), (-h^2/8) *
      (C*(edgeworthHermiteSection (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) y).eval x)) =
      C*(-h^2)*(∑ p : Fin (d+1) × Fin (d+1), (1/8 : ℝ) *
        (edgeworthHermiteSection (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) y).eval x) := by
    convert hPull (-h^2) (fun _ : Fin (d+1) × Fin (d+1) => (1/8 : ℝ))
      (fun p : Fin (d+1) × Fin (d+1) =>
        (edgeworthHermiteSection (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) y).eval x) using 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  have h₆ : (∑ p : (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1)),
      (h^2*edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72) *
        (C*(edgeworthHermiteSection (edgeworthTupleMultiplicity p.1+
          edgeworthTupleMultiplicity p.2) y).eval x)) =
      C*h^2*(∑ p : (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1)),
        (edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72) *
          (edgeworthHermiteSection (edgeworthTupleMultiplicity p.1+
            edgeworthTupleMultiplicity p.2) y).eval x) := by
    convert hPull (h^2) (fun p : (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1)) =>
      edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72)
      (fun p : (Fin 3 → Fin (d+1)) × (Fin 3 → Fin (d+1)) =>
        (edgeworthHermiteSection (edgeworthTupleMultiplicity p.1+
          edgeworthTupleMultiplicity p.2) y).eval x) using 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h₃,h₄,hV,h₆]
  change C + _ = C * _
  ring


/-- PSE Theorem 9.11. The n-dependent coefficients of the exact signed comparator stay
bounded as long as the first-order sample factor is bounded by one. -/
theorem edgeworth_hermite_comparator_uniform_envelope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ h : ℝ, |h| ≤ 1 → ∀ x : EuclideanSpace ℝ ι,
      |edgeworthHermiteComparator μ h x| ≤
        C*((1+‖x‖)^p*Real.exp (-(1/2 : ℝ)*‖x‖^2)) := by
  let k := edgeworthComparatorPowers (ι := ι)
  let w := fun a => |edgeworthComparatorWeights μ 1 a|
  obtain ⟨C,hC,p,hB⟩ := edgeworth_finite_hermite_envelope k w (fun a => abs_nonneg _)
  refine ⟨C,hC,p,fun h hh x => hB (edgeworthComparatorWeights μ h) ?_ x⟩
  have h₁ : ∀ t : ℝ, |h*t| ≤ |t| := fun t => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hh
  have h₂ : ∀ t : ℝ, |h^2*t| ≤ |t| := fun t => by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hh)
  intro a
  rcases a with (_ | u | u | p | p)
  · cases ‹Unit›
    exact le_rfl
  · change |h*edgeworthTupleMoment μ u/6| ≤ |1*edgeworthTupleMoment μ u/6|
    rw [one_mul,mul_div_assoc]
    exact h₁ _
  · change |h^2*edgeworthTupleMoment μ u/24| ≤ |1^2*edgeworthTupleMoment μ u/24|
    simp only [one_pow,one_mul]
    rw [mul_div_assoc]
    exact h₂ _
  · change |-h^2/8| ≤ |-(1 : ℝ)^2/8|
    rw [show -h^2/8 = h^2*(-(1/8)) by ring]
    simpa only [one_pow,neg_div] using h₂ (- (1/8 : ℝ))
  · change |h^2*edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72| ≤
      |(1 : ℝ)^2*edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72|
    simp only [one_pow,one_mul]
    convert h₂ (edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72) using 2
    ring


/-- PSE Theorem 9.11. Split the exact comparator by its three positive total Hermite
degrees. The quartic family includes the covariance correction. -/
theorem edgeworth_hermite_comparator_split_degrees
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    let I₃ := Fin 3 → ι
    let I₄ := (Fin 4 → ι) ⊕ (ι × ι)
    let I₆ := (Fin 3 → ι) × (Fin 3 → ι)
    ∃ (k₃ : I₃ → ι → ℕ) (c₃ : I₃ → ℝ)
      (k₄ : I₄ → ι → ℕ) (c₄ : I₄ → ℝ)
      (k₆ : I₆ → ι → ℕ) (c₆ : I₆ → ℝ),
      (∀ a, (∑ i, k₃ a i) = 3) ∧
      (∀ a, (∑ i, k₄ a i) = 4) ∧
      (∀ a, (∑ i, k₆ a i) = 6) ∧
      ∀ h : ℝ, ∀ x : EuclideanSpace ℝ ι,
        edgeworthHermiteComparator μ h x = edgeworthHermiteDensity 0 x +
          h*(∑ a, c₃ a*edgeworthHermiteDensity (k₃ a) x) +
          h^2*((∑ a, c₄ a*edgeworthHermiteDensity (k₄ a) x) +
            (∑ a, c₆ a*edgeworthHermiteDensity (k₆ a) x)) := by
  intro I₃ I₄ I₆
  let k₃ : I₃ → ι → ℕ := edgeworthTupleMultiplicity
  let k₄ : I₄ → ι → ℕ :=
    Sum.elim edgeworthTupleMultiplicity (fun p => edgeworthTwiceAt p.1+edgeworthTwiceAt p.2)
  let k₆ : I₆ → ι → ℕ := fun p => edgeworthTupleMultiplicity p.1+edgeworthTupleMultiplicity p.2
  let c₃ : I₃ → ℝ := fun u => edgeworthTupleMoment μ u/6
  let c₄ : I₄ → ℝ := Sum.elim (fun u => edgeworthTupleMoment μ u/24) (fun _ => -(1/8 : ℝ))
  let c₆ : I₆ → ℝ := fun p => edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72
  have h2 (i : ι) : (∑ j, edgeworthTwiceAt i j) = 2 := by simp [edgeworthTwiceAt]
  refine ⟨k₃,c₃,k₄,c₄,k₆,c₆,fun a => edgeworth_tuple_multiplicity_total a,?_,?_,?_⟩
  · intro a
    rcases a with (u | ⟨i,j⟩)
    · exact edgeworth_tuple_multiplicity_total u
    · simp [k₄,Finset.sum_add_distrib,h2]
  · intro a
    simp [k₆,Finset.sum_add_distrib,edgeworth_tuple_multiplicity_total]
  · intro h x
    simp only [edgeworthHermiteComparator,Fintype.sum_sum_type,Fintype.sum_unique,
      edgeworthComparatorWeights,edgeworthComparatorPowers,one_mul,k₃,k₄,k₆,c₃,c₄,c₆]
    simp only [Finset.mul_sum,mul_add]
    have h₃ : (∑ u : Fin 3 → ι, h*edgeworthTupleMoment μ u/6 *
        edgeworthHermiteDensity (edgeworthTupleMultiplicity u) x) =
        ∑ u : Fin 3 → ι, h*((edgeworthTupleMoment μ u/6) *
          edgeworthHermiteDensity (edgeworthTupleMultiplicity u) x) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    have h₄ : (∑ u : Fin 4 → ι, h^2*edgeworthTupleMoment μ u/24 *
        edgeworthHermiteDensity (edgeworthTupleMultiplicity u) x) =
        ∑ u : Fin 4 → ι, h^2*((edgeworthTupleMoment μ u/24) *
          edgeworthHermiteDensity (edgeworthTupleMultiplicity u) x) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    have hV : (∑ p : ι × ι, -(h^2)/8 *
        edgeworthHermiteDensity (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) x) =
        ∑ p : ι × ι, h^2*(-(1/8 : ℝ) *
          edgeworthHermiteDensity (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) x) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    have h₆ : (∑ p : (Fin 3 → ι) × (Fin 3 → ι),
        h^2*edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72 *
          edgeworthHermiteDensity (edgeworthTupleMultiplicity p.1+edgeworthTupleMultiplicity p.2) x) =
        ∑ p : (Fin 3 → ι) × (Fin 3 → ι),
          h^2*((edgeworthTupleMoment μ p.1*edgeworthTupleMoment μ p.2/72) *
            edgeworthHermiteDensity (edgeworthTupleMultiplicity p.1+edgeworthTupleMultiplicity p.2) x) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    have hSum₄ :
        (∑ a : I₄, h^2*(c₄ a*edgeworthHermiteDensity (k₄ a) x)) =
          (∑ u : Fin 4 → ι, h^2*((edgeworthTupleMoment μ u/24) *
            edgeworthHermiteDensity (edgeworthTupleMultiplicity u) x)) +
          (∑ p : ι × ι, h^2*(-(1/8 : ℝ) *
            edgeworthHermiteDensity (edgeworthTwiceAt p.1+edgeworthTwiceAt p.2) x)) := by
      change (∑ a : (Fin 4 → ι) ⊕ (ι × ι), h^2*(c₄ a*edgeworthHermiteDensity (k₄ a) x)) = _
      simp [Fintype.sum_sum_type,c₄,k₄]
    rw [h₃,h₄,hV,h₆]
    have hh : (∑ a : I₄, h^2*(Sum.elim (fun u => edgeworthTupleMoment μ u/24)
        (fun _ => -(1/8 : ℝ)) a * edgeworthHermiteDensity
          ((Sum.elim edgeworthTupleMultiplicity (fun p => edgeworthTwiceAt p.1+edgeworthTwiceAt p.2)) a) x)) = _ :=
      hSum₄
    rw [hh]
    ring

end Hansen_PSE.Ch09.SmoothEdgeworth
