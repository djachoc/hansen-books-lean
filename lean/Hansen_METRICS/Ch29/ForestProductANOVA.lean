import StatLean.ConcentrationInequalities.EfronStein.Tensorization
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped BigOperators ENNReal Classical

namespace Hansen_METRICS.Ch29

section FiniteSet

variable {ι : Type*} [DecidableEq ι]

private def subsetComponent (G : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * G B

private lemma subsetComponent_insert (G : Finset ι → ℝ) {i : ι} {A : Finset ι}
    (hi : i ∉ A) :
    subsetComponent G (insert i A) =
      subsetComponent (fun B => G (insert i B)) A - subsetComponent G A := by
  simp only [subsetComponent, Finset.sum_powerset_insert hi]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  have hBi : i ∉ B := fun h => hi ((Finset.mem_powerset.1 hB) h)
  rw [Finset.insert_sdiff_of_notMem _ hBi, Finset.card_insert_of_notMem (by simp [hi]),
    Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi]
  rw [pow_succ]
  ring

private lemma sum_subsetComponent (A : Finset ι) (G : Finset ι → ℝ) :
    ∑ B ∈ A.powerset, subsetComponent G B = G A := by
  induction A using Finset.induction_on generalizing G with
  | empty => simp [subsetComponent]
  | @insert i A hi hA =>
    simp only [Finset.sum_powerset_insert hi]
    have hBi : ∀ B ∈ A.powerset,
        subsetComponent G (insert i B) =
          subsetComponent (fun C => G (insert i C)) B - subsetComponent G B := by
      intro B hB
      exact subsetComponent_insert G fun h => hi ((Finset.mem_powerset.1 hB) h)
    rw [Finset.sum_congr rfl hBi, Finset.sum_sub_distrib, hA, hA]
    ring

end FiniteSet

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]

/-- The finite product ANOVA component attached to the retained coordinates A. -/
noncomputable def forestProductComponent
    (f : (∀ i, E i) → ℝ) (A : Finset ι) (x : ∀ i, E i) : ℝ :=
  subsetComponent (fun B => avgOn Q Bᶜ f x) A

theorem forest_product_component_expansion (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    ∑ A ∈ (Finset.univ : Finset ι).powerset, forestProductComponent Q f A x = f x := by
  simpa only [forestProductComponent, Finset.compl_univ, avgOn_empty] using
    sum_subsetComponent (Finset.univ : Finset ι) (fun B => avgOn Q Bᶜ f x)

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem forest_product_component_empty (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    forestProductComponent Q f ∅ x = ∫ y, f y ∂Measure.pi Q := by
  simp [forestProductComponent, subsetComponent]

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem forest_product_component_singleton (f : (∀ i, E i) → ℝ) (i : ι)
    (x : ∀ i, E i) :
    forestProductComponent Q f {i} x =
      avgOn Q ({i}ᶜ : Finset ι) f x - ∫ y, f y ∂Measure.pi Q := by
  change subsetComponent (fun B => avgOn Q Bᶜ f x) (insert i ∅) = _
  rw [subsetComponent_insert _ (by simp)]
  simp [subsetComponent, Finset.compl_singleton]

theorem measurable_forestProductComponent {f : (∀ i, E i) → ℝ} (hf : Measurable f)
    (A : Finset ι) : Measurable (forestProductComponent Q f A) := by
  unfold forestProductComponent subsetComponent
  exact Finset.measurable_sum _ fun B _ =>
    measurable_const.mul (stronglyMeasurable_avgOn Q Bᶜ hf).measurable

theorem memLp_forestProductComponent {f : (∀ i, E i) → ℝ} (hf : Measurable f)
    (hf₂ : MemLp f 2 (Measure.pi Q)) (A : Finset ι) :
    MemLp (forestProductComponent Q f A) 2 (Measure.pi Q) := by
  unfold forestProductComponent subsetComponent
  exact memLp_finsetSum _ fun B _ => (memLp_avgOn Q Bᶜ hf hf₂).const_mul _

omit [∀ i, IsProbabilityMeasure (Q i)] in
private lemma avgOn_update_of_mem {f : (∀ i, E i) → ℝ} {B : Finset ι} {i : ι}
    (hi : i ∈ B) (x : ∀ i, E i) (y : E i) :
    avgOn Q B f (Function.update x i y) = avgOn Q B f x := by
  unfold avgOn
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change f (mixAt B (Function.update x i y) z) = f (mixAt B x z)
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp [mixAt, hi]
  · by_cases hB : j ∈ B <;> simp [mixAt, hB, Function.update_of_ne hj]

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem forest_product_component_update_of_notMem (f : (∀ i, E i) → ℝ)
    {A : Finset ι} {i : ι} (hi : i ∉ A) (x : ∀ i, E i) (y : E i) :
    forestProductComponent Q f A (Function.update x i y) = forestProductComponent Q f A x := by
  unfold forestProductComponent subsetComponent
  apply Finset.sum_congr rfl
  intro B hB
  dsimp only
  rw [avgOn_update_of_mem Q (Finset.mem_compl.2
    fun h => hi ((Finset.mem_powerset.1 hB) h))]

private lemma condMeanAt_avgOn (f : (∀ i, E i) → ℝ) (hf : Integrable f (Measure.pi Q))
    (B : Finset ι) (i : ι) :
    condMeanAt Q i (avgOn Q B f) =ᵐ[Measure.pi Q] avgOn Q (insert i B) f := by
  by_cases hi : i ∈ B
  · rw [Finset.insert_eq_of_mem hi]
    exact Eventually.of_forall fun x => by
      simp [condMeanAt, avgOn_update_of_mem Q hi]
  · exact (avgOn_insert Q B hi hf).symm

private lemma condMeanAt_ae_integrable_slice (i : ι) {f : (∀ i, E i) → ℝ}
    (hf : Integrable f (Measure.pi Q)) :
    ∀ᵐ x ∂Measure.pi Q, Integrable (fun y => f (Function.update x i y)) (Q i) :=
  ((measurePreserving_updateAt Q i).integrable_comp_of_integrable hf).prod_right_ae

private lemma condMeanAt_subsetComponent (f : (∀ i, E i) → ℝ)
    (hf : Integrable f (Measure.pi Q)) (i : ι) (A : Finset ι) :
    condMeanAt Q i (forestProductComponent Q f A) =ᵐ[Measure.pi Q]
      fun x => subsetComponent (fun B => avgOn Q (insert i Bᶜ) f x) A := by
  have hslices : ∀ᵐ x ∂Measure.pi Q, ∀ B : Finset ι,
      Integrable (fun y => avgOn Q Bᶜ f (Function.update x i y)) (Q i) :=
    ae_all_iff.2 fun B => condMeanAt_ae_integrable_slice Q i (integrable_avgOn Q Bᶜ hf)
  have haverages : ∀ᵐ x ∂Measure.pi Q, ∀ B : Finset ι,
      condMeanAt Q i (avgOn Q Bᶜ f) x = avgOn Q (insert i Bᶜ) f x :=
    ae_all_iff.2 fun B => condMeanAt_avgOn Q f hf Bᶜ i
  filter_upwards [hslices, haverages] with x hx hA
  unfold forestProductComponent subsetComponent condMeanAt
  rw [integral_finsetSum _ (fun B _ => (hx B).const_mul _)]
  exact Finset.sum_congr rfl (fun B _ => by rw [integral_const_mul, ← condMeanAt, hA B])

/-- Integrating a retained coordinate out of its ANOVA component gives zero. -/
theorem forest_product_component_degenerate (f : (∀ i, E i) → ℝ)
    (hf : Integrable f (Measure.pi Q)) {i : ι} {A : Finset ι} (hi : i ∈ A) :
    condMeanAt Q i (forestProductComponent Q f A) =ᵐ[Measure.pi Q] 0 := by
  filter_upwards [condMeanAt_subsetComponent Q f hf i A] with x hx
  rw [hx, ← Finset.insert_erase hi, subsetComponent_insert _ (Finset.notMem_erase i A)]
  have hSet (B : Finset ι) : insert i (insert i B)ᶜ = insert i Bᶜ := by
    ext j
    by_cases h : j = i <;> simp [h]
  simp only [hSet, sub_self, Pi.zero_apply]

omit [∀ i, IsProbabilityMeasure (Q i)] in
/-- An ANOVA component vanishes when its label contains a coordinate the input ignores. -/
theorem forest_product_component_eq_zero_of_update_eq (f : (∀ i, E i) → ℝ)
    {i : ι} {A : Finset ι} (hi : i ∈ A)
    (hignore : ∀ (x : ∀ i, E i) (y : E i), f (Function.update x i y) = f x)
    (x : ∀ i, E i) :
    forestProductComponent Q f A x = 0 := by
  rw [forestProductComponent, ← Finset.insert_erase hi,
    subsetComponent_insert _ (Finset.notMem_erase i A)]
  have hval (B : Finset ι) : avgOn Q (insert i B)ᶜ f x = avgOn Q Bᶜ f x := by
    unfold avgOn
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    change f (mixAt (insert i B)ᶜ x z) = f (mixAt Bᶜ x z)
    rw [← hignore (mixAt (insert i B)ᶜ x z) (mixAt Bᶜ x z i)]
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj, mixAt, Finset.piecewise, Finset.mem_compl, Finset.mem_insert, hj, false_or]
  simp only [hval, sub_self]

/-- Different retained coordinate sets give pairwise orthogonal components. -/
theorem forest_product_component_orthogonal {f g : (∀ i, E i) → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 (Measure.pi Q))
    (hg₂ : MemLp g 2 (Measure.pi Q)) {A B : Finset ι} (hAB : A ≠ B) :
    ∫ x, forestProductComponent Q f A x * forestProductComponent Q g B x
        ∂Measure.pi Q = 0 := by
  let P := forestProductComponent Q f A
  let R := forestProductComponent Q g B
  have hP := memLp_forestProductComponent Q hf hf₂ A
  have hR := memLp_forestProductComponent Q hg hg₂ B
  have hzero : ∀ {i : ι} {H K : (∀ i, E i) → ℝ},
      MemLp H 2 (Measure.pi Q) → MemLp K 2 (Measure.pi Q) →
      condMeanAt Q i H =ᵐ[Measure.pi Q] 0 →
      (∀ x y, K (Function.update x i y) = K x) →
      (∫ x, H x * K x ∂Measure.pi Q) = 0 := by
    intro i H K hH hK hH0 hKinv
    have hprod : Integrable (fun x => H x * K x) (Measure.pi Q) := hH.integrable_mul hK
    rw [← integral_integral_update Q i hprod]
    have hz : (fun x => ∫ y, H (Function.update x i y) * K (Function.update x i y) ∂Q i) =
        fun x => condMeanAt Q i H x * K x := by
      funext x
      simp only [hKinv, integral_mul_const, condMeanAt]
    rw [hz]
    calc
      (∫ x, condMeanAt Q i H x * K x ∂Measure.pi Q) = ∫ _ : (∀ i, E i), (0 : ℝ) ∂Measure.pi Q := by
        apply integral_congr_ae
        filter_upwards [hH0] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      _ = 0 := integral_zero _ _
  by_cases h : A ⊆ B
  · have h' : ¬ B ⊆ A := fun h' => hAB (Finset.Subset.antisymm h h')
    obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.1 h'
    rw [show (fun x => forestProductComponent Q f A x * forestProductComponent Q g B x) =
      (fun x => forestProductComponent Q g B x * forestProductComponent Q f A x) by
      funext x; exact mul_comm _ _]
    exact hzero hR hP (forest_product_component_degenerate Q g (hg₂.integrable (by norm_num)) hiB)
      (forest_product_component_update_of_notMem Q f hiA)
  · obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.1 h
    exact hzero hP hR (forest_product_component_degenerate Q f (hf₂.integrable (by norm_num)) hiA)
      (forest_product_component_update_of_notMem Q g hiB)

/-- The sum of the order-two and higher components of a product-space kernel. -/
noncomputable def forestHigherProductComponent
    (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => 2 ≤ A.card),
    forestProductComponent Q f A x

theorem forest_higher_product_component_eq (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    forestHigherProductComponent Q f x =
      f x - forestProductComponent Q f ∅ x - ∑ i, forestProductComponent Q f {i} x := by
  classical
  let U : Finset (Finset ι) := Finset.univ.filter (fun A => 2 ≤ A.card)
  let L : Finset (Finset ι) := insert ∅ (Finset.univ.image fun i : ι => ({i} : Finset ι))
  have hUL : U ∪ L = (Finset.univ : Finset ι).powerset := by
    ext A
    simp only [Finset.mem_powerset, Finset.subset_univ, iff_true, Finset.mem_union, U, L,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    by_cases hlarge : 2 ≤ A.card
    · exact Or.inl hlarge
    · have hCards : A.card = 0 ∨ A.card = 1 := by omega
      rcases hCards with hA | hA
      · exact Or.inr (Or.inl (Finset.card_eq_zero.1 hA))
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hA
        exact Or.inr (Or.inr ⟨i, rfl⟩)
  have hd : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro A hU hL
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hL
    rcases hL with rfl | ⟨i, rfl⟩ <;> simp at hU
  have h := forest_product_component_expansion Q f x
  rw [← hUL, Finset.sum_union hd] at h
  have hL : ∑ A ∈ L, forestProductComponent Q f A x =
      forestProductComponent Q f ∅ x + ∑ i, forestProductComponent Q f {i} x := by
    unfold L
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  rw [hL] at h
  unfold forestHigherProductComponent
  linarith only [h]

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (Q i)] in
private lemma integral_orthogonal_finset_sum_sq
    {T : Type*} (A : Finset T) (p : T → (∀ i, E i) → ℝ)
    (hLp : ∀ i ∈ A, MemLp (p i) 2 (Measure.pi Q))
    (hOrth : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (∫ x, p i x * p j x ∂Measure.pi Q) = 0) :
    (∫ x, (∑ i ∈ A, p i x)^2 ∂Measure.pi Q) =
      ∑ i ∈ A, ∫ x, (p i x)^2 ∂Measure.pi Q := by
  classical
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  have hMul (i j : T) (hi : i ∈ A) (hj : j ∈ A) :
      Integrable (fun x => p i x * p j x) (Measure.pi Q) := (hLp i hi).integrable_mul (hLp j hj)
  rw [integral_finsetSum A (f := fun i x => ∑ j ∈ A, p i x * p j x) (fun i hi =>
    integrable_finsetSum A (f := fun j x => p i x * p j x) (fun j hj => hMul i j hi hj))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum A (f := fun j x => p i x * p j x) (fun j hj => hMul i j hi hj)]
  exact Finset.sum_eq_single_of_mem i hi (fun j hj hji => hOrth i hi j hj hji.symm)

theorem forest_product_component_sq_sum {f : (∀ i, E i) → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 (Measure.pi Q)) :
    (∑ A : Finset ι, ∫ x, (forestProductComponent Q f A x)^2 ∂Measure.pi Q) =
      ∫ x, (f x)^2 ∂Measure.pi Q := by
  rw [← integral_orthogonal_finset_sum_sq Q Finset.univ (forestProductComponent Q f)
    (fun A _ => memLp_forestProductComponent Q hf hf₂ A)
    (fun _ _ _ _ h => forest_product_component_orthogonal Q hf hf hf₂ hf₂ h)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hU : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by
    ext A
    simp
  change (∑ A : Finset ι, forestProductComponent Q f A x)^2 = (f x)^2
  rw [← hU, forest_product_component_expansion Q f x]

theorem forest_product_component_mean {T : Type*} [Fintype T]
    (f : T → (∀ i, E i) → ℝ)
    (hf : ∀ t, Integrable (f t) (Measure.pi Q)) (c : ℝ) (A : Finset ι) :
    forestProductComponent Q (fun x => c * ∑ t, f t x) A =ᵐ[Measure.pi Q]
      fun x => c * ∑ t, forestProductComponent Q (f t) A x := by
  have hSlices : ∀ᵐ x ∂Measure.pi Q, ∀ (B : Finset ι) (t : T),
      Integrable (fun z => f t (mixAt Bᶜ x z)) (Measure.pi Q) :=
    ae_all_iff.2 fun B => ae_all_iff.2 fun t => ae_integrable_mixAt Q Bᶜ (hf t)
  filter_upwards [hSlices] with x hx
  have hAvg (B : Finset ι) :
      avgOn Q Bᶜ (fun x => c * ∑ t, f t x) x = c * ∑ t, avgOn Q Bᶜ (f t) x := by
    unfold avgOn
    rw [integral_const_mul, integral_finsetSum _ (fun t _ => hx B t)]
  simp only [forestProductComponent, subsetComponent, hAvg]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro B _
  ring

/-- The second moment of an averaged higher-order projection is bounded by
the average input energy times the largest inclusion fraction of its active terms. -/
theorem forest_higher_average_component_sq_le {T : Type*} [Fintype T] [Nonempty T]
    (f : T → (∀ i, E i) → ℝ) (hf : ∀ t, Measurable (f t))
    (hf₂ : ∀ t, MemLp (f t) 2 (Measure.pi Q))
    (active : Finset ι → T → Prop) (r : ℝ) (hr : 0 ≤ r)
    (hzeros : ∀ A, 2 ≤ A.card → ∀ t, ¬ active A t → ∀ x,
      forestProductComponent Q (f t) A x = 0)
    (hfrac : ∀ A, 2 ≤ A.card → ((Finset.univ.filter (active A)).card : ℝ) / Fintype.card T ≤ r) :
    (∫ x, (forestHigherProductComponent Q (fun x => (Fintype.card T : ℝ)⁻¹ * ∑ t, f t x) x)^2
      ∂Measure.pi Q) ≤
      r * ((Fintype.card T : ℝ)⁻¹ * ∑ t, ∫ x, (f t x)^2 ∂Measure.pi Q) := by
  classical
  let S := (Finset.univ : Finset (Finset ι)).filter (fun A => 2 ≤ A.card)
  let N : ℝ := Fintype.card T
  let U (x : ∀ i, E i) := N⁻¹ * ∑ t, f t x
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card T
    exact_mod_cast Fintype.card_pos (α := T)
  have hU : Measurable U := measurable_const.mul (Finset.measurable_sum _ fun t _ => hf t)
  have hU₂ : MemLp U 2 (Measure.pi Q) := (memLp_finsetSum _ (fun t _ => hf₂ t)).const_mul _
  have hCp (t : T) (A : Finset ι) := memLp_forestProductComponent Q (hf t) (hf₂ t) A
  have hStep (A : Finset ι) (hA : 2 ≤ A.card) :
      (∫ x, (forestProductComponent Q U A x)^2 ∂Measure.pi Q) ≤
        r * (N⁻¹ * ∑ t, ∫ x, (forestProductComponent Q (f t) A x)^2 ∂Measure.pi Q) := by
    let P := Finset.univ.filter (active A)
    let C (t : T) := forestProductComponent Q (f t) A
    have hFrac : (P.card : ℝ) / N ≤ r := hfrac A hA
    have hMean : forestProductComponent Q U A =ᵐ[Measure.pi Q]
        fun x => N⁻¹ * ∑ t ∈ P, C t x := by
      filter_upwards [forest_product_component_mean Q f
        (fun t => (hf₂ t).integrable (by norm_num)) N⁻¹ A] with x hx
      change forestProductComponent Q U A x = _ at hx
      rw [hx]
      congr 1
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht =>
        hzeros A hA t (fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) x).symm
    have hInt : Integrable (fun x => r * (N⁻¹ * ∑ t, (C t x)^2)) (Measure.pi Q) :=
      ((integrable_finsetSum _ (fun t _ => (hCp t A).integrable_sq)).const_mul _).const_mul _
    calc
      _ ≤ ∫ x, r * (N⁻¹ * ∑ t, (C t x)^2) ∂Measure.pi Q := by
        refine integral_mono_ae (memLp_forestProductComponent Q hU hU₂ A).integrable_sq hInt ?_
        filter_upwards [hMean] with x hx
        change forestProductComponent Q U A x = _ at hx
        rw [hx, mul_pow]
        have hCS := sq_sum_le_card_mul_sum_sq (s := P) (f := fun t => C t x)
        calc
          N⁻¹ ^ 2 * (∑ t ∈ P, C t x) ^ 2 ≤ N⁻¹ ^ 2 * ((P.card : ℝ) * ∑ t ∈ P, (C t x)^2) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
          _ = ((P.card : ℝ) / N) * (N⁻¹ * ∑ t ∈ P, (C t x)^2) := by rw [div_eq_mul_inv]; ring
          _ ≤ r * (N⁻¹ * ∑ t ∈ P, (C t x)^2) :=
            mul_le_mul_of_nonneg_right hFrac (by positivity)
          _ ≤ _ := by
            have hSub : (∑ t ∈ P, (C t x)^2) ≤ ∑ t, (C t x)^2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun t _ _ =>
                sq_nonneg (C t x)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSub (inv_nonneg.2 hN.le)) hr
      _ = _ := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ (f := fun t x => (C t x)^2)
            (fun t _ => (hCp t A).integrable_sq)]
  change ∫ x, (∑ A ∈ S, forestProductComponent Q U A x)^2 ∂Measure.pi Q ≤ _
  rw [integral_orthogonal_finset_sum_sq Q S (forestProductComponent Q U)
    (fun A _ => memLp_forestProductComponent Q hU hU₂ A)
    (fun _ _ _ _ h => forest_product_component_orthogonal Q hU hU hU₂ hU₂ h)]
  calc
    _ ≤ ∑ A ∈ S, r * (N⁻¹ * ∑ t, ∫ x, (forestProductComponent Q (f t) A x)^2 ∂Measure.pi Q) :=
      Finset.sum_le_sum (fun A hA => hStep A (Finset.mem_filter.1 hA).2)
    _ = r * (N⁻¹ * ∑ t, ∑ A ∈ S, ∫ x, (forestProductComponent Q (f t) A x)^2 ∂Measure.pi Q) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      gcongr with t
      rw [← forest_product_component_sq_sum Q (hf t) (hf₂ t)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        integral_nonneg fun _ => sq_nonneg _


end Product

end Hansen_METRICS.Ch29
