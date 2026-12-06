import Hansen_METRICS.Ch29.ForestKernelProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped BigOperators Classical ENNReal Topology

namespace Hansen_METRICS.Ch29

variable {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]

private lemma forest_singleton_sum_for_embedding (Q : Measure E) [IsProbabilityMeasure Q]
    {n s : ℕ} {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data)
    (j₀ : Fin s) (e : Fin s ↪ Fin n) (x : Fin n → E) :
      (∑ i, forestProductComponent (fun _ : Fin n => Q) (fun a => τ (a ∘ e)) {i} x) =
        ∑ j : Fin s, forestKernelScore Q τ j₀ (x (e j)) := by
  have hRange (i : Fin n) (hi : i ∉ (Finset.univ : Finset (Fin s)).map e) :
      forestProductComponent (fun _ : Fin n => Q) (fun a => τ (a ∘ e)) {i} x = 0 := by
    apply forest_product_component_eq_zero_of_update_eq _ _ (Finset.mem_singleton_self i)
    intro y z
    have hi' : i ∉ Set.range e := by
      intro hi'
      obtain ⟨j, hj⟩ := hi'
      exact hi (Finset.mem_map.2 ⟨j, Finset.mem_univ j, hj⟩)
    change τ (Function.update y i z ∘ e) = τ (y ∘ e)
    rw [forest_composition_update_eq e hi']
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin s)).map e,
        forestProductComponent (fun _ : Fin n => Q) (fun a => τ (a ∘ e)) {i} x :=
      (Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin s)).map e))
        (fun i _ hi => hRange i hi)).symm
    _ = ∑ j : Fin s,
        forestProductComponent (fun _ : Fin n => Q) (fun a => τ (a ∘ e)) {e j} x :=
      Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl (fun j _ => by
      rw [forest_product_component_embedding_singleton Q e hτ, forest_kernelScore_perm Q hτ hSymm j j₀])

private lemma forest_active_embedding_fraction {n s : ℕ} (hs : s ≤ n)
    (A : Finset (Fin n)) (hA : 2 ≤ A.card) :
      ((@Finset.filter (Fin s ↪ Fin n) (fun e => ∀ i ∈ A, i ∈ Set.range e)
          (fun _ => Classical.propDecidable _) Finset.univ).card : ℝ) / Fintype.card (Fin s ↪ Fin n) ≤ ((s : ℝ) / n)^2 := by
  obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.1 hA
  let b : Fin 2 ↪ Fin n := ⟨fun k => if k = 0 then i else j, by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all⟩
  have hsub : (@Finset.filter (Fin s ↪ Fin n) (fun e => ∀ i ∈ A, i ∈ Set.range e)
          (fun _ => Classical.propDecidable _) Finset.univ) ⊆
      (Finset.univ.filter fun e : Fin s ↪ Fin n => Set.range b ⊆ Set.range e) := by
    intro e he
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have he' := ((@Finset.mem_filter (Fin s ↪ Fin n)
      (fun e => ∀ i ∈ A, i ∈ Set.range e) (fun _ => Classical.propDecidable _) Finset.univ e).1 he).2
    intro a ha
    obtain ⟨k, hk⟩ := ha
    rw [← hk]
    fin_cases k
    · exact he' i hi
    · exact he' j hj
  refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans (forest_pair_embedding_fraction_le hs b)
  exact_mod_cast Finset.card_le_card hsub

set_option maxHeartbeats 400000 in
private theorem forest_subsample_higher_component_identification (Q : Measure E) [IsProbabilityMeasure Q]
    {n s : ℕ} (hs : s ≤ n) (j₀ : Fin s)
    {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q)))
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data) :
    let m := ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => Q),
      forestHigherProductComponent (fun _ : Fin n => Q) (forestSubsampleAverage τ) x =
        forestSubsampleAverage τ x - m - ((s : ℝ) / n) *
          ∑ i, forestKernelScore Q τ j₀ (x i) := by
  dsimp only
  let I := Fin s ↪ Fin n
  let P := Measure.pi (fun _ : Fin n => Q)
  let m := ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)
  let f (e : I) (x : Fin n → E) := τ (x ∘ e)
  let U (x : Fin n → E) := (Fintype.card I : ℝ)⁻¹ * ∑ e, f e x
  let ψ := forestKernelScore Q τ j₀
  have hF₂ (e : I) : MemLp (f e) 2 P := hτ₂.comp_measurePreserving (forest_sample_embedding_law Q e)
  let : Nonempty I := ⟨Fin.castLEEmb hs⟩
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hMean (A : Finset (Fin n)) :
      forestProductComponent (fun _ : Fin n => Q) U A =ᵐ[P]
        fun x => (Fintype.card I : ℝ)⁻¹ *
          ∑ e, forestProductComponent (fun _ : Fin n => Q) (f e) A x :=
    forest_product_component_mean _ f (fun e => (hF₂ e).integrable (by norm_num)) _ A
  have hCenter : forestProductComponent (fun _ : Fin n => Q) U ∅ =ᵐ[P] fun _ => m := by
    filter_upwards [hMean ∅] with x hx
    rw [hx]
    have he (e : I) : forestProductComponent (fun _ : Fin n => Q) (f e) ∅ x = m :=
      forest_product_component_embedding_empty Q e hτ x
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hProjection : ∀ᵐ x ∂P,
      (∑ i, forestProductComponent (fun _ : Fin n => Q) U {i} x) =
        ((s : ℝ) / n) * ∑ i, ψ (x i) := by
    have hAll : ∀ᵐ x ∂P, ∀ i : Fin n,
        forestProductComponent (fun _ : Fin n => Q) U {i} x =
          (Fintype.card I : ℝ)⁻¹ *
            ∑ e, forestProductComponent (fun _ : Fin n => Q) (f e) {i} x :=
      ae_all_iff.2 (fun i => hMean {i})
    filter_upwards [hAll] with x hx

    calc
      _ = ∑ i : Fin n, (Fintype.card I : ℝ)⁻¹ *
          ∑ e, forestProductComponent (fun _ : Fin n => Q) (f e) {i} x :=
        Finset.sum_congr rfl (fun i _ => hx i)
      _ = (Fintype.card I : ℝ)⁻¹ * ∑ i : Fin n,
          ∑ e, forestProductComponent (fun _ : Fin n => Q) (f e) {i} x :=
        (Finset.mul_sum _ _ _).symm
      _ = (Fintype.card I : ℝ)⁻¹ * ∑ e : I,
          ∑ i, forestProductComponent (fun _ : Fin n => Q) (f e) {i} x := by
          rw [Finset.sum_comm]
      _ = (Fintype.card I : ℝ)⁻¹ * ∑ e : I, ∑ j : Fin s, ψ (x (e j)) := by
          exact congrArg ((Fintype.card I : ℝ)⁻¹ * ·)
            (Finset.sum_congr rfl (fun e _ => forest_singleton_sum_for_embedding Q hτ hSymm j₀ e x))
      _ = _ := forest_average_first_order_scores hs (fun i => ψ (x i))
  change ∀ᵐ x ∂P, forestHigherProductComponent (fun _ : Fin n => Q) U x =
    forestSubsampleAverage τ x - m - ((s : ℝ) / n) * ∑ i, ψ (x i)
  filter_upwards [hCenter, hProjection] with x hcx hpx
  rw [forest_higher_product_component_eq, hcx, hpx]
  rfl

set_option maxHeartbeats 500000 in
/-- The exact subsample average differs from its population mean and linear
projection by a square-integrable remainder with second moment at most
the kernel's second moment times the square of the subsampling fraction. -/
theorem forest_subsample_remainder_sq_le (Q : Measure E) [IsProbabilityMeasure Q]
    {n s : ℕ} (hs : s ≤ n) (j₀ : Fin s)
    {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q)))
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data) :
    let m := ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)
    let R (x : Fin n → E) := forestSubsampleAverage τ x - m -
      ((s : ℝ) / n) * ∑ i, forestKernelScore Q τ j₀ (x i)
    Integrable (fun x => (R x)^2) (Measure.pi (fun _ : Fin n => Q)) ∧
      (∫ x, (R x)^2 ∂Measure.pi (fun _ : Fin n => Q)) ≤
        ((s : ℝ) / n)^2 * ∫ y, (τ y)^2 ∂Measure.pi (fun _ : Fin s => Q) := by
  dsimp only
  let I := Fin s ↪ Fin n
  let P := Measure.pi (fun _ : Fin n => Q)
  let m := ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)
  let f (e : I) (x : Fin n → E) := τ (x ∘ e)
  let U (x : Fin n → E) := (Fintype.card I : ℝ)⁻¹ * ∑ e, f e x
  let ψ := forestKernelScore Q τ j₀
  let active (A : Finset (Fin n)) (e : I) := ∀ i ∈ A, i ∈ Set.range e
  have hF (e : I) : Measurable (f e) := hτ.comp (forest_sample_embedding_law Q e).measurable
  have hF₂ (e : I) : MemLp (f e) 2 P := hτ₂.comp_measurePreserving (forest_sample_embedding_law Q e)
  have hU : Measurable U := measurable_const.mul (Finset.measurable_sum _ fun e _ => hF e)
  have hU₂ : MemLp U 2 P := (memLp_finsetSum _ (fun e _ => hF₂ e)).const_mul _
  let : Nonempty I := ⟨Fin.castLEEmb hs⟩
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hR : ∀ᵐ x ∂P,
      forestHigherProductComponent (fun _ : Fin n => Q) U x =
        forestSubsampleAverage τ x - m - ((s : ℝ) / n) * ∑ i, ψ (x i) :=
    forest_subsample_higher_component_identification Q hs j₀ hτ hτ₂ hSymm
  have hHigherInt :
      MemLp (forestHigherProductComponent (fun _ : Fin n => Q) U) 2 P :=
    memLp_finsetSum _ (fun A _ => memLp_forestProductComponent _ hU hU₂ A)
  have hR2 : (fun x => (forestHigherProductComponent (fun _ : Fin n => Q) U x)^2) =ᵐ[P]
      fun x => (forestSubsampleAverage τ x - m - ((s : ℝ) / n) * ∑ i, ψ (x i))^2 :=
    hR.mono fun x hx => congrArg (· ^ 2) hx
  refine ⟨hHigherInt.integrable_sq.congr hR2, ?_⟩
  rw [← integral_congr_ae hR2]
  have hZero (A : Finset (Fin n)) (_hA : 2 ≤ A.card) (e : I) (he : ¬ active A e) (x : Fin n → E) :
      forestProductComponent (fun _ : Fin n => Q) (f e) A x = 0 := by
    simp only [active] at he
    push Not at he
    obtain ⟨i, hiA, hi⟩ := he
    apply forest_product_component_eq_zero_of_update_eq _ _ hiA
    intro y z
    change τ (Function.update y i z ∘ e) = τ (y ∘ e)
    rw [forest_composition_update_eq e hi]
  have hFraction (A : Finset (Fin n)) (hA : 2 ≤ A.card) := forest_active_embedding_fraction hs A hA
  refine (forest_higher_average_component_sq_le (fun _ : Fin n => Q) f hF hF₂ active _
    (sq_nonneg _) hZero hFraction).trans_eq ?_
  have hEnergy (e : I) : (∫ x, (f e x)^2 ∂P) =
      ∫ y, (τ y)^2 ∂Measure.pi (fun _ : Fin s => Q) := by
    have hLaw := forest_sample_embedding_law Q e
    exact forest_integral_comp_meas hLaw (hτ.pow_const 2)
  change ((s : ℝ) / n)^2 * ((Fintype.card I : ℝ)⁻¹ * ∑ e : I, ∫ x, (f e x)^2 ∂P) = _
  simp only [hEnergy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc ((Fintype.card I : ℝ)⁻¹), inv_mul_cancel₀ hN, one_mul]


/-- The exact finite remainder bound transferred back to the original iid sample. -/
theorem forest_iid_subsample_remainder_sq_le (Q : Measure E) [IsProbabilityMeasure Q]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Z : ℕ → Ξ → E)
    (hZ : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z μ) (hLaw : ∀ i, μ.map (Z i) = Q)
    {n s : ℕ} (hs : s ≤ n) (j₀ : Fin s)
    {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q)))
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data) :
    let m := ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)
    let R (ω : Ξ) := forestSubsampleAverage τ (fun i : Fin n => Z i.val ω) - m -
      ((s : ℝ) / n) * ∑ i : Fin n, forestKernelScore Q τ j₀ (Z i.val ω)
    Integrable (fun ω => (R ω)^2) μ ∧
      (∫ ω, (R ω)^2 ∂μ) ≤ ((s : ℝ) / n)^2 *
        ∫ y, (τ y)^2 ∂Measure.pi (fun _ : Fin s => Q) := by
  dsimp only
  let m := ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)
  let R (x : Fin n → E) := forestSubsampleAverage τ x - m -
    ((s : ℝ) / n) * ∑ i, forestKernelScore Q τ j₀ (x i)
  let P := Measure.pi (fun _ : Fin n => Q)
  let X (ω : Ξ) (i : Fin n) := Z i.val ω
  have hLawX : MeasurePreserving X μ P := forest_iid_sample_law Q μ Z hZ hInd hLaw n
  have hL := forest_subsample_remainder_sq_le Q hs j₀ hτ hτ₂ hSymm
  have hInt : Integrable (fun x => (R x)^2) P := hL.1
  refine ⟨hLawX.integrable_comp_of_integrable hInt, ?_⟩
  have hEq : (∫ ω, (R (X ω))^2 ∂μ) = ∫ x, (R x)^2 ∂P := by
    calc
      _ = ∫ x, (R x)^2 ∂(μ.map X) := (integral_map hLawX.measurable.aemeasurable
        (hLawX.map_eq ▸ hInt.aestronglyMeasurable)).symm
      _ = _ := by rw [hLawX.map_eq]
  change (∫ ω, (R (X ω))^2 ∂μ) ≤ _
  rw [hEq]
  exact hL.2


end Hansen_METRICS.Ch29
