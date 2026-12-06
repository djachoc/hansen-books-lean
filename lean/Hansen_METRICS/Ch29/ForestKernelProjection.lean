import Hansen_METRICS.Ch29.ForestFirstOrderLimit
import Hansen_METRICS.Ch29.ForestProductANOVA
import Hansen_METRICS.Ch29.ForestPairCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped BigOperators Classical ENNReal Topology

namespace Hansen_METRICS.Ch29

variable {E Ξ Seed : Type*} [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Seed]

theorem forest_integral_comp_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {F : A → B} (hF : MeasurePreserving F μ ν)
    {g : B → ℝ} (hg : Measurable g) :
    (∫ a, g (F a) ∂μ) = ∫ b, g b ∂ν := by
  calc
    _ = ∫ b, g b ∂(μ.map F) := (integral_map hF.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [hF.map_eq]

/-- The average over a random seed is symmetric when the seed prediction has the
same distribution after every data permutation. -/
theorem forest_seed_average_symmetric {s : ℕ} (ν : Measure Seed)
    (k : (Fin s → E) × Seed → ℝ) (hk : Measurable k)
    (hsym : ∀ data (p : Equiv.Perm (Fin s)),
      ν.map (fun y => k (data ∘ p, y)) = ν.map (fun y => k (data, y)))
    (data : Fin s → E) (p : Equiv.Perm (Fin s)) :
    (∫ y, k (data ∘ p, y) ∂ν) = ∫ y, k (data, y) ∂ν := by
  have hMap (x : Fin s → E) :
      (∫ y, id y ∂(ν.map (fun y => k (x, y)))) = ∫ y, k (x, y) ∂ν :=
    integral_map (hk.comp (measurable_const.prodMk measurable_id)).aemeasurable
      measurable_id.aestronglyMeasurable
  rw [← hMap, hsym, hMap]

theorem forest_sample_embedding_law (Q : Measure E) [IsProbabilityMeasure Q] {n s : ℕ}
    (e : Fin s ↪ Fin n) :
    MeasurePreserving (fun x : Fin n → E => x ∘ e)
      (Measure.pi (fun _ : Fin n => Q)) (Measure.pi (fun _ : Fin s => Q)) := by
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (e j)), ?_⟩
  have hInd : iIndepFun (fun (j : Fin n) (x : Fin n → E) => x j)
      (Measure.pi fun _ : Fin n => Q) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  change (Measure.pi (fun _ : Fin n => Q)).map (fun x j => x (e j)) = _
  rw [(hInd.precomp e.injective).map_fun_eq_pi_map (fun j : Fin s => (measurable_pi_apply (e j)).aemeasurable)]
  simp only [(measurePreserving_eval (fun _ : Fin n => Q) (e _)).map_eq]

/-- The conditional-mean score fixing one coordinate of a product kernel. -/
noncomputable def forestKernelScore (Q : Measure E) {s : ℕ}
    (τ : (Fin s → E) → ℝ) (j : Fin s) (z : E) : ℝ :=
  (∫ y, τ (Function.update y j z) ∂Measure.pi (fun _ : Fin s => Q)) -
    ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q)

theorem forest_kernelScore_measurable (Q : Measure E) [IsProbabilityMeasure Q] {s : ℕ}
    {τ : (Fin s → E) → ℝ} (hτ : Measurable τ) (j : Fin s) :
    Measurable (forestKernelScore Q τ j) := by
  unfold forestKernelScore
  refine Measurable.sub_const ?_ _
  have hUpdate : Measurable (fun p : E × (Fin s → E) => Function.update p.2 j p.1) :=
    (measurable_update' (a := j)).comp measurable_swap
  exact (hτ.comp hUpdate).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace E] in
private lemma forest_mix_embedding_update {n s : ℕ} (e : Fin s ↪ Fin n)
    (j : Fin s) (x y : Fin n → E) :
    mixAt ({e j}ᶜ : Finset (Fin n)) x y ∘ e =
      Function.update (y ∘ e) j (x (e j)) := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [mixAt]
  · have he := fun h => hij (e.injective h)
    change mixAt ({e j}ᶜ : Finset (Fin n)) x y (e i) = Function.update (y ∘ e) j (x (e j)) i
    rw [Function.update_of_ne hij]
    exact Finset.piecewise_eq_of_mem _ _ _ (by simpa only [Finset.mem_compl, Finset.mem_singleton] using he)

theorem forest_product_component_embedding_empty (Q : Measure E) [IsProbabilityMeasure Q]
    {n s : ℕ} (e : Fin s ↪ Fin n) {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (x : Fin n → E) :
    forestProductComponent (fun _ : Fin n => Q) (fun a => τ (a ∘ e)) ∅ x =
      ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q) := by
  rw [forest_product_component_empty]
  exact forest_integral_comp_meas (forest_sample_embedding_law Q e) hτ

theorem forest_product_component_embedding_singleton (Q : Measure E) [IsProbabilityMeasure Q]
    {n s : ℕ} (e : Fin s ↪ Fin n) {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (j : Fin s) (x : Fin n → E) :
    forestProductComponent (fun _ : Fin n => Q) (fun a => τ (a ∘ e)) {e j} x =
      forestKernelScore Q τ j (x (e j)) := by
  rw [forest_product_component_singleton, forestKernelScore]
  have hMap := forest_sample_embedding_law Q e
  have hMean : (∫ a, τ (a ∘ e) ∂Measure.pi (fun _ : Fin n => Q)) =
      ∫ y, τ y ∂Measure.pi (fun _ : Fin s => Q) := by
    exact forest_integral_comp_meas hMap hτ
  rw [hMean]
  congr 1
  unfold avgOn
  simp_rw [forest_mix_embedding_update]
  exact forest_integral_comp_meas hMap (hτ.comp (measurable_update_left (a := j) (x := x (e j))))

omit [MeasurableSpace E] in
theorem forest_composition_update_eq {n s : ℕ} (e : Fin s ↪ Fin n) {i : Fin n}
    (hi : i ∉ Set.range e) (x : Fin n → E) (y : E) :
    Function.update x i y ∘ e = x ∘ e := by
  funext j
  exact Function.update_of_ne (fun H => hi ⟨j, H⟩) y x

theorem forest_kernelScore_mean (Q : Measure E) [IsProbabilityMeasure Q]
    {s : ℕ} {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q))) (j : Fin s) :
    (∫ z, forestKernelScore Q τ j z ∂Q) = 0 := by
  have hScore := forest_kernelScore_measurable Q hτ j
  have hEval := measurePreserving_eval (fun _ : Fin s => Q) j
  rw [← forest_integral_comp_meas hEval hScore]
  simp only [Function.eval]
  have hcomp : ∀ x : Fin s → E,
      forestKernelScore Q τ j (x j) =
        forestProductComponent (fun _ : Fin s => Q) τ {j} x := by
    intro x
    exact (forest_product_component_embedding_singleton Q (Function.Embedding.refl _) hτ j x).symm
  simp_rw [hcomp]
  simp_rw [forest_product_component_singleton]
  rw [integral_sub
    (integrable_avgOn (fun _ : Fin s => Q) {j}ᶜ (hτ₂.integrable (by norm_num)))
    (integrable_const _), integral_avgOn _ _ (hτ₂.integrable (by norm_num))]
  simp

theorem forest_kernelScore_memLp (Q : Measure E) [IsProbabilityMeasure Q]
    {s : ℕ} {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q))) (j : Fin s) :
    MemLp (forestKernelScore Q τ j) 2 Q := by
  have hScore := forest_kernelScore_measurable Q hτ j
  have hEval := measurePreserving_eval (fun _ : Fin s => Q) j
  have h := memLp_forestProductComponent (fun _ : Fin s => Q) hτ hτ₂ {j}
  have hComp : MemLp (forestKernelScore Q τ j ∘ Function.eval j) 2
      (Measure.pi (fun _ : Fin s => Q)) := by
    convert h using 1
    funext x
    exact (forest_product_component_embedding_singleton Q (Function.Embedding.refl _) hτ j x).symm
  have hMap := (memLp_map_measure_iff hScore.aestronglyMeasurable hEval.measurable.aemeasurable).2 hComp
  simpa only [hEval.map_eq] using hMap

theorem forest_kernelScore_perm (Q : Measure E) [IsProbabilityMeasure Q]
    {s : ℕ} {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data)
    (j l : Fin s) (z : E) :
    forestKernelScore Q τ j z = forestKernelScore Q τ l z := by
  let p := Equiv.swap j l
  have hp : p l = j := Equiv.swap_apply_right j l
  have hPrev : MeasurePreserving (fun y : Fin s → E => y ∘ p)
      (Measure.pi (fun _ : Fin s => Q)) (Measure.pi (fun _ : Fin s => Q)) :=
    forest_sample_embedding_law Q p.toEmbedding
  unfold forestKernelScore
  congr 1
  have hSwap (y : Fin s → E) :
      Function.update y j z ∘ p = Function.update (y ∘ p) l z := by
    funext i
    by_cases h : i = l
    · subst i
      simp [Function.comp_def, hp]
    · have h' : p i ≠ j := fun h' => h (p.injective (h'.trans hp.symm))
      simp [Function.comp_def, Function.update_of_ne, h, h']
  calc
    (∫ y, τ (Function.update y j z) ∂Measure.pi (fun _ : Fin s => Q)) =
      ∫ y, τ (Function.update (y ∘ p) l z) ∂Measure.pi (fun _ : Fin s => Q) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change τ (Function.update y j z) = τ (Function.update (y ∘ p) l z)
        rw [← hSwap, hSymm]
    _ = _ := by
      have hm : Measurable (fun y : Fin s → E => Function.update y l z) :=
        (measurable_update' (a := l)).comp (measurable_id.prodMk measurable_const)
      exact forest_integral_comp_meas hPrev (g := fun y => τ (Function.update y l z)) (hτ.comp hm)

/-- For a symmetric kernel, the sum of the second moments of its identical
one-coordinate scores is bounded by the kernel's second moment. -/
theorem forest_kernelScore_energy_le (Q : Measure E) [IsProbabilityMeasure Q]
    {s : ℕ} {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q)))
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data) (j₀ : Fin s) :
    (s : ℝ) * forestScoreSecondMoment Q (forestKernelScore Q τ j₀) ≤
      ∫ x, (τ x)^2 ∂Measure.pi (fun _ : Fin s => Q) := by
  let P := Measure.pi (fun _ : Fin s => Q)
  let p (A : Finset (Fin s)) := ∫ x, (forestProductComponent (fun _ : Fin s => Q) τ A x)^2 ∂P
  let A₁ := (Finset.univ : Finset (Fin s)).image (fun j => ({j} : Finset (Fin s)))
  have hEval (j : Fin s) :
      p {j} = forestScoreSecondMoment Q (forestKernelScore Q τ j₀) := by
    have hScore (x : Fin s → E) :
        forestProductComponent (fun _ : Fin s => Q) τ {j} x = forestKernelScore Q τ j₀ (x j) :=
      (forest_product_component_embedding_singleton Q (Function.Embedding.refl _) hτ j x).trans
        (forest_kernelScore_perm Q hτ hSymm j j₀ (x j))
    dsimp only [p, forestScoreSecondMoment]
    simp_rw [hScore]
    have hMP := measurePreserving_eval (fun _ : Fin s => Q) j
    exact forest_integral_comp_meas hMP ((forest_kernelScore_measurable Q hτ j₀).pow_const 2)
  have hSum :
      (s : ℝ) * forestScoreSecondMoment Q (forestKernelScore Q τ j₀) = ∑ A ∈ A₁, p A := by
    unfold A₁
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    simp [hEval]
  rw [hSum, ← forest_product_component_sq_sum _ hτ hτ₂]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A₁) fun _ _ _ =>
    integral_nonneg fun _ => sq_nonneg _

/-- The product-law representation of iid observations indexed by a finite initial sample. -/
theorem forest_iid_sample_law (Q : Measure E) [IsProbabilityMeasure Q]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Z : ℕ → Ξ → E)
    (hZ : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z μ)
    (hLaw : ∀ i, μ.map (Z i) = Q) (n : ℕ) :
    MeasurePreserving (fun ω (i : Fin n) => Z i.val ω) μ
      (Measure.pi (fun _ : Fin n => Q)) := by
  refine ⟨Measurable.of_eval (fun i => hZ i.val), ?_⟩
  have h := (hInd.precomp Fin.val_injective).map_fun_eq_pi_map (fun i : Fin n => (hZ i.val).aemeasurable)
  simpa only [hLaw] using h

/-- Truncating a symmetric kernel bounds the truncated score uniformly and
controls the residual score using the kernel moment divided by subsample size. -/
theorem forest_kernelScore_truncation_bounds (Q : Measure E) [IsProbabilityMeasure Q]
    {s : ℕ} {τ : (Fin s → E) → ℝ} (hτ : Measurable τ)
    (hτ₂ : MemLp τ 2 (Measure.pi (fun _ : Fin s => Q)))
    (hSymm : ∀ data (p : Equiv.Perm (Fin s)), τ (data ∘ p) = τ data)
    (j : Fin s) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hMom : Integrable (fun x => |τ x| ^ (2 + δ)) (Measure.pi (fun _ : Fin s => Q))) :
    let τ₀ (x : Fin s → E) := if |τ x| ≤ M then τ x else 0
    let ψ₀ := forestKernelScore Q τ₀ j
    let ψᵣ (z : E) := forestKernelScore Q τ j z - ψ₀ z
    (∀ z, |ψ₀ z| ≤ 2 * M) ∧ MemLp ψᵣ 2 Q ∧
      (s : ℝ) * forestScoreSecondMoment Q ψᵣ ≤
        (∫ x, |τ x| ^ (2 + δ) ∂Measure.pi (fun _ : Fin s => Q)) / M ^ δ := by
  dsimp only
  let P := Measure.pi (fun _ : Fin s => Q)
  let C : Set (Fin s → E) := {x | |τ x| ≤ M}
  let τ₀ (x : Fin s → E) := if |τ x| ≤ M then τ x else 0
  let τᵣ (x : Fin s → E) := τ x - τ₀ x
  have hC : MeasurableSet C := measurableSet_le hτ.abs measurable_const
  have hτ₀ : Measurable τ₀ := hτ.indicator hC
  have hτ₀₂ : MemLp τ₀ 2 P := hτ₂.indicator hC
  have hτᵣ : Measurable τᵣ := hτ.sub hτ₀
  have hτᵣ₂ : MemLp τᵣ 2 P := hτ₂.sub hτ₀₂
  have hSymmᵣ (x : Fin s → E) (p : Equiv.Perm (Fin s)) : τᵣ (x ∘ p) = τᵣ x := by
    simp only [τᵣ, τ₀, hSymm]
  have hBound (x : Fin s → E) : |τ₀ x| ≤ M := by
    by_cases h : |τ x| ≤ M
    · simp [τ₀, h]
    · simp [τ₀, h, hM.le]
  have hSmall (z : E) : |forestKernelScore Q τ₀ j z| ≤ 2 * M := by
    have hFirst : |∫ y, τ₀ (Function.update y j z) ∂P| ≤ M := by
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (μ := P) (C := M) (f := fun y => τ₀ (Function.update y j z))
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hBound (Function.update y j z)))
    have hSecond : |∫ y, τ₀ y ∂P| ≤ M := by
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (μ := P) (C := M) (f := τ₀)
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hBound y))
    exact (abs_sub _ _).trans (by linarith only [hFirst, hSecond])
  let ψ₀ := forestKernelScore Q τ₀ j
  let ψᵣ (z : E) := forestKernelScore Q τ j z - ψ₀ z
  have hψᵣ : MemLp ψᵣ 2 Q := (forest_kernelScore_memLp Q hτ hτ₂ j).sub
    (forest_kernelScore_memLp Q hτ₀ hτ₀₂ j)
  refine ⟨hSmall, hψᵣ, ?_⟩
  have hInt (f : (Fin s → E) → ℝ) (hf : Integrable f P) :
      ∀ᵐ z ∂Q, Integrable (fun y => f (Function.update y j z)) P :=
    ((measurePreserving_updateAt_swap (fun _ : Fin s => Q) j).integrable_comp_of_integrable hf).prod_right_ae
  have hEq : ψᵣ =ᵐ[Q] forestKernelScore Q τᵣ j := by
    have hτ₁ := hτ₂.integrable (by norm_num)
    have hτ₀₁ := hτ₀₂.integrable (by norm_num)
    filter_upwards [hInt τ hτ₁, hInt τ₀ hτ₀₁] with z hz hz₀
    change forestKernelScore Q τ j z - forestKernelScore Q τ₀ j z = forestKernelScore Q τᵣ j z
    unfold forestKernelScore
    simp only [τᵣ]
    rw [integral_sub hz hz₀, integral_sub hτ₁ hτ₀₁]
    ring
  change (s : ℝ) * forestScoreSecondMoment Q ψᵣ ≤ _
  have hMomentEq : forestScoreSecondMoment Q ψᵣ =
      forestScoreSecondMoment Q (forestKernelScore Q τᵣ j) :=
    integral_congr_ae (hEq.mono fun z hz => congrArg (· ^ 2) hz)
  rw [hMomentEq]
  refine (forest_kernelScore_energy_le Q hτᵣ hτᵣ₂ hSymmᵣ j).trans ?_
  rw [← integral_div]
  apply integral_mono hτᵣ₂.integrable_sq
    (by simpa only [div_eq_mul_inv] using hMom.mul_const ((M ^ δ)⁻¹))
  intro x
  by_cases h : |τ x| ≤ M
  · simpa only [τᵣ, τ₀, ite_eq_left h, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (div_nonneg (Real.rpow_nonneg (abs_nonneg (τ x)) (2 + δ)) (Real.rpow_nonneg hM.le δ))
  · have hτpos : 0 < |τ x| := hM.trans (lt_of_not_ge h)
    simp only [τᵣ, τ₀, ite_eq_right h, sub_zero]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hM _), Real.rpow_add hτpos, Real.rpow_two, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hM.le (le_of_not_ge h) hδ.le) (sq_nonneg _)


end Hansen_METRICS.Ch29
