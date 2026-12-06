/-
ECON Theorem 29.6 support: the upper bound on column energy gives bounded
covariates, and Hoeffding's inequality with a union bound controls the
entrywise deviation of any sub-sample Gram matrix from its population value.
-/

import Hansen_METRICS.Ch29.PartialLinearCore

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

private theorem gram_coord_measurable {Ζ : Type*} [MeasurableSpace Ζ] {d : ℕ}
    {y : Ζ → EuclideanSpace ℝ (Fin d)} (hy : Measurable y) (j : Fin d) :
    Measurable fun z => (y z).ofLp j :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hy)

/-- ECON Theorem 29.6. The almost-sure upper bound on column energy in an
i.i.d. sample gives an almost-sure coordinate bound. -/
theorem pl_covariate_bounded {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ∀ᵐ ω ∂μ, ∀ j : Fin (p n), |(x n (Z i ω)).ofLp j| ≤ 1 := by
  have hx := hModel.covariate_measurable n
  rw [ae_all_iff]
  intro j
  let g : Ζ → ℝ := fun z => ((x n z).ofLp j) ^ 2
  have hg : Measurable g := (gram_coord_measurable hx j).pow_const 2
  let B : Set Ζ := {z | 1 < g z}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hg
  have hprod := hModel.independent.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ => B) (fun _ _ => hB)
  have hsame (k : ℕ) : μ (Z k ⁻¹' B) = μ (Z 0 ⁻¹' B) := (hModel.identical k).measure_mem_eq hB
  have hnull : μ (⋂ k ∈ Finset.range n, Z k ⁻¹' B) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (hModel.column_energy n))
    intro ω hω
    simp only [mem_iInter, Finset.mem_range, mem_preimage] at hω
    change ¬ ∀ j : Fin (p n), ∑ i : Fin n, ((x n (Z i.val ω)).ofLp j) ^ 2 ≤ n
    intro hstd
    have hlt : ∑ _k : Fin n, (1 : ℝ) < ∑ k : Fin n, ((x n (Z k.val ω)).ofLp j) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k _ => hω k.val k.isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hlt
    exact (not_le_of_gt hlt) (hstd j)
  rw [hnull, Finset.prod_congr rfl (fun k _ => hsame k), Finset.prod_const,
    Finset.card_range] at hprod
  have h0 : μ (Z 0 ⁻¹' B) = 0 := (pow_eq_zero_iff (n := n) (by omega)).1 hprod.symm
  have hi : μ (Z i ⁻¹' B) = 0 := (hsame i).trans h0
  rw [ae_iff]
  refine measure_mono_null ?_ hi
  intro ω hω
  have h1 : 1 < |(x n (Z i ω)).ofLp j| := lt_of_not_ge hω
  change 1 < ((x n (Z i ω)).ofLp j) ^ 2
  rw [← sq_abs]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 29.6. Helper: Hoeffding and union bound for the entrywise deviation of a sub-sample covariate Gram matrix from its population value. -/
theorem pl_gram_deviation_tail {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) {n : ℕ} (hn : 0 < n)
    {q : ℕ} (hq : 0 < q) (idx : Fin q → ℕ) (hidx : Function.Injective idx) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j l : Fin (p n), t < |(q : ℝ)⁻¹ * ∑ r : Fin q,
        (x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l -
        ∫ ω', (x n (Z 0 ω')).ofLp j * (x n (Z 0 ω')).ofLp l ∂μ|} ≤
      ENNReal.ofReal (2 * (p n : ℝ) ^ 2 * Real.exp (-(q : ℝ) * t ^ 2 / 2)) := by
  have hZ := hModel.sample_measurable
  have hx := hModel.covariate_measurable n
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let rate := Real.exp (-(q : ℝ) * t ^ 2 / 2)
  have hrate : 0 ≤ rate := (Real.exp_pos _).le
  have hcc : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_one]
    norm_num
  have hpair (j l : Fin (p n)) : μ {ω | t < |(q : ℝ)⁻¹ * ∑ r : Fin q,
        (x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l -
        ∫ ω', (x n (Z 0 ω')).ofLp j * (x n (Z 0 ω')).ofLp l ∂μ|} ≤
      ENNReal.ofReal (2 * rate) := by
    let f : Ζ → ℝ := fun z => (x n z).ofLp j * (x n z).ofLp l
    have hf : Measurable f := (gram_coord_measurable hx j).mul (gram_coord_measurable hx l)
    let m : ℝ := ∫ ω', f (Z 0 ω') ∂μ
    let Y : Fin q → Ω → ℝ := fun r ω => f (Z (idx r) ω) - m
    have hind : iIndepFun Y μ :=
      (hModel.independent.precomp hidx).comp (fun _ z => f z - m)
        (fun _ => hf.sub measurable_const)
    have hY (r : Fin q) : HasSubgaussianMGF (Y r) 1 μ := by
      have hb : ∀ᵐ ω ∂μ, (f ∘ Z (idx r)) ω ∈ Icc (-1 : ℝ) 1 := by
        filter_upwards [pl_covariate_bounded hModel hn (idx r)] with ω hω
        rw [mem_Icc, ← abs_le]
        change |(x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l| ≤ 1
        rw [abs_mul]
        exact (mul_le_mul (hω j) (hω l) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hsg := hasSubgaussianMGF_of_mem_Icc (hf.comp (hZ (idx r))).aemeasurable hb
      have hint : μ[f ∘ Z (idx r)] = m := ((hModel.identical (idx r)).comp hf).integral_eq
      rw [hcc, hint] at hsg
      exact hsg
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) (fun r _ => hY r)
    let S : Ω → ℝ := fun ω => ∑ r ∈ Finset.univ, Y r ω
    have hexp : -((q : ℝ) * t) ^ 2 / (2 * (q : ℝ)) = -(q : ℝ) * t ^ 2 / 2 := by
      field_simp
    have hp := hsum.measure_ge_le (ε := (q : ℝ) * t) (by positivity)
    have hm := hsum.neg.measure_ge_le (ε := (q : ℝ) * t) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast, hexp] at hp hm
    have hp' : μ {ω | (q : ℝ) * t ≤ S ω} ≤ ENNReal.ofReal rate := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using hp)
    have hm' : μ {ω | (q : ℝ) * t ≤ -S ω} ≤ ENNReal.ofReal rate := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def, Pi.neg_apply] using hm)
    have hS (ω : Ω) : (q : ℝ)⁻¹ * ∑ r : Fin q, f (Z (idx r) ω) - m = (q : ℝ)⁻¹ * S ω := by
      simp only [S, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hsub : {ω | t < |(q : ℝ)⁻¹ * ∑ r : Fin q,
        (x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l -
        ∫ ω', (x n (Z 0 ω')).ofLp j * (x n (Z 0 ω')).ofLp l ∂μ|} ⊆
        {ω | (q : ℝ) * t ≤ S ω} ∪ {ω | (q : ℝ) * t ≤ -S ω} := by
      intro ω hω
      have h1 : t < |(q : ℝ)⁻¹ * S ω| := by rw [← hS ω]; exact hω
      rw [abs_mul, abs_inv, abs_of_pos hqR] at h1
      have h2 : (q : ℝ) * t < |S ω| := by
        have h3 := mul_lt_mul_of_pos_left h1 hqR
        rwa [← mul_assoc, mul_inv_cancel₀ hqR.ne', one_mul] at h3
      change (q : ℝ) * t ≤ S ω ∨ (q : ℝ) * t ≤ -S ω
      rcases le_or_gt 0 (S ω) with h | h
      · exact Or.inl (by rw [abs_of_nonneg h] at h2; exact h2.le)
      · exact Or.inr (by rw [abs_of_neg h] at h2; exact h2.le)
    calc _ ≤ μ {ω | (q : ℝ) * t ≤ S ω} + μ {ω | (q : ℝ) * t ≤ -S ω} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal rate + ENNReal.ofReal rate := add_le_add hp' hm'
      _ = _ := by rw [← ENNReal.ofReal_add hrate hrate, ← two_mul rate]
  have heq : {ω | ∃ j l : Fin (p n), t < |(q : ℝ)⁻¹ * ∑ r : Fin q,
        (x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l -
        ∫ ω', (x n (Z 0 ω')).ofLp j * (x n (Z 0 ω')).ofLp l ∂μ|} =
      ⋃ j : Fin (p n), ⋃ l : Fin (p n), {ω | t < |(q : ℝ)⁻¹ * ∑ r : Fin q,
        (x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l -
        ∫ ω', (x n (Z 0 ω')).ofLp j * (x n (Z 0 ω')).ofLp l ∂μ|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [heq]
  calc _ ≤ ∑' j : Fin (p n), μ (⋃ l : Fin (p n), {ω | t < |(q : ℝ)⁻¹ * ∑ r : Fin q,
        (x n (Z (idx r) ω)).ofLp j * (x n (Z (idx r) ω)).ofLp l -
        ∫ ω', (x n (Z 0 ω')).ofLp j * (x n (Z 0 ω')).ofLp l ∂μ|}) := measure_iUnion_le _
    _ ≤ ∑' _j : Fin (p n), ∑' _l : Fin (p n), ENNReal.ofReal (2 * rate) :=
        ENNReal.tsum_le_tsum fun j => (measure_iUnion_le _).trans
          (ENNReal.tsum_le_tsum fun l => hpair j l)
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end Hansen_METRICS.Ch29
