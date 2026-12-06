import Hansen_METRICS.Ch29.PartialLinearCore
import Mathlib.Probability.Independence.InfinitePi

/-!
ECON Theorems 29.5 and 29.6: non-vacuity of `PartialLinearSample`.
An explicit instance with i.i.d. rows, independent fair `{0, 1}` dummy covariates
(`p n = n`, second moment `1/2`), Rademacher outcome and treatment errors and zero
nuisance coefficients satisfies every field of the structure, including the
column-energy bound, exogeneity and the sub-Gaussian error kernel.
-/

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

/-- ECON Theorem 29.5. Non-vacuity instance: a fair coin on `{0, 1}` used for every coordinate. -/
def plNVCoin : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

/-- ECON Theorem 29.5. The non-vacuity coin is a probability measure. -/
instance plNVCoin_isProbabilityMeasure : IsProbabilityMeasure plNVCoin := ⟨by
  simp only [plNVCoin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- ECON Theorem 29.5. Integrals against the non-vacuity coin are averages of two values. -/
theorem plNVCoin_integral (g : ℝ → ℝ) : ∫ t, g t ∂plNVCoin = (g 0 + g 1) / 2 := by
  rw [plNVCoin, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- ECON Theorem 29.5. Non-vacuity sample space: an i.i.d. array of coin coordinates. -/
def plNVμ : Measure (ℕ → ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => plNVCoin))

/-- ECON Theorem 29.5. The non-vacuity sample law is a probability measure. -/
instance plNVμ_isProbabilityMeasure : IsProbabilityMeasure plNVμ := by
  unfold plNVμ; infer_instance

/-- ECON Theorem 29.5. Non-vacuity rows: row `i` is the coordinate sequence `ω i`. -/
def plNVZ (i : ℕ) (ω : ℕ → ℕ → ℝ) : ℕ → ℝ := ω i

/-- ECON Theorem 29.5. Clipping to `[0, 1]` (the identity on the coin support). -/
def plNVclip (t : ℝ) : ℝ := max 0 (min 1 t)

/-- ECON Theorem 29.5. The map `t ↦ 2t - 1` clipped to `[-1, 1]` (Rademacher on the coin support). -/
def plNVsign (t : ℝ) : ℝ := max (-1) (min 1 (2 * t - 1))

/-- ECON Theorem 29.5. Non-vacuity outcome error: a Rademacher sign from coordinate 0. -/
def plNVe (z : ℕ → ℝ) : ℝ := plNVsign (z 0)

/-- ECON Theorem 29.5. Non-vacuity treatment error: a Rademacher sign from coordinate 1. -/
def plNVV (z : ℕ → ℝ) : ℝ := plNVsign (z 1)

/-- ECON Theorem 29.5. Non-vacuity dimension `p n = n`. -/
def plNVp (n : ℕ) : ℕ := n

/-- ECON Theorem 29.5. Non-vacuity covariates: independent `{0,1}` dummies from coordinates `j + 2`. -/
def plNVx (n : ℕ) (z : ℕ → ℝ) : EuclideanSpace ℝ (Fin (plNVp n)) :=
  WithLp.toLp 2 (fun j => plNVclip (z (j.val + 2)))

/-- ECON Theorem 29.5. Clipping is measurable. -/
@[fun_prop] theorem plNV_clip_meas : Measurable plNVclip :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

/-- ECON Theorem 29.5. The clipped sign is measurable. -/
@[fun_prop] theorem plNV_sign_meas : Measurable plNVsign :=
  (continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_id).sub continuous_const))).measurable

/-- ECON Theorem 29.5. Non-vacuity rows are measurable. -/
@[fun_prop] theorem plNV_Z_meas (i : ℕ) : Measurable (plNVZ i) := measurable_pi_apply i

/-- ECON Theorem 29.5. The non-vacuity outcome error is measurable. -/
@[fun_prop] theorem plNV_e_meas : Measurable plNVe := plNV_sign_meas.comp (measurable_pi_apply 0)

/-- ECON Theorem 29.5. The non-vacuity treatment error is measurable. -/
@[fun_prop] theorem plNV_V_meas : Measurable plNVV := plNV_sign_meas.comp (measurable_pi_apply 1)

/-- ECON Theorem 29.5. The non-vacuity covariate map is measurable. -/
@[fun_prop] theorem plNV_x_meas (n : ℕ) : Measurable (plNVx n) := by
  unfold plNVx; fun_prop

/-- ECON Theorem 29.5. The clipped sign is bounded by one. -/
theorem plNV_sign_abs_le (t : ℝ) : |plNVsign t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- ECON Theorem 29.5. Clipped coordinates have square at most one. -/
theorem plNV_clip_sq_le (t : ℝ) : plNVclip t ^ 2 ≤ 1 :=
  pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

/-- ECON Theorem 29.5. The clipped sign at zero. -/
theorem plNV_sign_zero : plNVsign 0 = -1 := by
  unfold plNVsign
  rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, min_eq_right (by norm_num), max_self]

/-- ECON Theorem 29.5. The clipped sign at one. -/
theorem plNV_sign_one : plNVsign 1 = 1 := by
  unfold plNVsign
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, min_self, max_eq_right (by norm_num)]

/-- ECON Theorem 29.5. Clipping at zero. -/
theorem plNV_clip_zero : plNVclip 0 = 0 := by
  unfold plNVclip; rw [min_eq_right zero_le_one, max_self]

/-- ECON Theorem 29.5. Clipping at one. -/
theorem plNV_clip_one : plNVclip 1 = 1 := by
  unfold plNVclip; rw [min_self, max_eq_right zero_le_one]

/-- ECON Theorem 29.5. Every scalar coordinate of the non-vacuity array has the coin law. -/
theorem plNV_coord_map (i k : ℕ) :
    plNVμ.map (fun ω : ℕ → ℕ → ℝ => ω i k) = plNVCoin := by
  have h : (fun ω : ℕ → ℕ → ℝ => ω i k) =
      (fun f : ℕ → ℝ => f k) ∘ (fun ω : ℕ → ℕ → ℝ => ω i) := rfl
  rw [h, ← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply i)]
  simp only [plNVμ, Measure.infinitePi_map_eval]

/-- ECON Theorem 29.5. Integrals of one coordinate of the non-vacuity array. -/
theorem plNV_coord_integral (i k : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω i k) ∂plNVμ = (g 0 + g 1) / 2 := by
  rw [← plNVCoin_integral g, ← plNV_coord_map i k]
  exact (integral_map ((measurable_pi_apply k).comp (measurable_pi_apply i)).aemeasurable
    hg.aestronglyMeasurable).symm

/-- ECON Theorem 29.5. All scalar coordinates of the non-vacuity array are independent. -/
theorem plNV_iIndep_coords :
    iIndepFun (fun (q : ℕ × ℕ) (ω : ℕ → ℕ → ℝ) => ω q.1 q.2) plNVμ :=
  iIndepFun_uncurry_infinitePi' (Ω := fun _ _ => ℝ) (𝓧 := fun _ _ => ℝ)
    (X := fun _ _ (t : ℝ) => t) (fun _ _ => plNVCoin) (fun _ _ => measurable_id)

/-- ECON Theorem 29.5. The non-vacuity rows are independent. -/
theorem plNV_iIndep_rows : iIndepFun plNVZ plNVμ :=
  iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => plNVCoin))
    (X := fun _ (z : ℕ → ℝ) => z) (fun _ => measurable_id)

/-- ECON Theorem 29.5. The non-vacuity rows are identically distributed. -/
theorem plNV_ident (i : ℕ) : IdentDistrib (plNVZ i) (plNVZ 0) plNVμ plNVμ where
  aemeasurable_fst := (measurable_pi_apply i).aemeasurable
  aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
  map_eq := by
    show Measure.map (fun ω : ℕ → ℕ → ℝ => ω i) plNVμ = Measure.map (fun ω : ℕ → ℕ → ℝ => ω 0) plNVμ
    simp only [plNVμ, Measure.infinitePi_map_eval]

/-- ECON Theorem 29.5. Disjoint finite blocks of coordinates are independent. -/
theorem plNV_indep_blocks (S T : Finset (ℕ × ℕ)) (hST : Disjoint S T) :
    IndepFun (fun ω (q : S) => ω q.1.1 q.1.2) (fun ω (q : T) => ω q.1.1 q.1.2) plNVμ :=
  plNV_iIndep_coords.indepFun_finset S T hST
    (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))

/-- ECON Theorem 29.5. Coordinate tuples over a finite block are measurable. -/
theorem plNV_tuple_meas (S : Finset (ℕ × ℕ)) :
    Measurable (fun (ω : ℕ → ℕ → ℝ) (q : S) => ω q.1.1 q.1.2) :=
  Measurable.of_eval fun q => (measurable_pi_apply q.1.2).comp (measurable_pi_apply q.1.1)

/-- ECON Theorem 29.5. A mean-zero variable independent of `g` has zero conditional mean given `g`. -/
theorem plNV_condExp_zero {β : Type*} [MeasurableSpace β] {f : (ℕ → ℕ → ℝ) → ℝ}
    {g : (ℕ → ℕ → ℝ) → β} (hf : Measurable f) (hfi : Integrable f plNVμ) (hg : Measurable g)
    (hind : IndepFun f g plNVμ) (h0 : ∫ ω, f ω ∂plNVμ = 0) :
    plNVμ[f | MeasurableSpace.comap g inferInstance] =ᵐ[plNVμ] 0 := by
  haveI : IsFiniteMeasure (plNVμ.trim hg.comap_le) := isFiniteMeasure_trim hg.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hg.comap_le hfi
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero).symm
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hind' := hind.symm.comp (measurable_const.indicator ht : Measurable
    (t.indicator fun _ => (1 : ℝ))) measurable_id
  have hmul : ∫ ω, ((t.indicator (fun _ => (1 : ℝ)) ∘ g) * (id ∘ f)) ω ∂plNVμ = 0 := by
    rw [hind'.integral_mul_eq_mul_integral
      ((measurable_const.indicator ht).comp hg).aestronglyMeasurable hf.aestronglyMeasurable]
    simp [h0]
  have hR : ∫ x in g ⁻¹' t, f x ∂plNVμ = 0 := by
    rw [← integral_indicator (hg ht)]
    refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans hmul
    by_cases hω : g ω ∈ t <;> simp [Set.indicator_apply, hω]
  rw [hR]
  simp

/-- ECON Theorem 29.5. A clipped sign of one coordinate is integrable. -/
theorem plNV_integrable_coord (i k : ℕ) :
    Integrable (fun ω : ℕ → ℕ → ℝ => plNVsign (ω i k)) plNVμ :=
  Integrable.of_bound
    ((plNV_sign_meas.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact plNV_sign_abs_le _)

/-- ECON Theorem 29.5. Bounded signs give a bounded linear combination. -/
theorem plNV_lin_mem (a b s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    a * s + b * t ∈ Set.Icc (-(|a| + |b|)) (|a| + |b|) := by
  have h1 : |a * s| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) hs
  have h2 : |b * t| ≤ |b| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) ht
  have h3 := abs_add_le (a * s) (b * t)
  have h4 : |a * s + b * t| ≤ |a| + |b| := by linarith
  rw [Set.mem_Icc]
  exact abs_le.1 h4

/-- ECON Theorem 29.5. Sub-Gaussian MGF bounds are monotone in the variance proxy. -/
theorem plNV_subG_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c d : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hcd : c ≤ d) : HasSubgaussianMGF X d μ := by
  have hcd' : (c : ℝ) ≤ d := hcd
  exact ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 (by gcongr))⟩

/-- ECON Theorem 29.5. Hoeffding's proxy for `[-(|a|+|b|), |a|+|b|]` is at most `2(a²+b²)`. -/
theorem plNV_param_le (a b : ℝ) :
    (‖(|a| + |b|) - -(|a| + |b|)‖₊ / 2) ^ 2 ≤ ⟨a ^ 2 + b ^ 2, by positivity⟩ * (2 : ℝ≥0) := by
  refine NNReal.coe_le_coe.1 ?_
  have e1 : (((‖(|a| + |b|) - -(|a| + |b|)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (|a| + |b|) ^ 2 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat]
    rw [show (|a| + |b|) - -(|a| + |b|) = 2 * (|a| + |b|) by ring,
      abs_of_nonneg (by positivity)]
    ring
  rw [e1]
  refine le_of_le_of_eq ?_ (NNReal.coe_mul ⟨a ^ 2 + b ^ 2, by positivity⟩ 2).symm
  simp only [NNReal.coe_ofNat]
  show (|a| + |b|) ^ 2 ≤ (a ^ 2 + b ^ 2) * 2
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- ECON Theorem 29.5. A scaled clipped sign of one coordinate is integrable. -/
theorem plNV_integrable_sign (c : ℝ) (i k : ℕ) :
    Integrable (fun ω : ℕ → ℕ → ℝ => c * plNVsign (ω i k)) plNVμ :=
  Integrable.of_bound
    ((measurable_const.mul (plNV_sign_meas.comp
      ((measurable_pi_apply k).comp (measurable_pi_apply i)))).aestronglyMeasurable) |c|
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg c) (plNV_sign_abs_le _))

/-- ECON Theorem 29.5. An empty support makes the restricted-eigenvalue cone trivial. -/
theorem plNV_RE_empty {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v = 0) (κ : ℝ) :
    RestrictedEigenvalue A (coefficientSupport v) κ 3 := by
  subst hv
  intro Δ hΔ
  have hS : coefficientSupport (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by
    ext i; simp [coefficientSupport]
  rw [hS] at hΔ
  have hsum : ∑ i, |Δ.ofLp i| ≤ 0 := by simpa [reCone, l1Norm] using hΔ
  have hΔ0 : Δ = 0 := by
    ext i
    have h1 := (Finset.single_le_sum (fun j _ => abs_nonneg (Δ.ofLp j))
      (Finset.mem_univ i)).trans hsum
    have h2 : |Δ.ofLp i| = 0 := le_antisymm h1 (abs_nonneg _)
    simpa using h2
  subst hΔ0
  simp

/-- ECON Assumption 29.1. Zero coefficients satisfy Assumption 29.1 for any design. -/
theorem assumption29_1_of_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℕ → ℕ) (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (p n)) ℝ)
    (b : ∀ n, EuclideanSpace ℝ (Fin (p n))) (hb : ∀ n, b n = 0) :
    Assumption29_1 μ p X b 1 where
  constant_pos := one_pos
  restricted_eigenvalue_probability := by
    refine Tendsto.congr (fun n => ?_) tendsto_const_nhds
    have hu : {ω | RestrictedEigenvalue (X n ω) (coefficientSupport (b n)) ((1 : ℝ) ^ 2) 3} =
        Set.univ := Set.eq_univ_of_forall fun ω => plNV_RE_empty (X n ω) (b n) (hb n) _
    rw [hu]
    simp

/-- ECON Theorem 29.5. Non-vacuity of `PartialLinearSample` with a non-±1 design: i.i.d. rows,
independent fair `{0,1}` dummy covariates (`p n = n`), Rademacher outcome and treatment errors,
zero nuisance coefficients, any `θ`, `c = 1`, `σ² = 2`. -/
theorem partialLinearSample_nonvacuous (θ : ℝ) :
    PartialLinearSample plNVμ plNVp plNVZ plNVe plNVV plNVx (fun _ => 0) (fun _ => 0) θ 1 2 where
  sample_measurable i := plNV_Z_meas i
  independent := plNV_iIndep_rows
  identical := plNV_ident
  covariate_measurable := plNV_x_meas
  outcome_error_measurable := plNV_e_meas
  treatment_error_measurable := plNV_V_meas
  outcomes_square := MemLp.of_bound (by fun_prop : Measurable (plNVe ∘ plNVZ 0)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact plNV_sign_abs_le (ω 0 0))
  treatment_square := MemLp.of_bound (by fun_prop : Measurable (plNVV ∘ plNVZ 0)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact plNV_sign_abs_le (ω 0 1))
  score_square := MemLp.of_bound
    (by fun_prop : Measurable (fun ω => plNVV (plNVZ 0 ω) * plNVe (plNVZ 0 ω))).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (plNV_sign_abs_le (ω 0 1)) (abs_nonneg _) (plNV_sign_abs_le (ω 0 0)))
  treatment_nonzero := by
    show 0 < ∫ ω, plNVsign (ω 0 1) ^ 2 ∂plNVμ
    rw [plNV_coord_integral 0 1 (g := fun t => plNVsign t ^ 2) (by fun_prop),
      plNV_sign_zero, plNV_sign_one]
    norm_num
  treatment_exogeneity := by
    intro n
    let S : Finset (ℕ × ℕ) := {0} ×ˢ {1}
    let T : Finset (ℕ × ℕ) := {0} ×ˢ Finset.Ico 2 (n + 2)
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨i, k⟩ h1 h2
      simp only [S, T, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
      omega
    have memS : ((0, 1) : ℕ × ℕ) ∈ S := by simp [S]
    have memT (j : Fin (plNVp n)) : ((0, j.val + 2) : ℕ × ℕ) ∈ T := by
      have hj := j.isLt
      simp only [plNVp] at hj
      simp only [T, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, true_and]
      omega
    let g1 : (S → ℝ) → ℝ := fun y => plNVsign (y ⟨_, memS⟩)
    let g2 : (T → ℝ) → EuclideanSpace ℝ (Fin (plNVp n)) :=
      fun y => WithLp.toLp 2 fun j => plNVclip (y ⟨_, memT j⟩)
    have hg1 : Measurable g1 := plNV_sign_meas.comp (measurable_pi_apply _)
    have hg2 : Measurable g2 := by simp only [g2]; fun_prop
    have hind : IndepFun (plNVV ∘ plNVZ 0) (plNVx n ∘ plNVZ 0) plNVμ :=
      (plNV_indep_blocks S T hST).comp hg1 hg2
    refine plNV_condExp_zero (by fun_prop) (plNV_integrable_coord 0 1) (by fun_prop) hind ?_
    show ∫ ω, plNVsign (ω 0 1) ∂plNVμ = 0
    rw [plNV_coord_integral 0 1 plNV_sign_meas, plNV_sign_zero, plNV_sign_one]
    norm_num
  outcome_exogeneity := by
    intro n XD
    let S : Finset (ℕ × ℕ) := {0} ×ˢ {0}
    let T : Finset (ℕ × ℕ) := {0} ×ˢ Finset.Ico 1 (n + 2)
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨i, k⟩ h1 h2
      simp only [S, T, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
      omega
    have memS : ((0, 0) : ℕ × ℕ) ∈ S := by simp [S]
    have memT1 : ((0, 1) : ℕ × ℕ) ∈ T := by
      simp only [T, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, true_and]
      omega
    have memT (j : Fin (plNVp n)) : ((0, j.val + 2) : ℕ × ℕ) ∈ T := by
      have hj := j.isLt
      simp only [plNVp] at hj
      simp only [T, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, true_and]
      omega
    let g1 : (S → ℝ) → ℝ := fun y => plNVsign (y ⟨_, memS⟩)
    let gv : (T → ℝ) → EuclideanSpace ℝ (Fin (plNVp n)) :=
      fun y => WithLp.toLp 2 fun j => plNVclip (y ⟨_, memT j⟩)
    let g2 : (T → ℝ) → EuclideanSpace ℝ (Fin (plNVp n)) × ℝ :=
      fun y => (gv y, ⟪(0 : EuclideanSpace ℝ (Fin (plNVp n))), gv y⟫_ℝ + plNVsign (y ⟨_, memT1⟩))
    have hg1 : Measurable g1 := plNV_sign_meas.comp (measurable_pi_apply _)
    have hgv : Measurable gv := by simp only [gv]; fun_prop
    have hg2 : Measurable g2 := hgv.prodMk
      ((continuous_inner.measurable.comp (measurable_const.prodMk hgv)).add
        (plNV_sign_meas.comp (measurable_pi_apply _)))
    have hind : IndepFun (plNVe ∘ plNVZ 0) XD plNVμ :=
      (plNV_indep_blocks S T hST).comp hg1 hg2
    have hXD : Measurable XD := hg2.comp (plNV_tuple_meas T)
    refine plNV_condExp_zero (by fun_prop) (plNV_integrable_coord 0 0) hXD hind ?_
    show ∫ ω, plNVsign (ω 0 0) ∂plNVμ = 0
    rw [plNV_coord_integral 0 0 plNV_sign_meas, plNV_sign_zero, plNV_sign_one]
    norm_num
  column_energy n := Eventually.of_forall fun ω j => by
    calc ∑ i : Fin n, ((plNVx n (plNVZ i.val ω)).ofLp j) ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => plNV_clip_sq_le (ω i.val (j.val + 2))
      _ = n := by simp
  error_kernel := by
    intro n X F
    let S : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.Ico 2 (n + 2)
    let T : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range 2
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨i, k⟩ h1 h2
      simp only [S, T, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    have memS (i : Fin n) (j : Fin (plNVp n)) : ((i.val, j.val + 2) : ℕ × ℕ) ∈ S := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [plNVp] at hj
      simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      omega
    have memT0 (i : Fin n) : ((i.val, 0) : ℕ × ℕ) ∈ T := by
      have hi := i.isLt
      simp only [T, Finset.mem_product, Finset.mem_range]
      omega
    have memT1 (i : Fin n) : ((i.val, 1) : ℕ × ℕ) ∈ T := by
      have hi := i.isLt
      simp only [T, Finset.mem_product, Finset.mem_range]
      omega
    let gX : (S → ℝ) → Matrix (Fin n) (Fin (plNVp n)) ℝ :=
      fun y => Matrix.of fun i j => plNVclip (y ⟨_, memS i j⟩)
    let gF : (T → ℝ) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun y => (WithLp.toLp 2 fun i => plNVsign (y ⟨_, memT0 i⟩),
        WithLp.toLp 2 fun i => plNVsign (y ⟨_, memT1 i⟩))
    have hgX : Measurable gX := Measurable.of_eval_matrix _ fun i j => by
      simp only [gX, Matrix.of_apply]; fun_prop
    have hgF : Measurable gF := by simp only [gF]; fun_prop
    have hXm : Measurable X := hgX.comp (plNV_tuple_meas S)
    have hFm : Measurable F := hgF.comp (plNV_tuple_meas T)
    have hind : IndepFun X F plNVμ := (plNV_indep_blocks S T hST).comp hgX hgF

    have hκ : plNVμ.map (fun ω => (X ω, F ω)) =
        plNVμ.map X ⊗ₘ Kernel.const _ (plNVμ.map F) := by
      rw [Measure.compProd_const]
      exact (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hFm.aemeasurable).1 hind
    filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hXm.aemeasurable
      hFm.aemeasurable hκ] with A hA
    rw [hA, Kernel.const_apply]
    refine ⟨?_, ?_⟩
    · have hrow : iIndepFun (fun (i : Fin n) => (fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) => (z.1.ofLp i, z.2.ofLp i)) ∘ F) plNVμ :=
        (plNV_iIndep_rows.precomp Fin.val_injective).comp
          (fun _ (z : ℕ → ℝ) => (plNVsign (z 0), plNVsign (z 1)))
          (fun _ => (plNV_sign_meas.comp (measurable_pi_apply 0)).prodMk
            (plNV_sign_meas.comp (measurable_pi_apply 1)))
      have hfm : ∀ i : Fin n, Measurable (fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) => (z.1.ofLp i, z.2.ofLp i)) := fun i => by fun_prop
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hfm i).aemeasurable)]
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hfm i).comp hFm).aemeasurable)] at hrow
      rw [Measure.map_map (Measurable.of_eval fun i => hfm i) hFm]
      simp_rw [Measure.map_map (hfm _) hFm]
      exact hrow
    · intro i a b
      have hgm : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          a * z.1.ofLp i + b * z.2.ofLp i) := by fun_prop
      have hb : ∀ᵐ z ∂(plNVμ.map F),
          a * z.1.ofLp i + b * z.2.ofLp i ∈ Set.Icc (-(|a| + |b|)) (|a| + |b|) := by
        refine (ae_map_iff hFm.aemeasurable ?_).2 ?_
        · exact measurableSet_Icc.preimage hgm
        · exact Eventually.of_forall fun ω => plNV_lin_mem a b (plNVsign (ω i.val 0))
            (plNVsign (ω i.val 1)) (plNV_sign_abs_le _) (plNV_sign_abs_le _)
      have hc : ∫ z, (a * z.1.ofLp i + b * z.2.ofLp i) ∂(plNVμ.map F) = 0 := by
        rw [integral_map hFm.aemeasurable hgm.aestronglyMeasurable]
        show ∫ ω, a * plNVsign (ω i.val 0) + b * plNVsign (ω i.val 1) ∂plNVμ = 0
        rw [integral_add (plNV_integrable_sign a i.val 0) (plNV_integrable_sign b i.val 1),
          plNV_coord_integral i.val 0 (g := fun t => a * plNVsign t) (by fun_prop),
          plNV_coord_integral i.val 1 (g := fun t => b * plNVsign t) (by fun_prop),
          plNV_sign_zero, plNV_sign_one]
        ring
      exact plNV_subG_mono
        (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hgm.aemeasurable hb hc)
        (plNV_param_le a b)
  first_stage_RE := by
    intro X
    exact assumption29_1_of_eq_zero plNVμ plNVp X _ fun _ => rfl
  reduced_form_RE := by
    intro X
    exact assumption29_1_of_eq_zero plNVμ plNVp X _ fun _ => by simp
  dimension_grows := tendsto_id
  sparse := by
    refine tendsto_const_nhds.congr fun n => ?_
    simp [coefficientSupport]

/-- ECON Theorem 29.5. In the non-vacuity instance every covariate has second moment `1/2`, so the
design is not the degenerate `±1` design (which has second moment `1`). -/
theorem partialLinearSample_nonvacuous_design_second_moment (n : ℕ) (j : Fin (plNVp n)) :
    ∫ ω, ((plNVx n (plNVZ 0 ω)).ofLp j) ^ 2 ∂plNVμ = 1 / 2 := by
  show ∫ ω, plNVclip (ω 0 (j.val + 2)) ^ 2 ∂plNVμ = 1 / 2
  rw [plNV_coord_integral 0 (j.val + 2) (g := fun t => plNVclip t ^ 2) (by fun_prop),
    plNV_clip_zero, plNV_clip_one]
  norm_num

end Hansen_METRICS.Ch29
