import Hansen_METRICS.Ch10.BootstrapModes
import Hansen_METRICS.Ch10.JackknifeAndBootstrapCore
import StatLean.HypothesisTesting.Bootstrap.Defs

/-!
ECON Chapter 10: Efron resampling and bootstrap convergence.

Efron's nonparametric bootstrap is modelled by the index law `ch10j_efronIndexMeasure n` on
`Fin n → Fin n` (i.i.d. uniform draws), used as the constant kernel
`Kernel.const Ω (ch10j_efronIndexMeasure n)`. The resample of a sample `y : Fin n → E` is
`fun i => y (ι i)`.

(1) Results 10.9-10.11: the law of the resample is `P_n^{⊗n}`, and the exact conditional moments
  of one bootstrap draw and of the bootstrap mean (including (10.14)).
(2) Theorems 10.1-10.3 and 10.5: `p → p*`, the bootstrap weak law, and the bootstrap continuous
  mapping theorems, stated with the modes of `Hansen_METRICS.Ch10.BootstrapModes`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Hansen_METRICS.Ch10

/-! ### Efron resampling: definitions and basic integrals -/

/-- ECON Result (10.9 sampling from the empirical distribution).
The Efron bootstrap sample `(y (ι 0), …, y (ι (n - 1)))` of the sample `y` for the index draw
`ι : Fin n → Fin n`. -/
def ch10_resample {E : Type*} {n : ℕ} (y : Fin n → E) (ι : Fin n → Fin n) : Fin n → E :=
  fun i => y (ι i)

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
Sample mean `ȳ = n⁻¹ ∑ⱼ yⱼ` of a sample `y : Fin n → E`. -/
def ch10_sampleMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ} (y : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ j, y j

/-- ECON Result (10.11 moments of the bootstrap mean).
Bootstrap sample mean `Ȳ* = n⁻¹ ∑ᵢ y (ι i)` (Definition 10.11). -/
def ch10_bootstrapMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ} (y : Fin n → E)
    (ι : Fin n → Fin n) : E :=
  ch10_sampleMean (ch10_resample y ι)

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
Sample covariance matrix with divisor `n`, `Σ̂ = n⁻¹ ∑ⱼ (yⱼ - ȳ)(yⱼ - ȳ)'`, entrywise. -/
def ch10_sampleCov {m n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    (n : ℝ)⁻¹ * ∑ j, (y j a - ch10_sampleMean y a) * (y j b - ch10_sampleMean y b)

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
`r`-th central sample moment `μ̂_r = n⁻¹ ∑ⱼ (yⱼ - ȳ)^r` of a scalar sample. -/
def ch10_sampleCentralMoment {n : ℕ} (y : Fin n → ℝ) (r : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, (y j - ch10_sampleMean y) ^ r

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
`r`-th sample cumulant `κ̂_r`: the `r`-th cumulant of the empirical distribution `P_n` of the
scalar sample. -/
def ch10_sampleCumulant {n : ℕ} (y : Fin n → ℝ) (r : ℕ) : ℝ :=
  Hansen_PSE.Common.cumulant id (StatLean.HypothesisTesting.empiricalMeasure y) r

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
Coordinates of a finite sum in `EuclideanSpace`. -/
theorem ch10_euclidean_sum_apply {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (a : Fin m) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih => simp [Finset.sum_insert hj, ih]

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
Coordinates of the sample mean: `ȳ a = n⁻¹ ∑ⱼ yⱼ a`. -/
theorem ch10_sampleMean_apply {m n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin m)) (a : Fin m) :
    ch10_sampleMean y a = (n : ℝ)⁻¹ * ∑ j, y j a := by
  simp [ch10_sampleMean, ch10_euclidean_sum_apply]

/-- ECON Result (10.9 sampling from the empirical distribution).
The uniform index law `ch10j_uniformFin n` is a finite measure for every `n`. -/
instance ch10_instIsFiniteMeasureUniformFin (n : ℕ) : IsFiniteMeasure (ch10j_uniformFin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ch10j_uniformFin 0 = 0 := by simp [ch10j_uniformFin]
    rw [h0]
    infer_instance
  · have := ch10j_isProbabilityMeasure_uniformFin hn
    infer_instance

/-- ECON Result (10.9 sampling from the empirical distribution).
Expectation under one uniform index draw: `∫ g dU = n⁻¹ • ∑ⱼ g j`. -/
theorem ch10_integral_uniformFin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (g : Fin n → F) :
    ∫ j, g j ∂(ch10j_uniformFin n) = (n : ℝ)⁻¹ • ∑ j, g j := by
  rw [ch10j_uniformFin, integral_smul_measure,
    integral_finsetSum_measure fun j _ => Integrable.of_finite, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  simp only [integral_dirac]

/-- ECON Result (10.9 sampling from the empirical distribution).
Reading the data at one uniform index draw is a draw from the empirical distribution `P_n`. -/
theorem ch10_uniformFin_map {E : Type*} [MeasurableSpace E] {n : ℕ} (y : Fin n → E) :
    (ch10j_uniformFin n).map y = StatLean.HypothesisTesting.empiricalMeasure y := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite y) hs]
  simp only [ch10j_uniformFin, StatLean.HypothesisTesting.empiricalMeasure, Measure.smul_apply,
    Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ ((measurable_of_finite y) hs), Measure.dirac_apply' _ hs]
  by_cases h : y j ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show j ∈ y ⁻¹' s from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show j ∉ y ⁻¹' s from h)]

/-- ECON Result (10.9 sampling from the empirical distribution).
Each coordinate `y (ι i)` of the Efron resample has law `P_n`. -/
theorem ch10_efron_map_coord {E : Type*} [MeasurableSpace E] {n : ℕ} (y : Fin n → E)
    (i : Fin n) :
    (ch10j_efronIndexMeasure n).map (fun ι => y (ι i)) =
      StatLean.HypothesisTesting.empiricalMeasure y := by
  have := ch10j_isProbabilityMeasure_uniformFin (Nat.succ_le_of_lt (Fin.pos i))
  have hmp := measurePreserving_eval (fun _ : Fin n => ch10j_uniformFin n) i
  rw [← ch10_uniformFin_map, ← hmp.map_eq,
    Measure.map_map (measurable_of_finite y) hmp.measurable]
  rfl

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
Bootstrap expectation of a function of one resampled index:
`E*[g(ι i)] = n⁻¹ • ∑ⱼ g j`. -/
theorem ch10_integral_efron_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (i : Fin n) (g : Fin n → F) :
    ∫ ι, g (ι i) ∂(ch10j_efronIndexMeasure n) = (n : ℝ)⁻¹ • ∑ j, g j := by
  have := ch10j_isProbabilityMeasure_uniformFin (Nat.succ_le_of_lt (Fin.pos i))
  have hmp := measurePreserving_eval (fun _ : Fin n => ch10j_uniformFin n) i
  rw [← ch10_integral_uniformFin, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable AEStronglyMeasurable.of_discrete]
  rfl

/-- ECON Result (10.11 moments of the bootstrap mean).
Two distinct resampled indices are independent:
`E*[f(ι j) g(ι k)] = E*[f(ι j)] E*[g(ι k)]` for `j ≠ k`. -/
theorem ch10_integral_efron_mul_coord {n : ℕ} (f g : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    ∫ ι, f (ι j) * g (ι k) ∂(ch10j_efronIndexMeasure n) =
      ((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i) := by
  have := ch10j_isProbabilityMeasure_uniformFin (Nat.succ_le_of_lt (Fin.pos j))
  have hind : iIndepFun (fun (i : Fin n) (ι : Fin n → Fin n) => ι i)
      (ch10j_efronIndexMeasure n) :=
    iIndepFun_pi (μ := fun _ : Fin n => ch10j_uniformFin n) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  rw [(hind.indepFun hjk).integral_fun_comp_mul_comp (measurable_pi_apply j).aemeasurable
    (measurable_pi_apply k).aemeasurable AEStronglyMeasurable.of_discrete
    AEStronglyMeasurable.of_discrete, ch10_integral_efron_coord j f,
    ch10_integral_efron_coord k g, smul_eq_mul, smul_eq_mul]

/-- ECON Result (10.11 moments of the bootstrap mean).
Second cross moment of two resampled sums:
`E*[(∑ⱼ f(ι j))(∑ₖ g(ι k))] = ∑ᵢ fᵢ gᵢ + (n - 1) (n⁻¹ ∑ f) (∑ g)`. -/
theorem ch10_integral_efron_sum_mul_sum {n : ℕ} (f g : Fin n → ℝ) :
    ∫ ι, (∑ j, f (ι j)) * (∑ k, g (ι k)) ∂(ch10j_efronIndexMeasure n) =
      ∑ i, f i * g i + ((n : ℝ) - 1) * ((n : ℝ)⁻¹ * ∑ i, f i) * ∑ i, g i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  have hterm : ∀ j k : Fin n, ∫ ι, f (ι j) * g (ι k) ∂(ch10j_efronIndexMeasure n) =
      if j = k then (n : ℝ)⁻¹ * ∑ i, f i * g i
      else ((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i) := by
    intro j k
    split_ifs with hjk
    · subst hjk
      rw [ch10_integral_efron_coord j (fun i => f i * g i), smul_eq_mul]
    · exact ch10_integral_efron_mul_coord f g hjk
  rw [Finset.sum_congr rfl fun j _ =>
    (integral_finsetSum _ fun k _ => Integrable.of_finite).trans
      (Finset.sum_congr rfl fun k _ => hterm j k)]
  have hinner : ∀ j : Fin n, (∑ k : Fin n, if j = k then (n : ℝ)⁻¹ * ∑ i, f i * g i
      else ((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i)) =
      (n : ℝ)⁻¹ * ∑ i, f i * g i + ((n : ℝ) - 1) *
        (((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i)) := by
    intro j
    have : (∑ k : Fin n, if j = k then (n : ℝ)⁻¹ * ∑ i, f i * g i
        else ((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i)) =
        ∑ k : Fin n, (((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i) +
          if j = k then (n : ℝ)⁻¹ * ∑ i, f i * g i -
            ((n : ℝ)⁻¹ * ∑ i, f i) * ((n : ℝ)⁻¹ * ∑ i, g i) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### Result 10.9 -/

/-- ECON Result (10.9 sampling from the empirical distribution).
Every index vector has bootstrap probability `n⁻ⁿ`, so `P*(S) = n⁻ⁿ · #S`. -/
theorem ch10_efron_real_eq_card {n : ℕ} (S : Set (Fin n → Fin n)) :
    (ch10j_efronIndexMeasure n).real S = ((n : ℝ)⁻¹) ^ n * (Nat.card S : ℝ) := by
  classical
  have hsing : ∀ j : Fin n, ch10j_uniformFin n {j} = (n : ℝ≥0∞)⁻¹ := by
    intro j
    simp only [ch10j_uniformFin, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      exact Set.indicator_of_notMem (by simpa using hne) _
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hpt : ∀ ι : Fin n → Fin n, ch10j_efronIndexMeasure n {ι} = ((n : ℝ≥0∞)⁻¹) ^ n := by
    intro ι
    rw [ch10j_efronIndexMeasure, Measure.pi_singleton]
    simp [hsing]
  have hS : S = ((S.toFinset : Finset (Fin n → Fin n)) : Set (Fin n → Fin n)) := by simp
  rw [measureReal_def]
  conv_lhs => rw [hS]
  rw [← sum_measure_singleton]
  simp only [hpt, Finset.sum_const, nsmul_eq_mul]
  rw [Nat.card_eq_card_toFinset S]
  simp [ENNReal.toReal_inv, mul_comm]

/-- ECON Result (10.9 sampling from the empirical distribution).
Sampling with replacement from the data is sampling from the EDF. Conditionally on the sample
`y`: (i) each resampled observation `y (ι i)` has law `P_n`, (ii) the resample
`(y (ι 0), …, y (ι (n-1)))` has law `P_n^{⊗n}`, (iii) for every measurable statistic `T`, the
bootstrap statistic `T(Y*)` has the ideal bootstrap distribution `G_n(·, F_n)`, the image of
`P_n^{⊗n}` under `T` (10.9), and (iv) explicitly, `P*(T(Y*) ∈ A) = n⁻ⁿ · #{ι | T(y ∘ ι) ∈ A}`. -/
theorem result_10_9_sampling_empirical_distribution {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] {n : ℕ} (y : Fin n → E) :
    (∀ i : Fin n, (ch10j_efronIndexMeasure n).map (fun ι => y (ι i)) =
      StatLean.HypothesisTesting.empiricalMeasure y) ∧
    (ch10j_efronIndexMeasure n).map (ch10_resample y) =
      Measure.pi (fun _ : Fin n => StatLean.HypothesisTesting.empiricalMeasure y) ∧
    (∀ T : (Fin n → E) → F, Measurable T →
      (ch10j_efronIndexMeasure n).map (fun ι => T (ch10_resample y ι)) =
        (Measure.pi fun _ : Fin n => StatLean.HypothesisTesting.empiricalMeasure y).map T) ∧
    (∀ (T : (Fin n → E) → F) (A : Set F),
      (ch10j_efronIndexMeasure n).real {ι | T (ch10_resample y ι) ∈ A} =
        ((n : ℝ)⁻¹) ^ n * (Nat.card {ι : Fin n → Fin n // T (ch10_resample y ι) ∈ A} : ℝ)) := by
  have hpi : (ch10j_efronIndexMeasure n).map (ch10_resample y) =
      Measure.pi (fun _ : Fin n => StatLean.HypothesisTesting.empiricalMeasure y) := by
    rw [ch10j_efronIndexMeasure,
      show ch10_resample y = fun (ι : Fin n → Fin n) (i : Fin n) => y (ι i) from rfl,
      Measure.pi_map_pi (fun _ => (measurable_of_finite y).aemeasurable)]
    simp only [ch10_uniformFin_map]
  refine ⟨fun i => ch10_efron_map_coord y i, hpi, fun T hT => ?_, fun T A => ?_⟩
  · rw [← hpi, Measure.map_map hT (measurable_of_finite _)]
    rfl
  · rw [ch10_efron_real_eq_card]
    rfl

/-! ### Result 10.10 -/

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
On a finite probability space every random variable has an everywhere finite moment generating
function, so `0` lies in the interior of its domain. -/
theorem ch10_zero_mem_interior_integrableExpSet {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (X : α → ℝ) :
    0 ∈ interior (integrableExpSet X μ) := by
  have : integrableExpSet X μ = Set.univ :=
    Set.eq_univ_of_forall fun _ => Integrable.of_finite
  rw [this, interior_univ]
  exact Set.mem_univ _

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
The cumulants of one resampled observation `z (ι i)` are the sample cumulants `κ̂_r`. -/
theorem ch10_cumulant_efron_coord {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (r : ℕ) :
    Hansen_PSE.Common.cumulant (fun ι : Fin n → Fin n => z (ι i)) (ch10j_efronIndexMeasure n) r =
      ch10_sampleCumulant z r := by
  have hmgf : mgf (fun ι : Fin n → Fin n => z (ι i)) (ch10j_efronIndexMeasure n) =
      mgf id (StatLean.HypothesisTesting.empiricalMeasure z) := by
    funext t
    simp only [mgf]
    rw [← ch10_efron_map_coord z i, integral_map (measurable_of_finite _).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Real.exp (t * id x)).aestronglyMeasurable]
    rfl
  unfold Hansen_PSE.Common.cumulant ch10_sampleCumulant Hansen_PSE.Common.cumulant cgf
  rw [hmgf]

/-- ECON Result (10.10 conditional moments of a bootstrap draw).
Conditionally on the data, one bootstrap draw `Y* = y (ι i)` has:
(i) mean `E*[Y*] = ȳ` (vector data in any Banach space),
(ii) covariance `Σ̂` (divisor `n`), `E*[(Y*-ȳ)_a (Y*-ȳ)_b] = Σ̂_ab = E*[Y*_a Y*_b] - ȳ_a ȳ_b`,
and, for scalar data,
(iii) `r`-th moment `E*[Y*^r] = n⁻¹ ∑ yⱼ^r` and `r`-th central moment `μ̂_r`,
(iv) `r`-th cumulant `κ*_r = κ̂_r`, the `r`-th sample cumulant,
(v) the sample cumulants in terms of the central sample moments:
`κ̂₁ = ȳ`, `κ̂₂ = μ̂₂`, `κ̂₃ = μ̂₃`, `κ̂₄ = μ̂₄ - 3μ̂₂²`, `κ̂₅ = μ̂₅ - 10μ̂₃μ̂₂`,
`κ̂₆ = μ̂₆ - 15μ̂₄μ̂₂ - 10μ̂₃² + 30μ̂₂³`. -/
theorem result_10_10_conditional_moments_bootstrap_draw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m n : ℕ} (i : Fin n) (y : Fin n → E)
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → ℝ) :
    ∫ ι, y (ι i) ∂(ch10j_efronIndexMeasure n) = ch10_sampleMean y ∧
    (∀ a b : Fin m,
      ∫ ι, (x (ι i) a - ch10_sampleMean x a) * (x (ι i) b - ch10_sampleMean x b)
          ∂(ch10j_efronIndexMeasure n) = ch10_sampleCov x a b ∧
      ∫ ι, x (ι i) a * x (ι i) b ∂(ch10j_efronIndexMeasure n) -
          ch10_sampleMean x a * ch10_sampleMean x b = ch10_sampleCov x a b) ∧
    (∀ r : ℕ,
      ∫ ι, z (ι i) ^ r ∂(ch10j_efronIndexMeasure n) = (n : ℝ)⁻¹ * ∑ j, z j ^ r ∧
      ∫ ι, (z (ι i) - ch10_sampleMean z) ^ r ∂(ch10j_efronIndexMeasure n) =
        ch10_sampleCentralMoment z r ∧
      Hansen_PSE.Common.cumulant (fun ι : Fin n → Fin n => z (ι i))
        (ch10j_efronIndexMeasure n) r = ch10_sampleCumulant z r) ∧
    (ch10_sampleCumulant z 1 = ch10_sampleMean z ∧
      ch10_sampleCumulant z 2 = ch10_sampleCentralMoment z 2 ∧
      ch10_sampleCumulant z 3 = ch10_sampleCentralMoment z 3 ∧
      ch10_sampleCumulant z 4 =
        ch10_sampleCentralMoment z 4 - 3 * ch10_sampleCentralMoment z 2 ^ 2 ∧
      ch10_sampleCumulant z 5 = ch10_sampleCentralMoment z 5 -
        10 * ch10_sampleCentralMoment z 3 * ch10_sampleCentralMoment z 2 ∧
      ch10_sampleCumulant z 6 = ch10_sampleCentralMoment z 6 -
        15 * ch10_sampleCentralMoment z 4 * ch10_sampleCentralMoment z 2 -
        10 * ch10_sampleCentralMoment z 3 ^ 2 + 30 * ch10_sampleCentralMoment z 2 ^ 3) := by
  have hn : 0 < n := Fin.pos i
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨?_, fun a b => ⟨?_, ?_⟩, fun r => ⟨?_, ?_, ch10_cumulant_efron_coord z i r⟩, ?_⟩
  · rw [ch10_integral_efron_coord i y]
    rfl
  · rw [ch10_integral_efron_coord i
      (fun j => (x j a - ch10_sampleMean x a) * (x j b - ch10_sampleMean x b)), smul_eq_mul]
    rfl
  · rw [ch10_integral_efron_coord i (fun j => x j a * x j b), smul_eq_mul]
    simp only [ch10_sampleCov, Matrix.of_apply, ch10_sampleMean_apply]
    set ca := (n : ℝ)⁻¹ * ∑ j, x j a
    set cb := (n : ℝ)⁻¹ * ∑ j, x j b
    have hsa : ∑ j, x j a = n * ca := by simp only [ca]; field_simp
    have hsb : ∑ j, x j b = n * cb := by simp only [cb]; field_simp
    have e : ∀ j, (x j a - ca) * (x j b - cb) = x j a * x j b - ca * x j b - cb * x j a +
        ca * cb := fun j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsa, hsb]
    field_simp
    ring
  · rw [ch10_integral_efron_coord i (fun j => z j ^ r), smul_eq_mul]
  · rw [ch10_integral_efron_coord i (fun j => (z j - ch10_sampleMean z) ^ r), smul_eq_mul]
    rfl
  · -- explicit sample cumulants, through the cumulants of one bootstrap draw
    set X : (Fin n → Fin n) → ℝ := fun ι => z (ι i) with hX
    have h0 := ch10_zero_mem_interior_integrableExpSet (ch10j_efronIndexMeasure n) X
    have hmean : ∫ ι, X ι ∂(ch10j_efronIndexMeasure n) = ch10_sampleMean z := by
      rw [hX, ch10_integral_efron_coord i z]
      rfl
    have hcm : ∀ k : ℕ, centralMoment X k (ch10j_efronIndexMeasure n) =
        ch10_sampleCentralMoment z k := by
      intro k
      simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmean]
      rw [hX, ch10_integral_efron_coord i (fun j => (z j - ch10_sampleMean z) ^ k), smul_eq_mul]
      rfl
    have hvar : variance X (ch10j_efronIndexMeasure n) = ch10_sampleCentralMoment z 2 := by
      rw [← centralMoment_two_eq_variance (measurable_of_finite X).aemeasurable, hcm]
    have hk : ∀ r, ch10_sampleCumulant z r =
        Hansen_PSE.Common.cumulant X (ch10j_efronIndexMeasure n) r :=
      fun r => (ch10_cumulant_efron_coord z i r).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk, Hansen_PSE.Common.cumulant_one h0, hmean]
    · rw [hk, Hansen_PSE.Common.cumulant_two h0, hvar]
    · rw [hk, Hansen_PSE.Common.cumulant_three h0, hcm]
    · rw [hk, Hansen_PSE.Common.cumulant_four h0, hcm, hvar]
    · rw [hk, Hansen_PSE.Common.cumulant_five h0, hcm, hcm, hvar]
    · rw [hk, Hansen_PSE.Common.cumulant_six h0, hcm, hcm, hcm, hvar]

/-! ### Result 10.11 -/

/-- ECON Result (10.11 moments of the bootstrap mean).
Conditional mean of the bootstrap mean: `E*[Ȳ*] = ȳ`. -/
theorem ch10_integral_bootstrapMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (y : Fin n → E) :
    ∫ ι, ch10_bootstrapMean y ι ∂(ch10j_efronIndexMeasure n) = ch10_sampleMean y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ch10_bootstrapMean, ch10_sampleMean]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [ch10_bootstrapMean, ch10_sampleMean, ch10_resample]
  rw [integral_smul, integral_finsetSum _ fun j _ => Integrable.of_finite]
  simp only [fun j => ch10_integral_efron_coord j y, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- ECON Result (10.11 moments of the bootstrap mean).
Conditional covariance of the bootstrap mean: `E*[(Ȳ* - ȳ)_a (Ȳ* - ȳ)_b] = Σ̂_ab / n`. -/
theorem ch10_integral_bootstrapMean_cov {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (a b : Fin m) :
    ∫ ι, (ch10_bootstrapMean x ι a - ch10_sampleMean x a) *
        (ch10_bootstrapMean x ι b - ch10_sampleMean x b) ∂(ch10j_efronIndexMeasure n) =
      (n : ℝ)⁻¹ * ch10_sampleCov x a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ch10_bootstrapMean, ch10_sampleMean, ch10_sampleCov]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ca := ch10_sampleMean x a
  set cb := ch10_sampleMean x b
  have hfun : (fun ι : Fin n → Fin n => (ch10_bootstrapMean x ι a - ca) *
      (ch10_bootstrapMean x ι b - cb)) = fun ι => (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
      ((∑ j, (fun i => x i a - ca) (ι j)) * (∑ k, (fun i => x i b - cb) (ι k))) := by
    funext ι
    simp only [ch10_bootstrapMean, ch10_resample, ch10_sampleMean_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [hfun, integral_const_mul,
    ch10_integral_efron_sum_mul_sum (fun i => x i a - ca) (fun i => x i b - cb)]
  have hsa : ∑ i, (x i a - ca) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ca, ch10_sampleMean_apply]
    field_simp
    ring
  rw [hsa]
  simp only [ch10_sampleCov, Matrix.of_apply, mul_zero, zero_mul, add_zero]
  ring

/-- ECON Result (10.11 moments of the bootstrap mean).
Cumulants are additive over finite independent families on a finite probability space. -/
theorem ch10_cumulant_finset_sum {α ι : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ] {X : ι → α → ℝ}
    (hind : iIndepFun X μ) (r : ℕ) (s : Finset ι) :
    Hansen_PSE.Common.cumulant (∑ j ∈ s, X j) μ r =
      ∑ j ∈ s, Hansen_PSE.Common.cumulant (X j) μ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hc : cgf (0 : α → ℝ) μ = 0 := by
      funext t
      simp [cgf, mgf]
    simp [Hansen_PSE.Common.cumulant, hc]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hi : IndepFun (X a) (∑ j ∈ s, X j) μ :=
      (hind.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _) ha).symm
    exact Hansen_PSE.Common.cumulant_add_of_indepFun hi
      (ch10_zero_mem_interior_integrableExpSet μ _)
      (ch10_zero_mem_interior_integrableExpSet μ _) r

/-- ECON Result (10.11 moments of the bootstrap mean).
Cumulants of the normalized bootstrap mean `Z* = √n (Ȳ* - ȳ)`:
`κ_r(Z*) = n · (√n)⁻ʳ · κ̂_r = n^{1 - r/2} κ̂_r` for `r ≥ 2`. -/
theorem ch10_cumulant_normalized_bootstrapMean {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) {r : ℕ}
    (hr : 2 ≤ r) :
    Hansen_PSE.Common.cumulant
        (fun ι => Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z))
        (ch10j_efronIndexMeasure n) r =
      n * (Real.sqrt n)⁻¹ ^ r * ch10_sampleCumulant z r := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  let W : Fin n → (Fin n → Fin n) → ℝ := fun j ι =>
    (Real.sqrt n)⁻¹ * (z (ι j) + -ch10_sampleMean z)
  have hfun : (fun ι => Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) =
      ∑ j, W j := by
    funext ι
    simp only [Finset.sum_apply, W, ch10_bootstrapMean, ch10_resample, ch10_sampleMean,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [hs2]
    ring
  have := ch10j_isProbabilityMeasure_uniformFin hn
  have hind : iIndepFun W (ch10j_efronIndexMeasure n) :=
    iIndepFun_pi (μ := fun _ : Fin n => ch10j_uniformFin n)
      (X := fun _ i => (Real.sqrt n)⁻¹ * (z i + -ch10_sampleMean z))
      (fun _ => (measurable_of_finite _).aemeasurable)
  rw [hfun, ch10_cumulant_finset_sum hind r Finset.univ]
  have hW : ∀ j, Hansen_PSE.Common.cumulant (W j) (ch10j_efronIndexMeasure n) r =
      (Real.sqrt n)⁻¹ ^ r * ch10_sampleCumulant z r := by
    intro j
    rw [show W j = fun ι => (Real.sqrt n)⁻¹ * (fun ι => z (ι j) + -ch10_sampleMean z) ι
        from rfl,
      Hansen_PSE.Common.cumulant_const_mul (ch10_zero_mem_interior_integrableExpSet _ _),
      Hansen_PSE.Common.cumulant_add_const_of_two_le
        (ch10_zero_mem_interior_integrableExpSet _ _) _ hr, ch10_cumulant_efron_coord]
  simp only [hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- ECON Result (10.11 moments of the bootstrap mean).
Conditionally on the data:
(i) `E*[Ȳ*] = ȳ` (vector data in any Banach space),
(ii) `var*[Ȳ*] = Σ̂ / n` entrywise, for data in `ℝ^m`,
and, for scalar data with `n ≥ 1`, writing `Z* = √n (Ȳ* - ȳ)` and `κ̂_r` for the sample
cumulants,
(iii) `var*[Ȳ*] = σ̂² / n` with `σ̂² = μ̂₂`, and `E*[Z*²] = κ̂₂`,
(iv) the exact moments (10.14), with every cumulant hatted (the printed `κ₂` in the sixth moment
is read `κ̂₂`): `E*[Z*³] = κ̂₃ / √n`, `E*[Z*⁴] = κ̂₄ / n + 3κ̂₂²`,
`E*[Z*⁵] = κ̂₅ / n^{3/2} + 10κ̂₃κ̂₂ / √n`,
`E*[Z*⁶] = κ̂₆ / n² + (15κ̂₄κ̂₂ + 10κ̂₃²) / n + 15κ̂₂³`. -/
theorem result_10_11_moments_bootstrap_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m n : ℕ} (y : Fin n → E) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (z : Fin n → ℝ) :
    ∫ ι, ch10_bootstrapMean y ι ∂(ch10j_efronIndexMeasure n) = ch10_sampleMean y ∧
    (∀ a b : Fin m,
      ∫ ι, (ch10_bootstrapMean x ι a - ch10_sampleMean x a) *
          (ch10_bootstrapMean x ι b - ch10_sampleMean x b) ∂(ch10j_efronIndexMeasure n) =
        (n : ℝ)⁻¹ * ch10_sampleCov x a b) ∧
    (0 < n →
      ∫ ι, (ch10_bootstrapMean z ι - ch10_sampleMean z) ^ 2 ∂(ch10j_efronIndexMeasure n) =
        ch10_sampleCentralMoment z 2 / n ∧
      ∫ ι, (Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) ^ 2
          ∂(ch10j_efronIndexMeasure n) = ch10_sampleCumulant z 2 ∧
      ∫ ι, (Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) ^ 3
          ∂(ch10j_efronIndexMeasure n) = ch10_sampleCumulant z 3 / Real.sqrt n ∧
      ∫ ι, (Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) ^ 4
          ∂(ch10j_efronIndexMeasure n) =
        ch10_sampleCumulant z 4 / n + 3 * ch10_sampleCumulant z 2 ^ 2 ∧
      ∫ ι, (Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) ^ 5
          ∂(ch10j_efronIndexMeasure n) =
        ch10_sampleCumulant z 5 / (n : ℝ) ^ ((3 : ℝ) / 2) +
          10 * ch10_sampleCumulant z 3 * ch10_sampleCumulant z 2 / Real.sqrt n ∧
      ∫ ι, (Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) ^ 6
          ∂(ch10j_efronIndexMeasure n) =
        ch10_sampleCumulant z 6 / (n : ℝ) ^ 2 +
          (15 * ch10_sampleCumulant z 4 * ch10_sampleCumulant z 2 +
            10 * ch10_sampleCumulant z 3 ^ 2) / n + 15 * ch10_sampleCumulant z 2 ^ 3) := by
  refine ⟨ch10_integral_bootstrapMean y, ch10_integral_bootstrapMean_cov x, fun hn => ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  set Zs : (Fin n → Fin n) → ℝ := fun ι =>
    Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z) with hZs
  have h0 := ch10_zero_mem_interior_integrableExpSet (ch10j_efronIndexMeasure n) Zs
  have hmean : ∫ ι, Zs ι ∂(ch10j_efronIndexMeasure n) = 0 := by
    rw [hZs, integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      ch10_integral_bootstrapMean, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hcm : ∀ k : ℕ, centralMoment Zs k (ch10j_efronIndexMeasure n) =
      ∫ ι, Zs ι ^ k ∂(ch10j_efronIndexMeasure n) := by
    intro k
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmean, sub_zero]
  have hvar : variance Zs (ch10j_efronIndexMeasure n) = ch10_sampleCumulant z 2 := by
    rw [← Hansen_PSE.Common.cumulant_two h0, ch10_cumulant_normalized_bootstrapMean hn z le_rfl]
    field_simp
    rw [hs2]
  have h2 : ∫ ι, Zs ι ^ 2 ∂(ch10j_efronIndexMeasure n) = ch10_sampleCumulant z 2 := by
    rw [← hcm, centralMoment_two_eq_variance (measurable_of_finite Zs).aemeasurable, hvar]
  have k3 := ch10_cumulant_normalized_bootstrapMean hn z (by norm_num : 2 ≤ 3)
  have k4 := ch10_cumulant_normalized_bootstrapMean hn z (by norm_num : 2 ≤ 4)
  have k5 := ch10_cumulant_normalized_bootstrapMean hn z (by norm_num : 2 ≤ 5)
  have k6 := ch10_cumulant_normalized_bootstrapMean hn z (by norm_num : 2 ≤ 6)
  have c3 := Hansen_PSE.Common.cumulant_three h0
  have c4 := Hansen_PSE.Common.cumulant_four h0
  have c5 := Hansen_PSE.Common.cumulant_five h0
  have c6 := Hansen_PSE.Common.cumulant_six h0
  simp only [hcm, hvar] at c3 c4 c5 c6
  change Hansen_PSE.Common.cumulant Zs _ 3 = _ at k3
  change Hansen_PSE.Common.cumulant Zs _ 4 = _ at k4
  change Hansen_PSE.Common.cumulant Zs _ 5 = _ at k5
  change Hansen_PSE.Common.cumulant Zs _ 6 = _ at k6
  rw [k3] at c3
  rw [k4] at c4
  rw [k5] at c5
  rw [k6] at c6
  have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have h3 : ∫ ι, Zs ι ^ 3 ∂(ch10j_efronIndexMeasure n) =
      n * (Real.sqrt n)⁻¹ ^ 3 * ch10_sampleCumulant z 3 := c3.symm
  have h4 : ∫ ι, Zs ι ^ 4 ∂(ch10j_efronIndexMeasure n) =
      n * (Real.sqrt n)⁻¹ ^ 4 * ch10_sampleCumulant z 4 + 3 * ch10_sampleCumulant z 2 ^ 2 := by
    linarith
  refine ⟨?_, h2, ?_, ?_, ?_, ?_⟩
  · have hsq : ∀ ι, (ch10_bootstrapMean z ι - ch10_sampleMean z) ^ 2 = (n : ℝ)⁻¹ * Zs ι ^ 2 := by
      intro ι
      simp only [hZs, mul_pow, hs2]
      field_simp
    simp only [hsq]
    rw [integral_const_mul, h2]
    -- κ̂₂ = μ̂₂
    have hk2 : ch10_sampleCumulant z 2 = ch10_sampleCentralMoment z 2 :=
      ((result_10_10_conditional_moments_bootstrap_draw (E := ℝ) (m := 0) ⟨0, hn⟩ z
        (fun _ => 0) z).2.2.2).2.1
    rw [hk2, div_eq_inv_mul]
  · rw [h3]
    generalize Real.sqrt (n : ℝ) = s at hs hs2 ⊢
    rw [← hs2]
    field_simp
  · rw [h4]
    generalize Real.sqrt (n : ℝ) = s at hs hs2 ⊢
    rw [← hs2]
    field_simp
  · have : ∫ ι, Zs ι ^ 5 ∂(ch10j_efronIndexMeasure n) =
        n * (Real.sqrt n)⁻¹ ^ 5 * ch10_sampleCumulant z 5 +
          10 * (n * (Real.sqrt n)⁻¹ ^ 3 * ch10_sampleCumulant z 3) * ch10_sampleCumulant z 2 := by
      rw [← h3]
      linarith
    rw [this, h32]
    generalize Real.sqrt (n : ℝ) = s at hs hs2 ⊢
    rw [← hs2]
    field_simp
  · have : ∫ ι, Zs ι ^ 6 ∂(ch10j_efronIndexMeasure n) =
        n * (Real.sqrt n)⁻¹ ^ 6 * ch10_sampleCumulant z 6 +
          15 * (n * (Real.sqrt n)⁻¹ ^ 4 * ch10_sampleCumulant z 4 +
            3 * ch10_sampleCumulant z 2 ^ 2) * ch10_sampleCumulant z 2 +
          10 * (n * (Real.sqrt n)⁻¹ ^ 3 * ch10_sampleCumulant z 3) ^ 2 -
          30 * ch10_sampleCumulant z 2 ^ 3 := by
      rw [← h3, ← h4]
      linarith
    rw [this]
    generalize Real.sqrt (n : ℝ) = s at hs hs2 ⊢
    rw [← hs2]
    field_simp
    ring

/-! ### Convergence in probability: general lemmas -/

/-- ECON Theorem 10.3.
Domination for convergence in probability to zero: if `0 ≤ f i x ≤ g i x` and `g → 0` in
measure, then `f → 0` in measure. -/
theorem ch10_tendstoInMeasure_zero_of_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} {f g : ι → α → ℝ} (hg : TendstoInMeasure μ g l (fun _ => 0))
    (hf0 : ∀ i x, 0 ≤ f i x) (hfg : ∀ i x, f i x ≤ g i x) :
    TendstoInMeasure μ f l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => bot_le) fun i => measure_mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hx ⊢
  rw [abs_of_nonneg (hf0 i x)] at hx
  exact hx.trans ((hfg i x).trans (le_abs_self _))

/-- ECON Theorem 10.2.
The sum of two nonnegative sequences converging to zero in measure converges to zero in
measure. -/
theorem ch10_tendstoInMeasure_zero_add {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} {f g : ι → α → ℝ} (hf : TendstoInMeasure μ f l (fun _ => 0))
    (hg : TendstoInMeasure μ g l (fun _ => 0)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hg0 : ∀ i x, 0 ≤ g i x) :
    TendstoInMeasure μ (fun i x => f i x + g i x) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have h12 := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12
    (fun _ => bot_le) fun i => (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hx ⊢
  rw [abs_of_nonneg (add_nonneg (hf0 i x) (hg0 i x))] at hx
  rw [abs_of_nonneg (hf0 i x), abs_of_nonneg (hg0 i x)]
  by_contra hcon
  push Not at hcon
  linarith [hcon.1, hcon.2]

/-- ECON Theorem 10.2.
Bootstrap convergence in probability is preserved by sums: `A →p* a` and `B →p* b` give
`A + B →p* a + b`. -/
theorem ch10_tendstoInProbStar_add {Ω E : Type*} {Ωs : ℕ → Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableSpace (Ωs n)] [SeminormedAddCommGroup E] {P : Measure Ω}
    {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsFiniteKernel (κ n)] {A B : ∀ n, Ω → Ωs n → E}
    {a b : Ω → E} (hA : TendstoInProbStar P κ A a) (hB : TendstoInProbStar P κ B b) :
    TendstoInProbStar P κ (fun n ω ωs => A n ω ωs + B n ω ωs) (fun ω => a ω + b ω) := by
  intro ε hε
  refine ch10_tendstoInMeasure_zero_of_le
    (ch10_tendstoInMeasure_zero_add (hA (ε / 2) (half_pos hε)) (hB (ε / 2) (half_pos hε))
      (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg))
    (fun _ _ => measureReal_nonneg) fun n ω => ?_
  refine (measureReal_mono (s₂ := {ωs | ε / 2 < dist (A n ω ωs) (a ω)} ∪
    {ωs | ε / 2 < dist (B n ω ωs) (b ω)}) (fun ωs hωs => ?_)).trans
    (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hωs ⊢
  by_contra hcon
  push Not at hcon
  have := dist_add_add_le (A n ω ωs) (B n ω ωs) (a ω) (b ω)
  linarith [hcon.1, hcon.2]

/-! ### Theorem 10.1 -/

/-- ECON Theorem 10.1.
If `Z_n →p Z` then `Z_n →p* Z`: a data statistic converging in probability converges in
bootstrap probability, for every bootstrap kernel family `κ` (the event `‖Z_n - Z‖ > ε` does
not depend on the resample, so its bootstrap probability is `0` or the kernel mass of the whole
space). -/
theorem theorem_10_1 {Ω E : Type*} {Ωs : ℕ → Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableSpace (Ωs n)] [PseudoMetricSpace E] {P : Measure Ω}
    {κ : ∀ n, Kernel Ω (Ωs n)} {Zn : ℕ → Ω → E} {Z : Ω → E}
    (h : TendstoInMeasure P Zn atTop Z) :
    TendstoInProbStar P κ (fun n ω _ => Zn n ω) Z := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hempty : {_x : Ωs n | ε < dist (Zn n ω) (Z ω)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx => (not_lt.mpr hlt.le) hx
  rw [hempty, measureReal_empty, dist_self] at hω
  linarith

/-- ECON Theorem 10.1.
`Z_n →p Z` gives `Z_n →p* Z` when the bootstrap probability is the conditional probability given
an arbitrary sub-σ-algebra `F n` (for instance `σ(Y₁, …, Yₙ)`), so that `Z_n` and `Z` need not be
`F n`-measurable: `P(‖Z_n − Z‖ > ε | F n) → 0` in probability, by the conditional Jensen bound
`E|P(A | F n)| ≤ P(A)` and Markov's inequality. -/
theorem theorem_10_1_condExp {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    (F : ℕ → MeasurableSpace Ω) {Zn : ℕ → Ω → E} {Z : Ω → E}
    (hZn : ∀ n, Measurable (Zn n)) (hZ : Measurable Z)
    (h : TendstoInMeasure P Zn atTop Z) {ε : ℝ} (hε : 0 < ε) :
    TendstoInMeasure P
      (fun n => P[{ω | ε < dist (Zn n ω) (Z ω)}.indicator (fun _ => (1 : ℝ)) | F n]) atTop
      (fun _ => 0) := by
  have hset : ∀ n, MeasurableSet {ω | ε < dist (Zn n ω) (Z ω)} := fun n =>
    measurableSet_lt measurable_const ((hZn n).dist hZ)
  have hP : Tendsto (fun n => P {ω | ε < dist (Zn n ω) (Z ω)}) atTop (𝓝 0) := by
    have := tendstoInMeasure_iff_dist.mp h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun _ => bot_le) fun n => measure_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.le
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun n => ?_
  have h0 : (P[{ω | ε < dist (Zn n ω) (Z ω)}.indicator (fun _ => (1 : ℝ)) | F n] -
      fun _ => (0 : ℝ)) =
      P[{ω | ε < dist (Zn n ω) (Z ω)}.indicator (fun _ => (1 : ℝ)) | F n] := by
    funext ω
    simp
  rw [h0]
  refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_const (hset n).nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
  simp

/-! ### Theorem 10.3 -/

/-- ECON Theorem 10.3.
Bootstrap continuous mapping theorem: if `Z_n* →p* c` and `g` is continuous at `c`, then
`g(Z_n*) →p* g(c)`. -/
theorem theorem_10_3 {Ω E F : Type*} {Ωs : ℕ → Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableSpace (Ωs n)] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsFiniteKernel (κ n)]
    {Zs : ∀ n, Ω → Ωs n → E} {c : E} {g : E → F}
    (hZ : TendstoInProbStar P κ Zs (fun _ => c)) (hg : ContinuousAt g c) :
    TendstoInProbStar P κ (fun n ω ωs => g (Zs n ω ωs)) (fun _ => g c) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ch10_tendstoInMeasure_zero_of_le (hZ (δ / 2) (half_pos hδ))
    (fun _ _ => measureReal_nonneg) fun n ω => measureReal_mono fun ωs hωs => ?_
  simp only [Set.mem_ofPred_eq] at hωs ⊢
  by_contra hle
  push Not at hle
  have := hδg (lt_of_le_of_lt hle (half_lt_self hδ))
  linarith

/-! ### Definition 10.1 on the joint space -/

/-- ECON Theorem 10.1.
`p*`-convergence is unconditional convergence in probability on the joint space: for jointly
measurable bootstrap statistics, `Z_n* →p* Z` if and only if, for every `ε > 0`,
`(P ⊗ κ_n)(‖Z_n* - Z‖ > ε) → 0`. The proof uses the tower identity
`(P ⊗ κ_n)(A) = ∫ κ_n ω A_ω dP`, bounded convergence and Markov's inequality. -/
theorem ch10_tendstoInProbStar_iff_compProd {Ω E : Type*} {Ωs : ℕ → Type*}
    [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ωs n)] [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)] {Zs : ∀ n, Ω → Ωs n → E}
    {Z : Ω → E} (hZs : ∀ n, Measurable fun p : Ω × Ωs n => Zs n p.1 p.2) (hZ : Measurable Z) :
    TendstoInProbStar P κ Zs Z ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (P ⊗ₘ κ n) {p | ε < dist (Zs n p.1 p.2) (Z p.1)}) atTop (𝓝 0) := by
  have hA : ∀ (ε : ℝ) n, MeasurableSet {p : Ω × Ωs n | ε < dist (Zs n p.1 p.2) (Z p.1)} :=
    fun ε n => measurableSet_lt measurable_const ((hZs n).dist (hZ.comp measurable_fst))
  have hU : ∀ (ε : ℝ) n, Measurable fun ω => κ n ω {ωs | ε < dist (Zs n ω ωs) (Z ω)} :=
    fun ε n => Kernel.measurable_kernel_prodMk_left (hA ε n)
  have hcp : ∀ (ε : ℝ) n, (P ⊗ₘ κ n) {p | ε < dist (Zs n p.1 p.2) (Z p.1)} =
      ∫⁻ ω, κ n ω {ωs | ε < dist (Zs n ω ωs) (Z ω)} ∂P :=
    fun ε n => Measure.compProd_apply (hA ε n)
  constructor
  · intro h ε hε
    simp only [hcp ε]
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    rcases eq_or_ne e ⊤ with rfl | hetop
    · exact Eventually.of_forall fun _ => le_top
    set r : ℝ := e.toReal / 2 with hr
    have hr0 : 0 < r := half_pos (ENNReal.toReal_pos he.ne' hetop)
    have h1 := (tendstoInMeasure_iff_dist.mp (h ε hε)) r hr0
    have h2 := (ENNReal.tendsto_nhds_zero.mp h1) (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr0)
    filter_upwards [h2] with n hn
    set S : Set Ω := {ω | r ≤ dist ((κ n ω).real {ωs | ε < dist (Zs n ω ωs) (Z ω)}) 0}
      with hSdef
    have hSm : MeasurableSet S :=
      measurableSet_le measurable_const ((hU ε n).ennreal_toReal.dist measurable_const)
    have hpt : ∀ ω, κ n ω {ωs | ε < dist (Zs n ω ωs) (Z ω)} ≤
        ENNReal.ofReal r + S.indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        exact le_add_left prob_le_one
      · rw [Set.indicator_of_notMem hω, add_zero]
        simp only [hSdef, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg measureReal_nonneg, not_le] at hω
        rw [← ENNReal.ofReal_toReal (measure_ne_top (κ n ω) _)]
        exact ENNReal.ofReal_le_ofReal hω.le
    calc ∫⁻ ω, κ n ω {ωs | ε < dist (Zs n ω ωs) (Z ω)} ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal r + S.indicator 1 ω) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal r + P S := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hSm]
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by gcongr
      _ = e := by
        rw [← ENNReal.ofReal_add hr0.le hr0.le, hr, add_halves, ENNReal.ofReal_toReal hetop]
  · intro h ε hε
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    have hη' : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
    have hlim : Tendsto (fun n => (P ⊗ₘ κ n) {p | ε < dist (Zs n p.1 p.2) (Z p.1)} /
        ENNReal.ofReal η) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.div_const (h ε hε) (Or.inr hη')
      rwa [ENNReal.zero_div] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans
      ((meas_ge_le_lintegral_div (hU ε n).aemeasurable hη' ENNReal.ofReal_ne_top).trans ?_)
    · simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        at hω ⊢
      exact ENNReal.ofReal_le_of_le_toReal hω
    · rw [hcp ε n]

/-! ### Theorem 10.2 -/

/-- ECON Theorem 10.2.
Conditional Chebyshev bound for the bootstrap mean of a sample in `ℝ^m`:
`E*‖Ȳ* - ȳ‖² = tr(Σ̂)/n ≤ n⁻² ∑ⱼ ‖yⱼ‖²`. -/
theorem ch10_integral_norm_sq_bootstrapMean_sub_le {m n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∫ ι, ‖ch10_bootstrapMean x ι - ch10_sampleMean x‖ ^ 2 ∂(ch10j_efronIndexMeasure n) ≤
      ((n : ℝ) ^ 2)⁻¹ * ∑ j, ‖x j‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
  have hterm : ∀ a : Fin m, ∫ ι, (ch10_bootstrapMean x ι - ch10_sampleMean x) a ^ 2
      ∂(ch10j_efronIndexMeasure n) = (n : ℝ)⁻¹ * ch10_sampleCov x a a := by
    intro a
    rw [← ch10_integral_bootstrapMean_cov x a a]
    congr 1
    funext ι
    simp [sq]
  have hcov : ∀ a : Fin m, ch10_sampleCov x a a ≤ (n : ℝ)⁻¹ * ∑ j, x j a ^ 2 := by
    intro a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ch10_sampleCov]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [ch10_sampleCov, Matrix.of_apply, ch10_sampleMean_apply]
    set c := (n : ℝ)⁻¹ * ∑ j, x j a
    have hsum : ∑ j, x j a = n * c := by simp only [c]; field_simp
    have key : ∑ j, (x j a - c) * (x j a - c) = ∑ j, x j a ^ 2 - n * c ^ 2 := by
      have e : ∀ j, (x j a - c) * (x j a - c) = x j a ^ 2 - 2 * c * x j a + c ^ 2 :=
        fun j => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
      ring
    rw [key]
    have : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
    have hinv : 0 ≤ (n : ℝ)⁻¹ := by positivity
    nlinarith
  simp only [hterm]
  calc ∑ a, (n : ℝ)⁻¹ * ch10_sampleCov x a a
      ≤ ∑ a : Fin m, (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ j, x j a ^ 2) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hcov a) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ((n : ℝ) ^ 2)⁻¹ * ∑ j, ∑ a, x j a ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- ECON Theorem 10.2.
Conditional Chebyshev inequality for the bootstrap mean:
`P*(‖Ȳ* - ȳ‖ > ε) ≤ ε⁻² n⁻² ∑ⱼ ‖yⱼ‖²`. -/
theorem ch10_efron_real_norm_gt_le {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hε : 0 < ε) :
    (ch10j_efronIndexMeasure n).real {ι | ε < ‖ch10_bootstrapMean x ι - ch10_sampleMean x‖} ≤
      (ε ^ 2)⁻¹ * (((n : ℝ) ^ 2)⁻¹ * ∑ j, ‖x j‖ ^ 2) := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := ch10j_efronIndexMeasure n)
    (f := fun ι => ‖ch10_bootstrapMean x ι - ch10_sampleMean x‖ ^ 2)
    (ae_of_all _ fun _ => sq_nonneg _) Integrable.of_finite (ε ^ 2)
  have hsub : (ch10j_efronIndexMeasure n).real
      {ι | ε < ‖ch10_bootstrapMean x ι - ch10_sampleMean x‖} ≤
      (ch10j_efronIndexMeasure n).real
        {ι | ε ^ 2 ≤ ‖ch10_bootstrapMean x ι - ch10_sampleMean x‖ ^ 2} := by
    refine measureReal_mono fun ι hι => ?_
    simp only [Set.mem_ofPred_eq] at hι ⊢
    exact pow_le_pow_left₀ hε.le hι.le 2
  have hb := ch10_integral_norm_sq_bootstrapMean_sub_le x
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hε2]
  nlinarith

/-- ECON Theorem 10.2.
Uniform integrability passes to dominated families: if `‖g i x‖ ≤ ‖f i x‖` and `f` is uniformly
integrable, so is `g`. -/
theorem ch10_uniformIntegrable_of_norm_le {α ι β γ : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup β] [NormedAddCommGroup γ] {f : ι → α → β}
    {g : ι → α → γ} (hf : UniformIntegrable f 1 μ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hle : ∀ i x, ‖g i x‖ ≤ ‖f i x‖) : UniformIntegrable g 1 μ := by
  obtain ⟨hunif, C, hC⟩ := hf
  refine ⟨unifIntegrable_iff.mpr fun ε hε => ?_, C, fun i =>
    (eLpNorm_mono (hg i) (hle i)).trans (hC i)⟩
  obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.mp hunif ε hε
  exact ⟨δ, hδ, fun i s hμs =>
    (eLpNorm_mono (hg i).restrict (hle i)).trans (h i s hμs)⟩

/-- ECON Theorem 10.2.
Weak law for pairwise independent, uniformly integrable random vectors in `ℝ^m` with a common
mean `μ`: the sample mean of the first `n` observations converges in probability to `μ`. -/
theorem ch10_tendstoInMeasure_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) P) (hUI : UniformIntegrable Y 1 P)
    {μ : EuclideanSpace ℝ (Fin m)} (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    TendstoInMeasure P (fun n ω => ch10_sampleMean (fun i : Fin n => Y i ω)) atTop
      (fun _ => μ) := by
  rw [Hansen_METRICS.Ch06.result_6_2_componentwise_convergence_probability]
  intro a
  have hproj : Measurable fun y : EuclideanSpace ℝ (Fin m) => y a :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.measurable
  set X : ℕ → Ω → ℝ := fun i ω => Y i ω a with hXdef
  have hXind : Pairwise fun i j => IndepFun (X i) (X j) P :=
    fun i j hij => (hindep hij).comp hproj hproj
  have hle : ∀ i ω, ‖X i ω‖ ≤ ‖Y i ω‖ := fun i ω => by
    simpa [hXdef] using PiLp.norm_apply_le (Y i ω) a
  have hXUI : UniformIntegrable X 1 P :=
    ch10_uniformIntegrable_of_norm_le hUI
      (fun i => (hproj.comp_aemeasurable (hUI.memLp i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable) hle
  have hint : ∀ i, Integrable (Y i) P := fun i => memLp_one_iff_integrable.mp (hUI.memLp i)
  have hEX : ∀ i, ∫ ω, X i ω ∂P = μ a := by
    intro i
    have := (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
      (hint i)
    rw [hmean i] at this
    exact this
  have h := (Hansen_PSE.Ch09.result_9_5_weak_law_uniform_integrability_part2_pairwise hXind
    hXUI).2
  have hE : ∀ n : ℕ, 1 ≤ n → ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∂P = μ a := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hXUI.memLp i).integrable le_rfl]
    simp only [hEX, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hE n hn, sub_zero, ch10_sampleMean_apply]
  simp only [hXdef]
  rw [Fin.sum_univ_eq_sum_range (fun i => Y i ω a) n]

/-- ECON Theorem 10.2.
First half of the bootstrap weak law: if the observations `Y_i ∈ ℝ^m` are uniformly integrable
(no independence is needed), then `Ȳ* - Ȳ →p* 0` for Efron's bootstrap. -/
theorem ch10_tendstoInProbStar_bootstrapMean_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hUI : UniformIntegrable Y 1 P) :
    TendstoInProbStar P (fun n => Kernel.const Ω (ch10j_efronIndexMeasure n))
      (fun n ω ι => ch10_bootstrapMean (fun i : Fin n => Y i ω) ι -
        ch10_sampleMean (fun i : Fin n => Y i ω)) (fun _ => 0) := by
  intro ε hε
  have h20 := theorem_10_20 (by norm_num : (1 : ℝ) < 2) hUI
  have hc : ContinuousAt (fun t : ℝ => (ε ^ 2)⁻¹ * t) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  have h := Hansen_METRICS.Ch06.theorem_6_6 hc h20
  simp only [mul_zero] at h
  refine ch10_tendstoInMeasure_zero_of_le h (fun _ _ => measureReal_nonneg) fun n ω => ?_
  simp only [Kernel.const_apply, dist_zero_right]
  refine (ch10_efron_real_norm_gt_le _ hε).trans (le_of_eq ?_)
  congr 2
  · rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
  · rw [Fin.sum_univ_eq_sum_range (fun i => ‖Y i ω‖ ^ 2) n]
    simp only [Real.rpow_two]

/-- ECON Theorem 10.2.
Bootstrap weak law of large numbers. If the observations `Y_i ∈ ℝ^m` are (pairwise) independent
and uniformly integrable, with common mean `E[Y_i] = μ`, then for Efron's bootstrap
`Ȳ* - Ȳ →p* 0` and `Ȳ* →p* μ`. -/
theorem theorem_10_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) P) (hUI : UniformIntegrable Y 1 P)
    {μ : EuclideanSpace ℝ (Fin m)} (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    TendstoInProbStar P (fun n => Kernel.const Ω (ch10j_efronIndexMeasure n))
        (fun n ω ι => ch10_bootstrapMean (fun i : Fin n => Y i ω) ι -
          ch10_sampleMean (fun i : Fin n => Y i ω)) (fun _ => 0) ∧
      TendstoInProbStar P (fun n => Kernel.const Ω (ch10j_efronIndexMeasure n))
        (fun n ω ι => ch10_bootstrapMean (fun i : Fin n => Y i ω) ι) (fun _ => μ) := by
  have h1 := ch10_tendstoInProbStar_bootstrapMean_sub (P := P) hUI
  refine ⟨h1, ?_⟩
  have h2 := theorem_10_1 (κ := fun n => Kernel.const Ω (ch10j_efronIndexMeasure n))
    (ch10_tendstoInMeasure_sampleMean hindep hUI hmean)
  simpa only [sub_add_cancel, zero_add] using ch10_tendstoInProbStar_add h1 h2

/-! ### Theorem 10.5 -/

/-- ECON Theorem 10.5.
Upper Lipschitz envelope `u_k(x) = sup_y (h y - k · dist x y)` of a function `h`. -/
def ch10_upperEnvelope {E : Type*} [PseudoMetricSpace E] (h : E → ℝ) (k : ℝ) (x : E) : ℝ :=
  ⨆ y, (h y - k * dist x y)

section Envelope

variable {E : Type*} [PseudoMetricSpace E] {h : E → ℝ} {M : ℝ}

/-- ECON Theorem 10.5.
The family defining the upper envelope of a function bounded by `M` is bounded above. -/
theorem ch10_upperEnvelope_bddAbove (hM : ∀ x, |h x| ≤ M) {k : ℝ} (hk : 0 ≤ k) (x : E) :
    BddAbove (Set.range fun y => h y - k * dist x y) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (sub_le_self _ (mul_nonneg hk dist_nonneg)).trans ((le_abs_self _).trans (hM y))

/-- ECON Theorem 10.5.
The upper envelope lies above the function. -/
theorem ch10_le_upperEnvelope (hM : ∀ x, |h x| ≤ M) {k : ℝ} (hk : 0 ≤ k) (x : E) :
    h x ≤ ch10_upperEnvelope h k x :=
  le_ciSup_of_le (ch10_upperEnvelope_bddAbove hM hk x) x (by simp)

/-- ECON Theorem 10.5.
The upper envelope of a function bounded by `M` is bounded by `M`. -/
theorem ch10_upperEnvelope_le (hM : ∀ x, |h x| ≤ M) {k : ℝ} (hk : 0 ≤ k) (x : E) :
    ch10_upperEnvelope h k x ≤ M := by
  have : Nonempty E := ⟨x⟩
  exact ciSup_le fun y =>
    (sub_le_self _ (mul_nonneg hk dist_nonneg)).trans ((le_abs_self _).trans (hM y))

/-- ECON Theorem 10.5.
One-sided Lipschitz bound for the upper envelope. -/
theorem ch10_upperEnvelope_le_add (hM : ∀ x, |h x| ≤ M) {k : ℝ} (hk : 0 ≤ k) (x x' : E) :
    ch10_upperEnvelope h k x ≤ ch10_upperEnvelope h k x' + k * dist x x' := by
  have : Nonempty E := ⟨x⟩
  refine ciSup_le fun y => ?_
  have h1 : h y - k * dist x' y ≤ ch10_upperEnvelope h k x' :=
    le_ciSup (ch10_upperEnvelope_bddAbove hM hk x') y
  have h2 : dist x' y ≤ dist x x' + dist x y := by
    have := dist_triangle x' x y
    rw [dist_comm x' x] at this
    exact this
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  rw [mul_add] at h3
  linarith

/-- ECON Theorem 10.5.
The upper envelope with slope `k ≥ 0` is `k`-Lipschitz. -/
theorem ch10_upperEnvelope_lipschitz (hM : ∀ x, |h x| ≤ M) {k : ℝ} (hk : 0 ≤ k) :
    LipschitzWith (Real.toNNReal k) (ch10_upperEnvelope h k) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.coe_toNNReal _ hk, Real.dist_eq, abs_sub_le_iff]
  have h1 := ch10_upperEnvelope_le_add hM hk x x'
  have h2 := ch10_upperEnvelope_le_add hM hk x' x
  rw [dist_comm x' x] at h2
  constructor <;> linarith

/-- ECON Theorem 10.5.
At a continuity point of a bounded function `h`, the upper envelopes `u_k(x)` decrease to `h x`
as `k → ∞`. -/
theorem ch10_tendsto_upperEnvelope (hM : ∀ x, |h x| ≤ M) {x : E} (hx : ContinuousAt h x) :
    Tendsto (fun k : ℕ => ch10_upperEnvelope h k x) atTop (𝓝 (h x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * M / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlow := ch10_le_upperEnvelope hM hk0 x
  have hup : ch10_upperEnvelope h k x ≤ h x + ε / 2 := by
    have : Nonempty E := ⟨x⟩
    refine ciSup_le fun y => ?_
    have hd0 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg hk0 dist_nonneg
    rcases lt_or_ge (dist y x) δ with hy | hy
    · have h1 := hδh hy
      rw [Real.dist_eq] at h1
      have := (abs_lt.mp h1).2
      linarith
    · have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
      have h2M : 2 * M ≤ k * δ := by
        have := (div_le_iff₀ hδ).mp (hN.trans hkN)
        linarith
      have hd : (k : ℝ) * δ ≤ k * dist x y :=
        mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hy) hk0
      have hy1 := (abs_le.mp (hM y)).2
      have hx1 := (abs_le.mp (hM x)).1
      linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- ECON Theorem 10.5.
The upper envelope with integer slope `k`, as a bounded continuous function. -/
def ch10_upperEnvelopeBCF (h : E → ℝ) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (k : ℕ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨ch10_upperEnvelope h k, (ch10_upperEnvelope_lipschitz hM (Nat.cast_nonneg k)).continuous⟩
    (2 * M) fun x y => by
      have hx1 := ch10_le_upperEnvelope hM (Nat.cast_nonneg k) x
      have hy1 := ch10_le_upperEnvelope hM (Nat.cast_nonneg k) y
      have hx2 := ch10_upperEnvelope_le hM ((Nat.cast_nonneg k : (0 : ℝ) ≤ k)) x
      have hy2 := ch10_upperEnvelope_le hM ((Nat.cast_nonneg k : (0 : ℝ) ≤ k)) y
      have hx3 := (abs_le.mp (hM x)).1
      have hy3 := (abs_le.mp (hM y)).1
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith

/-- ECON Theorem 10.5.
Evaluation of `ch10_upperEnvelopeBCF`. -/
@[simp] theorem ch10_upperEnvelopeBCF_apply (hM : ∀ x, |h x| ≤ M) (k : ℕ) (x : E) :
    ch10_upperEnvelopeBCF h hM k x = ch10_upperEnvelope h k x := rfl

end Envelope

/-- ECON Theorem 10.5.
Sandwich approximation (portmanteau step): a bounded function `h` that is continuous `μ`-almost
everywhere lies between two bounded continuous functions `l ≤ h ≤ u` with
`∫ u dμ - ∫ l dμ < η`, for any finite measure `μ` and any `η > 0`. -/
theorem ch10_exists_bcf_sandwich {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] {h : E → ℝ} {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) (hcont : ∀ᵐ x ∂μ, ContinuousAt h x) {η : ℝ} (hη : 0 < η) :
    ∃ l u : E →ᵇ ℝ, (∀ x, l x ≤ h x) ∧ (∀ x, h x ≤ u x) ∧
      ∫ x, u x ∂μ - ∫ x, l x ∂μ < η := by
  have hM' : ∀ x, |(fun y => -h y) x| ≤ M := fun x => by simpa only [abs_neg] using hM x
  let U : ℕ → E →ᵇ ℝ := fun k => ch10_upperEnvelopeBCF h hM k
  let L : ℕ → E →ᵇ ℝ := fun k => -ch10_upperEnvelopeBCF (fun y => -h y) hM' k
  have hU : ∀ k x, h x ≤ U k x := fun k x => ch10_le_upperEnvelope hM (Nat.cast_nonneg k) x
  have hL : ∀ k x, L k x ≤ h x := fun k x => by
    have : -h x ≤ ch10_upperEnvelope (fun y => -h y) k x :=
      ch10_le_upperEnvelope hM' (Nat.cast_nonneg k) x
    simp only [L, BoundedContinuousFunction.coe_neg, Pi.neg_apply, ch10_upperEnvelopeBCF_apply]
    linarith
  let F : ℕ → E → ℝ := fun k x => U k x - L k x
  have hFm : ∀ k, AEStronglyMeasurable (F k) μ := fun k =>
    ((U k).continuous.sub (L k).continuous).aestronglyMeasurable
  have hFb : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ 2 * M := by
    intro k
    refine ae_of_all _ fun x => ?_
    have h1 := ch10_upperEnvelope_le hM ((Nat.cast_nonneg k : (0 : ℝ) ≤ k)) x
    have h2 := ch10_upperEnvelope_le hM' ((Nat.cast_nonneg k : (0 : ℝ) ≤ k)) x
    have h3 := hU k x
    have h4 := hL k x
    have hx := abs_le.mp (hM x)
    simp only [L, U, BoundedContinuousFunction.coe_neg, Pi.neg_apply,
      ch10_upperEnvelopeBCF_apply] at h3 h4
    simp only [F, L, U, BoundedContinuousFunction.coe_neg, Pi.neg_apply,
      ch10_upperEnvelopeBCF_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 0) := by
    filter_upwards [hcont] with x hx
    have h1 := ch10_tendsto_upperEnvelope hM hx
    have h2 := ch10_tendsto_upperEnvelope hM' (x := x) hx.neg
    have h3 := h1.add h2
    simp only [add_neg_cancel] at h3
    refine h3.congr fun k => ?_
    simp only [F, L, U, BoundedContinuousFunction.coe_neg, Pi.neg_apply,
      ch10_upperEnvelopeBCF_apply, sub_neg_eq_add]
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => 2 * M) hFm
    (integrable_const _) hFb hFlim
  simp only [integral_zero] at hDCT
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hDCT).2 η hη).exists
  refine ⟨L k, U k, hL k, hU k, ?_⟩
  rw [← integral_sub ((U k).integrable μ) ((L k).integrable μ)]
  exact hk

/-- ECON Theorem 10.5.
Bootstrap continuous mapping theorem for convergence in bootstrap distribution (vector form of
Definition 10.2 with bounded continuous test functions). If `Z_n* →d* μ`, `g` is Borel measurable
and its discontinuity set is `μ`-null (`P[Z ∈ D_g] = 0`, the corrected reading of the printed
`P*[Z* ∈ D_g] = 0`), then `g(Z_n*) →d* μ ∘ g⁻¹`, the law of `g(Z)`. -/
theorem theorem_10_5 {Ω E F : Type*} {Ωs : ℕ → Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableSpace (Ωs n)] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsFiniteKernel (κ n)]
    {Zs : ∀ n, Ω → Ωs n → E} (hZs : ∀ n ω, Measurable (Zs n ω)) {μ : Measure E}
    [IsFiniteMeasure μ] {g : E → F} (hg : Measurable g) (hcont : ∀ᵐ x ∂μ, ContinuousAt g x)
    (hZ : TendstoInDistStarBC P κ Zs μ) :
    TendstoInDistStarBC P κ (fun n ω ωs => g (Zs n ω ωs)) (μ.map g) := by
  intro f
  rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
  set h : E → ℝ := fun x => f (g x) with hhdef
  have hM : ∀ x, |h x| ≤ ‖f‖ := fun x => by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm (g x)
  have hhcont : ∀ᵐ x ∂μ, ContinuousAt h x := by
    filter_upwards [hcont] with x hx
    exact f.continuous.continuousAt.comp hx
  have hhm : Measurable h := f.continuous.measurable.comp hg
  have hint : ∀ n ω, Integrable (fun ωs => h (Zs n ω ωs)) (κ n ω) := fun n ω =>
    ⟨(hhm.comp (hZs n ω)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := ‖f‖) (ae_of_all _ fun ωs => by
        rw [Real.norm_eq_abs]
        exact hM _)⟩
  have hintμ : Integrable h μ :=
    ⟨hhm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := ‖f‖) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact hM _)⟩
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨l, u, hl, hu, hlu⟩ := ch10_exists_bcf_sandwich μ hM hhcont (η := ε / 3) (by positivity)
  have hL := tendstoInMeasure_iff_dist.mp (hZ l) (ε / 3) (by positivity)
  have hU := tendstoInMeasure_iff_dist.mp (hZ u) (ε / 3) (by positivity)
  have hsum := hL.add hU
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  have hlμ : ∫ x, l x ∂μ ≤ ∫ x, h x ∂μ := integral_mono (l.integrable μ) hintμ hl
  have huμ : ∫ x, h x ∂μ ≤ ∫ x, u x ∂μ := integral_mono hintμ (u.integrable μ) hu
  have hlκ : ∫ ωs, l (Zs n ω ωs) ∂(κ n ω) ≤ ∫ ωs, h (Zs n ω ωs) ∂(κ n ω) :=
    integral_mono ((l.integrable (Measure.map (Zs n ω) (κ n ω))).comp_measurable (hZs n ω))
      (hint n ω) fun ωs => hl _
  have huκ : ∫ ωs, h (Zs n ω ωs) ∂(κ n ω) ≤ ∫ ωs, u (Zs n ω ωs) ∂(κ n ω) :=
    integral_mono (hint n ω)
      ((u.integrable (Measure.map (Zs n ω) (κ n ω))).comp_measurable (hZs n ω)) fun ωs => hu _
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [abs_lt] at h1 h2
  have hω' : ε ≤ |∫ ωs, h (Zs n ω ωs) ∂(κ n ω) - ∫ x, h x ∂μ| := hω
  rcases le_abs'.mp hω' with hω'' | hω'' <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Hansen_METRICS.Ch10
