import Hansen_PSE.Common.Cumulants
import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch06.SampleMomentsAndBLUE
import Hansen_PSE.Ch06.SampleVarianceAndVector
import StatLean.AsymptoticStatistics.ForMathlib.Probability.CumulantCharFun
import StatLean.MultipleTesting.ForMathlib.ChiSquared
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
PSE Chapter 6, Part 4: Higher Moments & Cumulants of the Sample Mean, and Exact Normal Sampling
Theory (Sections 6.17-6.22).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat Finset RealInnerProductSpace Matrix

namespace Hansen_PSE.Ch06

/-! ### Section 6.17: Higher Moments and Cumulants of the Normalized Sample Mean -/

/-- PSE Result (6.17 third moment of the normalized sample mean).
Normalized sample mean `Z_n = √n * (X̄_n - μ)` (Definition 6.17). -/
def normalizedSampleMean {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (μ : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt n * (sampleMean X ω - μ)

private lemma normalizedSampleMean_eq_inv_sqrt_sum {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (μ : ℝ) (ω : Ω) :
    normalizedSampleMean X μ ω = (Real.sqrt n)⁻¹ * ∑ j : Fin n, (X j ω - μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  unfold normalizedSampleMean sampleMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne', hsn_ne]
  rw [hsq]

private lemma abs_prod_le_one_add_sum_pow {m : ℕ} (z : Fin m → ℝ) (s : Finset (Fin m)) :
    |∏ r ∈ s, z r| ≤ 1 + ∑ r : Fin m, |z r| ^ m := by
  classical
  have hsum_nn : 0 ≤ ∑ r : Fin m, |z r| ^ m :=
    Finset.sum_nonneg fun r _ => pow_nonneg (abs_nonneg _) m
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hsum_nn]
  · set M : ℝ := s.sup' hs (fun r => |z r|)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hs (fun r => |z r|)
    have hM_eq : M = |z r₀| := hr₀
    have hM_nn : 0 ≤ M := hM_eq.symm ▸ abs_nonneg _
    have hprod_le : |∏ r ∈ s, z r| ≤ M ^ #s := by
      rw [Finset.abs_prod]
      calc
        (∏ r ∈ s, |z r|) ≤ ∏ _r ∈ s, M := by
          gcongr with r hr
          exact Finset.le_sup' (fun k => |z k|) hr
        _ = M ^ #s := Finset.prod_const M
    rcases le_total M 1 with hM1 | hM1
    · have h1 : M ^ #s ≤ 1 := pow_le_one₀ hM_nn hM1
      linarith
    · have hcard : #s ≤ m := by
        calc #s ≤ #(Finset.univ : Finset (Fin m)) := Finset.card_le_univ s
          _ = m := Fintype.card_fin m
      have hpow : M ^ #s ≤ M ^ m := pow_le_pow_right₀ hM1 hcard
      have hsingle : M ^ m ≤ ∑ r : Fin m, |z r| ^ m := by
        rw [hM_eq]
        exact Finset.single_le_sum (f := fun r : Fin m => |z r| ^ m)
          (fun r _ => pow_nonneg (abs_nonneg (z r)) m) (Finset.mem_univ r₀)
      linarith

private lemma integrable_subprod_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (_hm_pos : 1 ≤ m)
    {Y : Fin n → Ω → ℝ} (hY_Lp : ∀ j : Fin n, MemLp (Y j) (m : ℝ≥0∞) P)
    (idx : Fin m → Fin n) (s : Finset (Fin m)) :
    Integrable (fun ω => ∏ r ∈ s, Y (idx r) ω) P := by
  have hpow_int : ∀ r : Fin m, Integrable (fun ω => |Y (idx r) ω| ^ m) P := by
    intro r
    have h := (hY_Lp (idx r)).integrable_norm_rpow (by positivity : (m : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top m)
    simpa [Real.norm_eq_abs] using h
  have hdom : Integrable (fun ω => 1 + ∑ r : Fin m, |Y (idx r) ω| ^ m) P :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun r _ => hpow_int r)
  refine hdom.mono'
    (Finset.aestronglyMeasurable_fun_prod s fun r _ => (hY_Lp (idx r)).aestronglyMeasurable)
    (ae_of_all P fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_le_one_add_sum_pow (fun r => Y (idx r) ω) s

private lemma integral_prod_eq_zero_of_singleton_index {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} (_hm_pos : 1 ≤ m)
    {Y : Fin n → Ω → ℝ} (hindY : iIndepFun Y P)
    (hY_Lp : ∀ j : Fin n, MemLp (Y j) (m : ℝ≥0∞) P)
    (hY_zero : ∀ j : Fin n, (∫ ω, Y j ω ∂P) = 0)
    {idx : Fin m → Fin n} {r₀ : Fin m}
    (hsingle : ∀ r : Fin m, r ≠ r₀ → idx r ≠ idx r₀) :
    (∫ ω, (∏ r : Fin m, Y (idx r) ω) ∂P) = 0 := by
  classical
  let k₀ : Fin n := idx r₀
  let S : Finset (Fin n) := {k₀}
  let T : Finset (Fin n) := (Finset.univ.erase r₀).image idx
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha haT
    rw [Finset.mem_singleton] at ha
    subst ha
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp haT
    exact hsingle r (Finset.ne_of_mem_erase hr) hreq
  have hind_ST :
      IndepFun (fun ω (j : S) => Y j ω) (fun ω (j : T) => Y j ω) P :=
    hindY.indepFun_finset₀ S T hST (fun j => (hY_Lp j).aemeasurable)
  let φS : (S → ℝ) → ℝ := fun u => u ⟨k₀, Finset.mem_singleton_self k₀⟩
  let φT : (T → ℝ) → ℝ := fun v =>
    ∏ r ∈ (Finset.univ.erase r₀).attach, v ⟨idx r.1, Finset.mem_image_of_mem idx r.2⟩
  have hφS_meas : Measurable φS := measurable_pi_apply _
  have hφT_meas : Measurable φT :=
    Finset.measurable_prod _ fun r _ => measurable_pi_apply _
  have hind_prod_att :
      IndepFun (Y k₀)
        (fun ω => ∏ r ∈ (Finset.univ.erase r₀).attach, Y (idx r.1) ω) P :=
    hind_ST.comp hφS_meas hφT_meas
  have hprod_att :
      (fun ω => ∏ r ∈ (Finset.univ.erase r₀).attach, Y (idx r.1) ω) =
        fun ω => ∏ r ∈ Finset.univ.erase r₀, Y (idx r) ω := by
    ext ω
    exact Finset.prod_attach (Finset.univ.erase r₀) (fun r => Y (idx r) ω)
  have hind_prod :
      IndepFun (Y k₀) (fun ω => ∏ r ∈ Finset.univ.erase r₀, Y (idx r) ω) P := by
    rwa [hprod_att] at hind_prod_att
  have hsplit : ∀ ω : Ω,
      (∏ r : Fin m, Y (idx r) ω) = Y k₀ ω * ∏ r ∈ Finset.univ.erase r₀, Y (idx r) ω := by
    intro ω
    exact (Finset.mul_prod_erase Finset.univ (fun r => Y (idx r) ω) (Finset.mem_univ r₀)).symm
  simp_rw [hsplit]
  rw [hind_prod.integral_fun_mul_eq_mul_integral (hY_Lp k₀).aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_prod _ fun r _ => (hY_Lp (idx r)).aestronglyMeasurable),
    hY_zero k₀, zero_mul]

/-- PSE Result (6.17 third moment of the normalized sample mean).
Equation `(6.2)`: under i.i.d. sampling with `0 < n` and `MemLp (X i) 3 P`, the third moment of
`Z_n = √n * (X̄_n - μ)` equals `μ₃ / √n`, where `μ₃ = centralMoment (X i) 3 P`. -/
theorem result_6_17_third_moment_normalized_sample {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL3 : MemLp (X i) 3 P) :
    (∫ ω, normalizedSampleMean X (∫ ω', X i ω' ∂P) ω ^ 3 ∂P) =
      centralMoment (X i) 3 P / Real.sqrt n := by
  classical
  set μ : ℝ := ∫ ω', X i ω' ∂P
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω - μ
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
  have hidY : ∀ j k : Fin n, IdentDistrib (Y j) (Y k) P P :=
    fun j k => (hid j k).comp (measurable_id.sub_const μ)
  have hY_L3 : ∀ j : Fin n, MemLp (Y j) (3 : ℝ≥0∞) P :=
    fun j => ((hid i j).memLp_snd hL3).sub (memLp_const μ)
  have hY_zero : ∀ j : Fin n, (∫ ω, Y j ω ∂P) = 0 := by
    intro j
    have hj_int : Integrable (X j) P :=
      (((hid i j).memLp_snd hL3).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 3)).integrable le_rfl
    have hμj : (∫ ω, X j ω ∂P) = μ := (hid j i).integral_eq
    simp [Y, integral_sub hj_int (integrable_const μ), hμj]
  have hZ_eq : ∀ ω : Ω,
      normalizedSampleMean X μ ω ^ 3 =
        ((Real.sqrt n)⁻¹) ^ 3 * ∑ idx : Fin 3 → Fin n, ∏ r : Fin 3, Y (idx r) ω := by
    intro ω
    rw [normalizedSampleMean_eq_inv_sqrt_sum hn X μ ω, mul_pow]
    congr 1
    change (∑ j : Fin n, Y j ω) ^ 3 = _
    have hp := Fintype.prod_sum (fun (_ : Fin 3) (j : Fin n) => Y j ω)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    exact hp
  simp_rw [hZ_eq]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun idx _ =>
      integrable_subprod_of_memLp (by decide : 1 ≤ 3) hY_L3 idx Finset.univ)]
  let diag : Finset (Fin 3 → Fin n) := Finset.univ.image (fun j : Fin n => fun _ : Fin 3 => j)
  have hoff : ∀ idx : Fin 3 → Fin n, idx ∉ diag →
      (∫ ω, (∏ r : Fin 3, Y (idx r) ω) ∂P) = 0 := by
    intro idx hnot
    have hnot_all : ¬ (idx 0 = idx 1 ∧ idx 1 = idx 2) := by
      intro hall
      apply hnot
      refine Finset.mem_image.mpr ⟨idx 0, Finset.mem_univ _, ?_⟩
      ext r
      fin_cases r <;> simp [hall.1, hall.2]
    by_cases h01 : idx 0 = idx 1
    · have h12 : idx 1 ≠ idx 2 := fun h => hnot_all ⟨h01, h⟩
      refine integral_prod_eq_zero_of_singleton_index (by decide) hindY hY_L3 hY_zero
        (r₀ := 2) fun r hr => ?_
      fin_cases r <;> simp_all
    · by_cases h02 : idx 0 = idx 2
      · refine integral_prod_eq_zero_of_singleton_index (by decide) hindY hY_L3 hY_zero
          (r₀ := 1) fun r hr => ?_
        fin_cases r <;> simp_all [Ne.symm]
      · refine integral_prod_eq_zero_of_singleton_index (by decide) hindY hY_L3 hY_zero
          (r₀ := 0) fun r hr => ?_
        fin_cases r <;> simp_all [Ne.symm]
  rw [← Finset.sum_subset (Finset.subset_univ diag) (fun idx _ hnot => hoff idx hnot),
    Finset.sum_image (fun j₁ _ j₂ _ heq => congrFun heq 0)]
  have hdiag_val : ∀ j : Fin n,
      (∫ ω, (∏ _r : Fin 3, Y j ω) ∂P) = centralMoment (X i) 3 P := by
    intro j
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hid3 : IdentDistrib (fun ω => Y j ω ^ 3) (fun ω => Y i ω ^ 3) P P :=
      (hidY j i).comp (measurable_id.pow_const 3)
    exact hid3.integral_eq
  simp_rw [hdiag_val]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hsn_pos.ne']
  rw [hsq]

/-- PSE Result (6.17 fourth moment of the normalized sample mean).
Equation `(6.3)`: under i.i.d. sampling with `0 < n` and `MemLp (X i) 4 P`,
`𝔼[Z_n⁴] = μ₄ / n + 3 * σ²² * (n - 1) / n = 3 * σ²² + (μ₄ - 3 * σ²²) / n`,
where `μ₄ = centralMoment (X i) 4 P` and `σ² = Var[X i; P]`. -/
theorem result_6_17_fourth_moment_normalized_sample {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P) (i : Fin n)
    (hL4 : MemLp (X i) 4 P) :
    (∫ ω, normalizedSampleMean X (∫ ω', X i ω' ∂P) ω ^ 4 ∂P) =
        centralMoment (X i) 4 P / (n : ℝ) +
          3 * Var[X i; P] ^ 2 * ((n : ℝ) - 1) / (n : ℝ) ∧
      (∫ ω, normalizedSampleMean X (∫ ω', X i ω' ∂P) ω ^ 4 ∂P) =
        3 * Var[X i; P] ^ 2 + (centralMoment (X i) 4 P - 3 * Var[X i; P] ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set μ : ℝ := ∫ ω', X i ω' ∂P
  set σ2 : ℝ := Var[X i; P]
  set μ4 : ℝ := centralMoment (X i) 4 P
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω - μ
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
  have hidY : ∀ j k : Fin n, IdentDistrib (Y j) (Y k) P P :=
    fun j k => (hid j k).comp (measurable_id.sub_const μ)
  have hY_L4 : ∀ j : Fin n, MemLp (Y j) 4 P :=
    fun j => ((hid i j).memLp_snd hL4).sub (memLp_const μ)
  have hX_L2 : ∀ j : Fin n, MemLp (X j) 2 P :=
    fun j => ((hid i j).memLp_snd hL4).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hY_zero : ∀ j : Fin n, (∫ ω, Y j ω ∂P) = 0 := by
    intro j
    have hj_int : Integrable (X j) P := (hX_L2 j).integrable one_le_two
    have hμj : (∫ ω, X j ω ∂P) = μ := (hid j i).integral_eq
    simp [Y, integral_sub hj_int (integrable_const μ), hμj]
  have hY_sq : ∀ j : Fin n, (∫ ω, Y j ω ^ 2 ∂P) = σ2 := by
    intro j
    have hμj : μ = ∫ ω', X j ω' ∂P := ((hid j i).integral_eq).symm
    dsimp [Y, σ2]
    rw [hμj, ← variance_eq_integral (hX_L2 j).aemeasurable, (hid j i).variance_eq]
  have hY_fourth : ∀ j : Fin n, (∫ ω, Y j ω ^ 4 ∂P) = μ4 :=
    fun j => ((hidY j i).comp (measurable_id.pow_const 4)).integral_eq
  -- Helper: for any `U` and `V` in `L⁴(P)`, all binomial products `U^4, 4 U^3 V, 6 U^2 V^2, 4 U V^3, V^4`
  -- are integrable:
  have hint_pow4' : ∀ {U : Ω → ℝ}, MemLp U 4 P → Integrable (fun ω => U ω ^ 4) P := by
    intro U hU
    have h := hU.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top 4)
    have habs : (fun x => ‖U x‖ ^ ENNReal.toReal 4) = fun ω => U ω ^ 4 := by
      ext ω
      norm_num [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
    rwa [habs] at h
  have hint_31 : ∀ {U V : Ω → ℝ}, MemLp U 4 P → MemLp V 4 P →
      Integrable (fun ω => 4 * U ω ^ 3 * V ω) P := by
    intro U V hU hV
    refine ((hint_pow4' hU).const_mul 3 |>.add (hint_pow4' hV)).mono'
      (((hU.aestronglyMeasurable.pow 3).const_mul 4).mul hV.aestronglyMeasurable)
      (ae_of_all P fun ω => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_mul, abs_pow]
    have hsos : 0 ≤ (|U ω| - |V ω|) ^ 2 * (3 * |U ω| ^ 2 + 2 * |U ω| * |V ω| + |V ω| ^ 2) := by
      positivity
    have hu4 : |U ω| ^ 4 = U ω ^ 4 := Even.pow_abs (by decide) (U ω)
    have hv4 : |V ω| ^ 4 = V ω ^ 4 := Even.pow_abs (by decide) (V ω)
    nlinarith
  have hint_22 : ∀ {U V : Ω → ℝ}, MemLp U 4 P → MemLp V 4 P →
      Integrable (fun ω => 6 * U ω ^ 2 * V ω ^ 2) P := by
    intro U V hU hV
    refine ((hint_pow4' hU).const_mul 3 |>.add ((hint_pow4' hV).const_mul 3)).mono'
      (((hU.aestronglyMeasurable.pow 2).const_mul 6).mul (hV.aestronglyMeasurable.pow 2))
      (ae_of_all P fun ω => ?_)
    simp only [Pi.add_apply]
    have hsos : 0 ≤ 3 * (U ω ^ 2 - V ω ^ 2) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 6 * U ω ^ 2 * V ω ^ 2)]
    nlinarith
  -- Induction on `s : Finset (Fin n)` for 1st, 2nd, and 4th moments of `S_s := ∑ j ∈ s, Y j`:
  have hS_moments : ∀ s : Finset (Fin n),
      (∫ ω, (∑ j ∈ s, Y j ω) ∂P) = 0 ∧
      (∫ ω, (∑ j ∈ s, Y j ω) ^ 2 ∂P) = (#s : ℝ) * σ2 ∧
      (∫ ω, (∑ j ∈ s, Y j ω) ^ 4 ∂P) =
        (#s : ℝ) * μ4 + 3 * (#s : ℝ) * ((#s : ℝ) - 1) * σ2 ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      obtain ⟨ih1, ih2, ih4⟩ := ih
      let B : Ω → ℝ := fun ω => ∑ j ∈ s, Y j ω
      have hA_L4 : MemLp (Y a) 4 P := hY_L4 a
      have hB_L4 : MemLp B 4 P := memLp_finsetSum s fun j _ => hY_L4 j
      have hA_L2 : MemLp (Y a) 2 P := hA_L4.mono_exponent (by norm_num)
      have hB_L2 : MemLp B 2 P := hB_L4.mono_exponent (by norm_num)
      have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr has
      have hind_vec : IndepFun (fun ω (j : ({a} : Finset (Fin n))) => Y j ω)
          (fun ω (j : s) => Y j ω) P :=
        hindY.indepFun_finset₀ {a} s hdisj fun j => (hY_L4 j).aemeasurable
      let φA : (({a} : Finset (Fin n)) → ℝ) → ℝ := fun u => u ⟨a, Finset.mem_singleton_self a⟩
      let φB : (s → ℝ) → ℝ := fun v => ∑ j ∈ s.attach, v ⟨j.1, j.2⟩
      have hφA_meas : Measurable φA := measurable_pi_apply _
      have hφB_meas : Measurable φB := Finset.measurable_sum s.attach fun _ _ => measurable_pi_apply _
      have hind_AB_att : IndepFun (Y a) (fun ω => ∑ j ∈ s.attach, Y j.1 ω) P :=
        hind_vec.comp hφA_meas hφB_meas
      have hatt_eq : (fun ω => ∑ j ∈ s.attach, Y j.1 ω) = B := by
        ext ω; exact Finset.sum_attach s (fun j => Y j ω)
      have hind_AB : IndepFun (Y a) B P := by rwa [hatt_eq] at hind_AB_att
      have hins : ∀ ω, (∑ j ∈ insert a s, Y j ω) = Y a ω + B ω :=
        fun ω => Finset.sum_insert has
      have hcard : (#(insert a s) : ℝ) = (#s : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [hins]
        rw [integral_add (hA_L2.integrable one_le_two) (hB_L2.integrable one_le_two),
          hY_zero a, ih1, add_zero]
      · have hsq_eq : ∀ ω, (∑ j ∈ insert a s, Y j ω) ^ 2 =
            (Y a ω ^ 2 + 2 * (Y a ω * B ω)) + B ω ^ 2 := by
          intro ω; rw [hins ω]; ring
        simp_rw [hsq_eq]
        have hint_AB : Integrable (fun ω => Y a ω * B ω) P := hA_L2.integrable_mul hB_L2
        have h12 : Integrable (fun ω => Y a ω ^ 2 + 2 * (Y a ω * B ω)) P :=
          hA_L2.integrable_sq.add (hint_AB.const_mul 2)
        rw [integral_add h12 hB_L2.integrable_sq,
          integral_add hA_L2.integrable_sq (hint_AB.const_mul 2),
          integral_const_mul,
          hind_AB.integral_fun_mul_eq_mul_integral hA_L2.aestronglyMeasurable hB_L2.aestronglyMeasurable,
          hY_zero a, zero_mul, mul_zero, add_zero, hY_sq a, ih2, hcard]
        ring
      · have hpow4_eq : ∀ ω, (∑ j ∈ insert a s, Y j ω) ^ 4 =
            (((Y a ω ^ 4 + 4 * Y a ω ^ 3 * B ω) + 6 * Y a ω ^ 2 * B ω ^ 2) +
              4 * Y a ω * B ω ^ 3) + B ω ^ 4 := by
          intro ω; rw [hins ω]; ring
        simp_rw [hpow4_eq]
        have hi1 := hint_pow4' hA_L4
        have hi2 := hint_31 hA_L4 hB_L4
        have hi3 := hint_22 hA_L4 hB_L4
        have hi4 : Integrable (fun ω => 4 * Y a ω * B ω ^ 3) P := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hint_31 hB_L4 hA_L4
        have hi5 := hint_pow4' hB_L4
        have hi12 : Integrable (fun ω => Y a ω ^ 4 + 4 * Y a ω ^ 3 * B ω) P := hi1.add hi2
        have hi123 : Integrable (fun ω => (Y a ω ^ 4 + 4 * Y a ω ^ 3 * B ω) +
            6 * Y a ω ^ 2 * B ω ^ 2) P := hi12.add hi3
        have hi1234 : Integrable (fun ω => ((Y a ω ^ 4 + 4 * Y a ω ^ 3 * B ω) +
            6 * Y a ω ^ 2 * B ω ^ 2) + 4 * Y a ω * B ω ^ 3) P := hi123.add hi4
        rw [integral_add hi1234 hi5,
          integral_add hi123 hi4,
          integral_add hi12 hi3,
          integral_add hi1 hi2]
        have h_31 : (∫ ω, 4 * Y a ω ^ 3 * B ω ∂P) = 0 := by
          have hrew : (fun ω => 4 * Y a ω ^ 3 * B ω) = fun ω => 4 * (Y a ω ^ 3 * B ω) := by
            ext ω; ring
          have hind31 : IndepFun (fun ω => Y a ω ^ 3) B P :=
            hind_AB.comp (measurable_id.pow_const 3) measurable_id
          rw [hrew, integral_const_mul,
            hind31.integral_fun_mul_eq_mul_integral
              ((continuous_pow 3).comp_aestronglyMeasurable hA_L4.aestronglyMeasurable)
              hB_L4.aestronglyMeasurable,
            ih1, mul_zero, mul_zero]
        have h_13 : (∫ ω, 4 * Y a ω * B ω ^ 3 ∂P) = 0 := by
          have hrew : (fun ω => 4 * Y a ω * B ω ^ 3) = fun ω => 4 * (Y a ω * B ω ^ 3) := by
            ext ω; ring
          have hind13 : IndepFun (Y a) (fun ω => B ω ^ 3) P :=
            hind_AB.comp measurable_id (measurable_id.pow_const 3)
          rw [hrew, integral_const_mul,
            hind13.integral_fun_mul_eq_mul_integral hA_L4.aestronglyMeasurable
              ((continuous_pow 3).comp_aestronglyMeasurable hB_L4.aestronglyMeasurable),
            hY_zero a, zero_mul, mul_zero]
        have h_22 : (∫ ω, 6 * Y a ω ^ 2 * B ω ^ 2 ∂P) = 6 * σ2 * ((#s : ℝ) * σ2) := by
          have hrew : (fun ω => 6 * Y a ω ^ 2 * B ω ^ 2) = fun ω => 6 * (Y a ω ^ 2 * B ω ^ 2) := by
            ext ω; ring
          have hind22 : IndepFun (fun ω => Y a ω ^ 2) (fun ω => B ω ^ 2) P :=
            hind_AB.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
          rw [hrew, integral_const_mul,
            hind22.integral_fun_mul_eq_mul_integral
              ((continuous_pow 2).comp_aestronglyMeasurable hA_L4.aestronglyMeasurable)
              ((continuous_pow 2).comp_aestronglyMeasurable hB_L4.aestronglyMeasurable),
            hY_sq a, ih2, mul_assoc]
        rw [hY_fourth a, h_31, h_22, h_13, ih4, hcard]
        ring
  have huniv4 := (hS_moments Finset.univ).2.2
  simp only [Finset.card_univ, Fintype.card_fin] at huniv4
  have hZ_eq : ∀ ω : Ω,
      normalizedSampleMean X μ ω ^ 4 = ((n : ℝ) ^ 2)⁻¹ * (∑ j : Fin n, Y j ω) ^ 4 := by
    intro ω
    rw [normalizedSampleMean_eq_inv_sqrt_sum hn X μ ω, mul_pow]
    congr 1
    have hsn : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      nlinarith
    rw [inv_pow, hsn]
  have hmain :
      (∫ ω, normalizedSampleMean X μ ω ^ 4 ∂P) =
        μ4 / (n : ℝ) + 3 * σ2 ^ 2 * ((n : ℝ) - 1) / (n : ℝ) := by
    simp_rw [hZ_eq]
    rw [integral_const_mul, huniv4]
    field_simp [hn0]
  refine ⟨hmain, hmain.trans ?_⟩
  field_simp [hn0]
  ring

/-! #### Cumulant Scaling, 3rd-6th Moments, and Set-Partition / Odd-Even Expansions -/

private lemma mem_interior_integrableExpSet_normalizedSampleMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hexp : 0 ∈ interior (integrableExpSet (X i) P)) :
    0 ∈ interior (integrableExpSet (normalizedSampleMean X (∫ ω', X i ω' ∂P)) P) := by
  set μ : ℝ := ∫ ω', X i ω' ∂P
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω - μ
  have hmY : ∀ j : Fin n, Measurable (Y j) := fun j => (hm j).sub_const μ
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
  have hY_exp : ∀ j : Fin n, integrableExpSet (Y j) P = integrableExpSet (X i) P := by
    intro j
    have h1 : integrableExpSet (Y j) P = integrableExpSet (X j) P := by
      simpa [Y, sub_eq_add_neg] using Hansen_PSE.Common.integrableExpSet_add_const (X j) P (-μ)
    rw [h1]
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    exact ((hid j i).comp (measurable_const_mul t).exp).integrable_iff
  -- Sum `S := ∑ j, Y j` has `interior (integrableExpSet (X i) P) ⊆ integrableExpSet S P`:
  let S_sum : Ω → ℝ := fun ω => ∑ j : Fin n, Y j ω
  have hS_sub : interior (integrableExpSet (X i) P) ⊆ integrableExpSet S_sum P := by
    intro t ht
    have h_all : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω => Real.exp (t * Y j ω)) P := by
      intro j _
      have hmem : t ∈ integrableExpSet (Y j) P := by
        rw [hY_exp j]
        exact interior_subset ht
      exact hmem
    change Integrable (fun ω => Real.exp (t * ∑ j : Fin n, Y j ω)) P
    simpa only [Finset.sum_apply] using hindY.integrable_exp_mul_sum hmY h_all
  have hS_int : 0 ∈ interior (integrableExpSet S_sum P) :=
    mem_interior.mpr ⟨interior (integrableExpSet (X i) P), hS_sub, isOpen_interior, hexp⟩
  -- Scaling by `(Real.sqrt n)⁻¹`:
  set c : ℝ := (Real.sqrt n)⁻¹
  have hZ_eq : normalizedSampleMean X μ = fun ω => c * S_sum ω := by
    ext ω
    exact normalizedSampleMean_eq_inv_sqrt_sum hn X μ ω
  rw [hZ_eq, mem_interior]
  refine ⟨(fun t : ℝ => t * c) ⁻¹' interior (integrableExpSet S_sum P), ?_,
    isOpen_interior.preimage (continuous_id.mul continuous_const), by simp [hS_int]⟩
  intro t ht
  have hct : t * c ∈ integrableExpSet S_sum P := interior_subset ht
  change Integrable (fun ω => Real.exp (t * (c * S_sum ω))) P
  have heq : (fun ω => Real.exp (t * (c * S_sum ω))) =
      fun ω => Real.exp ((t * c) * S_sum ω) := by
    ext ω; rw [mul_assoc]
  rw [heq]
  exact hct

/-- PSE Result (6.17 cumulants of the normalized sample mean).
If `0 < n`, `0 ∈ interior (integrableExpSet (X i) P)`, and `2 ≤ r`, then the `r`-th cumulant of
`Z_n = √n * (X̄_n - μ)` satisfies
`cumulant Z_n P r = (n : ℝ) ^ (1 - (r : ℝ) / 2) * cumulant (X i) P r`. -/
theorem result_6_17_cumulants_normalized_sample_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hexp : 0 ∈ interior (integrableExpSet (X i) P))
    {r : ℕ} (hr : 2 ≤ r) :
    Hansen_PSE.Common.cumulant (normalizedSampleMean X (∫ ω', X i ω' ∂P)) P r =
      (n : ℝ) ^ (1 - (r : ℝ) / 2) * Hansen_PSE.Common.cumulant (X i) P r := by
  set μ : ℝ := ∫ ω', X i ω' ∂P
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω - μ
  have hmY : ∀ j : Fin n, Measurable (Y j) := fun j => (hm j).sub_const μ
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
  have hY_exp : ∀ j : Fin n, integrableExpSet (Y j) P = integrableExpSet (X i) P := by
    intro j
    have h1 : integrableExpSet (Y j) P = integrableExpSet (X j) P := by
      simpa [Y, sub_eq_add_neg] using Hansen_PSE.Common.integrableExpSet_add_const (X j) P (-μ)
    rw [h1]
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    exact ((hid j i).comp (measurable_const_mul t).exp).integrable_iff
  have hY_cgf : ∀ (j : Fin n) (t : ℝ), cgf (Y j) P t = cgf (Y i) P t := by
    intro j t
    simp [cgf, mgf_congr_of_identDistrib (Y j) (Y i)
      ((hid j i).comp (measurable_id.sub_const μ)) t]
  let S_sum : Ω → ℝ := fun ω => ∑ j : Fin n, Y j ω
  have hS_exp : 0 ∈ interior (integrableExpSet S_sum P) := by
    refine mem_interior.mpr ⟨interior (integrableExpSet (X i) P), ?_, isOpen_interior, hexp⟩
    intro t ht
    have h_all : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω => Real.exp (t * Y j ω)) P := fun j _ => by
      have hmem : t ∈ integrableExpSet (Y j) P := by rw [hY_exp j]; exact interior_subset ht
      exact hmem
    change Integrable (fun ω => Real.exp (t * ∑ j : Fin n, Y j ω)) P
    simpa only [Finset.sum_apply] using hindY.integrable_exp_mul_sum hmY h_all
  have hS_cgf_ev : cgf S_sum P =ᶠ[𝓝 0] fun t => (n : ℝ) * cgf (Y i) P t := by
    filter_upwards [isOpen_interior.eventually_mem hexp] with t ht
    have h_all : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω => Real.exp (t * Y j ω)) P := fun j _ => by
      have hmem : t ∈ integrableExpSet (Y j) P := by rw [hY_exp j]; exact interior_subset ht
      exact hmem
    have hsum_cgf := hindY.cgf_sum hmY (s := Finset.univ) h_all
    have hfn : (∑ j ∈ (Finset.univ : Finset (Fin n)), Y j) = S_sum := by ext ω; simp [S_sum]
    rw [← hfn, hsum_cgf]
    simp_rw [hY_cgf _ t]
    simp
  have hS_cum :
      Hansen_PSE.Common.cumulant S_sum P r = (n : ℝ) * Hansen_PSE.Common.cumulant (X i) P r := by
    have hYi_cum : Hansen_PSE.Common.cumulant (Y i) P r = Hansen_PSE.Common.cumulant (X i) P r := by
      simpa [Y, sub_eq_add_neg] using
        Hansen_PSE.Common.cumulant_add_const_of_two_le hexp (-μ) hr
    rw [Hansen_PSE.Common.cumulant, hS_cgf_ev.iteratedDeriv_eq r,
      iteratedDeriv_const_mul_field, ← Hansen_PSE.Common.cumulant, hYi_cum]
  have hZ_eq : normalizedSampleMean X μ = fun ω => (Real.sqrt n)⁻¹ * S_sum ω := by
    ext ω
    exact normalizedSampleMean_eq_inv_sqrt_sum hn X μ ω
  rw [hZ_eq, Hansen_PSE.Common.cumulant_const_mul hS_exp (Real.sqrt n)⁻¹ r, hS_cum]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale : ((Real.sqrt n)⁻¹) ^ r * (n : ℝ) = (n : ℝ) ^ (1 - (r : ℝ) / 2) := by
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ) * (r : ℝ)) * (n : ℝ) =
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (r : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast _ r,
      ← Real.rpow_mul hn_pos.le, h1, ← Real.rpow_add hn_pos]
    congr 1
    ring
  rw [← mul_assoc, hscale]

/-- PSE Result (6.17 third through sixth moments).
Equations `(6.4)`-`(6.5)` (with the fifth-moment sign corrected to `+`): under i.i.d. sampling
with `0 < n` and `0 ∈ interior (integrableExpSet (X i) P)`, setting `κ_m = cumulant (X i) P m`,
1. `𝔼[Z_n³] = κ₃ / √n`
2. `𝔼[Z_n⁴] = κ₄ / n + 3 * κ₂²`
3. `𝔼[Z_n⁵] = κ₅ / n^(3/2) + 10 * κ₃ * κ₂ / √n`
4. `𝔼[Z_n⁶] = κ₆ / n² + (15 * κ₄ * κ₂ + 10 * κ₃²) / n + 15 * κ₂³`. -/
theorem result_6_17_third_through_sixth_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hexp : 0 ∈ interior (integrableExpSet (X i) P)) :
    let Z_n := normalizedSampleMean X (∫ ω', X i ω' ∂P)
    let κ := fun m => Hansen_PSE.Common.cumulant (X i) P m
    (∫ ω, Z_n ω ^ 3 ∂P) = κ 3 / Real.sqrt n ∧
      (∫ ω, Z_n ω ^ 4 ∂P) = κ 4 / (n : ℝ) + 3 * κ 2 ^ 2 ∧
      (∫ ω, Z_n ω ^ 5 ∂P) =
        κ 5 / (n : ℝ) ^ ((3 : ℝ) / 2) + 10 * κ 3 * κ 2 / Real.sqrt n ∧
      (∫ ω, Z_n ω ^ 6 ∂P) =
        κ 6 / (n : ℝ) ^ 2 + (15 * κ 4 * κ 2 + 10 * κ 3 ^ 2) / (n : ℝ) + 15 * κ 2 ^ 3 := by
  dsimp only
  set μ : ℝ := ∫ ω', X i ω' ∂P
  set Z_n : Ω → ℝ := normalizedSampleMean X μ
  set κ : ℕ → ℝ := fun m => Hansen_PSE.Common.cumulant (X i) P m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hZ_exp : 0 ∈ interior (integrableExpSet Z_n P) :=
    mem_interior_integrableExpSet_normalizedSampleMean P hn hm hind hid i hexp
  have hX_int : Integrable (X i) P := integrable_of_mem_interior_integrableExpSet hexp
  have hZ_mean : (∫ ω, Z_n ω ∂P) = 0 := by
    dsimp [Z_n, normalizedSampleMean]
    rw [integral_const_mul,
      integral_sub (integrable_sampleMean fun j => (hid i j).integrable_snd hX_int)
        (integrable_const μ),
      theorem_6_1_identDistrib P hn hid i hX_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, mul_zero]
  have hcm : ∀ m : ℕ, centralMoment Z_n m P = ∫ ω, Z_n ω ^ m ∂P := by
    intro m
    simp [centralMoment, hZ_mean]
  have hc2 := Hansen_PSE.Common.cumulant_two hZ_exp
  have hc3 := Hansen_PSE.Common.cumulant_three hZ_exp
  have hc4 := Hansen_PSE.Common.cumulant_four hZ_exp
  have hc5 := Hansen_PSE.Common.cumulant_five hZ_exp
  have hc6 := Hansen_PSE.Common.cumulant_six hZ_exp
  rw [hcm 3] at hc3 hc5 hc6
  rw [hcm 4] at hc4 hc6
  rw [hcm 5] at hc5
  rw [hcm 6] at hc6
  have hs2 := result_6_17_cumulants_normalized_sample_mean P hn hm hind hid i hexp (r := 2) (by decide)
  have hs3 := result_6_17_cumulants_normalized_sample_mean P hn hm hind hid i hexp (r := 3) (by decide)
  have hs4 := result_6_17_cumulants_normalized_sample_mean P hn hm hind hid i hexp (r := 4) (by decide)
  have hs5 := result_6_17_cumulants_normalized_sample_mean P hn hm hind hid i hexp (r := 5) (by decide)
  have hs6 := result_6_17_cumulants_normalized_sample_mean P hn hm hind hid i hexp (r := 6) (by decide)
  have hp2 : (n : ℝ) ^ (1 - (2 : ℝ) / 2) = 1 := by norm_num
  have hp3 : (n : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) from by ring, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  have hp4 : (n : ℝ) ^ (1 - (4 : ℝ) / 2) = (n : ℝ)⁻¹ := by
    rw [show (1 : ℝ) - 4 / 2 = -1 from by ring, Real.rpow_neg_one]
  have hp5 : (n : ℝ) ^ (1 - (5 : ℝ) / 2) = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (1 : ℝ) - 5 / 2 = -((3 : ℝ) / 2) from by ring, Real.rpow_neg hn_pos.le]
  have hp6 : (n : ℝ) ^ (1 - (6 : ℝ) / 2) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [show (1 : ℝ) - 6 / 2 = -(2 : ℝ) from by ring, Real.rpow_neg hn_pos.le, Real.rpow_two]
  change Hansen_PSE.Common.cumulant Z_n P 2 = _ at hs2
  change Hansen_PSE.Common.cumulant Z_n P 3 = _ at hs3
  change Hansen_PSE.Common.cumulant Z_n P 4 = _ at hs4
  change Hansen_PSE.Common.cumulant Z_n P 5 = _ at hs5
  change Hansen_PSE.Common.cumulant Z_n P 6 = _ at hs6
  simp only [Nat.cast_ofNat] at hs2 hs3 hs4 hs5 hs6
  rw [hp2, one_mul] at hs2
  rw [hp3] at hs3
  rw [hp4] at hs4
  rw [hp5] at hs5
  rw [hp6] at hs6
  have hvarZ : Var[Z_n; P] = κ 2 := hc2.symm.trans hs2
  rw [hvarZ] at hc4 hc5 hc6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hc3, hs3, div_eq_inv_mul]
  · linarith [hc4, hs4, show ((n : ℝ)⁻¹ * κ 4) = κ 4 / (n : ℝ) from (div_eq_inv_mul _ _).symm]
  · have h5 : (∫ ω, Z_n ω ^ 5 ∂P) = Hansen_PSE.Common.cumulant Z_n P 5 + 10 * (∫ ω, Z_n ω ^ 3 ∂P) * κ 2 := by
      linarith [hc5]
    rw [h5, hs5, ← hc3, hs3]
    field_simp [hsn_pos.ne', (Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 2)).ne']
    ring
  · have h4 : (∫ ω, Z_n ω ^ 4 ∂P) = (n : ℝ)⁻¹ * κ 4 + 3 * κ 2 ^ 2 := by linarith [hc4, hs4]
    have h6 : (∫ ω, Z_n ω ^ 6 ∂P) =
        Hansen_PSE.Common.cumulant Z_n P 6 + 15 * (∫ ω, Z_n ω ^ 4 ∂P) * κ 2 +
          10 * (∫ ω, Z_n ω ^ 3 ∂P) ^ 2 - 30 * κ 2 ^ 3 := by
      linarith [hc6]
    rw [h6, hs6, h4, ← hc3, hs3]
    have hsq_sn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn0, hsn_pos.ne']
    rw [hsq_sn]
    ring

/-! #### General Set-Partition Formula and Odd/Even Expansions (`Result 6.17`) -/

private lemma sum_card_parts {ι : Type*} [DecidableEq ι] {s : Finset ι} (fp : Finpartition s) :
    ∑ B ∈ fp.parts, #B = #s := by
  have h1 := Finset.card_biUnion (s := fp.parts) (t := id) fp.disjoint
  simp only [id_eq] at h1
  rw [← h1, ← Finset.sup_eq_biUnion, fp.sup_parts]

private lemma card_pair_finpartitions {ι : Type*} [DecidableEq ι] :
    ∀ (m : ℕ) (s : Finset ι), #s = 2 * m →
      #((Finset.univ : Finset (Finpartition s)).filter (fun fp => ∀ B ∈ fp.parts, #B = 2)) =
        (2 * m - 1)‼ := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hse : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hse
    have huniq : ∀ fp : Finpartition (∅ : Finset ι), fp.parts = ∅ :=
      fun fp => Finpartition.parts_eq_empty_iff.mpr Finset.bot_eq_empty.symm
    have hsub : Subsingleton (Finpartition (∅ : Finset ι)) :=
      ⟨fun fp₁ fp₂ => Finpartition.ext ((huniq fp₁).trans (huniq fp₂).symm)⟩
    have hfil : (Finset.univ : Finset (Finpartition (∅ : Finset ι))).filter
        (fun fp => ∀ B ∈ fp.parts, #B = 2) = Finset.univ := by
      ext fp; simp [huniq fp]
    rw [hfil, Finset.card_univ]
    obtain ⟨fp₀⟩ : Nonempty (Finpartition (∅ : Finset ι)) := inferInstance
    rw [Fintype.card_eq_one_iff.mpr ⟨fp₀, fun y => Subsingleton.elim y fp₀⟩]
    rfl
  | succ m ih =>
    intro s hs
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < #s)
    let G : Finpartition s → ℕ := fun fp => if ∀ B ∈ fp.parts, #B = 2 then 1 else 0
    have htotal :
        #((Finset.univ : Finset (Finpartition s)).filter (fun fp => ∀ B ∈ fp.parts, #B = 2)) =
          ∑ fp : Finpartition s, G fp := by
      simp [G]
    rw [htotal]
    let pairsThrough : Finset (Finset ι) :=
      (s.erase i₀).image (fun j => ({i₀, j} : Finset ι))
    have hzero_out : ∀ fp : Finpartition s, fp.part i₀ ∉ pairsThrough → G fp = 0 := by
      intro fp hnot
      dsimp [G]
      rw [ite_eq_right_iff]
      intro hall
      exfalso
      apply hnot
      have hmem : fp.part i₀ ∈ fp.parts := (Finpartition.part_mem fp).mpr hi₀
      have hcard2 : #(fp.part i₀) = 2 := hall _ hmem
      have hi₀_in : i₀ ∈ fp.part i₀ := (Finpartition.mem_part_self fp).mpr hi₀
      have herase1 : #((fp.part i₀).erase i₀) = 1 := by
        rw [Finset.card_erase_of_mem hi₀_in, hcard2]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp herase1
      have hj_mem : j ∈ (fp.part i₀).erase i₀ := by rw [hj_eq]; exact Finset.mem_singleton_self j
      have hj_s : j ∈ s.erase i₀ :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj_mem).1,
          fp.subset hmem (Finset.mem_of_mem_erase hj_mem)⟩
      refine Finset.mem_image.mpr ⟨j, hj_s, ?_⟩
      have hins := Finset.insert_erase hi₀_in
      rw [hj_eq] at hins
      exact hins
    have hsplit_sum :
        ∑ fp : Finpartition s, G fp =
          ∑ D ∈ pairsThrough,
            ∑ fp ∈ Finset.univ.filter (fun fp : Finpartition s => fp.part i₀ = D), G fp := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun fp : Finpartition s =>
          fp.part i₀ ∈ pairsThrough)) (fun fp _ hnot => hzero_out fp (by simpa using hnot)),
        ← Finset.sum_fiberwise_of_maps_to
          (g := fun fp : Finpartition s => fp.part i₀) (t := pairsThrough)
          (fun fp hfp => (Finset.mem_filter.mp hfp).2)]
      refine Finset.sum_congr rfl fun D hD => Finset.sum_congr ?_ fun _ _ => rfl
      ext fp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hD, h⟩⟩
    rw [hsplit_sum]
    have hinj : Set.InjOn (fun j : ι => ({i₀, j} : Finset ι)) (s.erase i₀) := by
      intro j₁ hj₁ j₂ _ heq
      dsimp only at heq
      have hj₁_ne : j₁ ≠ i₀ := (Finset.mem_erase.mp hj₁).1
      have hmem : j₁ ∈ ({i₀, j₂} : Finset ι) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      rcases Finset.mem_insert.mp hmem with rfl | h2
      · exact False.elim (hj₁_ne rfl)
      · exact Finset.mem_singleton.mp h2
    rw [Finset.sum_image hinj]
    have hterm : ∀ j ∈ s.erase i₀,
        (∑ fp ∈ Finset.univ.filter (fun fp : Finpartition s => fp.part i₀ = {i₀, j}), G fp) =
          (2 * m - 1)‼ := by
      intro j hj
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
      let D : Finset ι := {i₀, j}
      have hDs : D ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi₀
        · rw [Finset.mem_singleton.mp hx']; exact hj_s
      have hDne : D.Nonempty := ⟨i₀, by simp [D]⟩
      have hDcard : #D = 2 := Finset.card_pair hj_ne.symm
      have hfil_eq :
          Finset.univ.filter (fun fp : Finpartition s => fp.part i₀ = D) =
            Finset.univ.filter (fun fp : Finpartition s => D ∈ fp.parts) := by
        ext fp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h ▸ (Finpartition.part_mem fp).mpr hi₀,
          fun h => Finpartition.part_eq_of_mem fp h (by simp [D])⟩
      rw [hfil_eq, StatLean.AsymptoticStatistics.Cumulant.sum_filter_mem_parts hDs hDne G]
      have hG_add : ∀ σ : Finpartition (s \ D),
          G (StatLean.AsymptoticStatistics.Cumulant.addBlock hDs hDne σ) =
            if ∀ B ∈ σ.parts, #B = 2 then 1 else 0 := by
        intro σ
        dsimp [G]
        rw [StatLean.AsymptoticStatistics.Cumulant.addBlock_parts]
        congr 1
        exact propext ⟨fun h B hB => h B (Finset.mem_insert_of_mem hB),
          fun h B hB => by
            rcases Finset.mem_insert.mp hB with rfl | hB'
            · exact hDcard
            · exact h B hB'⟩
      simp_rw [hG_add]
      have hcard_sdiff : #(s \ D) = 2 * m := by
        rw [Finset.card_sdiff_of_subset hDs, hs, hDcard]
        omega
      simpa using ih (s \ D) hcard_sdiff
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hi₀, hs,
      smul_eq_mul]
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub, Nat.doubleFactorial_add_one]

/-- PSE Result (6.17 odd and even higher moments).
`n`-independent coefficient `a_{r j}` in the odd-order moment expansion of `Z_n`, defined solely
from the marginal law `μX = P.map (X i)` via partitions of `Fin r` with all blocks of size `≥ 2`
and `#fp.parts = (r - 1) / 2 - j`. -/
def oddMomentCoeff (μX : Measure ℝ) (r j : ℕ) : ℝ :=
  ∑ fp ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin r)))).filter
      (fun fp => (∀ B ∈ fp.parts, 2 ≤ #B) ∧ #fp.parts = (r - 1) / 2 - j),
    ∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant id μX #B

/-- PSE Result (6.17 odd and even higher moments).
`n`-independent coefficient `b_{r j}` in the even-order moment expansion of `Z_n`, defined solely
from the marginal law `μX = P.map (X i)` via partitions of `Fin r` with all blocks of size `≥ 2`
and `#fp.parts = r / 2 - j`. -/
def evenMomentCoeff (μX : Measure ℝ) (r j : ℕ) : ℝ :=
  ∑ fp ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin r)))).filter
      (fun fp => (∀ B ∈ fp.parts, 2 ≤ #B) ∧ #fp.parts = r / 2 - j),
    ∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant id μX #B

/-- PSE Result (6.17 odd and even higher moments).
Exact set-partition formula: for any `r : ℕ`, `0 < n`, and i.i.d. observations with MGF finite
near `0`,
`𝔼[Z_n^r] = ∑_{fp : Finpartition (Fin r), ∀ B ∈ fp, #B ≥ 2} n^{#fp - r / 2} * ∏_{B ∈ fp} κ_{#B}`. -/
theorem result_6_17_partition_formula {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hexp : 0 ∈ interior (integrableExpSet (X i) P)) (r : ℕ) :
    (∫ ω, normalizedSampleMean X (∫ ω', X i ω' ∂P) ω ^ r ∂P) =
      ∑ fp ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin r)))).filter
          (fun fp => ∀ B ∈ fp.parts, 2 ≤ #B),
        (n : ℝ) ^ ((#fp.parts : ℝ) - (r : ℝ) / 2) *
          ∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant (X i) P #B := by
  classical
  set μ : ℝ := ∫ ω', X i ω' ∂P
  set Z_n : Ω → ℝ := normalizedSampleMean X μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hZ_meas : Measurable Z_n :=
    ((measurable_sampleMean hm).sub_const μ).const_mul (Real.sqrt n)
  have hZ_exp : 0 ∈ interior (integrableExpSet Z_n P) :=
    mem_interior_integrableExpSet_normalizedSampleMean P hn hm hind hid i hexp
  have hX_int : Integrable (X i) P := integrable_of_mem_interior_integrableExpSet hexp
  have hZ_mean : (∫ ω, Z_n ω ∂P) = 0 := by
    dsimp [Z_n, normalizedSampleMean]
    rw [integral_const_mul,
      integral_sub (integrable_sampleMean fun j => (hid i j).integrable_snd hX_int)
        (integrable_const μ),
      theorem_6_1_identDistrib P hn hid i hX_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, mul_zero]
  have hZ_cum1 : Hansen_PSE.Common.cumulant Z_n P 1 = 0 := by
    rw [Hansen_PSE.Common.cumulant_one hZ_exp]
    exact hZ_mean
  let μZ : Measure ℝ := P.map Z_n
  have : IsProbabilityMeasure μZ :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hrec_Z : ∀ m : ℕ,
      (∫ x : ℝ, x ^ (m + 1) ∂μZ) =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * Hansen_PSE.Common.cumulant Z_n P (j + 1) *
            ∫ x : ℝ, x ^ (m - j) ∂μZ := by
    intro m
    have hmap_pow : ∀ d : ℕ, (∫ x : ℝ, x ^ d ∂μZ) = ∫ ω, Z_n ω ^ d ∂P :=
      fun d => integral_map hZ_meas.aemeasurable ((continuous_pow d).aestronglyMeasurable)
    simp_rw [hmap_pow]
    exact Hansen_PSE.Common.moment_eq_sum_cumulant_mul_moment hZ_exp m
  have hcum_bridge : ∀ j : ℕ, 1 ≤ j →
      StatLean.AsymptoticStatistics.Cumulant.cumulant id j μZ =
        Hansen_PSE.Common.cumulant Z_n P j :=
    StatLean.AsymptoticStatistics.Cumulant.cumulant_unique hrec_Z
  have hpart := StatLean.AsymptoticStatistics.Cumulant.partSum_mixedCumulant_const
    μZ (id : ℝ → ℝ) (Finset.univ : Finset (Fin r))
  simp only [StatLean.AsymptoticStatistics.Cumulant.partSum, Finset.card_univ, Fintype.card_fin,
    id_eq] at hpart
  have hmap_r : (∫ x : ℝ, x ^ r ∂μZ) = ∫ ω, Z_n ω ^ r ∂P :=
    integral_map hZ_meas.aemeasurable ((continuous_pow r).aestronglyMeasurable)
  rw [← hmap_r, ← hpart]
  have hblock : ∀ (fp : Finpartition (Finset.univ : Finset (Fin r))) (B : Finset (Fin r)),
      B ∈ fp.parts →
      StatLean.AsymptoticStatistics.Cumulant.mixedCumulant μZ (fun _ : Fin r => (id : ℝ → ℝ)) B =
        Hansen_PSE.Common.cumulant Z_n P #B := by
    intro fp B hB
    have hB_pos : 1 ≤ #B := Finset.card_pos.mpr (fp.nonempty_of_mem_parts hB)
    rw [StatLean.AsymptoticStatistics.Cumulant.mixedCumulant_const_fun μZ id #B B rfl,
      hcum_bridge #B hB_pos]
  have hsum_Z :
      (∑ fp : Finpartition (Finset.univ : Finset (Fin r)),
        ∏ B ∈ fp.parts,
          StatLean.AsymptoticStatistics.Cumulant.mixedCumulant μZ (fun _ : Fin r => id) B) =
      ∑ fp : Finpartition (Finset.univ : Finset (Fin r)),
        ∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant Z_n P #B :=
    Finset.sum_congr rfl fun fp _ => Finset.prod_congr rfl fun B hB => hblock fp B hB
  rw [hsum_Z]
  have hvanish : ∀ fp : Finpartition (Finset.univ : Finset (Fin r)),
      ¬ (∀ B ∈ fp.parts, 2 ≤ #B) →
      (∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant Z_n P #B) = 0 := by
    intro fp hnot
    push Not at hnot
    obtain ⟨B, hB, hlt⟩ := hnot
    have hB1 : #B = 1 := by
      have hpos : 1 ≤ #B := Finset.card_pos.mpr (fp.nonempty_of_mem_parts hB)
      omega
    exact Finset.prod_eq_zero hB (by rw [hB1, hZ_cum1])
  rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun fp _ hnot =>
    hvanish fp fun hall => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ fp, hall⟩))]
  refine Finset.sum_congr rfl fun fp hfp => ?_
  have hall : ∀ B ∈ fp.parts, 2 ≤ #B := (Finset.mem_filter.mp hfp).2
  have hscale_B : ∀ B ∈ fp.parts,
      Hansen_PSE.Common.cumulant Z_n P #B =
        (n : ℝ) ^ (1 - (#B : ℝ) / 2) * Hansen_PSE.Common.cumulant (X i) P #B :=
    fun B hB => result_6_17_cumulants_normalized_sample_mean P hn hm hind hid i hexp (hall B hB)
  rw [Finset.prod_congr rfl hscale_B, Finset.prod_mul_distrib]
  congr 1
  have hrpow_sum :
      ∀ s : Finset (Finset (Fin r)),
        (∏ B ∈ s, (n : ℝ) ^ (1 - (#B : ℝ) / 2)) =
          (n : ℝ) ^ (∑ B ∈ s, (1 - (#B : ℝ) / 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert B s hBs ihs =>
      rw [Finset.prod_insert hBs, Finset.sum_insert hBs, ihs, Real.rpow_add hn_pos]
  rw [hrpow_sum fp.parts]
  congr 1
  have hcards : (∑ B ∈ fp.parts, (#B : ℝ)) = (r : ℝ) := by
    have hc := sum_card_parts fp
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div, hcards]

/-- PSE Result (6.17 odd and even higher moments).
Combined partition formula, odd-order expansion (`Odd r`), odd-order `Icc` form (`3 ≤ r`), and
even-order expansion (`Even r`, with corrected leading Gaussian term `(r - 1)‼ * σ ^ r`) with
`n`-independent coefficients `oddMomentCoeff (P.map (X i))` and `evenMomentCoeff (P.map (X i))`. -/
theorem result_6_17_odd_even_higher_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hexp : 0 ∈ interior (integrableExpSet (X i) P)) :
    let Z_n := normalizedSampleMean X (∫ ω', X i ω' ∂P)
    let μX := P.map (X i)
    let σ := Real.sqrt (Var[X i; P])
    (∀ r : ℕ,
      (∫ ω, Z_n ω ^ r ∂P) =
        ∑ fp ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin r)))).filter
            (fun fp => ∀ B ∈ fp.parts, 2 ≤ #B),
          (n : ℝ) ^ ((#fp.parts : ℝ) - (r : ℝ) / 2) *
            ∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant (X i) P #B) ∧
    (∀ r : ℕ, Odd r →
      (∫ ω, Z_n ω ^ r ∂P) =
        ∑ j ∈ Finset.range ((r - 1) / 2),
          oddMomentCoeff μX r j * (n : ℝ) ^ (-(1 : ℝ) / 2 - (j : ℝ))) ∧
    (∀ r : ℕ, Odd r → 3 ≤ r →
      (∫ ω, Z_n ω ^ r ∂P) =
        ∑ j ∈ Finset.Icc 0 ((r - 3) / 2),
          oddMomentCoeff μX r j * (n : ℝ) ^ (-(1 : ℝ) / 2 - (j : ℝ))) ∧
    (∀ r : ℕ, Even r →
      (∫ ω, Z_n ω ^ r ∂P) =
        ((r - 1)‼ : ℝ) * σ ^ r +
          ∑ j ∈ Finset.Icc 1 ((r - 2) / 2),
            evenMomentCoeff μX r j * (n : ℝ) ^ (-(j : ℝ))) := by
  classical
  dsimp only
  have hcum_map : ∀ m : ℕ,
      Hansen_PSE.Common.cumulant id (P.map (X i)) m = Hansen_PSE.Common.cumulant (X i) P m := by
    intro m
    have hmgf : mgf id (P.map (X i)) = mgf (X i) P := mgf_id_map (μ := P) (hm i).aemeasurable
    have hcgf : cgf id (P.map (X i)) = cgf (X i) P := by
      ext t
      rw [cgf, cgf, hmgf]
    rw [Hansen_PSE.Common.cumulant, Hansen_PSE.Common.cumulant, hcgf]
  have hodd_range : ∀ r : ℕ, Odd r →
      (∫ ω, normalizedSampleMean X (∫ ω', X i ω' ∂P) ω ^ r ∂P) =
        ∑ j ∈ Finset.range ((r - 1) / 2),
          oddMomentCoeff (P.map (X i)) r j * (n : ℝ) ^ (-(1 : ℝ) / 2 - (j : ℝ)) := by
    intro r hodd
    obtain ⟨k, rfl⟩ := hodd
    rw [result_6_17_partition_formula P hn hm hind hid i hexp (2 * k + 1)]
    let goodParts :=
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (2 * k + 1))))).filter
        (fun fp => ∀ B ∈ fp.parts, 2 ≤ #B)
    have hparts_bounds : ∀ fp ∈ goodParts, 1 ≤ #fp.parts ∧ #fp.parts ≤ k := by
      intro fp hfp
      have hall : ∀ B ∈ fp.parts, 2 ≤ #B := (Finset.mem_filter.mp hfp).2
      have hsum : ∑ B ∈ fp.parts, #B = 2 * k + 1 := by
        simpa using sum_card_parts fp
      have h2m : 2 * #fp.parts ≤ 2 * k + 1 := by
        calc 2 * #fp.parts = ∑ _B ∈ fp.parts, 2 := by simp [mul_comm]
          _ ≤ ∑ B ∈ fp.parts, #B := Finset.sum_le_sum hall
          _ = 2 * k + 1 := hsum
      have hpos : 1 ≤ #fp.parts := by
        by_contra h0
        have he0 : fp.parts = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he0, Finset.sum_empty] at hsum
        omega
      exact ⟨hpos, by omega⟩
    have hr1 : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hr1,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun fp : Finpartition (Finset.univ : Finset (Fin (2 * k + 1))) => k - #fp.parts)
        (t := Finset.range k)
        (fun fp hfp => by
          obtain ⟨h1, h2⟩ := hparts_bounds fp hfp
          exact Finset.mem_range.mpr (by omega))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hfib :
        goodParts.filter (fun fp => k - #fp.parts = j) =
          (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (2 * k + 1))))).filter
            (fun fp => (∀ B ∈ fp.parts, 2 ≤ #B) ∧ #fp.parts = (2 * k + 1 - 1) / 2 - j) := by
      ext fp
      simp only [goodParts, Finset.mem_filter, Finset.mem_univ, true_and, hr1]
      constructor
      · rintro ⟨hall, hsub⟩
        have hle : #fp.parts ≤ k :=
          (hparts_bounds fp (Finset.mem_filter.mpr ⟨Finset.mem_univ fp, hall⟩)).2
        exact ⟨hall, by omega⟩
      · rintro ⟨hall, heq⟩
        exact ⟨hall, by omega⟩
    have hexp_eq : ∀ fp ∈ goodParts.filter (fun fp => k - #fp.parts = j),
        (n : ℝ) ^ ((#fp.parts : ℝ) - ((2 * k + 1 : ℕ) : ℝ) / 2) *
          (∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant (X i) P #B) =
        (∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant id (P.map (X i)) #B) *
          (n : ℝ) ^ (-(1 : ℝ) / 2 - (j : ℝ)) := by
      intro fp hfp
      rw [hfib, Finset.mem_filter] at hfp
      have hp_eq : #fp.parts = k - j := by rw [hfp.2.2, hr1]
      simp_rw [hcum_map]
      rw [mul_comm]
      congr 2
      rw [hp_eq, Nat.cast_sub hjk.le]
      push_cast
      ring
    rw [Finset.sum_congr rfl hexp_eq, ← Finset.sum_mul, hfib]
    rfl
  refine ⟨result_6_17_partition_formula P hn hm hind hid i hexp, hodd_range, ?_, ?_⟩
  · -- Odd `3 ≤ r`: `Finset.Icc 0 ((r - 3) / 2) = Finset.range ((r - 1) / 2)`:
    intro r hodd hr3
    rw [hodd_range r hodd]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
    omega
  · -- Even `r`:
    intro r heven
    obtain ⟨m, rfl⟩ := heven
    rw [← two_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [probReal_univ]
    rw [result_6_17_partition_formula P hn hm hind hid i hexp (2 * m)]
    let goodParts :=
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (2 * m))))).filter
        (fun fp => ∀ B ∈ fp.parts, 2 ≤ #B)
    have hparts_bounds : ∀ fp ∈ goodParts, 1 ≤ #fp.parts ∧ #fp.parts ≤ m := by
      intro fp hfp
      have hall : ∀ B ∈ fp.parts, 2 ≤ #B := (Finset.mem_filter.mp hfp).2
      have hsum : ∑ B ∈ fp.parts, #B = 2 * m := by simpa using sum_card_parts fp
      have h2p : 2 * #fp.parts ≤ 2 * m := by
        calc 2 * #fp.parts = ∑ _B ∈ fp.parts, 2 := by simp [mul_comm]
          _ ≤ ∑ B ∈ fp.parts, #B := Finset.sum_le_sum hall
          _ = 2 * m := hsum
      have hpos : 1 ≤ #fp.parts := by
        by_contra h0
        have he0 : fp.parts = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he0, Finset.sum_empty] at hsum
        omega
      exact ⟨hpos, by omega⟩
    rw [← Finset.sum_filter_add_sum_filter_not goodParts (fun fp => #fp.parts = m)]
    congr 1
    · have hpair_iff :
          goodParts.filter (fun fp => #fp.parts = m) =
            (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (2 * m))))).filter
              (fun fp => ∀ B ∈ fp.parts, #B = 2) := by
        ext fp
        simp only [goodParts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hall, hpm⟩
          intro B hB
          have hsum : ∑ C ∈ fp.parts, #C = 2 * m := by simpa using sum_card_parts fp
          have hsub_sum : ∑ C ∈ fp.parts, (#C - 2) = 0 := by
            have h1 : ∑ C ∈ fp.parts, (#C - 2 + 2) = 2 * m := by
              refine (Finset.sum_congr rfl fun C hC => ?_).trans hsum
              have := hall C hC; omega
            rw [Finset.sum_add_distrib, Finset.sum_const, hpm, smul_eq_mul] at h1
            omega
          have hB0 : #B - 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsub_sum B hB
          have := hall B hB
          omega
        · intro hpair
          refine ⟨fun B hB => by rw [hpair B hB], ?_⟩
          have hsum : ∑ B ∈ fp.parts, #B = 2 * m := by simpa using sum_card_parts fp
          rw [Finset.sum_congr rfl (fun B hB => hpair B hB), Finset.sum_const, smul_eq_mul] at hsum
          omega
      have hpair_val : ∀ fp ∈ goodParts.filter (fun fp => #fp.parts = m),
          (n : ℝ) ^ ((#fp.parts : ℝ) - ((2 * m : ℕ) : ℝ) / 2) *
            (∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant (X i) P #B) =
          (Real.sqrt (Var[X i; P])) ^ (2 * m) := by
        intro fp hfp
        have hpm : #fp.parts = m := (Finset.mem_filter.mp hfp).2
        have hpairs : ∀ B ∈ fp.parts, #B = 2 := by
          rw [hpair_iff, Finset.mem_filter] at hfp
          exact hfp.2
        have hexp0 : (#fp.parts : ℝ) - ((2 * m : ℕ) : ℝ) / 2 = 0 := by
          rw [hpm]; push_cast; ring
        rw [hexp0, Real.rpow_zero, one_mul,
          Finset.prod_congr rfl (fun B hB => by rw [hpairs B hB]),
          Finset.prod_const, hpm, Hansen_PSE.Common.cumulant_two hexp,
          pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
      rw [Finset.sum_congr rfl hpair_val, Finset.sum_const, hpair_iff, nsmul_eq_mul]
      congr 1
      have hcp := card_pair_finpartitions m (Finset.univ : Finset (Fin (2 * m))) (by simp)
      exact_mod_cast (by convert hcp)
    · have hIcc_eq : (2 * m - 2) / 2 = m - 1 := by omega
      have hm_div : (2 * m) / 2 = m := by omega
      rw [hIcc_eq,
        ← Finset.sum_fiberwise_of_maps_to
          (g := fun fp : Finpartition (Finset.univ : Finset (Fin (2 * m))) => m - #fp.parts)
          (t := Finset.Icc 1 (m - 1))
          (fun fp hfp => by
            obtain ⟨hmemP, hne_m⟩ := Finset.mem_filter.mp hfp
            obtain ⟨h1, h2⟩ := hparts_bounds fp hmemP
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      have hfib :
          (goodParts.filter (fun fp => ¬ #fp.parts = m)).filter (fun fp => m - #fp.parts = j) =
            (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (2 * m))))).filter
              (fun fp => (∀ B ∈ fp.parts, 2 ≤ #B) ∧ #fp.parts = (2 * m) / 2 - j) := by
        ext fp
        simp only [goodParts, Finset.mem_filter, Finset.mem_univ, true_and, hm_div]
        constructor
        · rintro ⟨⟨hall, _⟩, hsub⟩
          have hle : #fp.parts ≤ m :=
            (hparts_bounds fp (Finset.mem_filter.mpr ⟨Finset.mem_univ fp, hall⟩)).2
          exact ⟨hall, by omega⟩
        · rintro ⟨hall, heq⟩
          exact ⟨⟨hall, by omega⟩, by omega⟩
      have hexp_eq :
          ∀ fp ∈ (goodParts.filter (fun fp => ¬ #fp.parts = m)).filter (fun fp => m - #fp.parts = j),
          (n : ℝ) ^ ((#fp.parts : ℝ) - ((2 * m : ℕ) : ℝ) / 2) *
            (∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant (X i) P #B) =
          (∏ B ∈ fp.parts, Hansen_PSE.Common.cumulant id (P.map (X i)) #B) *
            (n : ℝ) ^ (-(j : ℝ)) := by
        intro fp hfp
        rw [hfib, Finset.mem_filter] at hfp
        have hp_eq : #fp.parts = m - j := by rw [hfp.2.2, hm_div]
        simp_rw [hcum_map]
        rw [mul_comm]
        congr 2
        rw [hp_eq, Nat.cast_sub (by omega : j ≤ m)]
        push_cast
        ring
      rw [Finset.sum_congr rfl hexp_eq, ← Finset.sum_mul, hfib]
      rfl

/-! ### Sections 6.18-6.22: Exact Normal Sampling Theory (Theorems 6.11-6.14 & Result 6.19) -/

/-- PSE Theorem 6.11.
If `0 < n` and `X_1, ..., X_n` are i.i.d. `gaussianReal μ v`, then
`P.map (sampleMean X) = gaussianReal μ (v / n)`. -/
theorem theorem_6_11 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P) :
    P.map (sampleMean X) = gaussianReal μ (v / (n : ℝ≥0)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hgauss_i : ∀ i : Fin n, HasGaussianLaw (X i) P := fun i => (hX i).hasGaussianLaw
  have hgauss_sum : HasGaussianLaw (fun ω => ∑ i : Fin n, X i ω) P :=
    hind.hasGaussianLaw_fun_sum hgauss_i
  have hgauss_mean : HasGaussianLaw (sampleMean X) P :=
    hgauss_sum.fun_smul (n : ℝ)⁻¹
  have hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P :=
    fun j k => ⟨(hX j).aemeasurable, (hX k).aemeasurable, (hX j).map_eq.trans (hX k).map_eq.symm⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hXi₀_L2 : MemLp (X i₀) 2 P := (hgauss_i i₀).memLp_two
  have hmean_X : (∫ ω, X i₀ ω ∂P) = μ := by
    refine (integral_map (hX i₀).aemeasurable aestronglyMeasurable_id).symm.trans ?_
    simp only [id_eq]
    rw [(hX i₀).map_eq, integral_id_gaussianReal]
  have hvar_X : Var[X i₀; P] = (v : ℝ) := by
    rw [← variance_id_map (hX i₀).aemeasurable, (hX i₀).map_eq, variance_id_gaussianReal]
  rw [hgauss_mean.map_eq_gaussianReal,
    theorem_6_1_identDistrib P hn hid i₀ (hXi₀_L2.integrable one_le_two), hmean_X,
    theorem_6_3 P hn hind hid i₀ hXi₀_L2, hvar_X]
  congr 1
  ext
  simp only [Real.coe_toNNReal', NNReal.coe_div, NNReal.coe_natCast]
  exact max_eq_left (div_nonneg v.coe_nonneg (Nat.cast_nonneg n))

/-- PSE Result (6.19 independence of residuals and sample mean).
Under normal sampling `X_i ~ᵢᵢᵈ gaussianReal μ v` (`0 < n`), the residual vector
`ê ω i = X_i ω - X̄_n ω` is independent of `X̄_n`, and hence `h ∘ ê` is independent of `X̄_n` for
every measurable function `h`. -/
theorem result_6_19_independence_residuals_sample_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P) :
    IndepFun (fun ω (i : Fin n) => X i ω - sampleMean X ω) (sampleMean X) P ∧
      ∀ {β : Type*} [MeasurableSpace β] {h : (Fin n → ℝ) → β}, Measurable h →
        IndepFun (fun ω => h (fun i => X i ω - sampleMean X ω)) (sampleMean X) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hgauss_vec : HasGaussianLaw (fun ω (i : Fin n) => X i ω) P :=
    hind.hasGaussianLaw fun i => (hX i).hasGaussianLaw
  let L_mean : (Fin n → ℝ) →L[ℝ] ℝ := (n : ℝ)⁻¹ • ∑ j : Fin n, ContinuousLinearMap.proj j
  let L_res : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin n → ℝ) - ContinuousLinearMap.pi (fun _ : Fin n => L_mean)
  let L_unit : (Fin n → ℝ) →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi (fun _ : Unit => L_mean)
  have hfun : (fun ω => (L_res.prod L_unit) (fun i => X i ω)) =
      (fun ω => (fun i : Fin n => X i ω - sampleMean X ω, fun _ : Unit => sampleMean X ω)) := by
    ext ω i <;> simp [L_res, L_unit, L_mean, sampleMean, Finset.mul_sum]
  have hjoint : HasGaussianLaw
      (fun ω => (fun i : Fin n => X i ω - sampleMean X ω, fun _ : Unit => sampleMean X ω)) P := by
    rw [← hfun]
    exact hgauss_vec.map_fun (L_res.prod L_unit)
  have hL2 : ∀ i : Fin n, MemLp (X i) 2 P := fun i => ((hX i).hasGaussianLaw).memLp_two
  have hmean_L2 : MemLp (sampleMean X) 2 P := memLp_sampleMean hL2
  have hvar_X : ∀ i : Fin n, Var[X i; P] = (v : ℝ) := by
    intro i
    rw [← variance_id_map (hX i).aemeasurable, (hX i).map_eq, variance_id_gaussianReal]
  have hcov_zero : ∀ (i : Fin n) (_ : Unit),
      cov[fun ω => X i ω - sampleMean X ω, sampleMean X; P] = 0 := by
    intro i _
    have hsub : (fun ω => X i ω - sampleMean X ω) = X i - sampleMean X := rfl
    rw [hsub, sub_eq_add_neg, covariance_add_left (hL2 i) hmean_L2.neg hmean_L2,
      covariance_neg_left, covariance_self hmean_L2.aemeasurable]
    have hcov_i : cov[X i, sampleMean X; P] = (v : ℝ) / (n : ℝ) := by
      unfold sampleMean
      rw [covariance_const_mul_right,
        covariance_fun_sum_right hL2 (hL2 i), Finset.sum_eq_single i]
      · rw [covariance_self (hL2 i).aemeasurable, hvar_X i, div_eq_inv_mul]
      · intro j _ hji
        exact (hind.indepFun hji.symm).covariance_eq_zero (hL2 i) (hL2 j)
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hvar_bar : Var[sampleMean X; P] = (v : ℝ) / (n : ℝ) :=
      theorem_6_3_pairwise P hn (fun _ _ hij => hind.indepFun hij) hL2 hvar_X
    linarith [hcov_i, hvar_bar]
  have hind_unit :
      IndepFun (fun ω (i : Fin n) => X i ω - sampleMean X ω) (fun ω (_ : Unit) => sampleMean X ω) P :=
    hjoint.indepFun_of_covariance_eval hcov_zero
  have hind_res : IndepFun (fun ω (i : Fin n) => X i ω - sampleMean X ω) (sampleMean X) P :=
    hind_unit.comp measurable_id (measurable_pi_apply ())
  exact ⟨hind_res, fun hh => hind_res.comp hh measurable_id⟩

/-- PSE Theorem 6.12.
Cochran / Student-Helmert theorem under normal sampling (`2 ≤ n`, `0 < v`,
`X_i ~ᵢᵢᵈ gaussianReal μ v`):
1. `P.map (sampleMean X) = gaussianReal μ (v / n)`
2. `P.map (fun ω => ((n : ℝ) - 1) * sampleVar X ω / (v : ℝ)) = chiSquared (n - 1)`
3. `IndepFun (sampleMean X) (sampleVar X) P`. -/
theorem theorem_6_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hm : ∀ i : Fin n, Measurable (X i))
    {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P) :
    P.map (sampleMean X) = gaussianReal μ (v / (n : ℝ≥0)) ∧
      P.map (fun ω => ((n : ℝ) - 1) * sampleVar X ω / (v : ℝ)) =
        Hansen_PSE.Common.chiSquared (n - 1) ∧
      IndepFun (sampleMean X) (sampleVar X) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn_pos : 0 < n := by omega
  have hv_real : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_real
  have hpart1 : P.map (sampleMean X) = gaussianReal μ (v / (n : ℝ≥0)) :=
    theorem_6_11 P hn_pos hind hX
  have hpart3 : IndepFun (sampleMean X) (sampleVar X) P := by
    have hres := (result_6_19_independence_residuals_sample_mean P hn_pos hind hX).2
      (h := fun e : Fin n → ℝ => ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, e i ^ 2)
      ((Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).pow_const 2).const_mul _)
    exact hres.symm
  refine ⟨hpart1, ?_, hpart3⟩
  let Zc : Fin n → Ω → ℝ := fun i ω => (Real.sqrt (v : ℝ))⁻¹ * (X i ω + (-μ))
  have hZc_meas : ∀ i : Fin n, Measurable (Zc i) :=
    fun i => ((hm i).add_const (-μ)).const_mul _
  have hZc_ind : iIndepFun Zc P :=
    hind.comp (fun _ => fun x : ℝ => (Real.sqrt (v : ℝ))⁻¹ * (x + (-μ)))
      (fun _ => (measurable_id.add_const (-μ)).const_mul _)
  have hZc_law : ∀ i : Fin n, P.map (Zc i) = gaussianReal 0 1 := by
    intro i
    change P.map ((fun y => (Real.sqrt (v : ℝ))⁻¹ * y) ∘ (fun x => x + (-μ)) ∘ X i) = _
    rw [← Measure.map_map (measurable_const_mul _) ((measurable_add_const (-μ)).comp (hm i)),
      ← Measure.map_map (measurable_add_const (-μ)) (hm i), (hX i).map_eq,
      gaussianReal_map_add_const, add_neg_cancel,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hv_real.le, inv_mul_cancel₀ hv_real.ne']
  let Zvec : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (fun i => Zc i ω)
  have hZvec_meas : Measurable Zvec :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_iff.mpr hZc_meas)
  have hZvec_law : P.map Zvec = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    change P.map (MeasurableEquiv.toLp 2 (Fin n → ℝ) ∘ fun ω i => Zc i ω) = _
    rw [← Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
      (measurable_pi_iff.mpr hZc_meas),
      hZc_ind.map_fun_eq_pi_map (fun i => (hZc_meas i).aemeasurable)]
    simp_rw [hZc_law]
    exact map_pi_eq_stdGaussian
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (Real.sqrt n)⁻¹)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ _i : Fin n, ‖(Real.sqrt n)⁻¹‖ ^ 2 = 1 := by
      simp only [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hn_rpos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn_rpos.ne']
    rw [hsq, Real.sqrt_one]
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have horn_s : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n => u₀)) := by
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · simp [hu₀_norm]
    · exfalso
      exact hjk (Subtype.ext (by simp [Set.mem_singleton_iff.mp j.2, Set.mem_singleton_iff.mp k.2]))
  obtain ⟨b, hb₀⟩ := horn_s.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).trans (Fintype.card_fin n).symm)
  have hb_i₀ : b i₀ = u₀ := hb₀ i₀ (Set.mem_singleton i₀)
  let Yrot : Fin n → Ω → ℝ := fun k ω => (b.repr (Zvec ω)) k
  have hYrot_meas : ∀ k : Fin n, Measurable (Yrot k) :=
    fun k => ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp
      (b.repr.continuous.measurable.comp hZvec_meas)) |> fun hm_pi =>
        (measurable_pi_apply k).comp hm_pi
  have hYrot_pi :
      P.map (fun ω k => Yrot k ω) = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    have h1 : P.map (b.repr ∘ Zvec) = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      rw [← Measure.map_map b.repr.continuous.measurable hZvec_meas, hZvec_law, stdGaussian_map]
    have h2 :
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm =
          Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      rw [← map_pi_eq_stdGaussian]
      change ((Measure.pi fun _ : Fin n => gaussianReal 0 1).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ))).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = _
      rw [Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    change P.map ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ∘ (b.repr ∘ Zvec)) = _
    rw [← Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
      (b.repr.continuous.measurable.comp hZvec_meas), h1, h2]
  have hYrot_law : ∀ k : Fin n, P.map (Yrot k) = gaussianReal 0 1 := by
    intro k
    have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k
    change P.map (Function.eval k ∘ fun ω j => Yrot j ω) = _
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_iff.mpr hYrot_meas),
      hYrot_pi, hmp.map_eq]
  let m_df : ℕ := n - 1
  have hm_df_pos : 0 < m_df := by omega
  have hm_eq : m_df + 1 = n := by omega
  let e_fin : Fin (m_df + 1) ≃ Fin n := finCongr hm_eq
  have he0 : e_fin 0 = i₀ := by ext; simp [e_fin, i₀]
  let W : Fin m_df → Ω → ℝ := fun j ω => Yrot (e_fin j.succ) ω
  have hW_meas : ∀ j : Fin m_df, Measurable (W j) := fun j => hYrot_meas (e_fin j.succ)
  have hW_law : ∀ j : Fin m_df, P.map (W j) = gaussianReal 0 1 :=
    fun j => hYrot_law (e_fin j.succ)
  have hW_ind : iIndepFun W P := by
    have hY_ind : iIndepFun Yrot P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun k => (hYrot_meas k).aemeasurable)]
      simp_rw [hYrot_law]
      exact hYrot_pi
    exact hY_ind.precomp (e_fin.injective.comp (Fin.succ_injective m_df))
  have hQ_eq : (fun ω => ((n : ℝ) - 1) * sampleVar X ω / (v : ℝ)) =
      fun ω => ∑ j : Fin m_df, (W j ω) ^ 2 := by
    ext ω
    have hnorm : ∑ k : Fin n, (Yrot k ω) ^ 2 = ∑ i : Fin n, (Zc i ω) ^ 2 := by
      have h1 : ‖b.repr (Zvec ω)‖ ^ 2 = ‖Zvec ω‖ ^ 2 := by rw [b.repr.norm_map]
      simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.norm_eq_abs, sq_abs] at h1
      exact h1
    have hsplit_sum :
        ∑ k : Fin n, (Yrot k ω) ^ 2 = (Yrot i₀ ω) ^ 2 + ∑ j : Fin m_df, (W j ω) ^ 2 := by
      rw [← e_fin.sum_comp (fun k => (Yrot k ω) ^ 2), Fin.sum_univ_succ, he0]
    have hY0 : Yrot i₀ ω = Real.sqrt n * (sampleMean X ω - μ) / Real.sqrt (v : ℝ) := by
      change (b.repr (Zvec ω)) i₀ = _
      rw [OrthonormalBasis.repr_apply_apply, hb_i₀, PiLp.inner_apply]
      simp only [u₀, Zvec, Zc, RCLike.inner_apply, conj_trivial]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
      have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_rpos.le
      unfold sampleMean
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_rpos.ne', hsn_ne, hsv_pos.ne']
      rw [hsq_n]
      ring
    have hZc_sum : ∑ i : Fin n, (Zc i ω) ^ 2 = (∑ i : Fin n, (X i ω - μ) ^ 2) / (v : ℝ) := by
      have hterm : ∀ i : Fin n, (Zc i ω) ^ 2 = (X i ω - μ) ^ 2 / (v : ℝ) := by
        intro i
        dsimp [Zc]
        rw [mul_pow, inv_pow, Real.sq_sqrt hv_real.le, sub_eq_add_neg, div_eq_inv_mul]
      simp_rw [hterm, ← Finset.sum_div]
    have hY0_sq : (Yrot i₀ ω) ^ 2 = (n : ℝ) * (sampleMean X ω - μ) ^ 2 / (v : ℝ) := by
      rw [hY0, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hv_real.le]
    have hvar_id := pluginSampleVar_eq_sub hn_pos X μ ω
    unfold pluginSampleVar knownMeanSampleVar at hvar_id
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hs_eq : ((n : ℝ) - 1) * sampleVar X ω = ∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2 := by
      unfold sampleVar
      field_simp [hn1_ne]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsum_res :
        ∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2 =
          (∑ i : Fin n, (X i ω - μ) ^ 2) - (n : ℝ) * (sampleMean X ω - μ) ^ 2 := by
      have hmul := congrArg ((n : ℝ) * ·) hvar_id
      field_simp [hn0] at hmul
      linarith
    have hW_sum : ∑ j : Fin m_df, (W j ω) ^ 2 = (∑ k : Fin n, (Yrot k ω) ^ 2) - (Yrot i₀ ω) ^ 2 := by
      linarith [hsplit_sum]
    rw [hW_sum, hnorm, hZc_sum, hY0_sq, hs_eq, hsum_res, sub_div]
  rw [hQ_eq]
  exact StatLean.MultipleTesting.map_sum_sq_eq_chiSquared hm_df_pos P W hW_meas hW_law hW_ind

/-- PSE Theorem 6.13.
Exact Student `t` distribution of the studentized ratio under normal sampling
(`2 ≤ n`, `0 < v`, `X_i ~ᵢᵢᵈ gaussianReal μ v`):
`P.map (fun ω => √n * (sampleMean X ω - μ) / sampleStdDev X ω) = studentT (n - 1)`. -/
theorem theorem_6_13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hm : ∀ i : Fin n, Measurable (X i))
    {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P) :
    P.map (fun ω => Real.sqrt n * (sampleMean X ω - μ) / sampleStdDev X ω) =
      Hansen_PSE.Common.studentT ((n : ℝ) - 1) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hv_real : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_real
  have hr_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨hmean_law, hchi_law, hind_ms⟩ := theorem_6_12 P hn hm hv hind hX
  let Z_stat : Ω → ℝ := fun ω => (Real.sqrt n / Real.sqrt (v : ℝ)) * (sampleMean X ω + (-μ))
  let Q_stat : Ω → ℝ := fun ω => ((n : ℝ) - 1) * sampleVar X ω / (v : ℝ)
  have hZ_meas : Measurable Z_stat :=
    ((measurable_sampleMean hm).add_const (-μ)).const_mul _
  have hQ_meas : Measurable Q_stat :=
    ((measurable_sampleVar hm).const_mul ((n : ℝ) - 1)).div_const (v : ℝ)
  have hZQ_ind : IndepFun Z_stat Q_stat P := by
    exact hind_ms.comp
      ((measurable_id.add_const (-μ)).const_mul (Real.sqrt n / Real.sqrt (v : ℝ)))
      ((measurable_id.const_mul ((n : ℝ) - 1)).div_const (v : ℝ))
  have hZ_law : HasLaw Z_stat (gaussianReal 0 1) P := by
    refine ⟨hZ_meas.aemeasurable, ?_⟩
    change P.map ((fun y => (Real.sqrt n / Real.sqrt (v : ℝ)) * y) ∘
      (fun x => x + (-μ)) ∘ sampleMean X) = _
    rw [← Measure.map_map (measurable_const_mul _) ((measurable_add_const (-μ)).comp (measurable_sampleMean hm)),
      ← Measure.map_map (measurable_add_const (-μ)) (measurable_sampleMean hm),
      hmean_law, gaussianReal_map_add_const, add_neg_cancel,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one,
      div_pow, Real.sq_sqrt hn_rpos.le, Real.sq_sqrt hv_real.le]
    field_simp [hn_rpos.ne', hv_real.ne']
  have hchi_cast : Hansen_PSE.Common.chiSquared (n - 1) = Hansen_PSE.Common.chiSqReal ((n : ℝ) - 1) := by
    unfold Hansen_PSE.Common.chiSquared
    congr 1
    have hle : 1 ≤ n := by omega
    rw [Nat.cast_sub hle, Nat.cast_one]
  have hQ_law : HasLaw Q_stat (Hansen_PSE.Common.chiSqReal ((n : ℝ) - 1)) P :=
    ⟨hQ_meas.aemeasurable, hchi_law.trans hchi_cast⟩
  have hT_law := Hansen_PSE.Common.hasLaw_studentT_of_stdNormal_chiSq hr_pos hZQ_ind hZ_law hQ_law
  have hpt : (fun ω => Z_stat ω / Real.sqrt (Q_stat ω / ((n : ℝ) - 1))) =
      fun ω => Real.sqrt n * (sampleMean X ω - μ) / sampleStdDev X ω := by
    ext ω
    have hQ_div : Q_stat ω / ((n : ℝ) - 1) = sampleVar X ω / (v : ℝ) := by
      dsimp [Q_stat]
      field_simp [hr_pos.ne']
    rw [hQ_div, Real.sqrt_div (sampleVar_nonneg X ω), ← sampleStdDev]
    dsimp [Z_stat]
    rw [sub_eq_add_neg]
    by_cases hs0 : sampleStdDev X ω = 0
    · simp [hs0]
    · field_simp [hsv_pos.ne', hs0]
  rw [← hpt]
  exact hT_law.map_eq

/-- PSE Theorem 6.14.
Exact multivariate normal distribution of the sample mean: if `0 < n`, `S.PosSemidef`, and
`X_1, ..., X_n : Ω → EuclideanSpace ℝ (Fin m)` are i.i.d. `multivariateGaussian μ S`, then
`P.map (fun ω => (n : ℝ)⁻¹ • ∑ i, X i ω) = multivariateGaussian μ ((n : ℝ)⁻¹ • S)`. -/
theorem theorem_6_14 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {S : Matrix (Fin m) (Fin m) ℝ}
    (hind : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) (multivariateGaussian μ S) P)
    (hS : S.PosSemidef) :
    P.map (fun ω => (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω) =
      multivariateGaussian μ ((n : ℝ)⁻¹ • S) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn_c0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hSn_psd : ((n : ℝ)⁻¹ • S).PosSemidef := hS.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  let S_sum : Ω → EuclideanSpace ℝ (Fin m) := fun ω => ∑ i : Fin n, X i ω
  have hS_aem : AEMeasurable S_sum P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hX i).aemeasurable
  refine Measure.ext_of_charFun ?_
  ext t
  have hLHS_scale :
      charFun (P.map (fun ω => (n : ℝ)⁻¹ • S_sum ω)) t =
        charFun (P.map S_sum) ((n : ℝ)⁻¹ • t) := by
    have hmap : P.map (fun ω => (n : ℝ)⁻¹ • S_sum ω) =
        (P.map S_sum).map (fun y => (n : ℝ)⁻¹ • y) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_smul _).aemeasurable hS_aem).symm
    rw [hmap, charFun_apply, charFun_apply,
      integral_map (measurable_const_smul _).aemeasurable (by fun_prop)]
    congr 1 with y
    rw [real_inner_smul_left, real_inner_smul_right]
  have hprod_cf := hind.charFun_map_fun_sum_eq_prod (fun i => (hX i).aemeasurable)
  change charFun (P.map S_sum) = _ at hprod_cf
  rw [hLHS_scale, hprod_cf, Finset.prod_apply]
  have hterm : ∀ i : Fin n,
      charFun (P.map (X i)) ((n : ℝ)⁻¹ • t) =
        charFun (multivariateGaussian μ S) ((n : ℝ)⁻¹ • t) :=
    fun i => by rw [(hX i).map_eq]
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    charFun_multivariateGaussian hS ((n : ℝ)⁻¹ • t),
    charFun_multivariateGaussian hSn_psd t,
    ← Complex.exp_nat_mul]
  congr 1
  have hinn : ⟪(n : ℝ)⁻¹ • t, μ⟫ = (n : ℝ)⁻¹ * ⟪t, μ⟫ := real_inner_smul_left _ _ _
  have hquad :
      ((n : ℝ)⁻¹ • t).ofLp ⬝ᵥ S *ᵥ ((n : ℝ)⁻¹ • t).ofLp =
        ((n : ℝ)⁻¹) ^ 2 * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
    change ((n : ℝ)⁻¹ • t.ofLp) ⬝ᵥ S *ᵥ ((n : ℝ)⁻¹ • t.ofLp) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hquad_rhs :
      t.ofLp ⬝ᵥ ((n : ℝ)⁻¹ • S) *ᵥ t.ofLp =
        (n : ℝ)⁻¹ * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hinn, hquad, hquad_rhs]
  push_cast
  field_simp [hn_c0]

/-- PSE Result (6.17 cumulants of the normalized sample mean).
Moment version: no moment generating function is needed. Under i.i.d. sampling with
`0 < n`, `2 ≤ r` and `MemLp (X i) r P`, the moment cumulants
`StatLean.AsymptoticStatistics.Cumulant.cumulant` of `Z_n = √n * (X̄_n - μ)` satisfy
`κ_r (Z_n) = n ^ (1 - r / 2) * κ_r (X_i)`. -/
theorem result_6_17_cumulants_normalized_sample_mean_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) {r : ℕ} (hr : 2 ≤ r) (hLr : MemLp (X i) r P) :
    StatLean.AsymptoticStatistics.Cumulant.cumulant
        (normalizedSampleMean X (∫ ω', X i ω' ∂P)) r P =
      (n : ℝ) ^ (1 - (r : ℝ) / 2) *
        StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) r P := by
  set μ : ℝ := ∫ ω', X i ω' ∂P
  have hpow : ∀ {f : Ω → ℝ}, MemLp f r P → ∀ k ≤ r, Integrable (fun ω => f ω ^ k) P := by
    intro f hf k hk
    have hfk : MemLp f k P := hf.mono_exponent (by exact_mod_cast hk)
    exact (hfk.integrable_norm_pow').mono' (hf.aestronglyMeasurable.pow k)
      (ae_of_all _ fun ω => (norm_pow _ _).le)
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω - μ
  have hmY : ∀ j : Fin n, Measurable (Y j) := fun j => (hm j).sub_const μ
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ => fun x : ℝ => x - μ) (fun _ => measurable_id.sub_const μ)
  have hLrX : ∀ j : Fin n, MemLp (X j) r P := fun j => (hid i j).memLp_snd hLr
  have hLrY : ∀ j : Fin n, MemLp (Y j) r P := fun j => (hLrX j).sub (memLp_const μ)
  have hsum : ∀ s : Finset (Fin n),
      StatLean.AsymptoticStatistics.Cumulant.cumulant (fun ω => ∑ j ∈ s, Y j ω) r P =
        ∑ j ∈ s, StatLean.AsymptoticStatistics.Cumulant.cumulant (Y j) r P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [StatLean.AsymptoticStatistics.Cumulant.cumulant_const (j := r) 0 (by omega) P]
      simp
    | @insert a s ha ih =>
      have hfun : (fun ω => ∑ j ∈ insert a s, Y j ω) =
          fun ω => (∑ j ∈ s, Y j ω) + Y a ω := by
        ext ω
        rw [Finset.sum_insert ha, add_comm]
      have hSmeas : Measurable fun ω => ∑ j ∈ s, Y j ω :=
        Finset.measurable_sum s fun j _ => hmY j
      have hSL : MemLp (fun ω => ∑ j ∈ s, Y j ω) r P := memLp_finsetSum s fun j _ => hLrY j
      have hind_sa : IndepFun (fun ω => ∑ j ∈ s, Y j ω) (Y a) P := by
        have h := hindY.indepFun_finsetSum_of_notMem hmY ha
        convert h using 1
        ext ω
        simp
      rw [hfun, StatLean.AsymptoticStatistics.Cumulant.cumulant_add_of_indepFun hSmeas (hmY a)
        hind_sa (by omega) (hpow hSL) (hpow (hLrY a)), ih, Finset.sum_insert ha, add_comm]
  have hYcum : ∀ j : Fin n, StatLean.AsymptoticStatistics.Cumulant.cumulant (Y j) r P =
      StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) r P := by
    intro j
    have h1 : StatLean.AsymptoticStatistics.Cumulant.cumulant (Y j) r P =
        StatLean.AsymptoticStatistics.Cumulant.cumulant (X j) r P := by
      have h := StatLean.AsymptoticStatistics.Cumulant.cumulant_add_const (X j) (hm j) (-μ) hr P
        (hpow (hLrX j))
      simpa [Y, sub_eq_add_neg] using h
    have h2 : ∀ k : Fin n, StatLean.AsymptoticStatistics.Cumulant.cumulant (X k) r P =
        StatLean.AsymptoticStatistics.Cumulant.cumulant id r (P.map (X k)) := fun k =>
      (StatLean.AsymptoticStatistics.Cumulant.cumulant_map P (hm k).aemeasurable id
        measurable_id r).symm
    rw [h1, h2 j, h2 i, (hid j i).map_eq]
  have hZ : normalizedSampleMean X μ = fun ω => (Real.sqrt n)⁻¹ * ∑ j : Fin n, Y j ω := by
    ext ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    simp only [normalizedSampleMean, sampleMean, Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_pos.ne', hsn_ne]
    rw [hsq]
  have hS : StatLean.AsymptoticStatistics.Cumulant.cumulant (fun ω => ∑ j : Fin n, Y j ω) r P =
      (n : ℝ) * StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) r P := by
    rw [hsum Finset.univ]
    simp only [hYcum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hZ, StatLean.AsymptoticStatistics.Cumulant.cumulant_const_smul, hS]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale : ((Real.sqrt n)⁻¹) ^ r * (n : ℝ) = (n : ℝ) ^ (1 - (r : ℝ) / 2) := by
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ) * (r : ℝ)) * (n : ℝ) =
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (r : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast _ r,
      ← Real.rpow_mul hn_pos.le, h1, ← Real.rpow_add hn_pos]
    congr 1
    ring
  rw [← mul_assoc, hscale]

/-- PSE Result (6.17 third through sixth moments).
Moment version: equations `(6.4)`-`(6.5)` (fifth-moment sign `+`) hold under
`MemLp (X i) 6 P` alone, with no moment generating function, where
`κ_m = StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) m P` are the moment cumulants:
1. `𝔼[Z_n³] = κ₃ / √n`
2. `𝔼[Z_n⁴] = κ₄ / n + 3 * κ₂²`
3. `𝔼[Z_n⁵] = κ₅ / n^(3/2) + 10 * κ₃ * κ₂ / √n`
4. `𝔼[Z_n⁶] = κ₆ / n² + (15 * κ₄ * κ₂ + 10 * κ₃²) / n + 15 * κ₂³`. -/
theorem result_6_17_third_through_sixth_moments_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hL6 : MemLp (X i) 6 P) :
    let Z_n := normalizedSampleMean X (∫ ω', X i ω' ∂P)
    let κ := fun m => StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) m P
    (∫ ω, Z_n ω ^ 3 ∂P) = κ 3 / Real.sqrt n ∧
      (∫ ω, Z_n ω ^ 4 ∂P) = κ 4 / (n : ℝ) + 3 * κ 2 ^ 2 ∧
      (∫ ω, Z_n ω ^ 5 ∂P) =
        κ 5 / (n : ℝ) ^ ((3 : ℝ) / 2) + 10 * κ 3 * κ 2 / Real.sqrt n ∧
      (∫ ω, Z_n ω ^ 6 ∂P) =
        κ 6 / (n : ℝ) ^ 2 + (15 * κ 4 * κ 2 + 10 * κ 3 ^ 2) / (n : ℝ) + 15 * κ 2 ^ 3 := by
  dsimp only
  set μ : ℝ := ∫ ω', X i ω' ∂P
  set Z_n : Ω → ℝ := normalizedSampleMean X μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX_int : Integrable (X i) P := hL6.integrable (by norm_num)
  have hZ_mean : (∫ ω, Z_n ω ∂P) = 0 := by
    dsimp [Z_n, normalizedSampleMean]
    rw [integral_const_mul,
      integral_sub (integrable_sampleMean fun j => (hid i j).integrable_snd hX_int)
        (integrable_const μ),
      theorem_6_1_identDistrib P hn hid i hX_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, mul_zero]
  have hk : ∀ r : ℕ, 2 ≤ r → r ≤ 6 →
      StatLean.AsymptoticStatistics.Cumulant.cumulant Z_n r P =
        (n : ℝ) ^ (1 - (r : ℝ) / 2) *
          StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) r P :=
    fun r h2 h6 => result_6_17_cumulants_normalized_sample_mean_memLp P hn hm hind hid i h2
      (hL6.mono_exponent (by exact_mod_cast h6))
  have hk1 : StatLean.AsymptoticStatistics.Cumulant.cumulant Z_n 1 P = 0 := by
    rw [StatLean.AsymptoticStatistics.Cumulant.cumulant_one, hZ_mean]
  have hk2 := hk 2 (by norm_num) (by norm_num)
  have hk3 := hk 3 (by norm_num) (by norm_num)
  have hk4 := hk 4 (by norm_num) (by norm_num)
  have hk5 := hk 5 (by norm_num) (by norm_num)
  have hk6 := hk 6 (by norm_num) (by norm_num)
  have hp2 : (n : ℝ) ^ (1 - (2 : ℝ) / 2) = 1 := by norm_num
  have hp3 : (n : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) from by ring, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  have hp4 : (n : ℝ) ^ (1 - (4 : ℝ) / 2) = (n : ℝ)⁻¹ := by
    rw [show (1 : ℝ) - 4 / 2 = -1 from by ring, Real.rpow_neg_one]
  have hp5 : (n : ℝ) ^ (1 - (5 : ℝ) / 2) = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (1 : ℝ) - 5 / 2 = -((3 : ℝ) / 2) from by ring, Real.rpow_neg hn_pos.le]
  have hp6 : (n : ℝ) ^ (1 - (6 : ℝ) / 2) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [show (1 : ℝ) - 6 / 2 = -(2 : ℝ) from by ring, Real.rpow_neg hn_pos.le, Real.rpow_two]
  simp only [Nat.cast_ofNat] at hk2 hk3 hk4 hk5 hk6
  rw [hp2, one_mul] at hk2
  rw [hp3] at hk3
  rw [hp4] at hk4
  rw [hp5] at hk5
  rw [hp6] at hk6
  have r1 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 1
  have r2 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 2
  have r3 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 3
  have r4 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 4
  have r5 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at r1 r2 r3 r4 r5
  norm_num [hk1, hZ_mean] at r1 r2 r3 r4 r5
  rw [hk2] at r1
  rw [hk3] at r2
  rw [hk2, hk4] at r3
  rw [hk2, hk3, hk5] at r4
  rw [hk2, hk3, hk4, hk6] at r5
  have hsqinv : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  set κ2 := StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 2 P
  set κ3 := StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 3 P
  set κ4 := StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 4 P
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination r2
  · linear_combination r3 + 3 * κ2 * r1
  · linear_combination r4 + 4 * κ2 * r2 + 6 * (Real.sqrt n)⁻¹ * κ3 * r1
  · linear_combination r5 + 5 * κ2 * r3 + (15 * κ2 ^ 2 + 10 * (n : ℝ)⁻¹ * κ4) * r1 +
      10 * (Real.sqrt n)⁻¹ * κ3 * r2 + 10 * κ3 ^ 2 * hsqinv

/-- PSE Result (6.17 third through sixth moments).
Fifth moment at its sharp threshold: under `MemLp (X i) 5 P` alone, with no moment
generating function, `𝔼[Z_n⁵] = κ₅ / n^(3/2) + 10 * κ₃ * κ₂ / √n`, where
`κ_m = StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) m P`. -/
theorem result_6_17_third_through_sixth_moments_fifth_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ j : Fin n, Measurable (X j))
    (hind : iIndepFun X P) (hid : ∀ j k : Fin n, IdentDistrib (X j) (X k) P P)
    (i : Fin n) (hL5 : MemLp (X i) 5 P) :
    (∫ ω, normalizedSampleMean X (∫ ω', X i ω' ∂P) ω ^ 5 ∂P) =
      StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 5 P / (n : ℝ) ^ ((3 : ℝ) / 2) +
        10 * StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 3 P *
          StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 2 P / Real.sqrt n := by
  set μ : ℝ := ∫ ω', X i ω' ∂P
  set Z_n : Ω → ℝ := normalizedSampleMean X μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX_int : Integrable (X i) P := hL5.integrable (by norm_num)
  have hZ_mean : (∫ ω, Z_n ω ∂P) = 0 := by
    dsimp [Z_n, normalizedSampleMean]
    rw [integral_const_mul,
      integral_sub (integrable_sampleMean fun j => (hid i j).integrable_snd hX_int)
        (integrable_const μ),
      theorem_6_1_identDistrib P hn hid i hX_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, mul_zero]
  have hk : ∀ r : ℕ, 2 ≤ r → r ≤ 5 →
      StatLean.AsymptoticStatistics.Cumulant.cumulant Z_n r P =
        (n : ℝ) ^ (1 - (r : ℝ) / 2) *
          StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) r P :=
    fun r h2 h5 => result_6_17_cumulants_normalized_sample_mean_memLp P hn hm hind hid i h2
      (hL5.mono_exponent (by exact_mod_cast h5))
  have hk1 : StatLean.AsymptoticStatistics.Cumulant.cumulant Z_n 1 P = 0 := by
    rw [StatLean.AsymptoticStatistics.Cumulant.cumulant_one, hZ_mean]
  have hk2 := hk 2 (by norm_num) (by norm_num)
  have hk3 := hk 3 (by norm_num) (by norm_num)
  have hk5 := hk 5 (by norm_num) (by norm_num)
  have hp2 : (n : ℝ) ^ (1 - (2 : ℝ) / 2) = 1 := by norm_num
  have hp3 : (n : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) from by ring, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  have hp5 : (n : ℝ) ^ (1 - (5 : ℝ) / 2) = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (1 : ℝ) - 5 / 2 = -((3 : ℝ) / 2) from by ring, Real.rpow_neg hn_pos.le]
  simp only [Nat.cast_ofNat] at hk2 hk3 hk5
  rw [hp2, one_mul] at hk2
  rw [hp3] at hk3
  rw [hp5] at hk5
  have r1 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 1
  have r2 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 2
  have r4 := StatLean.AsymptoticStatistics.Cumulant.moment_recursion P Z_n 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose] at r1 r2 r4
  norm_num [hk1, hZ_mean] at r1 r2 r4
  rw [hk2] at r1
  rw [hk3] at r2
  rw [hk2, hk3, hk5] at r4
  set κ2 := StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 2 P
  set κ3 := StatLean.AsymptoticStatistics.Cumulant.cumulant (X i) 3 P
  linear_combination r4 + 4 * κ2 * r2 + 6 * (Real.sqrt n)⁻¹ * κ3 * r1

end Hansen_PSE.Ch06
