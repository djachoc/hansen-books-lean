import Hansen_METRICS.Ch14.MixingLimits
import Hansen_METRICS.Ch14.ProjectionIdentification
import Hansen_METRICS.Ch07.ConsistencyAndCLT

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Hansen_METRICS.Ch14.NeweyWestAux

/-- ECON Theorem 14.34. Vanishing second moments imply convergence to zero in
probability. -/
theorem tendstoInMeasure_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P)
    (hSq : Tendsto (fun n => ∫ ω, (f n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hDiv : Tendsto (fun n => (∫ ω, (f n ω) ^ 2 ∂P) / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hSq.div_const (ε ^ 2)
  have hLim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, (f n ω) ^ 2 ∂P) / ε ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hDiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ => bot_le) (fun n => ?_)
  have hInt := (memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).1 (hf n)
  have hMarkov := meas_ge_le_lintegral_div hInt.aemeasurable.ennreal_ofReal
    (ε := ENNReal.ofReal (ε ^ 2)) (ne_of_gt (ENNReal.ofReal_pos.mpr hε2)) ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun ω => sq_nonneg (f n ω)),
    ← ENNReal.ofReal_div_of_pos hε2] at hMarkov
  refine (measure_mono (fun ω hω => ?_)).trans hMarkov
  change ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((f n ω) ^ 2)
  apply ENNReal.ofReal_le_ofReal
  have hω' : ε ≤ ‖f n ω - 0‖ := hω
  have hAbs : ε ≤ |f n ω| := by simpa only [sub_zero, Real.norm_eq_abs] using hω'
  rw [← sq_abs (f n ω)]
  gcongr

/-- ECON Theorem 14.34. Domination by a sequence converging to zero in probability. -/
theorem tendstoInMeasure_zero_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hfg : ∀ n ω, |f n ω| ≤ g n ω)
    (hg : TendstoInMeasure P g atTop (fun _ => 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  have h1 : ε ≤ ‖f n ω - 0‖ := hω
  show ε ≤ ‖g n ω - 0‖
  rw [sub_zero, Real.norm_eq_abs] at h1 ⊢
  exact h1.trans ((hfg n ω).trans (le_abs_self _))

/-- ECON Theorem 14.34. Sums of real sequences converging in probability. -/
theorem tendstoInMeasure_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {a b : ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => a))
    (hg : TendstoInMeasure μ g atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n x => f n x + g n x) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hsum := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => (measure_mono fun x hx => ?_).trans (measure_union_le _ _))
  have hx' : ε ≤ ‖f n x + g n x - (a + b)‖ := hx
  show ε / 2 ≤ ‖f n x - a‖ ∨ ε / 2 ≤ ‖g n x - b‖
  rw [Real.norm_eq_abs] at hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_contra hcon
  push Not at hcon
  have := abs_add_le (f n x - a) (g n x - b)
  have heq : f n x + g n x - (a + b) = (f n x - a) + (g n x - b) := by ring
  rw [heq] at hx'
  linarith [hcon.1, hcon.2]

/-- ECON Theorem 14.34. Products of real sequences converging in probability. -/
theorem tendstoInMeasure_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {a b : ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => a))
    (hg : TendstoInMeasure μ g atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n x => f n x * g n x) atTop (fun _ => a * b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  set K : ℝ := |a| + |b| + 1 with hK
  have hKpos : 0 < K := by positivity
  set η : ℝ := min 1 (ε / (2 * K)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hηK : η * K ≤ ε / 2 := by
    have : η ≤ ε / (2 * K) := min_le_right _ _
    calc η * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = ε / 2 := by field_simp
  have hsum := (hf η hηpos).add (hg η hηpos)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => (measure_mono fun x hx => ?_).trans (measure_union_le _ _))
  have hx' : ε ≤ ‖f n x * g n x - a * b‖ := hx
  show η ≤ ‖f n x - a‖ ∨ η ≤ ‖g n x - b‖
  rw [Real.norm_eq_abs] at hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have heq : f n x * g n x - a * b = (f n x - a) * g n x + a * (g n x - b) := by ring
  rw [heq] at hx'
  have hgb : |g n x| ≤ |b| + 1 := by
    have := abs_sub_abs_le_abs_sub (g n x) b
    have : η ≤ 1 := min_le_left _ _
    linarith
  have hA : |(f n x - a) * g n x| ≤ η * (|b| + 1) := by
    rw [abs_mul]
    exact mul_le_mul h1.le hgb (abs_nonneg _) hηpos.le
  have hB : |a * (g n x - b)| ≤ |a| * η := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  have htri := abs_add_le ((f n x - a) * g n x) (a * (g n x - b))
  have : η * (|b| + 1) + |a| * η = η * K := by rw [hK]; ring
  linarith

/-- ECON Theorem 14.34. A convergent deterministic sequence converges in probability. -/
theorem tendstoInMeasure_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a)) :
    TendstoInMeasure μ (fun n (_ : Ω) => c n) atTop (fun _ => a) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hev : ∀ᶠ n in atTop, |c n - a| < ε := by
    have := (Metric.tendsto_nhds.mp hc) ε hε
    simpa only [Real.dist_eq] using this
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  symm
  convert measure_empty (μ := μ)
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ε ≤ ‖c n - a‖ := hx
  rw [Real.norm_eq_abs] at hx'
  linarith

/-- ECON Theorem 14.34. A finite sum of shifted values of a nonnegative summable
two-sided sequence is bounded by the full series. -/
theorem sum_le_tsum_sub {B : ℤ → ℝ} (hB0 : ∀ k, 0 ≤ B k) (hB : Summable B)
    (s : Finset ℕ) (i : ℤ) : ∑ j ∈ s, B ((j : ℤ) - i) ≤ ∑' k, B k := by
  have hinj : Set.InjOn (fun j : ℕ => (j : ℤ) - i) s := fun a _ b _ h => by
    simpa using h
  rw [← Finset.sum_image hinj]
  exact Summable.sum_le_tsum _ (fun k _ => hB0 k) hB

/-- ECON Theorem 14.34. Variance of a finite sum under a summable lag bound on
the covariances. -/
theorem integral_sq_centered_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 P) (s : Finset ℕ)
    {B : ℤ → ℝ} (hB0 : ∀ k, 0 ≤ B k) (hB : Summable B)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, cov[Z i, Z j; P] ≤ B ((j : ℤ) - i)) :
    ∫ ω, (∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)) ^ 2 ∂P ≤ s.card * ∑' k, B k := by
  have hC (i : ℕ) : MemLp (fun ω => Z i ω - ∫ ω', Z i ω' ∂P) 2 P := (hZ i).sub (memLp_const _)
  have hI (i j : ℕ) : Integrable
      (fun ω => (Z i ω - ∫ ω', Z i ω' ∂P) * (Z j ω - ∫ ω', Z j ω' ∂P)) P :=
    (hC i).integrable_mul (hC j)
  have hexp : (fun ω => (∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)) ^ 2) =
      fun ω => ∑ i ∈ s, ∑ j ∈ s,
        (Z i ω - ∫ ω', Z i ω' ∂P) * (Z j ω - ∫ ω', Z j ω' ∂P) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  have hrow (i : ℕ) (hi : i ∈ s) : ∫ ω, ∑ j ∈ s,
      (Z i ω - ∫ ω', Z i ω' ∂P) * (Z j ω - ∫ ω', Z j ω' ∂P) ∂P ≤ ∑' k, B k := by
    rw [integral_finsetSum _ (fun j _ => hI i j)]
    calc _ = ∑ j ∈ s, cov[Z i, Z j; P] := rfl
      _ ≤ ∑ j ∈ s, B ((j : ℤ) - i) := Finset.sum_le_sum fun j hj => hcov i hi j hj
      _ ≤ ∑' k, B k := sum_le_tsum_sub hB0 hB s i
  calc _ ≤ ∑ i ∈ s, ∑' k, B k := Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Hansen_METRICS.Ch14.NeweyWestAux
