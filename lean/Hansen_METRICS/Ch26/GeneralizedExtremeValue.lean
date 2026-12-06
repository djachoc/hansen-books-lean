import Hansen_METRICS.Ch26.GumbelMoments
import Hansen_METRICS.Ch26.ChoiceCalculus
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open Hansen_PSE.Ch03
open scoped ENNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch26

def winningEvent {ι : Type*} (V : ι → ℝ) (j : ι) : Set (ι → ℝ) :=
  {ε | ∀ k, V k + ε k ≤ V j + ε j}

private def utilityMax {ι : Type*} [Fintype ι] [Nonempty ι] (V ε : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => V k + ε k)

private theorem utilityMax_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (V ε : ι → ℝ) (x : ℝ) :
    utilityMax V ε ≤ x ↔ ∀ k, V k + ε k ≤ x := by
  simp [utilityMax, Finset.sup'_le_iff]

private theorem le_utilityMax {ι : Type*} [Fintype ι] [Nonempty ι] (V ε : ι → ℝ) (k : ι) :
    V k + ε k ≤ utilityMax V ε :=
  Finset.le_sup' (fun i => V i + ε i) (Finset.mem_univ k)

private theorem utilityMax_measurable {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → ℝ) :
    Measurable (utilityMax V) := by
  unfold utilityMax
  have hf (k : ι) : Measurable (fun ε : ι → ℝ => V k + ε k) :=
    measurable_const.add (measurable_pi_apply k)
  have hh := Finset.measurable_sup' (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
    (fun k _ => hf k)
  have heq : (Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      (fun (k : ι) (ε : ι → ℝ) => V k + ε k)) =
      (fun (ε : ι → ℝ) => Finset.univ.sup' Finset.univ_nonempty (fun k => V k + ε k)) := by
    funext ε
    exact Finset.sup'_apply _ _ _
  rwa [heq] at hh

private theorem utilityMax_preimage_Iic {ι : Type*} [Fintype ι] [Nonempty ι]
    (V : ι → ℝ) (x : ℝ) : (utilityMax V) ⁻¹' Iic x = Iic (fun k => x - V k) := by
  ext ε
  change utilityMax V ε ≤ x ↔ ∀ i, ε i ≤ x - V i
  rw [utilityMax_le_iff]
  exact forall_congr' (fun k => by constructor <;> intro h <;> linarith)

private theorem mem_winningEvent_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (V ε : ι → ℝ) (j : ι) : ε ∈ winningEvent V j ↔ utilityMax V ε = V j + ε j := by
  change (∀ k, V k + ε k ≤ V j + ε j) ↔ _
  rw [← utilityMax_le_iff]
  exact ⟨fun h => le_antisymm h (le_utilityMax V ε j), fun h => h.le⟩

private theorem winningEvent_measurable {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → ℝ) (j : ι) :
    MeasurableSet (winningEvent V j) := by
  have h : winningEvent V j = {ε | utilityMax V ε = V j + ε j} := by
    ext ε
    exact mem_winningEvent_iff V ε j
  rw [h]
  exact measurableSet_eq_fun (utilityMax_measurable V) (measurable_const.add (measurable_pi_apply j))

private def bump {ι : Type*} [DecidableEq ι] (V : ι → ℝ) (j : ι) (t : ℝ) (k : ι) : ℝ :=
  if k = j then V k + t else V k

private theorem utilityMax_bump {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V ε : ι → ℝ) (j : ι) {t : ℝ} (ht : 0 ≤ t) :
    utilityMax (bump V j t) ε = max (utilityMax V ε) (V j + ε j + t) := by
  apply le_antisymm
  · apply (utilityMax_le_iff _ _ _).2
    intro k
    by_cases hk : k = j
    · subst k
      have h := le_max_right (utilityMax V ε) (V j + ε j + t)
      simpa only [bump, ↓reduceIte, add_right_comm (V j) (ε j)] using h
    · simpa only [bump, ite_eq_right hk] using
        (le_utilityMax V ε k).trans (le_max_left (utilityMax V ε) (V j + ε j + t))
  · apply max_le
    · apply (utilityMax_le_iff _ _ _).2
      intro k
      apply le_trans _ (le_utilityMax (bump V j t) ε k)
      unfold bump
      split_ifs <;> linarith
    · have h := le_utilityMax (bump V j t) ε j
      simpa only [bump, ↓reduceIte, add_right_comm (V j) (ε j)] using h

private theorem utilityMax_bump_slope {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V ε : ι → ℝ) (j : ι) {t : ℝ} (ht : 0 < t) :
    0 ≤ (utilityMax (bump V j t) ε - utilityMax V ε) / t ∧
      (utilityMax (bump V j t) ε - utilityMax V ε) / t ≤ 1 := by
  rw [utilityMax_bump V ε j ht.le]
  refine ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) ht.le, (div_le_iff₀ ht).2 ?_⟩
  rw [one_mul, sub_le_iff_le_add]
  have h := le_utilityMax V ε j
  exact max_le (by linarith) (by linarith)

private theorem winningEvent_probability_from_derivative
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (V : ι → ℝ) (j : ι)
    (L : (ι → ℝ) → ℝ) {d : ℝ}
    (hCDF : ∀ u : ι → ℝ, ∀ x : ℝ, μ (Iic (fun k => x - u k)) =
      ENNReal.ofReal (gumbelCDFReal (x - L u)))
    (hDerivative : HasDerivAt (fun t => L (bump V j t)) d 0) :
    μ (winningEvent V j) = ENNReal.ofReal d := by
  let F : ℝ → (ι → ℝ) → ℝ := fun t ε =>
    (utilityMax (bump V j t) ε - utilityMax V ε) / t
  let C : (ι → ℝ) → ℝ := (winningEvent V j).indicator 1
  have hlim_pt (ε : ι → ℝ) : Tendsto (fun t => F t ε) (𝓝[>] 0) (𝓝 (C ε)) := by
    by_cases hw : ε ∈ winningEvent V j
    · have hU := (mem_winningEvent_iff V ε j).1 hw
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, F t ε = 1 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        unfold F
        rw [utilityMax_bump V ε j ht'.le, hU, max_eq_right (le_add_of_nonneg_right ht'.le),
          add_sub_cancel_left, div_self ht'.ne']
      have hs : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝[>] 0] (fun t => F t ε) :=
        hev.mono (fun _ ht => ht.symm)
      simpa only [C, indicator_of_mem hw, Pi.one_apply] using tendsto_const_nhds.congr' hs
    · have hlt : V j + ε j < utilityMax V ε := lt_of_le_of_ne (le_utilityMax V ε j)
        (fun h => hw ((mem_winningEvent_iff V ε j).2 h.symm))
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, F t ε = 0 := by
        have hgap : 0 < utilityMax V ε - (V j + ε j) := sub_pos.mpr hlt
        filter_upwards [Ioo_mem_nhdsGT hgap] with t ht
        unfold F
        rw [utilityMax_bump V ε j ht.1.le,
          max_eq_left (by linarith [ht.2]), sub_self, zero_div]
      have hs : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] 0] (fun t => F t ε) :=
        hev.mono (fun _ ht => ht.symm)
      simpa only [C, indicator_of_notMem hw] using tendsto_const_nhds.congr' hs
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ ε ∂μ, ‖F t ε‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply ae_of_all
    intro ε
    have h := utilityMax_bump_slope V ε j (show 0 < t from ht)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have hm : Measurable (F t) :=
      ((utilityMax_measurable (bump V j t)).sub (utilityMax_measurable V)).div_const t
    exact hm.aestronglyMeasurable
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall hmeas) hdom (integrable_const _) (ae_of_all μ hlim_pt)
  have hdct' : Tendsto (fun t => ∫ ε, F t ε ∂μ) (𝓝[>] 0) (𝓝 ((μ (winningEvent V j)).toReal)) := by
    simpa only [C, integral_indicator_one (winningEvent_measurable V j), measureReal_def] using hdct
  have hmoment (u : ι → ℝ) := gumbelShift_integral (μ := μ) (utilityMax_measurable u) (L u)
    (fun x => by rw [utilityMax_preimage_Iic, hCDF])
  have hstep (t : ℝ) : (∫ ε, F t ε ∂μ) = (L (bump V j t) - L V) / t := by
    unfold F
    rw [integral_div, integral_sub (hmoment _).1 (hmoment _).1, (hmoment (bump V j t)).2,
      (hmoment V).2]
    ring
  have hbase : bump V j 0 = V := by ext k; by_cases hk : k = j <;> simp [bump, hk]
  have hder : Tendsto (fun t : ℝ => (L (bump V j t) - L V) / t) (𝓝[>] 0) (𝓝 d) := by
    have h := hDerivative.tendsto_slope
    have hs : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht => by simpa using ne_of_gt ht
    have h' := h.mono_left (nhdsWithin_mono _ hs)
    have hS : slope (fun t => L (bump V j t)) 0 = fun t => (L (bump V j t) - L V) / t := by
      funext t
      rw [slope_def_field, sub_zero, hbase]
    rwa [hS] at h'
  have heq := tendsto_nhds_unique hdct' (hder.congr' (Eventually.of_forall fun t => (hstep t).symm))
  rw [← heq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
 
private theorem bump_zero {ι : Type*} [DecidableEq ι] (V : ι → ℝ) (j : ι) : bump V j 0 = V := by
  funext k
  by_cases hk : k = j <;> simp [bump, hk]

def inclusiveSum {ι : Type*} [Fintype ι] (τ : ℝ) (V : ι → ℝ) : ℝ :=
  ∑ k, Real.exp (V k / τ)

private theorem inclusiveSum_pos {ι : Type*} [Fintype ι] [Nonempty ι] (τ : ℝ) (V : ι → ℝ) :
    0 < inclusiveSum τ V :=
  Finset.sum_pos (fun k _ => Real.exp_pos (V k / τ)) Finset.univ_nonempty

private theorem inclusive_shift {ι : Type*} [Fintype ι] [Nonempty ι] {τ : ℝ} (hτ : 0 < τ)
    (V : ι → ℝ) (x : ℝ) :
    (∑ k, Real.exp (-(x - V k) / τ)) ^ τ =
      Real.exp (-(x - τ * Real.log (inclusiveSum τ V))) := by
  have hs : (∑ k, Real.exp (-(x - V k) / τ)) = Real.exp (-x / τ) * inclusiveSum τ V := by
    unfold inclusiveSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← Real.exp_add]
      congr 1
      ring
  have hI := inclusiveSum_pos τ V
  calc
    (∑ k, Real.exp (-(x - V k) / τ)) ^ τ =
      (Real.exp (-x / τ) * inclusiveSum τ V)^τ := by rw [hs]
    _ = (Real.exp (-x / τ) * Real.exp (Real.log (inclusiveSum τ V)))^τ := by
      rw [Real.exp_log hI]
    _ = Real.exp (-(x - τ * Real.log (inclusiveSum τ V))) := by
      rw [← Real.exp_add, ← Real.exp_mul]
      congr 1
      field_simp
      ring

private theorem exp_bump_hasDerivAt {ι : Type*} [DecidableEq ι]
    (V : ι → ℝ) (j k : ι) (τ : ℝ) :
    HasDerivAt (fun t => Real.exp (bump V j t k / τ))
      (if k = j then Real.exp (V k / τ) * τ⁻¹ else 0) 0 := by
  by_cases hk : k = j
  · have hb : HasDerivAt (fun t : ℝ => (V k + t) / τ) (τ⁻¹) 0 := by
      simpa only [one_div, id_eq] using (((hasDerivAt_id (0 : ℝ)).const_add (V k)).div_const τ)
    simpa only [bump, hk, ↓reduceIte, add_zero, mul_comm] using hb.exp
  · simpa only [bump, ite_eq_right hk] using (hasDerivAt_const (0 : ℝ) (Real.exp (V k / τ)))


private theorem sum_hasDerivAt_pointwise {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    {d : ι → ℝ} {x : ℝ} (h : ∀ k, HasDerivAt (f k) (d k) x) :
    HasDerivAt (fun t => ∑ k, f k t) (∑ k, d k) x := by
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun k _ => h k)
  have heq : (∑ k, f k) = fun t => ∑ k, f k t := by
    funext t
    simp only [Finset.sum_apply]
  rwa [heq] at hsum

private theorem oneNestLocation_hasDerivAt {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) (V : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => τ * Real.log (inclusiveSum τ (bump V j t)))
      (softmax (fun k => V k / τ) j) 0 := by
  have hi : HasDerivAt (fun t => inclusiveSum τ (bump V j t))
      (Real.exp (V j / τ) * τ⁻¹) 0 := by
    simpa [inclusiveSum] using
      (sum_hasDerivAt_pointwise (fun k => exp_bump_hasDerivAt V j k τ))
  have hs : inclusiveSum τ (bump V j 0) ≠ 0 := (inclusiveSum_pos _ _).ne'
  have hl := (hi.log hs).const_mul τ
  have hEq : τ * (Real.exp (V j / τ) * τ⁻¹ / inclusiveSum τ (bump V j 0)) =
      softmax (fun k => V k / τ) j := by
    rw [bump_zero, softmax]
    change τ * (Real.exp (V j / τ) * τ⁻¹ / inclusiveSum τ V) =
      Real.exp (V j / τ) / inclusiveSum τ V
    field_simp
  rwa [hEq] at hl

/-- ECON Theorem 26.1. A joint GEV error law yields the scaled multinomial logit
choice probabilities. The joint distribution is specified by its lower rectangles. -/
theorem theorem_26_1 {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {τ : ℝ} (hτ₀ : 0 < τ)
    (hGEV : ∀ e : ι → ℝ, μ (Iic e) = ENNReal.ofReal
      (Real.exp (-(∑ k, Real.exp (-e k / τ)) ^ τ)))
    (V : ι → ℝ) (j : ι) :
    μ {ε | ∀ k, V k + ε k ≤ V j + ε j} = ENNReal.ofReal (softmax (fun k => V k / τ) j) := by
  classical
  apply winningEvent_probability_from_derivative μ V j (fun u => τ * Real.log (inclusiveSum τ u))
  · intro u x
    rw [hGEV, inclusive_shift hτ₀, gumbelCDFReal]
  · exact oneNestLocation_hasDerivAt hτ₀ V j

/-- ECON Theorem 26.1. Expected maximum utility under the GEV law: the maximum
`max_k (V_k + ε_k)` is integrable and its mean is the inclusive value
`τ log ∑_k exp(V_k/τ)` plus the mean of the standard Gumbel law. -/
theorem theorem_26_1_expected_max_utility {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {τ : ℝ} (hτ₀ : 0 < τ)
    (hGEV : ∀ e : ι → ℝ, μ (Iic e) = ENNReal.ofReal
      (Real.exp (-(∑ k, Real.exp (-e k / τ)) ^ τ)))
    (V : ι → ℝ) :
    Integrable (fun ε : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty
      (fun k => V k + ε k)) μ ∧
    ∫ ε, Finset.univ.sup' Finset.univ_nonempty (fun k => V k + ε k) ∂μ =
      τ * Real.log (∑ k, Real.exp (V k / τ)) + ∫ x : ℝ, x ∂gumbel := by
  have hf (k : ι) : Measurable (fun ε : ι → ℝ => V k + ε k) :=
    measurable_const.add (measurable_pi_apply k)
  have hh := Finset.measurable_sup' (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
    (fun k _ => hf k)
  have heq : (Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      (fun (k : ι) (ε : ι → ℝ) => V k + ε k)) =
      (fun (ε : ι → ℝ) => Finset.univ.sup' Finset.univ_nonempty (fun k => V k + ε k)) := by
    funext ε
    exact Finset.sup'_apply _ _ _
  rw [heq] at hh
  have hS : 0 < ∑ k, Real.exp (V k / τ) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (V k / τ)) Finset.univ_nonempty
  have h := gumbelShift_integral (μ := μ) hh (τ * Real.log (∑ k, Real.exp (V k / τ)))
    (fun x => by
      have hpre : (fun ε : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty
          (fun k => V k + ε k)) ⁻¹' Iic x = Iic (fun k => x - V k) := by
        ext ε
        simp only [mem_preimage, mem_Iic, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
          Pi.le_def]
        exact forall_congr' (fun k => by constructor <;> intro h <;> linarith)
      have hs : (∑ k, Real.exp (-(x - V k) / τ)) =
          Real.exp (-x / τ) * ∑ k, Real.exp (V k / τ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← Real.exp_add]
          congr 1
          ring
      have hkey : (∑ k, Real.exp (-(x - V k) / τ)) ^ τ =
          Real.exp (-(x - τ * Real.log (∑ k, Real.exp (V k / τ)))) := by
        have h2 : (Real.exp (-x / τ) * Real.exp (Real.log (∑ k, Real.exp (V k / τ)))) ^ τ =
            Real.exp (-(x - τ * Real.log (∑ k, Real.exp (V k / τ)))) := by
          rw [← Real.exp_add, ← Real.exp_mul]
          congr 1
          field_simp
          ring
        rw [hs, ← h2, Real.exp_log hS]
      rw [hpre, hGEV, gumbelCDFReal, hkey])
  exact ⟨h.1, by rw [h.2]; ring⟩

def nestInclusive {J : Type*} {A : J → Type*} [∀ j, Fintype (A j)]
    (τ : J → ℝ) (V : (Σ j, A j) → ℝ) (j : J) : ℝ :=
  inclusiveSum (τ j) (fun k => V ⟨j,k⟩)

private theorem nestInclusive_pos {J : Type*} {A : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (τ : J → ℝ) (V : (Σ j, A j) → ℝ) (j : J) : 0 < nestInclusive τ V j :=
  inclusiveSum_pos _ _

def nestTotal {J : Type*} [Fintype J] {A : J → Type*} [∀ j, Fintype (A j)]
    (τ : J → ℝ) (V : (Σ j, A j) → ℝ) : ℝ :=
  ∑ j, (nestInclusive τ V j) ^ τ j

private theorem nestTotal_pos {J : Type*} [Fintype J] [Nonempty J] {A : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (τ : J → ℝ) (V : (Σ j, A j) → ℝ) : 0 < nestTotal τ V :=
  Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (nestInclusive_pos τ V j) _) Finset.univ_nonempty

private theorem nest_shift {J : Type*} [Fintype J] [Nonempty J] {A : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] {τ : J → ℝ} (hτ : ∀ j, 0 < τ j)
    (V : (Σ j, A j) → ℝ) (x : ℝ) :
    (∑ j, (∑ k : A j, Real.exp (-(x - V ⟨j,k⟩) / τ j)) ^ τ j) =
      Real.exp (-(x - Real.log (nestTotal τ V))) := by
  have hOne (j : J) :
      (∑ k : A j, Real.exp (-(x - V ⟨j,k⟩) / τ j)) ^ τ j =
        Real.exp (-x) * (nestInclusive τ V j)^τ j := by
    rw [inclusive_shift (hτ j)]
    change Real.exp (-(x - τ j * Real.log (nestInclusive τ V j))) = _
    rw [show -(x - τ j * Real.log (nestInclusive τ V j)) =
      -x + Real.log (nestInclusive τ V j) * τ j by ring, Real.exp_add, Real.exp_mul,
      Real.exp_log (nestInclusive_pos τ V j)]
  simp_rw [hOne, ← Finset.mul_sum]
  change Real.exp (-x) * nestTotal τ V = _
  rw [show -(x - Real.log (nestTotal τ V)) = -x + Real.log (nestTotal τ V) by ring,
    Real.exp_add, Real.exp_log (nestTotal_pos τ V)]

private theorem nestInclusive_bump_derivative {J : Type*} [DecidableEq J] {A : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] [DecidableEq (Sigma A)]
    (τ : J → ℝ) (V : (Σ j, A j) → ℝ) (s : Sigma A) (j : J) :
    HasDerivAt (fun t => nestInclusive τ (bump V s t) j)
      (if j = s.1 then Real.exp (V s / τ j) * (τ j)⁻¹ else 0) 0 := by
  classical
  have hsum := sum_hasDerivAt_pointwise (fun k : A j => exp_bump_hasDerivAt V s ⟨j,k⟩ (τ j))
  change HasDerivAt (fun t => nestInclusive τ (bump V s t) j)
    (∑ k : A j, if (⟨j,k⟩ : Sigma A) = s
      then Real.exp (V ⟨j,k⟩ / τ j) * (τ j)⁻¹ else 0) 0 at hsum
  cases s with
  | mk sj sk =>
    by_cases hj : j = sj
    · subst j
      simpa using hsum
    · have hne (k : A j) : (⟨j,k⟩ : Sigma A) ≠ ⟨sj,sk⟩ :=
        fun h => hj (congrArg Sigma.fst h)
      simpa [hj, hne] using hsum

private theorem nestLocation_hasDerivAt {J : Type*} [Fintype J] [Nonempty J]
    [DecidableEq J] {A : J → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    [DecidableEq (Sigma A)]
    {τ : J → ℝ} (hτ : ∀ j, 0 < τ j) (V : (Σ j, A j) → ℝ) (s : Sigma A) :
    HasDerivAt (fun t => Real.log (nestTotal τ (bump V s t)))
      ((Real.exp (V s / τ s.1) / nestInclusive τ V s.1) *
        ((nestInclusive τ V s.1)^τ s.1 / nestTotal τ V)) 0 := by
  have hOne (j : J) : HasDerivAt
      (fun t => (nestInclusive τ (bump V s t) j)^τ j)
      (if j = s.1 then (nestInclusive τ V j)^(τ j-1) * Real.exp (V s / τ j) else 0) 0 := by
    have hI := nestInclusive_bump_derivative τ V s j
    have ha := hI.rpow_const (p := τ j) (Or.inl (nestInclusive_pos _ _ _).ne')
    rw [bump_zero] at ha
    by_cases hj : j = s.1
    · have hCancel : (Real.exp (V s / τ j) * (τ j)⁻¹) * τ j *
          (nestInclusive τ V j)^(τ j - 1) =
        (nestInclusive τ V j)^(τ j - 1) * Real.exp (V s / τ j) := by
        field_simp [(hτ j).ne']
      rw [ite_eq_left hj, hCancel] at ha
      rwa [ite_eq_left hj]
    · simpa only [ite_eq_right hj, zero_mul] using ha
  have hTotal : HasDerivAt (fun t => nestTotal τ (bump V s t))
      ((nestInclusive τ V s.1)^(τ s.1-1) * Real.exp (V s / τ s.1)) 0 := by
    simpa [nestTotal] using (sum_hasDerivAt_pointwise hOne)
  have hLog := hTotal.log (nestTotal_pos _ _).ne'
  rw [bump_zero, Real.rpow_sub (nestInclusive_pos _ _ _), Real.rpow_one] at hLog
  convert hLog using 1
  ring

/-- ECON Theorem 26.2. Nested GEV choice probabilities factor into the within-nest
logit probability and the nest share with the corresponding inclusive-value weight. -/
theorem theorem_26_2 {J : Type*} [Fintype J] [Nonempty J] {A : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (μ : Measure ((Σ j, A j) → ℝ)) [IsProbabilityMeasure μ]
    {τ : J → ℝ} (hτ₀ : ∀ j, 0 < τ j)
    (hGEV : ∀ e : (Σ j, A j) → ℝ, μ (Iic e) = ENNReal.ofReal
      (Real.exp (-∑ j, (∑ k : A j, Real.exp (-e ⟨j,k⟩ / τ j)) ^ τ j)))
    (V : (Σ j, A j) → ℝ) (s : Sigma A) :
    μ {ε | ∀ k, V k + ε k ≤ V s + ε s} =
      ENNReal.ofReal
        ((Real.exp (V s / τ s.1) / nestInclusive τ V s.1) *
          ((nestInclusive τ V s.1)^τ s.1 / nestTotal τ V)) := by
  classical
  have : Nonempty (Sigma A) := ⟨s⟩
  apply winningEvent_probability_from_derivative μ V s (fun u => Real.log (nestTotal τ u))
  · intro u x
    rw [hGEV, nest_shift hτ₀, gumbelCDFReal]
  · exact nestLocation_hasDerivAt hτ₀ V s

/-- ECON Theorem 26.2. Explicit form: with `I_j = ∑_m exp(V_{jm}/τ_j)`, the nested
GEV choice probability equals `(exp(V_{jk}/τ_j)/I_j) · (I_j^{τ_j} / ∑_ℓ I_ℓ^{τ_ℓ})`. -/
theorem theorem_26_2_explicit {J : Type*} [Fintype J] [Nonempty J] {A : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (μ : Measure ((Σ j, A j) → ℝ)) [IsProbabilityMeasure μ]
    {τ : J → ℝ} (hτ₀ : ∀ j, 0 < τ j)
    (hGEV : ∀ e : (Σ j, A j) → ℝ, μ (Iic e) = ENNReal.ofReal
      (Real.exp (-∑ j, (∑ k : A j, Real.exp (-e ⟨j,k⟩ / τ j)) ^ τ j)))
    (V : (Σ j, A j) → ℝ) (s : Sigma A) :
    μ {ε | ∀ k, V k + ε k ≤ V s + ε s} =
      ENNReal.ofReal
        ((Real.exp (V s / τ s.1) / ∑ m : A s.1, Real.exp (V ⟨s.1, m⟩ / τ s.1)) *
          ((∑ m : A s.1, Real.exp (V ⟨s.1, m⟩ / τ s.1)) ^ τ s.1 /
            ∑ l, (∑ m : A l, Real.exp (V ⟨l, m⟩ / τ l)) ^ τ l)) :=
  theorem_26_2 μ hτ₀ hGEV V s


/-- ECON Result (26.4 conditional logit response probabilities). A finite product
of standard Gumbel laws has the GEV rectangle probabilities at scale one. -/
theorem iidGumbel_GEV_one {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    (Measure.pi (fun _ : ι => gumbel)) (Iic e) =
      ENNReal.ofReal (Real.exp (-(∑ k, Real.exp (-e k / 1)) ^ (1 : ℝ))) := by
  let : IsProbabilityMeasure gumbel := isProbabilityMeasure_gumbel
  have hr : Iic e = Set.pi univ (fun k => Iic (e k)) := by
    ext ε
    simp only [mem_Iic, Set.mem_pi, mem_univ, forall_const, Pi.le_def]
  rw [hr, Measure.pi_pi]
  simp_rw [← ofReal_cdf, cdf_gumbel_eq, gumbelCDFReal]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
  simp only [Finset.sum_neg_distrib, div_one, Real.rpow_one]

/-- ECON Result (26.4 conditional logit response probabilities). Independence preserves
the error law in the regular conditional distribution given the regressors. The scale-one
case gives the conditional logit probabilities in the usual coefficient normalization. -/
theorem result_26_4_conditional_logit_response_probabilities
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (W : Ω → Fin p → ℝ) (X : Ω → ι → Fin q → ℝ) (ε : Ω → ι → ℝ)
    (hW : Measurable W) (hX : Measurable X) (hε : Measurable ε)
    (hInd : IndepFun (fun ω => (W ω, X ω)) ε P)
    {τ : ℝ} (hτ₀ : 0 < τ) (_hτ₁ : τ ≤ 1)
    (hGEV : ∀ e : ι → ℝ, (P.map ε) (Iic e) = ENNReal.ofReal
      (Real.exp (-(∑ k, Real.exp (-e k / τ)) ^ τ)))
    (β : ι → Fin p → ℝ) (γ : Fin q → ℝ) (j : ι) :
    let Z := fun ω => (W ω, X ω)
    let V := fun (z : (Fin p → ℝ) × (ι → Fin q → ℝ)) k =>
      (∑ i, z.1 i * β k i) + ∑ l, z.2 k l * γ l
    ∀ᵐ z ∂P.map Z,
      (condDistrib ε Z P z) (winningEvent (V z) j) =
        ENNReal.ofReal (softmax (fun k => V z k / τ) j) ∧
      (τ = 1 → (condDistrib ε Z P z) (winningEvent (V z) j) =
        ENNReal.ofReal (softmax (V z) j)) := by
  let Z := fun ω => (W ω, X ω)
  let V := fun (z : (Fin p → ℝ) × (ι → Fin q → ℝ)) k =>
    (∑ i, z.1 i * β k i) + ∑ l, z.2 k l * γ l
  classical
  have hZ : Measurable Z := hW.prodMk hX
  have hjoint : P.map (fun ω => (Z ω, ε ω)) =
      (P.map Z).prod (P.map ε) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hε.aemeasurable).1 hInd
  have hκ : condDistrib ε Z P =ᵐ[P.map Z] Kernel.const _ (P.map ε) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hε.aemeasurable
    rwa [Measure.compProd_const]
  have hProb : IsProbabilityMeasure (P.map ε) :=
    (Measure.isProbabilityMeasure_map_iff hε.aemeasurable).2 inferInstance
  change ∀ᵐ z ∂P.map Z,
    (condDistrib ε Z P z) (winningEvent (V z) j) =
      ENNReal.ofReal (softmax (fun k => V z k / τ) j) ∧
    (τ = 1 → (condDistrib ε Z P z) (winningEvent (V z) j) =
      ENNReal.ofReal (softmax (V z) j))
  filter_upwards [hκ] with z hz
  rw [hz, Kernel.const_apply]
  have hc := theorem_26_1 (P.map ε) hτ₀ hGEV (V z) j
  refine ⟨hc, fun h => ?_⟩
  simpa only [h, div_one, winningEvent] using hc

/-- ECON Result (26.4 conditional logit response probabilities). Explicit form of the
choice event: conditionally on `(W, X) = z`, the probability that alternative `j`
attains the maximal utility is the scaled logit probability. -/
theorem result_26_4_conditional_logit_response_probabilities_explicit
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (W : Ω → Fin p → ℝ) (X : Ω → ι → Fin q → ℝ) (ε : Ω → ι → ℝ)
    (hW : Measurable W) (hX : Measurable X) (hε : Measurable ε)
    (hInd : IndepFun (fun ω => (W ω, X ω)) ε P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hGEV : ∀ e : ι → ℝ, (P.map ε) (Iic e) = ENNReal.ofReal
      (Real.exp (-(∑ k, Real.exp (-e k / τ)) ^ τ)))
    (β : ι → Fin p → ℝ) (γ : Fin q → ℝ) (j : ι) :
    ∀ᵐ z ∂P.map (fun ω => (W ω, X ω)),
      (condDistrib ε (fun ω => (W ω, X ω)) P z)
          {e | ∀ k, ((∑ i, z.1 i * β k i) + ∑ l, z.2 k l * γ l) + e k ≤
            ((∑ i, z.1 i * β j i) + ∑ l, z.2 j l * γ l) + e j} =
        ENNReal.ofReal
          (softmax (fun k => ((∑ i, z.1 i * β k i) + ∑ l, z.2 k l * γ l) / τ) j) :=
  (result_26_4_conditional_logit_response_probabilities P W X ε hW hX hε hInd hτ₀ hτ₁
    hGEV β γ j).mono fun _ hz => hz.1

end Hansen_METRICS.Ch26

