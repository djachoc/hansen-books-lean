import Hansen_PSE.Common.StochasticOrder
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch29

private theorem linear_error_moments {m : ℕ} (P : Measure (Fin m → ℝ))
    [IsProbabilityMeasure P] (w : Fin m → ℝ) {σ2 : ℝ}
    (L2 : ∀ i : Fin m, MemLp (fun e => e i) 2 P)
    (hzero : ∀ i : Fin m, (∫ e, e i ∂P) = 0)
    (v : Fin m → ℝ) (hv : ∀ i, v i ≤ σ2)
    (hcov : ∀ i j : Fin m, cov[fun e => e i, fun e => e j; P] = (diagonal v) i j) :
    let T := fun e => w ⬝ᵥ e
    MemLp T 2 P ∧ (∫ e, T e ∂P) = 0 ∧ variance T P ≤ σ2 * (w ⬝ᵥ w) := by
  let A : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ i => w i
  have hL2 : MemLp (fun e => w ⬝ᵥ e) 2 P :=
    memLp_finsetSum Finset.univ fun i _ => (L2 i).const_mul (w i)
  refine ⟨hL2, ?_, ?_⟩
  · change ∫ e, ∑ i : Fin m, w i * e i ∂P = 0
    rw [integral_finsetSum _ fun i _ => ((L2 i).integrable one_le_two).const_mul (w i)]
    simp [integral_const_mul, hzero]
  · change variance (fun e => (A *ᵥ e) 0) P ≤ _
    have hA₂ : MemLp (fun e => (A *ᵥ e) (0 : Fin 1)) 2 P := hL2
    rw [← covariance_self hA₂.aemeasurable,
      Ch04.result_4_6_covariance_linear_transformation A L2 hcov]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, A, dotProduct,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc w i * v i * w i = v i * (w i * w i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv i) (mul_self_nonneg _)

private theorem self_dotProduct_nonnegative {m : ℕ} (w : Fin m → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

private theorem eq_zero_of_self_dotProduct_eq_zero {m : ℕ} (w : Fin m → ℝ) (h : w ⬝ᵥ w = 0) :
    w = 0 := by
  funext i
  have hi : w i * w i ≤ w ⬝ᵥ w :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
  simp only [h, Pi.zero_apply] at hi ⊢
  nlinarith

/-- ECON Result (29.22 improved cross-fit remainder bound). Conditional on the
training data and held-out design, the weighted error has mean zero and its
variance is bounded by the conditional variance cap times the weight norm squared.
The weights encode the fitted coefficient error multiplied by the held-out design
and divided by the square root of the normalizing sample size. -/
theorem result_29_22_improved_cross_fit_remainder {Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] (m : ℕ → ℕ)
    (ν : ∀ n, Measure (Θ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (K : ∀ n, Kernel (Θ n) (Fin (m n) → ℝ)) [∀ n, IsMarkovKernel (K n)]
    (w : ∀ n, Θ n → Fin (m n) → ℝ) (hw : ∀ n, Measurable (w n))
    (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hErrors : ∀ n, ∀ᵐ θ ∂ν n,
      (∀ i : Fin (m n), MemLp (fun e => e i) 2 (K n θ)) ∧
      (∀ i : Fin (m n), (∫ e, e i ∂K n θ) = 0) ∧
      ∃ v : Fin (m n) → ℝ, (∀ i, v i ≤ σ2) ∧
        ∀ i j : Fin (m n), cov[fun e => e i, fun e => e j; K n θ] = (diagonal v) i j)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hOrder : Hansen_PSE.Common.BoundedInProbability ν (fun n θ => w n θ ⬝ᵥ w n θ) atTop a) :
    let T := fun n (p : Θ n × (Fin (m n) → ℝ)) => w n p.1 ⬝ᵥ p.2
    (∀ n, ∀ᵐ θ ∂ν n, (∫ e, T n (θ, e) ∂K n θ) = 0 ∧
      variance (fun e => T n (θ, e)) (K n θ) ≤ σ2 * (w n θ ⬝ᵥ w n θ)) ∧
    Hansen_PSE.Common.BoundedInProbability (fun n => (ν n) ⊗ₘ (K n)) T atTop
      (fun n => Real.sqrt (a n)) := by
  let q := fun n (θ : Θ n) => w n θ ⬝ᵥ w n θ
  let T := fun n (p : Θ n × (Fin (m n) → ℝ)) => w n p.1 ⬝ᵥ p.2
  have hqm (n : ℕ) : Measurable (q n) := by
    change Measurable (fun θ : Θ n => ∑ i : Fin (m n), w n θ i * w n θ i)
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((measurable_pi_apply i).comp (hw n))).mul ((measurable_pi_apply i).comp (hw n))
  have hTm (n : ℕ) : Measurable (T n) := by
    change Measurable (fun p : Θ n × (Fin (m n) → ℝ) =>
      ∑ i : Fin (m n), w n p.1 i * p.2 i)
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).comp ((hw n).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have hMoment (n : ℕ) : ∀ᵐ θ ∂ν n,
      MemLp (fun e => T n (θ, e)) 2 (K n θ) ∧
      (∫ e, T n (θ, e) ∂K n θ) = 0 ∧
      variance (fun e => T n (θ, e)) (K n θ) ≤ σ2 * q n θ := by
    filter_upwards [hErrors n] with θ hθ
    obtain ⟨hl, h0, v, hv, hc⟩ := hθ
    exact linear_error_moments (K n θ) (w n θ) hl h0 v hv hc
  refine ⟨fun n => (hMoment n).mono fun _ h => h.2, ?_⟩
  intro ε hε
  obtain ⟨M, hM, hEvent⟩ := hOrder (ε / 4) (by positivity)
  let L := Real.sqrt (2 * σ2 * M / ε) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLrate : σ2 * M / L ^ 2 ≤ ε / 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * σ2 * M / ε)
    have hs := Real.sqrt_nonneg (2 * σ2 * M / ε)
    have hcomp : 2 * σ2 * M / ε ≤ L ^ 2 := by
      dsimp only [L]
      linarith only [hsq, hs, show (Real.sqrt (2 * σ2 * M / ε) + 1) ^ 2 =
        (Real.sqrt (2 * σ2 * M / ε)) ^ 2 +
          2 * Real.sqrt (2 * σ2 * M / ε) + 1 by ring]
    have hh := (div_le_iff₀ hε).mp hcomp
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    linarith only [hh]
  have hq₀ (n : ℕ) (θ : Θ n) : 0 ≤ q n θ := self_dotProduct_nonnegative (w n θ)
  let bad (n : ℕ) := {θ : Θ n | M * a n < q n θ}
  have hbad (n : ℕ) : MeasurableSet (bad n) := measurableSet_lt measurable_const (hqm n)
  have hEvent' : Filter.limsup (fun n => ν n (bad n)) atTop ≤ ENNReal.ofReal (ε / 4) := by
    simpa only [bad, q, Real.norm_eq_abs, abs_of_nonneg (ha _),
      abs_of_nonneg (hq₀ _ _)] using hEvent
  have hSmall : ∀ᶠ n in atTop, ν n (bad n) < ENNReal.ofReal (ε / 2) :=
    eventually_lt_of_limsup_lt (hEvent'.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
  have hBound (n : ℕ) :
      (ν n ⊗ₘ K n) {p | L * Real.sqrt (a n) < |T n p|} ≤
        ν n (bad n) + ENNReal.ofReal (ε / 2) := by
    rw [Measure.compProd_apply (measurableSet_lt measurable_const (hTm n).abs)]
    calc
      _ ≤ ∫⁻ θ, (bad n).indicator (fun _ => (1 : ℝ≥0∞)) θ + ENNReal.ofReal (ε / 2) ∂ν n := by
        apply lintegral_mono_ae
        filter_upwards [hMoment n] with θ hθ
        by_cases hb : θ ∈ bad n
        · rw [Set.indicator_of_mem hb]
          exact (prob_le_one).trans le_self_add
        · rw [Set.indicator_of_notMem hb, zero_add]
          have hq' : q n θ ≤ M * a n := le_of_not_gt hb
          rcases (ha n).eq_or_lt with hz | hz
          · have hqz : q n θ = 0 := le_antisymm (by simpa only [← hz, mul_zero] using hq') (hq₀ n θ)
            have hwz := eq_zero_of_self_dotProduct_eq_zero (w n θ) hqz
            have hset : Prod.mk θ ⁻¹' {p | L * Real.sqrt (a n) < |T n p|} = ∅ := by
              ext e
              simp [T, hwz, ← hz]
            rw [hset, measure_empty]
            exact bot_le
          · have ht : 0 < L * Real.sqrt (a n) := mul_pos hL (Real.sqrt_pos.mpr hz)
            have hprob := meas_ge_le_variance_div_sq hθ.1 ht
            rw [hθ.2.1] at hprob
            refine (measure_mono (fun e he => ?_)).trans (hprob.trans ?_)
            · change L * Real.sqrt (a n) ≤ |T n (θ, e) - 0|
              simpa only [sub_zero] using (show L * Real.sqrt (a n) < |T n (θ, e)| from he).le
            · apply ENNReal.ofReal_le_ofReal
              calc
                _ ≤ (σ2 * (M * a n)) / (L * Real.sqrt (a n)) ^ 2 :=
                  div_le_div_of_nonneg_right (hθ.2.2.trans (mul_le_mul_of_nonneg_left hq' hσ)) (by positivity)
                _ = σ2 * M / L ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hz.le]
                  field_simp
                _ ≤ _ := hLrate
      _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator (hbad n)), lintegral_indicator (hbad n)]
        simp
  refine ⟨L, hL.le, ?_⟩
  have hEvt : ∀ᶠ n in atTop,
      (ν n ⊗ₘ K n) {p | L * Real.sqrt (a n) < |T n p|} ≤ ENNReal.ofReal ε := by
    filter_upwards [hSmall] with n hn
    have hh := (hBound n).trans (add_le_add hn.le le_rfl)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hh
    exact hh
  have hLimsup := limsup_le_limsup (v := fun _ => ENNReal.ofReal ε) hEvt
  simpa only [limsup_const, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] using hLimsup

end Hansen_METRICS.Ch29
