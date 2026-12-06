import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch20

variable {Ξ : Type*} [MeasurableSpace Ξ]

private def seriesProductKernel {G : ℕ → Type*} [∀ n, MeasurableSpace (G n)]
    (K : (n : ℕ) → Kernel Ξ (G n)) [∀ n, IsMarkovKernel (K n)] :
    Kernel Ξ ((n : ℕ) → G n) :=
  ⟨fun x => Measure.infinitePi (fun n => K n x), by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
    rintro _ ⟨I, s, hs, rfl⟩
    have hsm (j : ℕ) : MeasurableSet (s j) := (Set.mem_univ_pi.mp hs) j
    simp_rw [Measure.infinitePi_pi _ (fun j _ => hsm j)]
    exact Finset.measurable_prod _ fun j _ => (K j).measurable_coe (hsm j)⟩

private instance seriesProductKernel_markov {G : ℕ → Type*} [∀ n, MeasurableSpace (G n)]
    (K : (n : ℕ) → Kernel Ξ (G n)) [∀ n, IsMarkovKernel (K n)] :
    IsMarkovKernel (seriesProductKernel K) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Measure.infinitePi (fun n => K n x))
    infer_instance

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Pairwise couplings for all sieve sizes can be realized on one extension
that preserves the original sample marginal. -/
theorem series_common_coupling_extension
    {E G : ℕ → Type*} [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSpace (G n)]
    [∀ n, StandardBorelSpace (G n)] [∀ n, Nonempty (G n)]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (f : (n : ℕ) → Ξ → E n) (hf : ∀ n, Measurable (f n))
    (ρ : (n : ℕ) → Measure (E n × G n)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hρ : ∀ n, (ρ n).fst = μ.map (f n)) :
    ∃ ν : Measure (Ξ × ((n : ℕ) → G n)), IsProbabilityMeasure ν ∧
      ν.fst = μ ∧ ∀ n, ν.map (fun z => (f n z.1, z.2 n)) = ρ n := by
  let K (n : ℕ) : Kernel Ξ (G n) := (ρ n).condKernel.comap (f n) (hf n)
  let _ (n : ℕ) : IsMarkovKernel (K n) := by
    dsimp only [K]
    infer_instance
  let ν : Measure (Ξ × ((n : ℕ) → G n)) := μ ⊗ₘ seriesProductKernel K
  refine ⟨ν, inferInstance, Measure.fst_compProd μ _, ?_⟩
  intro n
  have hm : Measurable (fun z : Ξ × ((n : ℕ) → G n) => (f n z.1, z.2 n)) :=
    ((hf n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    ← (ρ n).disintegrate (ρ n).condKernel, hρ, Measure.compProd_apply hs]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hf n)]
  apply lintegral_congr
  intro x
  have hs' : MeasurableSet ((fun g : G n => (f n x, g)) ⁻¹' s) :=
    hs.preimage measurable_prodMk_left
  change Measure.infinitePi (fun j => K j x)
      ((fun g : (j : ℕ) → G j => g n) ⁻¹' ((fun g => (f n x, g)) ⁻¹' s)) =
    (ρ n).condKernel (f n x) ((fun g => (f n x, g)) ⁻¹' s)
  rw [← Measure.map_apply (measurable_pi_apply n) hs', Measure.infinitePi_map_eval]
  rfl


private theorem series_measure_preimage_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {μ : Measure β} {f : α → β}
    (hf : Measurable f) (hmap : ν.map f = μ) (s : Set β) :
    ν (f ⁻¹' s) ≤ μ s := by
  calc
    _ ≤ ν (f ⁻¹' toMeasurable μ s) := measure_mono (preimage_mono (subset_toMeasurable μ s))
    _ = _ := by rw [← Measure.map_apply hf (measurableSet_toMeasurable _ _),
      hmap, measure_toMeasurable]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A family of pairwise vector couplings and uniform oracle equivalence imply
uniform process approximation on one sample-preserving extension. The event
bounds use outer measure, including for an arbitrary index set. -/
theorem series_uniform_coupling_of_oracle {S : Type*} {E G : ℕ → Type*}
    [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSpace (G n)]
    [∀ n, StandardBorelSpace (G n)] [∀ n, Nonempty (G n)]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (f : (n : ℕ) → Ξ → E n) (hf : ∀ n, Measurable (f n))
    (ρ : (n : ℕ) → Measure (E n × G n)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hρ : ∀ n, (ρ n).fst = μ.map (f n))
    (T : ℕ → S → Ξ → ℝ) (U : (n : ℕ) → S → E n → ℝ)
    (V : (n : ℕ) → S → G n → ℝ) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n)
    (hOracle : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      μ {ξ | ENNReal.ofReal ε ≤ ⨆ x, ENNReal.ofReal (L n * |T n x ξ - U n x (f n ξ)|)})
        atTop (𝓝 0))
    (hCouple : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ρ n {z | ENNReal.ofReal ε ≤ ⨆ x, ENNReal.ofReal (L n * |U n x z.1 - V n x z.2|)})
        atTop (𝓝 0)) :
    ∃ ν : Measure (Ξ × ((n : ℕ) → G n)), IsProbabilityMeasure ν ∧ ν.fst = μ ∧
      (∀ n, ν.map (fun z => z.2 n) = (ρ n).snd) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        ν {z | ENNReal.ofReal ε ≤ ⨆ x, ENNReal.ofReal (L n * |T n x z.1 - V n x (z.2 n)|)})
          atTop (𝓝 0) := by
  obtain ⟨ν, hν, hfst, hmap⟩ := series_common_coupling_extension μ f hf ρ hρ
  have hm (n : ℕ) : Measurable (fun z : Ξ × ((n : ℕ) → G n) => (f n z.1, z.2 n)) :=
    ((hf n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine ⟨ν, hν, hfst, ?_, ?_⟩
  · intro n
    rw [Measure.snd, ← hmap n, Measure.map_map measurable_snd (hm n)]
    rfl
  intro ε hε
  let A (n : ℕ) := {ξ | ENNReal.ofReal (ε / 3) ≤
    ⨆ x, ENNReal.ofReal (L n * |T n x ξ - U n x (f n ξ)|)}
  let B (n : ℕ) := {z : E n × G n | ENNReal.ofReal (ε / 3) ≤
    ⨆ x, ENNReal.ofReal (L n * |U n x z.1 - V n x z.2|)}
  have hlim : Tendsto (fun n => μ (A n) + ρ n (B n)) atTop (𝓝 0) := by
    simpa only [zero_add] using
      (hOracle (ε / 3) (by positivity)).add (hCouple (ε / 3) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  calc
    _ ≤ ν (Prod.fst ⁻¹' A n ∪ (fun z => (f n z.1, z.2 n)) ⁻¹' B n) := by
      apply measure_mono
      intro z hz
      by_contra hbad
      rw [mem_union, not_or] at hbad
      have hA (x : S) : L n * |T n x z.1 - U n x (f n z.1)| ≤ ε / 3 := by
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 3)).mp
        exact (le_iSup (fun x => ENNReal.ofReal (L n * |T n x z.1 - U n x (f n z.1)|)) x).trans
          (lt_of_not_ge hbad.1).le
      have hB (x : S) : L n * |U n x (f n z.1) - V n x (z.2 n)| ≤ ε / 3 := by
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 3)).mp
        exact (le_iSup (fun x => ENNReal.ofReal (L n * |U n x (f n z.1) - V n x (z.2 n)|)) x).trans
          (lt_of_not_ge hbad.2).le
      have hbound (x : S) : L n * |T n x z.1 - V n x (z.2 n)| ≤ 2 * ε / 3 := by
        have ht := mul_le_mul_of_nonneg_left
          (abs_sub_le (T n x z.1) (U n x (f n z.1)) (V n x (z.2 n))) (hL n)
        rw [mul_add] at ht
        linarith [hA x, hB x]
      exact ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith : 2 * ε / 3 < ε)).not_ge
        (hz.trans (iSup_le fun x => ENNReal.ofReal_le_ofReal (hbound x)))
    _ ≤ _ := (measure_union_le _ _).trans
      (add_le_add (series_measure_preimage_le measurable_fst hfst (A n))
        (series_measure_preimage_le (hm n) (hmap n) (B n)))

end Hansen_METRICS.Ch20
