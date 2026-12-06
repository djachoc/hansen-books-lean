import Hansen_METRICS.Ch29.HonestForestSplitTail
import Hansen_METRICS.Ch29.HonestForestSplitTilt
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The chance that an adapted coordinate split count falls below a fixed fraction
strictly smaller than its conditional split probability decays geometrically. -/
theorem forest_adapted_split_count_exponential {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (A : ℕ → Set Ω) (hA : ∀ i, @MeasurableSet Ω (F (i+1)) (A i))
    {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hrp : r < p)
    (hProb : ∀ i, ∀ᵐ ω ∂μ, p ≤ μ[(A i).indicator (fun _ => (1 : ℝ)) | F i] ω) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, μ.real
      {ω | (((Finset.range n).filter fun i => ω ∈ A i).card : ℝ) ≤ r*n} ≤ ρ^n := by
  obtain ⟨q,hq,hGap⟩ := forest_split_exponential_tilt hrp
  let b := 1 - (1-q)*p
  have hb : 0 ≤ b := by
    have h := mul_le_of_le_one_right (sub_nonneg.mpr hq.2.le) hp.2
    dsimp [b]
    linarith only [h,hq.1.le]
  have hqpow : 0 < q^r := Real.rpow_pos_of_pos hq.1 _
  refine ⟨b/(q^r), ⟨div_nonneg hb hqpow.le, (div_lt_one hqpow).2 hGap⟩, fun n => ?_⟩
  let k := ⌊r*(n : ℝ)⌋₊
  have hF : (k : ℝ) ≤ r*n := Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))
  have hSub : {ω | (((Finset.range n).filter fun i => ω ∈ A i).card : ℝ) ≤ r*n} ⊆
      {ω | ((Finset.range n).filter fun i => ω ∈ A i).card ≤ k} := fun _ h => Nat.le_floor h
  have hPow : (q^r)^n ≤ q^k := by
    rw [← Real.rpow_natCast (q^r) n, ← Real.rpow_mul hq.1.le, ← Real.rpow_natCast q k]
    exact Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le hF
  calc
    _ ≤ μ.real {ω | ((Finset.range n).filter fun i => ω ∈ A i).card ≤ k} := measureReal_mono hSub
    _ ≤ b^n / q^k := forest_adapted_split_count_lower_tail F A hA hp ⟨hq.1,hq.2.le⟩ hProb n k
    _ ≤ b^n / (q^r)^n := div_le_div_of_nonneg_left (pow_nonneg hb _) (pow_pos hqpow _) hPow
    _ = _ := (div_pow _ _ _).symm

end Hansen_METRICS.Ch29
