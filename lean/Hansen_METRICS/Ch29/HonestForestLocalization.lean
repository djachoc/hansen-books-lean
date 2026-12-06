import Hansen_METRICS.Ch29.HonestForestLocalizedWeight
import Hansen_METRICS.Ch29.HonestForestLocalizationRates
import Hansen_METRICS.Ch29.HonestForestLocalVariance

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Classical BigOperators Topology NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). For every positive exponent loss and neighborhood
radius, there is a measurable near-query region of that power-order mass
that carries asymptotically all integrated estimation weight. No symmetry
of the observation roles is required. -/
theorem forest_localized_estimation_weight_of_distance {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d k : ℕ} {α η r : ℝ}
    (hk : 0 < k) (hη : 0 < η) (hr : 0 < r)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (data : (n : ℕ) → Ω → Fin (s n) → (Fin d → ℝ) × ℝ)
    (hData : ∀ n, Measurable (data n))
    (hIndependent : ∀ n, iIndepFun (fun i (ω : Ω) => (data n ω i).1) μ)
    (hUniform : ∀ n i, Measure.map (fun ω => (data n ω i).1) μ =
      volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (tree : (n : ℕ) → (Fin (s n) → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : (n : ℕ) → Seed → Finset (Fin (s n)))
    (hSize : ∀ n seed, (I n seed).card = s n ∨ (I n seed).card = s n/2 ∨
      s n - (I n seed).card = s n/2)
    (hReg : ∀ n, k ≤ s n/2 → ∀ᵐ z ∂μ.prod ν,
      (tree n (data n z.1) z.2).regular (data n z.1) α k (I n z.2))
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hHonest : ∀ n seed (v w : Fin (s n) → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I n seed, (v j).2 = (w j).2) →
      tree n v seed = tree n w seed)
    (hPred : ∀ n (x : Fin d → ℝ), Measurable (fun z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree n z.1 z.2).leafWeight (I n z.2) (fun t => (z.1 t).1) x j * (z.1 j).2))
    (hDistance : Tendsto (fun n => ∫ z : Ω × Seed,
      forestLeafDistance (tree n (data n z.1) z.2) (I n z.2) (fun i => (data n z.1 i).1) x
      ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ C > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, ∀ᶠ n in atTop,
      let A := forestLocalizedFeatures x r ((s n:ℝ)^(-b))
      (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real A ≤ C*(s n:ℝ)^(-1+η) ∧
      1-δ ≤ ∑ i : Fin (s n), ∫ z : Ω × Seed,
        (tree n (data n z.1) z.2).leafWeight (I n z.2) (fun j => (data n z.1 j).1) x i *
          A.indicator (fun _ => (1:ℝ)) (data n z.1 i).1 ∂μ.prod ν := by
  obtain ⟨b,c,hb,hc,N,hN₀,hN,hExp₁,hExp₂⟩ := forest_choose_localization_exponents d hη
  let C : ℝ := 2*(d:ℝ)+(N:ℝ)^d*2^d
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (pow_pos (Nat.cast_pos.mpr hN₀) _) (by positivity))
  refine ⟨C,hC,b,⟨hb.1,hb.2.trans hc⟩,?_⟩
  intro δ hδ
  have hε : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  let rate (c : ℝ) := c*log c-c+1
  let badBound (s : ℕ) := (Fintype.card (ForestGridIndex d s):ℝ) *
    (exp (-((s:ℝ)/3*(s:ℝ)^(-c))*rate (1-(1/2))) +
      exp (-((s:ℝ)/3*(s:ℝ)^(-c))*rate (1+(1/2))))
  have hG : Tendsto badBound atTop (𝓝 0) := by
    simpa only [badBound, rate, rpow_zero, one_mul] using
      forest_grid_exception_power_tendsto d (a := 0) hε hc
  have hBad := hs.eventually (hG.eventually_lt_const (show (0:ℝ) < δ/2 by positivity))
  have hD := hDistance.eventually_lt_const (show (0:ℝ) < (δ/2)*r by positivity)
  have hGates := hs.eventually (forest_localization_rate_gates (d := d) (k := k) hb hc)
  filter_upwards [hGates, hD, hBad, tendsto_atTop.1 hs (2*k)] with n hg hd hbad hn
  obtain ⟨hs₂,hp₀,hmesh,hcut,hbig⟩ := hg
  have hs₀ : 0 < s n := by omega
  let A := forestLocalizedFeatures x r ((s n:ℝ)^(-b))
  have hSize₃ (seed : Seed) : (s n:ℝ)/3 ≤ (I n seed).card :=
    forest_estimate_card_ge_third hs₂ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)) (hSize n seed)
  have hA := forest_localized_features_mass_power_le hN hN₀ hs₂ x hx hb.1 hExp₁ hExp₂ (r := r)
  refine ⟨hA,?_⟩
  have hWeight := forest_expected_localized_weight_lower hs₀ hk hp₀ hr hmesh hε hcut hbig
    (data n) (hData n) (hIndependent n) (hUniform n) (tree n) (I n) hSize₃
    (hReg n (by omega)) x hx (hHonest n) (hPred n)
  have hDistBound := (div_lt_iff₀ hr).mpr hd
  change 1 ≤ (∑ i : Fin (s n), ∫ z : Ω × Seed,
      (tree n (data n z.1) z.2).leafWeight (I n z.2) (fun j => (data n z.1 j).1) x i *
        A.indicator (fun _ => (1:ℝ)) (data n z.1 i).1 ∂μ.prod ν) + badBound (s n) +
    (∫ z : Ω × Seed, forestLeafDistance (tree n (data n z.1) z.2) (I n z.2)
      (fun j => (data n z.1 j).1) x ∂μ.prod ν)/r at hWeight
  linarith only [hWeight, hbad, hDistBound]


/-- The query neighborhood can be chosen so that the localized observations
all retain a strictly positive conditional variance. -/
theorem forest_localized_features_variance_positive {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1) {L L₂ : ℝ≥0} {m m₂ : (Fin d → ℝ) → ℝ}
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hm₂ : LipschitzOnWith L₂ m₂ (Icc (0 : Fin d → ℝ) 1))
    (hVar : 0 < m₂ x-(m x)^2) :
    ∃ r > 0, ∀ q y, y ∈ forestLocalizedFeatures x r q →
      (m₂ x-(m x)^2)/2 ≤ m₂ y-(m y)^2 := by
  obtain ⟨r,hr,hNear⟩ := forest_conditional_variance_positive_near hx hm hm₂ hVar
  exact ⟨r,hr,fun _ y hy => hNear y hy.1 hy.2.2⟩

/-- The positive polynomial diameter rate yields the qualitative limit needed
for the localization step. -/
theorem forest_expected_leaf_distance_tendsto_of_power_rate {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    {d : ℕ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {a C : ℝ} (ha : 0 < a)
    (data : (n : ℕ) → Ω → Fin (s n) → Fin d → ℝ)
    (tree : ℕ → Ω × Seed → AxisTree d) (I : (n : ℕ) → Seed → Finset (Fin (s n)))
    (x : Fin d → ℝ)
    (hRate : ∀ᶠ n in atTop,
      (∫ z : Ω × Seed, forestLeafDistance (tree n z) (I n z.2) (data n z.1) x ∂μ.prod ν)
        ≤ C*(s n:ℝ)^(-a)) :
    Tendsto (fun n => ∫ z : Ω × Seed,
      forestLeafDistance (tree n z) (I n z.2) (data n z.1) x ∂μ.prod ν) atTop (𝓝 0) := by
  have hUpper := (((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).comp hs).const_mul C
  have hBound : Tendsto (fun n => C*(s n:ℝ)^(-a)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun n => ?_) hRate
  exact integral_nonneg fun z => Finset.sum_nonneg fun i _ =>
    mul_nonneg ((tree n z).leafWeight_mem_Icc (I n z.2) (data n z.1) x i).1 dist_nonneg

end Hansen_METRICS.Ch29
