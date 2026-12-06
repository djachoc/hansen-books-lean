import Hansen_METRICS.Ch29.HonestForestExpectedDiameter
import Hansen_METRICS.Ch29.HonestForestDiameterRates

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Classical Topology

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). The expected weighted leaf distance is of order
s^(-a) for each a below the bias exponent in Hansen's result. The estimate
set sizes and the random-split premise match the honest tree model. -/
theorem forest_leaf_distance_power_rate {Ω Seed : Type*} [MeasurableSpace Ω]
    [mSeed : MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d k : ℕ} {α p a : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hαmax : α ≤ 1/5) (hp : p ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) (hRate : a < p*log ((1-α)⁻¹)/(2*log (α⁻¹)))
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (data : (t : ℕ) → Ω → Fin (s t) → (Fin d → ℝ) × ℝ)
    (hData : ∀ t, Measurable (data t))
    (hIndependent : ∀ t, iIndepFun (fun i (ω : Ω) => (data t ω i).1) μ)
    (hUniform : ∀ t i, Measure.map (fun ω => (data t ω i).1) μ =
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
    (hSplit : ∀ n v b (j : Fin d),
      let H := fun seed => forestFixedHistory b (tree n v seed)
      let R := fun seed => forestFixedNext b (tree n v seed)
      let g := MeasurableSpace.comap H inferInstance
      Measurable[mSeed, _] H ∧ Measurable[mSeed, _] R ∧
        ∀ᵐ seed ∂ν, p*ν[{u | R u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] seed ≤
          ν[{u | R u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] seed) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (∫ z : Ω × Seed, forestLeafDistance (tree n (data n z.1) z.2) (I n z.2)
        (fun i => (data n z.1 i).1) x ∂μ.prod ν) ≤ C*(s n:ℝ)^(-a) := by
  obtain ⟨ε,η,b,u,hε,hη,hb,hu,hq,hGap,hExp⟩ := forest_choose_diameter_rate_parameters hα hαmax hp ha hRate
  have hα' : α ∈ Ioo (0 : ℝ) 1 := ⟨hα, by linarith only [hαmax]⟩
  let rate (c : ℝ) := c*log c-c+1
  have hC : ∀ᶠ n in atTop, 2*k ≤ s n := tendsto_atTop.1 hs _
  have hgates := hs.eventually (forest_diameter_rate_gates (d := d) (k := k) hε.1 hη hb)
  have hGrid := hs.eventually ((forest_grid_exception_power_tendsto d (a := a) hε hb).eventually_lt_const
    (by norm_num : (0:ℝ) < 1))
  refine ⟨1+(d:ℝ)*exp u, by positivity, ?_⟩
  filter_upwards [hC, hgates, hGrid] with n hn hgate hgrid
  obtain ⟨hs₂,hp₀,hmesh,hΔ,hbig,hdepth⟩ := hgate
  let S : ℝ := s n
  let p₀ := S^(-b)
  let ℓ := forestDiameterDepth α η (s n)
  let θ := forestGridContraction α ε
  have hS : 0 < S := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s n := by omega
  have hPbound := forest_diameter_depth_power_bounds hs_pos hα' hη.1.le
    (show p ∈ Icc (0:ℝ) 1 from ⟨hp.1.le,hp.2⟩) hq hu hGap hExp.le
  have hN (seed : Seed) : S/3 ≤ ((I n seed).card:ℝ) := forest_estimate_card_ge_third hs₂
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)) (hSize n seed)
  have hDepthGate (seed : Seed) : ((2*k-1 : ℕ):ℝ) ≤ α^ℓ*((I n seed).card:ℝ) :=
    hdepth.trans (mul_le_mul hPbound.1 (hN seed) (div_nonneg hS.le (by norm_num)) (pow_nonneg hα.le _))
  have hXC : ∀ᵐ ω ∂μ, ∀ i : Fin (s n), (data n ω i).1 ∈ Icc (0 : Fin d → ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hM : Measurable (fun ω => (data n ω i).1) := ((measurable_pi_apply i).comp (hData n)).fst
    apply ae_of_ae_map hM.aemeasurable
    rw [hUniform n i]
    exact ae_restrict_mem measurableSet_Icc
  have hFinite := forest_expected_leaf_distance_le (m := s n) (n := ℓ)
    hs_pos hk hα' hε ⟨hp.1.le,hp.2⟩ hq hp₀ hmesh hΔ (hbig.trans_le hPbound.1)
    (data n) (hData n) (hIndependent n) (hUniform n) hXC (tree n) (I n) hN hDepthGate
    (hReg n (by omega)) x hx (hHonest n) (hPred n) (hSplit n)
  let G := (Fintype.card (ForestGridIndex d (s n)):ℝ) *
    (exp (-(S/3*p₀)*rate (1-ε)) + exp (-(S/3*p₀)*rate (1+ε)))
  have hGridScaled : S^a*G ≤ 1 := (by simpa only [S, p₀, G, rate, mul_assoc] using hgrid : S^a*G < 1).le
  have hG : G ≤ S^(-a) := by
    have he : S^a*S^(-a) = 1 := by rw [← rpow_add hS, add_neg_cancel, rpow_zero]
    exact le_of_mul_le_mul_left (hGridScaled.trans_eq he.symm) (rpow_pos_of_pos hS _)
  calc
    _ ≤ G + (d:ℝ)*(1-(1-θ)*p)^ℓ := hFinite
    _ ≤ S^(-a) + (d:ℝ)*(exp u*S^(-a)) :=
      add_le_add hG (mul_le_mul_of_nonneg_left hPbound.2 (Nat.cast_nonneg _))
    _ = _ := by ring

end Hansen_METRICS.Ch29
