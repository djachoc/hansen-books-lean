import Hansen_METRICS.Ch16.IIDRandomWalk
import Hansen_METRICS.Ch16.SpuriousMoments
import Hansen_METRICS.Ch16.SpuriousBrownianNondegeneracy

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix
namespace Hansen_METRICS.Ch16

private theorem measurable_normalizedLevelPath {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω m) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (normalizedLevelPath Y n) := by
  let F := EuclideanSpace ℝ (Fin m)
  let L : (Fin (n+1) → F) →ₗ[ℝ] UnitPath m :=
    { toFun := fun x => seriesStepPath n fun j => x ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩
      map_add' := by intro x y; apply lp.ext; funext t; rfl
      map_smul' := by intro c x; apply lp.ext; funext t; rfl }
  have hL : Measurable L := L.toContinuousLinearMap.continuous.measurable
  let f (w : Ω) (i : Fin (n+1)) := (Real.sqrt n)⁻¹ • Y (i.val:ℤ) w
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    change Measurable (((Real.sqrt n)⁻¹ : ℝ) • Y (i.val:ℤ))
    exact (hY (i.val:ℤ)).const_smul ((Real.sqrt n)⁻¹ : ℝ)
  have hEq : normalizedLevelPath Y n = L ∘ f := by
    funext w
    apply lp.ext
    funext t
    have he : min (seriesGridIndex n t.1).val n = (seriesGridIndex n t.1).val :=
      min_eq_left (Nat.le_of_lt_succ (seriesGridIndex n t.1).isLt)
    change ((Real.sqrt n)⁻¹ • Y ((seriesGridIndex n t.1).val:ℤ) w).ofLp t.2 =
      ((Real.sqrt n)⁻¹ • Y ((min (seriesGridIndex n t.1).val n : ℕ):ℤ) w).ofLp t.2
    rw [he]
  rw [hEq]
  exact hL.comp hf

private theorem measurable_gridMoments (n : ℕ) : Measurable (spuriousGridMoments n) := by
  obtain ⟨M,hM⟩ := weightedLevelGridReadout_lipschitz (m := 5) (w := fun _ => 1) (W := 1) (by simp)
  exact (hM n 0 n n le_rfl).continuous.measurable.comp continuous_spuriousMomentFeature.measurable

private theorem aemeasurable_brownian_spuriousPathMoments {ν : Measure (UnitPath 2)}
    (hB : IsVectorBrownianPathLaw 1 ν) : AEMeasurable spuriousPathMoments ν := by
  obtain ⟨g,⟨L,hL⟩,hg⟩ := exists_continuous_unitPathIntegral_extension
    (m := 5) (w := fun _ => 1) (W := 1) (a := 0) (b := 1)
    measurable_const zero_le_one zero_le_one (by simp)
  apply (hL.continuous.measurable.comp continuous_spuriousMomentFeature.measurable).aemeasurable.congr
  filter_upwards [hB.continuous_paths] with p hp
  exact hg (fun j => (spuriousMomentFeature_continuous_time hp j).measurable)

private theorem spuriousStatisticFromMoments_nonzero {z : ℝ × ℝ × ℝ}
    (hC : z.1 ≠ 0) (hV : 0 < z.2.1) (hX : 0 < z.2.2)
    (hD : z.1^2 < z.2.1*z.2.2) :
    (spuriousStatisticFromMoments z).1 ≠ 0 ∧
    (spuriousStatisticFromMoments z).2.1 ≠ 0 ∧
    (spuriousStatisticFromMoments z).2.2 ≠ 0 := by
  let r := z.1/(Real.sqrt z.2.2*Real.sqrt z.2.1)
  have hr : r ≠ 0 := div_ne_zero hC (mul_ne_zero (Real.sqrt_pos.2 hX).ne' (Real.sqrt_pos.2 hV).ne')
  have hR : r^2 < 1 := by
    dsimp [r]
    rw [div_pow, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hV.le]
    exact (div_lt_one (mul_pos hX hV)).2 (by rwa [mul_comm])
  exact ⟨hr, div_ne_zero hC hX.ne', div_ne_zero hr (Real.sqrt_pos.2 (sub_pos.2 hR)).ne'⟩

set_option maxHeartbeats 1400000 in
/-- ECON Result (16.15 spurious regression asymptotics). The fitted slope,
correlation, and scaled t-ratio have the nondegenerate Brownian limits. -/
theorem result_16_15_spurious_regression_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : VectorSeries Ω 2) (hMeas : ∀ t, Measurable (e t))
    (hY : ∀ t, Measurable (Y t))
    (hInd : iIndepFun e P) (hSame : ∀ t, IdentDistrib (e t) (e 0) P P)
    (hMom : MemLp (e 0) 2 P) (hMean : ∫ ω, e 0 ω ∂P = 0)
    (hCov : seriesLagCovariance P e 0 = 1)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    ∃ ν : Measure (UnitPath 2), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω => spuriousSampleStatistics n (fun t => Y t ω))
        (ν.map spuriousBrownianStatistics) ∧
      (∀ᵐ p ∂ν, (spuriousBrownianStatistics p).1 ≠ 0 ∧
        (spuriousBrownianStatistics p).2.1 ≠ 0 ∧ (spuriousBrownianStatistics p).2.2 ≠ 0) := by
  obtain ⟨ν,hB,hPartial⟩ := theorem_16_1 e (iidNaturalFiltration e hMeas)
    (stationaryErgodicMDS_of_iid e hMeas hInd hSame hMom hMean)
  rw [hCov] at hB
  let _ : IsProbabilityMeasure ν := hB.probability
  have hLevels := vector_randomWalk_level_weak_of_partialSum_weak Y e hY hInc hPartial
  let U (n : ℕ) (w : Ω) := spuriousGridMoments n (normalizedLevelPath Y n w)
  let q := ν.map spuriousPathMoments
  have hPathm := aemeasurable_brownian_spuriousPathMoments hB
  let _ : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hPathm).2 inferInstance
  have hGrid : WeakConvergesOuter (fun _ => P) U q := spurious_grid_moments_weak hB hLevels
  let R := spuriousStatisticFromMoments ∘ spuriousCenterMoments
  have hR : Measurable R := measurable_spuriousStatisticFromMoments.comp continuous_spuriousCenterMoments.measurable
  let H (v : EuclideanSpace ℝ (Fin 5)) := spuriousCenterMoments v
  let Good : Set (EuclideanSpace ℝ (Fin 5)) :=
    {v | 0 < (H v).2.1 ∧ 0 < (H v).2.2 ∧ (H v).1^2 < (H v).2.1*(H v).2.2}
  have hGoodm : MeasurableSet Good := by
    have h₀ := continuous_spuriousCenterMoments.fst
    have h₁ := continuous_spuriousCenterMoments.snd.fst
    have h₂ := continuous_spuriousCenterMoments.snd.snd
    exact (isOpen_lt continuous_const h₁).measurableSet.inter
      ((isOpen_lt continuous_const h₂).measurableSet.inter
        (isOpen_lt (h₀.pow 2) (h₁.mul h₂)).measurableSet)
  have hGood : ∀ᵐ v ∂q, v ∈ Good := by
    refine (ae_map_iff hPathm hGoodm).2 ?_
    filter_upwards [hB.continuous_paths,spuriousBrownian_gram_pos hB] with p hp hPos
    simpa only [H,spuriousPathMoments_centered hp] using hPos
  have hRc : ∀ᵐ v ∂q, ContinuousAt R v := hGood.mono fun v hv => by
    rcases hv with ⟨hV,hX,hD⟩
    exact (continuousAt_spuriousStatisticFromMoments hV hX hD).comp continuous_spuriousCenterMoments.continuousAt
  have hAll := outer_weakConverges_ae_continuous_readout hGrid hR
    (fun n => hR.comp ((measurable_gridMoments n).comp (measurable_normalizedLevelPath Y hY n))) hRc
  have hMap : q.map R = ν.map spuriousBrownianStatistics := by
    rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hPathm]
    apply Measure.map_congr
    filter_upwards [hB.continuous_paths] with p hp
    exact (spuriousBrownianStatistics_eq_readout hp).symm
  rw [hMap] at hAll
  refine ⟨ν,hB,?_,?_⟩
  · intro g
    refine (hAll g).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [spuriousSampleStatistics_eq_readout Y hn, U, R, Function.comp_apply]
  · filter_upwards [hB.continuous_paths,spuriousBrownian_cross_ne_zero hB,spuriousBrownian_gram_pos hB]
      with p hp hC hGram
    rw [spuriousBrownianStatistics_eq_readout hp, spuriousPathMoments_centered hp]
    exact spuriousStatisticFromMoments_nonzero hC hGram.1 hGram.2.1 hGram.2.2

/-- ECON Result (16.15 spurious regression asymptotics). Real algebra behind the
identity `n^{-1/2} T = ρ̂ / √(1-ρ̂²)` when the residual variance is `RSS/n`. -/
theorem result_16_15_spurious_regression_asymptotics_t_algebra (W X V nn : ℝ)
    (hX : 0 < X) (hn : 0 < nn) (hR : 0 < V - W^2/X) :
    W / (Real.sqrt X * Real.sqrt V) / Real.sqrt (1 - (W / (Real.sqrt X * Real.sqrt V))^2) =
      (Real.sqrt nn)⁻¹ * ((W/X) / Real.sqrt (((V - W^2/X) / nn) / X)) := by
  have hV : 0 < V := by
    have : 0 ≤ W^2/X := div_nonneg (sq_nonneg W) hX.le
    linarith
  have h1 : 1 - (W / (Real.sqrt X * Real.sqrt V))^2 = (V - W^2/X) / V := by
    rw [div_pow, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hV.le]
    field_simp
  rw [h1, Real.sqrt_div hR.le, Real.sqrt_div (div_pos hR hn).le, Real.sqrt_div hR.le]
  have ha : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hb : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have hc : 0 < Real.sqrt (V - W^2/X) := Real.sqrt_pos.2 hR
  have hd : 0 < Real.sqrt nn := Real.sqrt_pos.2 hn
  have hXa : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX.le).symm
  generalize Real.sqrt (V - W^2/X) = c at *
  generalize Real.sqrt V = b at *
  generalize Real.sqrt nn = d at *
  generalize Real.sqrt X = a at *
  subst hXa
  field_simp

/-- ECON Result (16.15 spurious regression asymptotics). The third component of
`spuriousSampleStatistics` is the classical OLS t-ratio on the slope, divided by
`√n`, with residual variance `RSS/n`. The second is the OLS slope `β̂`, and the
first is the sample correlation of the demeaned levels. -/
theorem result_16_15_spurious_regression_asymptotics_ols_t (n : ℕ) (hn : 0 < n)
    (Y : ℤ → EuclideanSpace ℝ (Fin 2)) :
    let x (j : Fin n) := (demeanedLevels (fun t => Y t) n (j.val+1)).ofLp 1
    let y (j : Fin n) := (demeanedLevels (fun t => Y t) n (j.val+1)).ofLp 0
    let β := (∑ j, x j * y j) / ∑ j, (x j)^2
    let rss := ∑ j, (y j - β * x j)^2
    0 < ∑ j, (x j)^2 → 0 < rss →
    spuriousSampleStatistics n Y =
      ((∑ j, x j * y j) / (Real.sqrt (∑ j, (x j)^2) * Real.sqrt (∑ j, (y j)^2)), β,
        (Real.sqrt n)⁻¹ * (β / Real.sqrt ((rss / n) / ∑ j, (x j)^2))) := by
  intro x y β rss hX hR
  have hexp : rss = (∑ j, (y j)^2) - 2*β*(∑ j, x j * y j) + β^2 * ∑ j, (x j)^2 := by
    simp only [rss, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrss : rss = (∑ j, (y j)^2) - (∑ j, x j * y j)^2 / ∑ j, (x j)^2 := by
    rw [hexp]
    simp only [β]
    field_simp
    ring
  have key := result_16_15_spurious_regression_asymptotics_t_algebra (∑ j, x j * y j)
    (∑ j, (x j)^2) (∑ j, (y j)^2) (n : ℝ) hX (by exact_mod_cast hn) (hrss ▸ hR)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change _ = (Real.sqrt n)⁻¹ * (β / Real.sqrt ((rss / n) / ∑ j, (x j)^2))
  rw [hrss]
  exact key

/-- ECON Result (16.15 spurious regression asymptotics). A nonzero value of
`ρ/√(1-ρ²)` forces `0 < ρ² < 1`. -/
theorem result_16_15_spurious_regression_asymptotics_rho_sq_mem (ρ : ℝ)
    (h : ρ / Real.sqrt (1 - ρ^2) ≠ 0) : 0 < ρ^2 ∧ ρ^2 < 1 := by
  refine ⟨?_, ?_⟩
  · rcases (sq_nonneg ρ).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : ρ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 heq.symm
      exact h (by simp [this])
  · by_contra hge
    have hge' : 1 ≤ ρ^2 := not_lt.mp hge
    have : Real.sqrt (1 - ρ^2) = 0 := Real.sqrt_eq_zero'.2 (by linarith)
    exact h (by rw [this, div_zero])


/-- ECON Result (16.15 spurious regression asymptotics). The scaled t-ratio limit
is `ρ/√(1-ρ²)` for the Brownian correlation `ρ`. -/
theorem result_16_15_spurious_regression_asymptotics_brownian_t_eq (p : UnitPath 2) :
    (spuriousBrownianStatistics p).2.2 = (spuriousBrownianStatistics p).1 /
      Real.sqrt (1 - ((spuriousBrownianStatistics p).1)^2) := by
  simp only [spuriousBrownianStatistics]

/-- ECON Result (16.15 spurious regression asymptotics). The sample `R² = ρ̂²`
converges weakly to the squared Brownian correlation, which lies in `(0,1)`
almost surely. -/
theorem result_16_15_spurious_regression_asymptotics_r2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : VectorSeries Ω 2) (hMeas : ∀ t, Measurable (e t))
    (hY : ∀ t, Measurable (Y t))
    (hInd : iIndepFun e P) (hSame : ∀ t, IdentDistrib (e t) (e 0) P P)
    (hMom : MemLp (e 0) 2 P) (hMean : ∫ ω, e 0 ω ∂P = 0)
    (hCov : seriesLagCovariance P e 0 = 1)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    ∃ ν : Measure (UnitPath 2), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => ((spuriousSampleStatistics n (fun t => Y t ω)).1)^2)
        ((ν.map spuriousBrownianStatistics).map (fun s : ℝ × ℝ × ℝ => s.1^2)) ∧
      (∀ᵐ p ∂ν, 0 < ((spuriousBrownianStatistics p).1)^2 ∧
        ((spuriousBrownianStatistics p).1)^2 < 1) := by
  obtain ⟨ν, hB, hW, hNZ⟩ := result_16_15_spurious_regression_asymptotics Y e hMeas hY hInd hSame
    hMom hMean hCov hInc
  have hg : Continuous (fun s : ℝ × ℝ × ℝ => s.1^2) := continuous_fst.pow 2
  have hW2 := hW.map (fun s : ℝ × ℝ × ℝ => s.1^2) hg hg.measurable.aemeasurable
  refine ⟨ν, hB, hW2, ?_⟩
  filter_upwards [hNZ] with p hp
  have h3 := hp.2.2
  rw [result_16_15_spurious_regression_asymptotics_brownian_t_eq] at h3
  exact result_16_15_spurious_regression_asymptotics_rho_sq_mem _ h3

end Hansen_METRICS.Ch16
