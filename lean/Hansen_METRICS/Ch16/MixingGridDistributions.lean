import Hansen_METRICS.Ch16.MixingGapLimits
import Hansen_METRICS.Ch16.FiniteDimensionalLimits
import StatLean.TimeSeries.Mixing.Inequalities

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_PSE.Common
open StatLean.TimeSeries
open scoped ENNReal Topology Matrix RealInnerProductSpace

namespace Hansen_METRICS.Ch16

private theorem mixing_alpha_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) :
    Tendsto (Ch14.alphaMix P u) atTop (𝓝 0) := by
  let a : ℝ := 1-2/r
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (by linarith [h.order] : 0 < r)).mpr h.order)
  have hMix : Summable (fun l => (Ch14.alphaMix P u l)^a) := by
    simpa only [a, stationaryMixingIncrements_alphaMix_eq h] using h.mixing
  have ht := (Real.continuous_rpow_const (q := a⁻¹) (inv_nonneg.mpr ha.le)).continuousAt.tendsto.comp
    hMix.tendsto_atTop_zero
  simpa only [Function.comp_def, ← Real.rpow_mul (Ch14.alphaMix_nonneg _ _ _),
    mul_inv_cancel₀ ha.ne', Real.rpow_one, Real.zero_rpow (inv_ne_zero ha.ne')] using ht

set_option maxHeartbeats 2200000 in
/-- ECON Theorem 16.4. Increments on a sorted grid are asymptotically
jointly Gaussian. Removing short gaps gives asymptotic factorization of their
characteristic functions while preserving their marginal limits. -/
theorem mixing_grid_blocks_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (τ : Fin (k+1) → UnitTime) (hτ : StrictMono τ) :
    let C := seriesLongRunCovariance P u
    let ℓ (j : Fin k) := (τ j.succ : ℝ) - (τ j.castSucc : ℝ)
    let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
      fun ia jb => if ia.1 = jb.1 then ℓ ia.1 * C ia.2 jb.2 else 0
    TendstoInDistribution (fun (n : ℕ) ω =>
      (WithLp.toLp 2 (fun ja : Fin k × Fin m => (Real.sqrt n)⁻¹ *
        ((vectorPartialSum u (seriesGridIndex n (τ ja.1.succ)) ω).ofLp ja.2 -
         (vectorPartialSum u (seriesGridIndex n (τ ja.1.castSucc)) ω).ofLp ja.2)) :
           EuclideanSpace ℝ (Fin k × Fin m)))
      atTop (id : EuclideanSpace ℝ (Fin k × Fin m) → _) (fun _ => P) (multivariateGaussian 0 V) := by
  classical
  intro C ℓ V
  let a (j : Fin k) (n : ℕ) := (seriesGridIndex n (τ j.castSucc)).val
  let b (j : Fin k) (n : ℕ) := (seriesGridIndex n (τ j.succ)).val
  let len (j : Fin k) (n : ℕ) := b j n - (a j n + mixingGap n)
  let offset (j : Fin k) (n : ℕ) := a j n + mixingGap n
  let Y (j : Fin k) (n : ℕ) (ω : Ω) :=
    (Real.sqrt n)⁻¹ • mixingVectorSum u (offset j n) (len j n) ω
  let Z (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k × Fin m) :=
    WithLp.toLp 2 (fun ja => (Y ja.1 n ω).ofLp ja.2)
  let Zfull (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k × Fin m) :=
    WithLp.toLp 2 (fun ja => (Real.sqrt n)⁻¹ *
      ((vectorPartialSum u (b ja.1 n) ω).ofLp ja.2 - (vectorPartialSum u (a ja.1 n) ω).ofLp ja.2))
  have hℓ (j : Fin k) : 0 < ℓ j := sub_pos.mpr (hτ j.castSucc_lt_succ)
  have hV : V.PosSemidef :=
    weightedBlockCovariance_posSemidef ℓ C (fun j => (hℓ j).le)
      (stationaryMixingIncrements_endpoint h).2.1
  have hD (j : Fin k) := mixing_trimmed_window (hτ j.castSucc_lt_succ)
  have hY (j : Fin k) (n : ℕ) : Measurable (Y j n) := by
    change Measurable ((Real.sqrt n)⁻¹ • mixingVectorSum u (offset j n) (len j n))
    exact (mixingVectorSum_measurable u h.measurable _ _).const_smul _
  have hM (n : ℕ) : Measurable (Z n) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun ja => (PiLp.continuous_apply 2 _ ja.2).measurable.comp (hY _ _))
  have hZ : TendstoInDistribution Z atTop id (fun _ => P) (multivariateGaussian 0 V) := by
    apply TendstoInDistribution.of_tendsto_charFun (fun n => (hM n).aemeasurable)
      measurable_id.aemeasurable
    intro v
    let vj (j : Fin k) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => v.ofLp (j,i))
    let φ (n : ℕ) (j : Fin k) (ω : Ω) :=
      Complex.exp ((↑(inner ℝ (Y j n ω) (vj j)) : ℂ) * Complex.I)
    let Cj (j : Fin k) : Matrix (Fin m) (Fin m) ℝ := ℓ j • C
    have hCj (j : Fin k) : (Cj j).PosSemidef :=
      (stationaryMixingIncrements_endpoint h).2.1.smul (hℓ j).le
    have hLap (j : Fin k) :
        Tendsto (fun n => ∫ ω, φ n j ω ∂P) atTop
          (𝓝 (charFun (multivariateGaussian 0 (Cj j)) (vj j))) := by
      have hp := (mixing_scaledBlock_tendsto h (fun n => offset j n) (len j) (hℓ j).le
        (hD j).2.1 (hD j).2.2).tendsto_charFun (vj j)
      have he (n : ℕ) : charFun (P.map (Y j n)) (vj j) = ∫ ω, φ n j ω ∂P := by
        rw [charFun_apply, integral_map (hY j n).aemeasurable (by fun_prop)]
      change Tendsto (fun n => charFun (P.map (Y j n)) (vj j)) atTop _ at hp
      simpa only [he, Measure.map_id] using hp
    have hPack (n : ℕ) : charFun (P.map (Z n)) v = ∫ ω, ∏ j, φ n j ω ∂P := by
      rw [charFun_apply, integral_map (hM n).aemeasurable (by fun_prop)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      have hh : inner ℝ (Z n ω) v = ∑ j, inner ℝ (Y j n ω) (vj j) := by
        simp only [PiLp.inner_apply, Fintype.sum_prod_type, Z, vj]
      change Complex.exp ((↑(inner ℝ (Z n ω) v) : ℂ) * Complex.I) = ∏ j, φ n j ω
      rw [hh, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hG (j : Fin k) :
        charFun (multivariateGaussian 0 (Cj j)) (vj j) =
          Complex.exp (-((ℓ j * ((vj j).ofLp ⬝ᵥ C *ᵥ (vj j).ofLp) : ℝ) : ℂ)/2) := by
      rw [charFun_multivariateGaussian (hCj j)]
      have hh : (vj j).ofLp ⬝ᵥ Cj j *ᵥ (vj j).ofLp =
          ℓ j * ((vj j).ofLp ⬝ᵥ C *ᵥ (vj j).ofLp) := by
        rw [show Cj j = ℓ j • C from rfl, Matrix.smul_mulVec, dotProduct_smul]
        rfl
      rw [hh]
      simp [neg_div]
    have hGauss :
        (∏ j, charFun (multivariateGaussian 0 (Cj j)) (vj j)) =
          charFun (multivariateGaussian 0 V) v := by
      simp_rw [hG]
      rw [← Complex.exp_sum, charFun_multivariateGaussian hV, block_quadratic ℓ C v.ofLp]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_sum]
      congr 1
      simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div, vj]
    have hDel : Tendsto (fun n : ℕ => Ch14.alphaMix P u (mixingGap n+1)) atTop (𝓝 0) :=
      (mixing_alpha_tendsto_zero h).comp ((tendsto_add_atTop_nat 1).comp mixingGap_tendsto_atTop)
    have hSep (n : ℕ) :
        ‖(∫ ω, ∏ j, φ n j ω ∂P) - ∏ j, ∫ ω, φ n j ω ∂P‖ ≤
          16*(k : ℝ)*Ch14.alphaMix P u (mixingGap n+1) := by
      by_cases hk : 0 < k
      · let W (j : Fin k) : MeasurableSpace Ω := ⨆ i : Fin (len j n),
          MeasurableSpace.comap (u ((offset j n : ℤ)+(i.val : ℤ)+1)) inferInstance
        have hW (j : Fin k) : W j ≤ mΩ := iSup_le fun i => (h.measurable _).comap_le
        have hφ (j : Fin k) : Measurable[W j] (φ n j) := by
          have hm (i : Fin (len j n)) :
              Measurable[W j] (u ((offset j n : ℤ)+(i.val : ℤ)+1)) :=
            Measurable.of_comap_le (le_iSup (fun i : Fin (len j n) =>
              MeasurableSpace.comap (u ((offset j n : ℤ)+(i.val : ℤ)+1)) inferInstance) i)
          let _ : MeasurableSpace Ω := W j
          have hY' : Measurable (Y j n) := by
            have hSum : (fun ω => mixingVectorSum u (offset j n) (len j n) ω) =
                (fun ω => ∑ i : Fin (len j n), u ((offset j n : ℤ)+(i.val : ℤ)+1) ω) := by
              funext ω
              exact (Fin.sum_univ_eq_sum_range _ (len j n)).symm
            change Measurable ((Real.sqrt n)⁻¹ • (fun ω => mixingVectorSum u (offset j n) (len j n) ω))
            rw [hSum]
            exact (Finset.measurable_fun_sum _ fun i _ => hm i).const_smul _
          have hg : Measurable (fun x : EuclideanSpace ℝ (Fin m) =>
              Complex.exp ((↑(inner ℝ x (vj j)) : ℂ) * Complex.I)) := by fun_prop
          exact hg.comp hY'
        have hbdd (j : Fin k) : ∀ᵐ ω ∂P, ‖φ n j ω‖ ≤ 1 :=
          .of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le
        apply (norm_integral_prod_sub_prod_integral_le_of_pos hk hW (φ n) hφ hbdd ?_).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Ch14.alphaMix_nonneg _ _ _))
        intro l hl
        let l' : Fin k := ⟨l.val+1,hl⟩
        let t := (offset l' n : ℤ)+1
        have hEq : t-((mixingGap n+1 : ℕ) : ℤ) = b l n := by
          have he : l'.castSucc = l.succ := Fin.ext rfl
          simp only [t, offset, Nat.cast_add, Nat.cast_one, a, b, he]
          ring
        apply Ch14.alphaMixCoeff_le_alphaMix (t := t) (l := mixingGap n+1)
        · rw [hEq]
          refine iSup_le fun j => iSup_le fun hj => iSup_le fun i => ?_
          have hr : b j n ≤ b l n := seriesGridIndex_mono n
            (hτ.monotone (by exact_mod_cast Nat.succ_le_succ hj))
          have hi := i.isLt
          have htime : ((offset j n : ℤ)+(i.val : ℤ)+1) ≤ (b l n : ℤ) := by
            dsimp [len] at hi
            change i.val < b j n - offset j n at hi
            omega
          exact (Ch14.pastSigma_measurable (Y := u) htime).comap_le
        · apply iSup_le
          intro i
          have ht : t ≤ (offset l' n : ℤ) + (i.val : ℤ) + 1 := by dsimp [t]; omega
          exact (Ch14.futureSigma_measurable (Y := u) ht).comap_le
      · have hk' : k = 0 := by omega
        subst k
        simp
    have hProd := tendsto_finsetProd Finset.univ (fun j _ => hLap j)
    have hErr : Tendsto (fun n => (∫ ω, ∏ j, φ n j ω ∂P) - ∏ j, ∫ ω, φ n j ω ∂P)
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hDel.const_mul (16*(k : ℝ)))
        (fun _ => norm_nonneg _) hSep
    rw [Measure.map_id, ← hGauss]
    simp_rw [hPack]
    simpa only [zero_add, sub_add_cancel] using hErr.add hProd
  have hMeasFull (n : ℕ) : Measurable (Zfull n) := by
    apply (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun ja => ?_)
    have hm (d : ℕ) : Measurable (vectorPartialSum u d) := by
      rw [← mixingVectorSum_zero_shift]
      exact mixingVectorSum_measurable u h.measurable 0 _
    let J := (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) ja.2).measurable
    exact ((J.comp (hm _)).sub (J.comp (hm _))).const_mul _
  apply tendstoInDistribution_of_tendstoInMeasure_sub Zfull id hZ _ (fun n => (hMeasFull n).aemeasurable)
  change TendstoInMeasure P (fun n ω => Zfull n ω - Z n ω) atTop (fun _ => 0)
  rw [tendstoInMeasure_euclideanSpace_iff_coord]
  intro ja
  have hGap := mixing_negligible_block h (fun n => (a ja.1 n : ℤ)) mixingGap mixingGap_ratio_tendsto_zero
  rw [tendstoInMeasure_euclideanSpace_iff_coord] at hGap
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl (hGap ja.2)
  · filter_upwards [(hD ja.1).1] with n hn
    apply Eventually.of_forall
    intro ω
    let j := ja.1
    change a j n + mixingGap n ≤ b j n at hn
    have hab : a j n ≤ b j n := (Nat.le_add_right _ _).trans hn
    have hS : vectorPartialSum u (b j n) ω - vectorPartialSum u (a j n) ω =
        mixingVectorSum u (a j n) (mixingGap n) ω + mixingVectorSum u (offset j n) (len j n) ω := by
      rw [← mixingVectorSum_zero_shift, ← mixingVectorSum_zero_shift]
      have h1 := mixingVectorSum_split u 0 (a j n) (b j n - a j n) ω
      rw [Nat.add_sub_of_le hab, zero_add] at h1
      rw [h1, add_sub_cancel_left]
      have h2 := mixingVectorSum_split u (a j n) (mixingGap n) (len j n) ω
      have he : mixingGap n + len j n = b j n - a j n := by
        change mixingGap n + (b j n - (a j n + mixingGap n)) = b j n - a j n
        omega
      rw [he] at h2
      exact h2
    change (Real.sqrt n)⁻¹ * (mixingVectorSum u (a j n) (mixingGap n) ω).ofLp ja.2 =
      (Real.sqrt n)⁻¹ * ((vectorPartialSum u (b j n) ω).ofLp ja.2 -
        (vectorPartialSum u (a j n) ω).ofLp ja.2) -
      (Real.sqrt n)⁻¹ * (mixingVectorSum u (offset j n) (len j n) ω).ofLp ja.2
    have hh := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x.ofLp ja.2) hS
    change ((vectorPartialSum u (b j n) ω).ofLp ja.2 - (vectorPartialSum u (a j n) ω).ofLp ja.2) =
      (mixingVectorSum u (a j n) (mixingGap n) ω).ofLp ja.2 +
        (mixingVectorSum u (offset j n) (len j n) ω).ofLp ja.2 at hh
    rw [hh]
    ring

end Hansen_METRICS.Ch16
