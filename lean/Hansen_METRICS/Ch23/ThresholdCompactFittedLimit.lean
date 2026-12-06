import Hansen_METRICS.Ch23.ThresholdCompactExpansion
import Hansen_METRICS.Ch23.ThresholdCompactOracleTransfer

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Matrix Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem threshold_divided_iSup {T : Type*} (a : T) (F : T → ℝ)
    (hF : BddAbove (range F)) {σ : ℝ} (hσ : 0 < σ) :
    (sSup (range F))/σ = sSup (range fun t => F t/σ) := by
  have hF' : BddAbove (range fun t => F t/σ) := by
    obtain ⟨M,hM⟩ := hF
    exact ⟨M/σ, forall_mem_range.2 fun t => div_le_div_of_nonneg_right (hM (mem_range_self t)) hσ.le⟩
  apply le_antisymm
  · apply (div_le_iff₀ hσ).2
    apply csSup_le ⟨_,mem_range_self a⟩
    rintro _ ⟨t,rfl⟩
    exact (div_le_iff₀ hσ).1 (le_csSup hF' (mem_range_self t))
  · apply csSup_le ⟨_,mem_range_self a⟩
    rintro _ ⟨t,rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hF (mem_range_self t)) hσ.le

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalized compact fitted improvement has the compact score
process limit after the local drift and profiling remainder are controlled. -/
theorem threshold_compact_fitted_improvement_weakLimit {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hq : Measurable q) (a : E[k₁]) (c : E[k₂]) (γ : ℝ) (R : ℕ)
    {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ)
    (h δ : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hScale : ∀ n > 0, δ n * Real.sqrt ((n : ℝ)*h n) = 1)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ n i ξ, y n i ξ = thresholdFit a (δ n • c)
      (x₁ (X i ξ)) (x₂ (X i ξ)) (q (X i ξ)) γ + e (X i ξ))
    {ν : Measure (LinfT (Icc (-(R : ℝ)) (R : ℝ)))} [IsProbabilityMeasure ν]
    (Y : ℕ → Ξ → LinfT (Icc (-(R : ℝ)) (R : ℝ)))
    (hY : WeakConvergesOuter (fun _ => μ) Y ν) :
    let T := Icc (-(R : ℝ)) (R : ℝ)
    let t₀ : T := ⟨0, ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩⟩
    let k (ω : Ω) := inner ℝ c (x₂ ω)
    let z (ω : Ω) := k ω * e ω
    let S (n : ℕ) (ξ : Ξ) (u : ℝ) := thresholdDesign (n := n) (fun i => x₁ (X i ξ))
      (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) u
    let G (n : ℕ) (ξ : Ξ) (u : ℝ) := (n : ℝ)⁻¹ • ((S n ξ u)ᵀ * S n ξ u)
    let U (n : ℕ) (ξ : Ξ) (u : ℝ) (v : Fin n → ℝ) := (Real.sqrt n)⁻¹ • ((S n ξ u)ᵀ *ᵥ v)
    let err (n : ℕ) (ξ : Ξ) := fun i : Fin n => e (X i.val ξ)
    let r (n : ℕ) (ξ : Ξ) (u : ℝ) :=
      thresholdMismatch (n := n) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ u c (δ n)
    let s (n : ℕ) (t : T) := γ+h n*t.val
    let sig (n : ℕ) (ξ : Ξ) (t : T) := ((n : ℝ)*h n)⁻¹ * ∑ i : Fin n,
      (thresholdLocalBin q γ (h n) (-(R : ℝ)) t.val).indicator (fun ω => (k ω)^2) (X i.val ξ)
    let drift (t : T) := (κ/σ) * |t.val|
    Integrable z P → (P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0) →
    (∀ n ξ (t : T), Y n ξ t = empiricalProcess P n (fun i : Fin n => X i.val ξ)
      (thresholdLocalScore q z γ (h n) (-(R : ℝ)) t.val)) →
    Tendsto (fun n => μ.real {ξ | ∃ t : T, ¬((S n ξ (s n t))ᵀ * S n ξ (s n t)).PosDef})
      atTop (𝓝 0) →
    (∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t : T, ε ≤ |sig n ξ t-(t.val+(R : ℝ))*κ|})
      atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t : T, ε ≤
      |thresholdGramScoreGain (G n ξ (s n t)) (U n ξ (s n t) (err n ξ+r n ξ (s n t))) -
        thresholdGramScoreGain (G n ξ γ) (U n ξ γ (err n ξ))|}) atTop (𝓝 0)) →
    WeakConvergesOuter (fun _ => μ) (fun n ξ => thresholdCompactProfileImprovement n ξ
      (fun i ξ => x₁ (X i ξ)) (fun i ξ => x₂ (X i ξ)) (fun i ξ => q (X i ξ)) y γ (h n) R / σ)
      ((ν.map (fun f : LinfT T => (-σ⁻¹) • f)).map (thresholdCompactSup t₀ drift)) := by
  dsimp only
  intro hz hz0 hRead hPD hDlim hGlim
  let T := Icc (-(R : ℝ)) (R : ℝ)
  let t₀ : T := ⟨0, ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩⟩
  let k (ω : Ω) := inner ℝ c (x₂ ω)
  let z (ω : Ω) := k ω * e ω
  let S (n : ℕ) (ξ : Ξ) (u : ℝ) := thresholdDesign (n := n) (fun i => x₁ (X i ξ))
    (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) u
  let G (n : ℕ) (ξ : Ξ) (u : ℝ) := (n : ℝ)⁻¹ • ((S n ξ u)ᵀ * S n ξ u)
  let U (n : ℕ) (ξ : Ξ) (u : ℝ) (v : Fin n → ℝ) := (Real.sqrt n)⁻¹ • ((S n ξ u)ᵀ *ᵥ v)
  let err (n : ℕ) (ξ : Ξ) := fun i : Fin n => e (X i.val ξ)
  let r (n : ℕ) (ξ : Ξ) (u : ℝ) :=
    thresholdMismatch (n := n) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ u c (δ n)
  let s (n : ℕ) (t : T) := γ+h n*t.val
  let sig (n : ℕ) (ξ : Ξ) (t : T) := ((n : ℝ)*h n)⁻¹ * ∑ i : Fin n,
    (thresholdLocalBin q γ (h n) (-(R : ℝ)) t.val).indicator (fun ω => (k ω)^2) (X i.val ξ)
  let dr (t : T) := (κ/σ)*|t.val|
  let F (n : ℕ) (ξ : Ξ) (t : T) := thresholdProfileImprovement n ξ
    (fun i ξ => x₁ (X i ξ)) (fun i ξ => x₂ (X i ξ)) (fun i ξ => q (X i ξ)) y γ (s n t)
  let Rg (n : ℕ) (ξ : Ξ) (t : T) :=
    thresholdGramScoreGain (G n ξ (s n t)) (U n ξ (s n t) (err n ξ+r n ξ (s n t))) -
      thresholdGramScoreGain (G n ξ γ) (U n ξ γ (err n ξ))
  let Fc (n : ℕ) (ξ : Ξ) (t : T) := F n ξ t/σ
  let Yc (n : ℕ) (ξ : Ξ) := (-σ⁻¹) • Y n ξ
  let f : LinfT T → LinfT T := fun y => (-σ⁻¹) • y
  have hf : Continuous f := continuous_id.const_smul (-σ⁻¹ : ℝ)
  let : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have hYc : WeakConvergesOuter (fun _ => μ) Yc (ν.map f) :=
    WeakConvergesOuter.continuous_comp hY hf
  have hLower : BddBelow (range dr) := ⟨0, forall_mem_range.2 fun t => by dsimp [dr]; positivity⟩
  have ht₀ (n : ℕ) : s n t₀ = γ := by simp [s,t₀]
  have hF (n : ℕ) (ξ : Ξ) : BddAbove (range (F n ξ)) := by
    let Q := profiledThresholdLoss n (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ))
      (fun i => q (X i ξ)) (fun i => y n i ξ)
    refine ⟨(n : ℝ)*Q γ, forall_mem_range.2 fun t => ?_⟩
    change (n : ℝ)*(Q γ-Q (s n t)) ≤ (n : ℝ)*Q γ
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (profiledThresholdLoss_nonneg _ _ _ _ _ _)) (Nat.cast_nonneg _)
  have hFc (n : ℕ) (ξ : Ξ) : BddAbove (range (Fc n ξ)) := by
    obtain ⟨M,hM⟩ := hF n ξ
    exact ⟨M/σ, forall_mem_range.2 fun t => div_le_div_of_nonneg_right (hM (mem_range_self t)) hσ.le⟩
  have hApprox (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => μ.real {ξ | ∃ t : T, ε ≤
      |(Fc n ξ t - (2*(Yc n ξ t-Yc n ξ t₀)-dr t))|}) atTop (𝓝 0) := by
    let ε' := ε*σ/4
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    let badP (n : ℕ) := {ξ | ∃ t : T, ¬((S n ξ (s n t))ᵀ * S n ξ (s n t)).PosDef}
    let badD (n : ℕ) := {ξ | ∃ t : T, ε' ≤ |sig n ξ t-(t.val+(R : ℝ))*κ|}
    let badG (n : ℕ) := {ξ | ∃ t : T, ε' ≤ |Rg n ξ t|}
    have hp : Tendsto (fun n => μ.real (badP n)) atTop (𝓝 0) := hPD
    have hd : Tendsto (fun n => μ.real (badD n)) atTop (𝓝 0) := hDlim ε' hε'
    have hg : Tendsto (fun n => μ.real (badG n)) atTop (𝓝 0) := hGlim ε' hε'
    have hSum : Tendsto (fun n => μ.real (badP n)+ (μ.real (badD n)+μ.real (badG n)))
        atTop (𝓝 0) := by
      simpa only [zero_add] using hp.add (hd.add hg)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hSub : {ξ | ∃ t : T, ε ≤ |(Fc n ξ t - (2*(Yc n ξ t-Yc n ξ t₀)-dr t))|} ⊆
        badP n ∪ (badD n ∪ badG n) := by
      rintro ξ ⟨t,ht⟩
      by_contra hbad
      have hp' (t : T) : ((S n ξ (s n t))ᵀ * S n ξ (s n t)).PosDef := by
        by_contra hb
        exact hbad (Or.inl ⟨t,hb⟩)
      have hp₀ := hp' t₀
      rw [ht₀] at hp₀
      have hS (t : T) : |sig n ξ t-(t.val+(R : ℝ))*κ| < ε' :=
        lt_of_not_ge fun h => hbad (Or.inr (Or.inl ⟨t,h⟩))
      have hG : |Rg n ξ t| < ε' := lt_of_not_ge fun h => hbad (Or.inr (Or.inr ⟨t,h⟩))
      have hDt : |(sig n ξ t-sig n ξ t₀)-κ*t.val| < 2*ε' := by
        have heq : (sig n ξ t-sig n ξ t₀)-κ*t.val =
            (sig n ξ t-(t.val+(R : ℝ))*κ)-(sig n ξ t₀-(t₀.val+(R : ℝ))*κ) := by
          change _ = _ - (sig n ξ t₀-(0+(R : ℝ))*κ)
          ring
        rw [heq]
        exact (abs_sub _ _).trans_lt (by linarith only [hS t,hS t₀])
      have hDrift : |(|sig n ξ t-sig n ξ t₀| - κ*|t.val|)| < 2*ε' := by
        rw [← abs_of_nonneg hκ, ← abs_mul]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hDt
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hId := threshold_profiled_local_improvement_identity hn (fun i => X i ξ) x₁ x₂ q e
        (fun i => y n i ξ) hq c a γ (hh n) (hScale n hn)
        (neg_nonpos.mpr (Nat.cast_nonneg R)) t.prop.1 (fun i => hy n i ξ) hp₀ (hp' t) hz hz0
      change F n ξ t = -|sig n ξ t-sig n ξ t₀| -
        2*(empiricalProcess P n (fun i : Fin n => X i.val ξ)
            (thresholdLocalScore q z γ (h n) (-(R : ℝ)) t.val) -
          empiricalProcess P n (fun i : Fin n => X i.val ξ)
            (thresholdLocalScore q z γ (h n) (-(R : ℝ)) t₀.val)) +
        (thresholdProjectionGain (S n ξ (s n t)) (err n ξ+r n ξ (s n t)) -
          thresholdProjectionGain (S n ξ γ) (err n ξ)) at hId
      rw [← hRead n ξ t, ← hRead n ξ t₀,
        thresholdProjectionGain_scaled (hp' t) _ hn', thresholdProjectionGain_scaled hp₀ _ hn'] at hId
      change F n ξ t = -|sig n ξ t - sig n ξ t₀| - 2*(Y n ξ t-Y n ξ t₀) + Rg n ξ t at hId
      have hYcEval (t : T) : Yc n ξ t = (-σ⁻¹)*Y n ξ t := by
        dsimp only [Yc]
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      have hEq : Fc n ξ t - (2*(Yc n ξ t-Yc n ξ t₀)-dr t) =
          (- (|sig n ξ t-sig n ξ t₀|-κ*|t.val|) + Rg n ξ t)/σ := by
        dsimp only [Fc,dr]
        rw [hId,hYcEval,hYcEval]
        ring
      have hSmall : |(Fc n ξ t - (2*(Yc n ξ t-Yc n ξ t₀)-dr t))| < ε := by
        rw [hEq,abs_div,abs_of_pos hσ,div_lt_iff₀ hσ]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_neg]
        dsimp only [ε'] at hG hDrift
        linarith only [hDrift,hG, mul_pos hε hσ]
      exact not_lt_of_ge ht hSmall
    exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  have hL := threshold_compactSup_weakLimit_of_criterion_approx Yc hYc t₀ dr hLower Fc hFc hApprox
  have hFinal (n : ℕ) (ξ : Ξ) : sSup (range (Fc n ξ)) =
      thresholdCompactProfileImprovement n ξ (fun i ξ => x₁ (X i ξ)) (fun i ξ => x₂ (X i ξ))
        (fun i ξ => q (X i ξ)) y γ (h n) R/σ :=
    (threshold_divided_iSup t₀ (F n ξ) (hF n ξ) hσ).symm
  simpa only [hFinal] using hL

end Hansen_METRICS.Ch23
