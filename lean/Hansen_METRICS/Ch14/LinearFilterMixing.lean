import Hansen_METRICS.Ch14.WienerAlgebra
import Mathlib.Probability.Independence.InfinitePi
import Hansen_METRICS.Ch14.Mixing
import StatLean.TimeSeries.Mixing.MarkovBridge
import StatLean.TimeSeries.Mixing.Relations
import StatLean.Bayesian.ForMathlib.TVDist

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory StatLean.TimeSeries StatLean.Minimaxity
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Hansen_METRICS.Ch14

private theorem innovation_shift_tv {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    [IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x)))] {C : ℝ}
    (hLip : ∀ u : ℝ, (∫ x : ℝ, |f (x - u) - f x|) ≤ C * |u|) (u : ℝ) :
    tvDist ((volume.withDensity (fun x => ENNReal.ofReal (f x))).map (fun x => x + u))
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) ≤ ENNReal.ofReal (C * |u|) := by
  let T : ℝ → ℝ := fun x => x + u
  let p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f (x - u))
  have hT : Measurable T := measurable_id.add_const u
  have hp : Measurable p := ENNReal.measurable_ofReal.comp hf
  have hq : Measurable q := ENNReal.measurable_ofReal.comp (hf.comp (measurable_id.sub_const u))
  have hMap : (volume.withDensity p).map T = volume.withDensity q := by
    ext s hs
    rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
      ← lintegral_indicator (hT hs), ← lintegral_indicator hs]
    have hShift := lintegral_map (hq.indicator hs) hT (μ := (volume : Measure ℝ))
    rw [show Measure.map T volume = volume from map_add_right_eq_self volume u] at hShift
    rw [hShift]
    apply lintegral_congr
    intro x
    by_cases hx : T x ∈ s <;> simp [hx, T, p, q]
  have : IsProbabilityMeasure (volume.withDensity q) := by
    rw [← hMap]
    exact ⟨by rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hi : Integrable f volume := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).2 ?_⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← withDensity_apply _ MeasurableSet.univ]
    simp
  have hiT : Integrable (fun x => f (x - u)) volume := by
    have hP := measurePreserving_add_right (volume : Measure ℝ) (-u)
    rw [show (fun x => f (x - u)) = f ∘ (fun x => x + -u) by rfl]
    exact hP.integrable_comp_of_integrable hi
  rw [hMap, StatLean.Bayesian.tvDist_withDensity_eq volume hq hp]
  refine (lintegral_mono (g := fun x => ENNReal.ofReal |f (x - u) - f x|) fun x => ?_).trans ?_
  · dsimp only [p, q]
    rw [← ENNReal.ofReal_sub _ (hf0 x)]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have hDiff : Integrable (fun x => |f (x - u) - f x|) volume := (hiT.sub hi).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hDiff (Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hLip u)

private theorem mixing_decay_of_beta_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (T : ℕ → ℝ) (hT : Summable (fun k : ℕ => T (k + 1))) {B : ℝ} :
    let a := fun l : ℕ => sSup (Set.range fun t : ℤ =>
      alphaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)))
    let b := fun l : ℕ => sSup (Set.range fun t : ℤ =>
      betaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)))
    (∀ l : ℕ, 0 < l → 4 * b l ≤ B * ∑' k : ℕ, T (k + l)) →
    (∀ l : ℕ, 0 < l → a l ≤ 4 * b l ∧ 4 * b l ≤ B * ∑' k : ℕ, T (k + l)) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  intro a b hB
  have hPast (t : ℤ) : sigmaLE Y t ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun s _ => (hY s).comap_le
  have hFuture (t : ℤ) : sigmaGE Y t ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun s _ => (hY s).comap_le
  have hLocal (l : ℕ) (t : ℤ) : 2 * alphaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)) ≤
      betaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)) :=
    two_mul_alphaMixCoeff_le_betaMixCoeff (hPast _) (hFuture _)
  have hβU (l : ℕ) : BddAbove (Set.range fun t : ℤ =>
      betaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l))) :=
    ⟨1, fun _ ⟨t, ht⟩ => ht ▸ betaMixCoeff_le_one (hPast _) (hFuture _)⟩
  have hα0 (l : ℕ) : 0 ≤ a l := by
    have hb : BddAbove (Set.range fun t : ℤ =>
        alphaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l))) :=
      ⟨1, fun _ ⟨t, ht⟩ => ht ▸ alphaMixCoeff_le_one⟩
    exact alphaMixCoeff_nonneg.trans (le_csSup hb ⟨0, rfl⟩)
  have hβ0 (l : ℕ) : 0 ≤ b l :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) alphaMixCoeff_nonneg).trans
      ((hLocal l 0).trans (le_csSup (hβU l) ⟨0, rfl⟩))
  have hab (l : ℕ) : a l ≤ 4 * b l := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨t, rfl⟩
    have h := (hLocal l t).trans (le_csSup (hβU l) ⟨t, rfl⟩)
    change 2 * alphaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)) ≤ b l at h
    linarith [hβ0 l]
  have hSum : Summable T := (summable_nat_add_iff 1).mp hT
  have hTail : Tendsto (fun l : ℕ => ∑' k : ℕ, T (k + l)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' k, T k)).sub hSum.hasSum.tendsto_sum_nat
    rw [sub_self] at h
    refine h.congr fun l => ?_
    rw [← hSum.sum_add_tsum_nat_add l]
    ring
  have hb : Tendsto b atTop (𝓝 0) := by
    have hC := hTail.const_mul (B / 4)
    simp only [mul_zero] at hC
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall hβ0) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    have H := hB l hl
    linarith
  refine ⟨fun l hl => ⟨hab l, hB l hl⟩, ?_, hb⟩
  have h4 := hb.const_mul (4 : ℝ)
  rw [mul_zero] at h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 hα0 hab

private theorem real_causal_inverse_unweighted (θ : ℕ → ℝ)
    (hθ : Summable (fun n => |θ n|))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 → (∑' n : ℕ, (θ n : ℂ) * z ^ n) ≠ 0) :
    ∃ a : ℕ → ℝ, Summable (fun j => |a j|) ∧ PowerSeries.mk θ * PowerSeries.mk a = 1 := by
  have hθC : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 0 * ‖(θ n : ℂ)‖) := by
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using hθ
  obtain ⟨ac, hac, hAC⟩ := exists_weighted_causal_inverse 0 (fun n => (θ n : ℂ)) hθC hInv
  let a := fun n => (ac n).re
  have ha : Summable (fun n => |a n|) :=
    (show Summable (fun n => ‖ac n‖) by simpa only [pow_zero, one_mul] using hac).of_nonneg_of_le
      (fun n => abs_nonneg _) (fun n => Complex.abs_re_le_norm _)
  refine ⟨a, ha, ?_⟩
  rw [mul_comm]
  ext n
  have hC := congrArg (fun (f : PowerSeries ℂ) => Complex.re (PowerSeries.coeff n f)) hAC
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one] at hC ⊢
  change Complex.reAddGroupHom (∑ ij ∈ Finset.antidiagonal n, ac ij.1 * (θ ij.2 : ℂ)) = _ at hC
  rw [map_sum] at hC
  by_cases hn : n = 0 <;>
    simpa [hn, Complex.mul_re, a] using hC

set_option maxHeartbeats 500000 in
private theorem triangular_shift (θ a d : ℕ → ℝ) (ha : Summable (fun n => |a n|))
    (hd : Summable (fun n => |d n|)) (hInv : PowerSeries.mk θ * PowerSeries.mk a = 1) :
    ∃ δ : ℕ → ℝ, Summable (fun n => |δ n|) ∧ (∑' n, |δ n|) ≤ (∑' n, |a n|) * (∑' n, |d n|) ∧
      (∀ n, (∑ ij ∈ Finset.antidiagonal n, θ ij.1 * δ ij.2) = d n) := by
  let δ : ℕ → ℝ := fun n => (Finset.antidiagonal n).sum (fun ij : ℕ × ℕ => a ij.1 * d ij.2)
  let b : ℕ → ℝ := fun n => (Finset.antidiagonal n).sum (fun ij : ℕ × ℕ => |a ij.1| * |d ij.2|)
  have hProd : Summable (fun ij : ℕ × ℕ => |a ij.1| * |d ij.2|) :=
    ha.mul_of_nonneg hd (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hb : Summable b := summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun n => |a n|) (g := fun n => |d n|) hProd
  have hδb (n : ℕ) : |δ n| ≤ b n := by
    simpa only [b, δ, abs_mul, Real.norm_eq_abs] using
      (norm_sum_le (Finset.antidiagonal n) (fun ij => a ij.1 * d ij.2))
  have hδ : Summable (fun n => |δ n|) := hb.of_nonneg_of_le (fun _ => abs_nonneg _) hδb
  refine ⟨δ, hδ, ?_, ?_⟩
  · refine (hδ.tsum_le_tsum hδb hb).trans_eq ?_
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => |a n|) (g := fun n => |d n|) (by simpa only [Real.norm_eq_abs, abs_abs] using ha)
      (by simpa only [Real.norm_eq_abs, abs_abs] using hd)).symm
  · intro n
    have hForm : PowerSeries.mk δ = PowerSeries.mk a * PowerSeries.mk d := by
      ext k
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, δ]
    have hEq : PowerSeries.mk θ * PowerSeries.mk δ = PowerSeries.mk d := by
      rw [hForm, ← mul_assoc, hInv, one_mul]
    have hCoeff := congrArg (PowerSeries.coeff (R := ℝ) n) hEq
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul] using hCoeff

private theorem density_coupling {p q : ℝ → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    [IsProbabilityMeasure (volume.withDensity p)] [IsProbabilityMeasure (volume.withDensity q)] :
    ∃ ξ : Measure (ℝ × ℝ), IsProbabilityMeasure ξ ∧
      ξ.map Prod.fst = volume.withDensity p ∧ ξ.map Prod.snd = volume.withDensity q ∧
      ξ {x | x.1 ≠ x.2} ≤ tvDist (volume.withDensity p) (volume.withDensity q) := by
  let d := fun x => min (p x) (q x)
  let u := fun x => p x - d x
  let v := fun x => q x - d x
  have hd : Measurable d := hp.min hq
  have hu : Measurable u := hp.sub hd
  have hv : Measurable v := hq.sub hd
  let D := volume.withDensity d
  let U := volume.withDensity u
  let V := volume.withDensity v
  have hDP : D + U = volume.withDensity p := by
    rw [← withDensity_add_right d hu]
    congr
    funext x
    exact add_tsub_cancel_of_le (min_le_left _ _)
  have hDQ : D + V = volume.withDensity q := by
    rw [← withDensity_add_right d hv]
    congr
    funext x
    exact add_tsub_cancel_of_le (min_le_right _ _)
  have hDU : D univ + U univ = 1 := by
    rw [← Measure.add_apply _ _, hDP, measure_univ]
  have hDV : D univ + V univ = 1 := by
    rw [← Measure.add_apply _ _, hDQ, measure_univ]
  have hD1 : D univ ≤ 1 := (self_le_add_right _ _).trans_eq hDU
  have hU1 : U univ ≤ 1 := (self_le_add_left _ _).trans_eq hDU
  have hV1 : V univ ≤ 1 := (self_le_add_left _ _).trans_eq hDV
  have hUV : U univ = V univ := (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top hD1)).mp (hDU.trans hDV.symm)
  have : IsFiniteMeasure U := ⟨hU1.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure V := ⟨hV1.trans_lt ENNReal.one_lt_top⟩
  let t := U univ
  have hTV : t = tvDist (volume.withDensity p) (volume.withDensity q) := by
    change (volume.withDensity u) univ = _
    rw [StatLean.Bayesian.tvDist_withDensity_eq volume hp hq, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    apply lintegral_congr
    intro x
    dsimp only [u, d]
    exact tsub_min
  let diag : ℝ → ℝ × ℝ := fun x => (x, x)
  have hm : Measurable diag := measurable_id.prodMk measurable_id
  let ξ := D.map diag + t⁻¹ • (U.prod V)
  have hA : ξ.map Prod.fst = volume.withDensity p := by
    change (D.map diag + t⁻¹ • U.prod V).map Prod.fst = _
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst hm]
    change D.map id + t⁻¹ • (U.prod V).map Prod.fst = _
    rw [Measure.map_id, Measure.map_fst_prod, ← hUV, ← hDP, smul_smul]
    by_cases ht : t = 0
    · have hU : U = 0 := Measure.measure_univ_eq_zero.mp ht
      simp [hU]
    · rw [ENNReal.inv_mul_cancel ht (ne_top_of_le_ne_top ENNReal.one_ne_top hU1), one_smul]
  have hB : ξ.map Prod.snd = volume.withDensity q := by
    change (D.map diag + t⁻¹ • U.prod V).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_map measurable_snd hm]
    change D.map id + t⁻¹ • (U.prod V).map Prod.snd = _
    rw [Measure.map_id, Measure.map_snd_prod, ← hDQ, smul_smul]
    by_cases ht : t = 0
    · have hV : V = 0 := Measure.measure_univ_eq_zero.mp (hUV.symm.trans ht)
      simp [hV]
    · rw [ENNReal.inv_mul_cancel ht (ne_top_of_le_ne_top ENNReal.one_ne_top hU1), one_smul]
  have hprob : IsProbabilityMeasure ξ := by
    constructor
    rw [← show (ξ.map Prod.fst) univ = ξ univ from by simp [Measure.map_apply measurable_fst]]
    rw [hA, measure_univ]
  have hMismatch : MeasurableSet {x : ℝ × ℝ | x.1 ≠ x.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine ⟨ξ, hprob, hA, hB, ?_⟩
  rw [← hTV]
  change (D.map diag + t⁻¹ • (U.prod V)) {x : ℝ × ℝ | x.1 ≠ x.2} ≤ t
  rw [Measure.add_apply, Measure.map_apply hm hMismatch]
  have hD0 : diag ⁻¹' {x : ℝ × ℝ | x.1 ≠ x.2} = ∅ := by ext x; simp [diag]
  rw [hD0, measure_empty, zero_add, Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right (measure_mono (subset_univ _)) _).trans ?_
  rw [← univ_prod_univ, Measure.prod_prod, ← hUV]
  by_cases ht : t = 0
  · simp [show U univ = 0 from ht, ht]
  · change t⁻¹ * (t * t) ≤ t
    rw [← mul_assoc, ENNReal.inv_mul_cancel ht (ne_top_of_le_ne_top ENNReal.one_ne_top hU1), one_mul]

private theorem countable_product_coupling_bound (μ ν : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ n, ∃ ξ : Measure (ℝ × ℝ), IsProbabilityMeasure ξ ∧
      ξ.map Prod.fst = μ n ∧ ξ.map Prod.snd = ν n ∧ ξ {x | x.1 ≠ x.2} ≤ tvDist (μ n) (ν n)) :
    tvDist (Measure.infinitePi μ) (Measure.infinitePi ν) ≤ ∑' n, tvDist (μ n) (ν n) := by
  choose ξ hξ hA hB hTV using h
  let Λ := Measure.infinitePi ξ
  let A : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun x n => (x n).1
  let B : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun x n => (x n).2
  have hAm : Measurable A := measurable_pi_iff.mpr fun n => measurable_fst.comp (measurable_pi_apply n)
  have hBm : Measurable B := measurable_pi_iff.mpr fun n => measurable_snd.comp (measurable_pi_apply n)
  have hLa : Λ.map A = Measure.infinitePi μ := by
    rw [show Λ.map A = Measure.infinitePi (fun n => (ξ n).map Prod.fst) from
      Measure.infinitePi_map_pi ξ (fun _ => measurable_fst), funext hA]
  have hLb : Λ.map B = Measure.infinitePi ν := by
    rw [show Λ.map B = Measure.infinitePi (fun n => (ξ n).map Prod.snd) from
      Measure.infinitePi_map_pi ξ (fun _ => measurable_snd), funext hB]
  conv_lhs => unfold tvDist
  refine iSup_le fun S => iSup_le fun hS => ?_
  rw [← hLa, ← hLb, Measure.map_apply hAm hS, Measure.map_apply hBm hS, tsub_le_iff_right]
  let D := fun n : ℕ => {x : ℕ → ℝ × ℝ | (x n).1 ≠ (x n).2}
  have hsub : A ⁻¹' S ⊆ (⋃ n, D n) ∪ B ⁻¹' S := by
    intro x hx
    by_cases hDx : x ∈ ⋃ n, D n
    · exact Or.inl hDx
    · apply Or.inr
      have hEq : A x = B x := by
        funext n
        by_contra hn
        exact hDx (mem_iUnion.mpr ⟨n, hn⟩)
      change A x ∈ S at hx
      change B x ∈ S
      rwa [hEq] at hx
  have hD (n : ℕ) : Λ (D n) ≤ tvDist (μ n) (ν n) := by
    have hMeas : MeasurableSet {x : ℝ × ℝ | x.1 ≠ x.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hv : Λ (D n) = (ξ n) {x : ℝ × ℝ | x.1 ≠ x.2} := by
      rw [← Measure.infinitePi_map_eval ξ n]
      exact (Measure.map_apply (μ := Λ) (measurable_pi_apply n) hMeas).symm
    exact hv.le.trans (hTV n)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_left ((measure_iUnion_le D).trans (ENNReal.tsum_le_tsum hD)) _))

private theorem product_mixture_tv_bound {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F G : A × B → E}
    (hF : Measurable F) (hG : Measurable G) {w : A → ℝ≥0∞} (hw : Measurable w)
    (hTV : ∀ᵐ a ∂μ, tvDist (ν.map (fun b => F (a, b))) (ν.map (fun b => G (a, b))) ≤ w a) :
    tvDist ((μ.prod ν).map F) ((μ.prod ν).map G) ≤ ∫⁻ a, w a ∂μ := by
  conv_lhs => unfold tvDist
  refine iSup_le fun S => iSup_le fun hS => ?_
  rw [Measure.map_apply hF hS, Measure.map_apply hG hS, tsub_le_iff_right,
    Measure.prod_apply (hF hS), Measure.prod_apply (hG hS), ← lintegral_add_left hw]
  refine lintegral_mono_ae ?_
  filter_upwards [hTV] with a ha
  have hf : Measurable (fun b => F (a,b)) := hF.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun b => G (a,b)) := hG.comp (measurable_const.prodMk measurable_id)
  have hs : (ν.map (fun b => F (a,b))) S - (ν.map (fun b => G (a,b))) S ≤ w a :=
    (le_iSup₂ (f := fun S (_ : MeasurableSet S) =>
      (ν.map (fun b => F (a,b))) S - (ν.map (fun b => G (a,b))) S) S hS).trans ha
  rw [Measure.map_apply hf hS, Measure.map_apply hg hS, tsub_le_iff_right] at hs
  exact hs

private theorem product_left_tv_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {ν ξ : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    tvDist (μ.prod ν) (μ.prod ξ) ≤ tvDist ν ξ := by
  conv_lhs => unfold tvDist
  refine iSup_le fun S => iSup_le fun hS => ?_
  rw [tsub_le_iff_right, Measure.prod_apply hS, Measure.prod_apply hS,
    ← show (∫⁻ _ : A, tvDist ν ξ ∂μ) = tvDist ν ξ by simp,
    ← lintegral_add_left measurable_const]
  refine lintegral_mono fun a => ?_
  have hs : MeasurableSet (Prod.mk a ⁻¹' S) := (measurable_const.prodMk measurable_id) hS
  exact tsub_le_iff_right.mp (le_iSup₂ (f := fun s (_ : MeasurableSet s) => ν s - ξ s) _ hs)

-- The finite-disjoint-family estimate is adapted from StatLean's
-- Mixing.MarkovBridge, sum_abs_toReal_sub_le_two_tvDist.
private theorem partition_tv_sum {E ι : Type*} [MeasurableSpace E] [Fintype ι] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ι → Set E}
    (hm : ∀ i, MeasurableSet (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∑ i, |μ.real (B i) - ν.real (B i)| ≤ 2 * (tvDist μ ν).toReal := by
  classical
  have hSide (Q R : Measure E) [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (s : Finset ι) :
      ∑ i ∈ s, (Q.real (B i) - R.real (B i)) ≤ (tvDist Q R).toReal := by
    let U := ⋃ i ∈ s, B i
    have hU : MeasurableSet U := Finset.measurableSet_biUnion s fun i _ => hm i
    have hSum (M : Measure E) [IsProbabilityMeasure M] : M.real U = ∑ i ∈ s, M.real (B i) := by
      simp only [measureReal_def, U]
      rw [measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hm i)]
      exact ENNReal.toReal_sum fun i _ => measure_ne_top _ _
    rw [Finset.sum_sub_distrib, ← hSum Q, ← hSum R]
    have hTv : Q U - R U ≤ tvDist Q R := le_iSup₂
      (f := fun U (_ : MeasurableSet U) => Q U - R U) U hU
    rcases le_total (R U) (Q U) with hQR | hRQ
    · rw [measureReal_def, measureReal_def, ← ENNReal.toReal_sub_of_le hQR (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (tvDist_le_one _ _)) hTv
    · exact (sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top _ _) hRQ)).trans ENNReal.toReal_nonneg
  let C := fun i => ν.real (B i) ≤ μ.real (B i)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ C]
  have hA : (∑ i ∈ Finset.univ.filter C, |μ.real (B i) - ν.real (B i)|) ≤ (tvDist μ ν).toReal := by
    simpa only [show (∑ i ∈ Finset.univ.filter C, |μ.real (B i) - ν.real (B i)|) = _
      from Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)]
      using hSide μ ν (Finset.univ.filter C)
  have hB : (∑ i ∈ Finset.univ.filter (fun i => ¬ C i), |μ.real (B i) - ν.real (B i)|) ≤
      (tvDist ν μ).toReal := by
    have hE : (∑ i ∈ Finset.univ.filter (fun i => ¬ C i), |μ.real (B i) - ν.real (B i)|) =
        ∑ i ∈ Finset.univ.filter (fun i => ¬ C i), (ν.real (B i) - μ.real (B i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2).le)]
    rw [hE]
    exact hSide ν μ _
  rw [tvDist_comm ν μ] at hB
  linarith

private theorem represent_disjoint_comap_sets {Ω E : Type*} [MeasurableSpace E]
    {X : Ω → E} {n : ℕ} {A : Fin n → Set Ω}
    (hm : ∀ j, MeasurableSet[MeasurableSpace.comap X inferInstance] (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ B : Fin n → Set E, (∀ j, MeasurableSet (B j)) ∧
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧ (∀ j, X ⁻¹' B j = A j) := by
  classical
  choose W hWm hWpre using hm
  let B := fun j => W j \ ⋃ j' ∈ Finset.univ.filter (fun j' => j' < j), W j'
  have hSub (j : Fin n) : B j ⊆ W j := sdiff_subset
  refine ⟨B, fun j => (hWm j).diff (Finset.measurableSet_biUnion _ fun j' _ => hWm j'), ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact disjoint_left.mpr fun x hx hy => hy.2
        (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (hSub i hx))
    · exact disjoint_left.mpr fun x hx hy => hx.2
        (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (hSub j hy))
  · intro j
    simp only [B, Set.preimage_sdiff, Set.preimage_iUnion, hWpre]
    refine subset_antisymm Set.sdiff_subset fun x hx => ⟨hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i hi
    exact disjoint_left.mp (hd (ne_of_gt (Finset.mem_filter.mp hi).2)) hx

private theorem prob_measure_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem betaMixCoeff_comap_le_joint_tv {Ω E F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y)
    {a b : MeasurableSpace Ω}
    (ha : a ≤ MeasurableSpace.comap X inferInstance) (hb : b ≤ MeasurableSpace.comap Y inferInstance) :
    let _ : MeasurableSpace Ω := mΩ
    betaMixCoeff P a b ≤ (tvDist (P.map (fun ω => (X ω, Y ω))) ((P.map X).prod (P.map Y))).toReal := by
  let _ : MeasurableSpace Ω := mΩ
  have hXY : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have := prob_measure_map (P := P) hX
  have := prob_measure_map (P := P) hY
  have := prob_measure_map (P := P) hXY
  unfold betaMixCoeff
  refine Real.sSup_le ?_ ENNReal.toReal_nonneg
  rintro _ ⟨I, J, A, B, hA, hB, hAd, hBd, _, _, rfl⟩
  obtain ⟨A', hAm, hAd', hA'⟩ := represent_disjoint_comap_sets (fun i => ha _ (hA i)) hAd
  obtain ⟨B', hBm, hBd', hB'⟩ := represent_disjoint_comap_sets (fun j => hb _ (hB j)) hBd
  let C := fun p : Fin I × Fin J => A' p.1 ×ˢ B' p.2
  have hCm (p : Fin I × Fin J) : MeasurableSet (C p) := (hAm p.1).prod (hBm p.2)
  have hCd : Pairwise fun p q => Disjoint (C p) (C q) := by
    intro p q hpq
    refine disjoint_left.mpr fun w hw hw' => ?_
    by_cases h : p.1 = q.1
    · exact disjoint_left.mp (hBd' (fun he => hpq (Prod.ext h he))) hw.2 hw'.2
    · exact disjoint_left.mp (hAd' h) hw.1 hw'.1
  have hD (i : Fin I) (j : Fin J) :
      (P.map (fun ω => (X ω, Y ω))).real (C (i,j)) - ((P.map X).prod (P.map Y)).real (C (i,j)) =
        (P (A i ∩ B j)).toReal - (P (A i)).toReal * (P (B j)).toReal := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hXY (hCm _)]
    change (P (X ⁻¹' A' i ∩ Y ⁻¹' B' j)).toReal -
        ((P.map X).prod (P.map Y) (A' i ×ˢ B' j)).toReal = _
    rw [Measure.prod_prod, ENNReal.toReal_mul, Measure.map_apply hX (hAm i), Measure.map_apply hY (hBm j),
      hA' i, hB' j]
  have hSum := partition_tv_sum (μ := P.map (fun ω => (X ω, Y ω)))
    (ν := (P.map X).prod (P.map Y)) hCm hCd
  rw [Fintype.sum_prod_type] at hSum
  simp_rw [hD] at hSum
  linarith

private theorem beta_bound_of_product_paths {Ω A B E F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Ω → A} {T : Ω → B}
    (hS : Measurable S) (hT : Measurable T) (hLaw : P.map (fun ω => (S ω, T ω)) = μ.prod ν)
    {X : A → E} (hX : Measurable X) {Y Y₀ : A × B → F} (hY : Measurable Y) (hY₀ : Measurable Y₀)
    (hInd : IndepFun (X ∘ S) (fun ω => Y₀ (S ω, T ω)) P)
    {a b : MeasurableSpace Ω} (ha : a ≤ MeasurableSpace.comap (X ∘ S) inferInstance)
    (hb : b ≤ MeasurableSpace.comap (fun ω => Y (S ω, T ω)) inferInstance)
    {w : A → ℝ≥0∞} (hw : Measurable w)
    (hTV : ∀ᵐ x ∂μ, tvDist (ν.map (fun y => Y (x, y))) (ν.map (fun y => Y₀ (x, y))) ≤ w x) :
    let _ : MeasurableSpace Ω := mΩ
    ENNReal.ofReal (betaMixCoeff P a b) ≤ 2 * ∫⁻ x, w x ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  let L := fun ω => (S ω, T ω)
  let U := fun p : A × B => (X p.1, Y p)
  let U₀ := fun p : A × B => (X p.1, Y₀ p)
  have hL : Measurable L := hS.prodMk hT
  have hU : Measurable U := (hX.comp measurable_fst).prodMk hY
  have hU₀ : Measurable U₀ := (hX.comp measurable_fst).prodMk hY₀
  have hmX : Measurable (X ∘ S) := hX.comp hS
  have hmY : Measurable (Y ∘ L) := hY.comp hL
  have hmY₀ : Measurable (Y₀ ∘ L) := hY₀.comp hL
  have := prob_measure_map hmX (P := P)
  have := prob_measure_map hmY (P := P)
  have := prob_measure_map hmY₀ (P := P)
  let M := P.map (U ∘ L)
  let M₀ := P.map (U₀ ∘ L)
  have hM : M = (μ.prod ν).map U := by
    change P.map (U ∘ L) = _
    rw [← Measure.map_map hU hL, hLaw]
  have hM₀ : M₀ = (μ.prod ν).map U₀ := by
    change P.map (U₀ ∘ L) = _
    rw [← Measure.map_map hU₀ hL, hLaw]
  have := prob_measure_map (P := P) (hU.comp hL)
  have := prob_measure_map (P := P) (hU₀.comp hL)
  have hTV0 : tvDist M M₀ ≤ ∫⁻ x, w x ∂μ := by
    rw [hM, hM₀]
    apply product_mixture_tv_bound hU hU₀ hw
    filter_upwards [hTV] with x hx
    let c : F → E × F := Prod.mk (X x)
    have hc : Measurable c := measurable_const.prodMk measurable_id
    have hF : Measurable (fun y => Y (x,y)) := hY.comp (measurable_const.prodMk measurable_id)
    have hG : Measurable (fun y => Y₀ (x,y)) := hY₀.comp (measurable_const.prodMk measurable_id)
    change tvDist (ν.map (c ∘ fun y => Y (x,y))) (ν.map (c ∘ fun y => Y₀ (x,y))) ≤ _
    rw [← Measure.map_map hc hF, ← Measure.map_map hc hG]
    exact (StatLean.Bayesian.tvDist_map_le _ _ hc).trans hx
  have hProd0 : M₀ = (P.map (X ∘ S)).prod (P.map (Y₀ ∘ L)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY₀.aemeasurable).mp hInd
  have hMarg : tvDist (P.map (Y ∘ L)) (P.map (Y₀ ∘ L)) ≤ ∫⁻ x, w x ∂μ := by
    rw [← show M.map Prod.snd = P.map (Y ∘ L) from Measure.map_map measurable_snd (hU.comp hL),
      ← show M₀.map Prod.snd = P.map (Y₀ ∘ L) from Measure.map_map measurable_snd (hU₀.comp hL)]
    exact (StatLean.Bayesian.tvDist_map_le _ _ measurable_snd).trans hTV0
  let K := (P.map (X ∘ S)).prod (P.map (Y ∘ L))
  have hTV1 : tvDist M₀ K ≤ ∫⁻ x, w x ∂μ := by
    rw [hProd0]
    change tvDist ((P.map (X ∘ S)).prod (P.map (Y₀ ∘ L)))
      ((P.map (X ∘ S)).prod (P.map (Y ∘ L))) ≤ _
    apply (product_left_tv_bound _).trans
    rwa [tvDist_comm]
  have hBeta := betaMixCoeff_comap_le_joint_tv (P := P) hmX hmY ha hb
  change ENNReal.ofReal (@betaMixCoeff Ω mΩ P a b) ≤ _
  change betaMixCoeff P a b ≤ (tvDist M K).toReal at hBeta
  have hFin : tvDist M K ≠ ∞ := by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (tvDist_le_one _ _)
  calc
    _ ≤ tvDist M K := by
      rw [← ENNReal.ofReal_toReal hFin]
      exact ENNReal.ofReal_le_ofReal hBeta
    _ ≤ tvDist M M₀ + tvDist M₀ K := StatLean.Bayesian.tvDist_triangle _ _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hTV0 hTV1

private theorem ofReal_tsum_nonneg {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) (hs : Summable f) :
    (∑' n, ENNReal.ofReal (f n)) = ENNReal.ofReal (∑' n, f n) := by
  let g : ℕ → ℝ≥0 := fun n => ⟨f n, h n⟩
  have hg : Summable g := NNReal.summable_coe.mp hs
  calc
    _ = (∑' n, (g n : ℝ≥0∞)) := by
      apply tsum_congr
      intro n
      rw [show ENNReal.ofReal (f n) = ((Real.toNNReal (f n) : ℝ≥0) : ℝ≥0∞) from rfl]
      congr 1
      exact NNReal.eq (Real.coe_toNNReal _ (h n))
    _ = _ := by
      rw [← ENNReal.coe_tsum hg]
      have hG : ((∑' n, g n : ℝ≥0) : ℝ) = ∑' n, f n := NNReal.coe_tsum
      rw [← hG, ENNReal.ofReal_coe_nnreal]

private theorem ae_absolute_summability_and_power_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    {c : ℕ → ℝ} (hc : Summable (fun n => |c n| ^ s)) {e : ℕ → Ω → ℝ}
    (he : ∀ n, Measurable (e n)) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hMom : ∀ n, (∫⁻ ω, ENNReal.ofReal (|e n ω| ^ s) ∂P) ≤ K) :
    (∀ᵐ ω ∂P, Summable (fun n => |c n * e n ω|)) ∧
    (∫⁻ ω, ENNReal.ofReal (|∑' n, c n * e n ω| ^ s) ∂P) ≤
      ENNReal.ofReal (∑' n, |c n| ^ s) * K := by
  let f := fun n ω => c n * e n ω
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (|f n ω| ^ s)
  have hgm (n : ℕ) : Measurable (g n) :=
    ENNReal.measurable_ofReal.comp (((Real.continuous_rpow_const hs₀.le).comp continuous_abs).measurable.comp
      (measurable_const.mul (he n)))
  have hTonelli : (∫⁻ ω, ∑' n, g n ω ∂P) ≤ ENNReal.ofReal (∑' n, |c n| ^ s) * K := by
    rw [lintegral_tsum (fun n => (hgm n).aemeasurable),
      ← ofReal_tsum_nonneg (fun n => Real.rpow_nonneg (abs_nonneg _) _) hc, ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro n
    have heq : (fun ω => g n ω) =
        fun ω => ENNReal.ofReal (|c n| ^ s) * ENNReal.ofReal (|e n ω| ^ s) := by
      funext ω
      simp only [g, f, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    have hme : Measurable (fun ω => ENNReal.ofReal (|e n ω| ^ s)) :=
      ENNReal.measurable_ofReal.comp (((Real.continuous_rpow_const hs₀.le).comp continuous_abs).measurable.comp (he n))
    rw [heq, lintegral_const_mul _ hme]
    exact mul_le_mul_right (hMom n) _
  have hSum : ∀ᵐ ω ∂P, Summable (fun n => |f n ω| ^ s) := by
    have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) hTonelli
    filter_upwards [ae_lt_top (.tsum hgm) hf] with ω hω
    have hN : ∀ n, 0 ≤ |f n ω| ^ s := fun n => Real.rpow_nonneg (abs_nonneg _) _
    let p : ℕ → ℝ≥0 := fun n => ⟨|f n ω| ^ s, hN n⟩
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := p)).mp
    have hp (n : ℕ) : (p n : ℝ≥0∞) = ENNReal.ofReal (|f n ω| ^ s) := by
      rw [show ENNReal.ofReal (|f n ω| ^ s) = ((Real.toNNReal (|f n ω| ^ s) : ℝ≥0) : ℝ≥0∞) from rfl]
      congr 1
      exact NNReal.eq (Real.coe_toNNReal _ (hN n)).symm
    simpa only [hp] using hω.ne
  have hAbsSum : ∀ᵐ ω ∂P, Summable (fun n => |f n ω|) := by
    filter_upwards [hSum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos))
    apply (summable_nat_add_iff N).mp
    have hs := (summable_nat_add_iff N).mpr hω
    refine hs.of_nonneg_of_le (fun n => abs_nonneg _) fun n => ?_
    have hsmall : |f (n + N) ω| ≤ 1 := by
      by_contra hn
      have ht := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (lt_of_not_ge hn) hs₀
      rw [Real.one_rpow] at ht
      exact ht.not_ge (show |f (n + N) ω| ^ s < 1 from hN _ (by omega)).le
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (f (n + N) ω)) hsmall hs₀.le hs₁)
  refine ⟨hAbsSum, ?_⟩
  refine (lintegral_mono_ae ?_).trans hTonelli
  filter_upwards [hSum, hAbsSum] with ω hω hωAbs
  have hF : Summable (fun n => f n ω) := summable_abs_iff.mp hωAbs
  have hPart (n : ℕ) : |∑ j ∈ Finset.range n, f j ω| ^ s ≤ ∑ j ∈ Finset.range n, |f j ω| ^ s := by
    induction n with
    | zero => simp [Real.zero_rpow hs₀.ne']
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hs₀.le).trans
        ((Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hs₀.le hs₁).trans
          (add_le_add_left ih _))
  have hPow := ((Real.continuous_rpow_const hs₀.le).comp continuous_abs).continuousAt.tendsto.comp
    hF.hasSum.tendsto_sum_nat
  have hLimit : |∑' n, f n ω| ^ s ≤ ∑' n, |f n ω| ^ s :=
    le_of_tendsto_of_tendsto' hPow hω.hasSum.tendsto_sum_nat hPart
  change ENNReal.ofReal (|∑' n, f n ω| ^ s) ≤ ∑' n, ENNReal.ofReal (|f n ω| ^ s)
  rw [ofReal_tsum_nonneg (fun n => Real.rpow_nonneg (abs_nonneg _) _) hω]
  exact ENNReal.ofReal_le_ofReal hLimit

private theorem shifted_density_map {f : ℝ → ℝ} (hf : Measurable f) (u : ℝ) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).map (fun x => x + u) =
      volume.withDensity (fun x => ENNReal.ofReal (f (x - u))) := by
  let T : ℝ → ℝ := fun x => x + u
  let p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f (x - u))
  have hT : Measurable T := measurable_id.add_const u
  have hq : Measurable q := ENNReal.measurable_ofReal.comp (hf.comp (measurable_id.sub_const u))
  change (volume.withDensity p).map T = volume.withDensity q
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT hs), ← lintegral_indicator hs]
  have hShift := lintegral_map (hq.indicator hs) hT (μ := (volume : Measure ℝ))
  rw [show Measure.map T volume = volume from map_add_right_eq_self volume u] at hShift
  rw [hShift]
  apply lintegral_congr
  intro x
  by_cases hx : T x ∈ s <;> simp [hx, T, p, q]

private theorem tvDist_shifted_triangular {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    [IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x)))] {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u : ℝ, (∫ x : ℝ, |f (x - u) - f x|) ≤ L * |u|)
    {θ a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (hInv : PowerSeries.mk θ * PowerSeries.mk a = 1)
    (c d : ℕ → ℝ) (hd : Summable (fun n => |d n|)) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (f x))
    let η := Measure.infinitePi (fun _ : ℕ => μ)
    tvDist (η.map (fun u n => c n + d n + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2))
        (η.map (fun u n => c n + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2)) ≤
      ENNReal.ofReal (L * ((∑' n, |a n|) * ∑' n, |d n|)) := by
  intro μ η
  obtain ⟨δ, hδ, hδnorm, hδeq⟩ := triangular_shift θ a d ha hd hInv
  let g : (ℕ → ℝ) → (ℕ → ℝ) := fun u n => c n + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2
  let S : (ℕ → ℝ) → (ℕ → ℝ) := fun u n => u n + δ n
  have hg : Measurable g := measurable_pi_iff.mpr fun n =>
    measurable_const.add (Finset.measurable_sum _ fun ij _ => measurable_const.mul (measurable_pi_apply ij.2))
  have hS : Measurable S := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).add_const _
  have hF : (fun (u : ℕ → ℝ) n => c n + d n + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2) = g ∘ S := by
    funext u n
    change c n + d n + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2 =
      c n + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * (u ij.2 + δ ij.2)
    simp only [mul_add, Finset.sum_add_distrib, hδeq, ← add_assoc]
    ring
  rw [hF, ← Measure.map_map hg hS]
  refine (StatLean.Bayesian.tvDist_map_le _ _ hg).trans ?_
  let v := fun n => μ.map (fun x => x + δ n)
  have hvM (n : ℕ) : Measurable (fun x : ℝ => x + δ n) := measurable_id.add_const _
  let prob : ∀ n, IsProbabilityMeasure (v n) := fun n => prob_measure_map (hvM n)
  have hMap : η.map S = Measure.infinitePi v :=
    Measure.infinitePi_map_pi (fun _ : ℕ => μ) hvM
  rw [hMap]
  refine (countable_product_coupling_bound v (fun _ : ℕ => μ) ?_).trans ?_
  · intro n
    let p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f (x - δ n))
    have hDensity : v n = volume.withDensity p := shifted_density_map hf (δ n)
    have : IsProbabilityMeasure (volume.withDensity p) := hDensity ▸ prob n
    rw [hDensity]
    exact density_coupling (ENNReal.measurable_ofReal.comp (hf.comp (measurable_id.sub_const _)))
      (ENNReal.measurable_ofReal.comp hf)
  · have hsum : Summable (fun n => L * |δ n|) := hδ.mul_left L
    calc
      _ ≤ ∑' n, ENNReal.ofReal (L * |δ n|) := ENNReal.tsum_le_tsum fun n => innovation_shift_tv hf hf0 hLip _
      _ = ENNReal.ofReal (L * ∑' n, |δ n|) := by
        rw [ofReal_tsum_nonneg (fun _ => mul_nonneg hL (abs_nonneg _)) hsum, tsum_mul_left]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδnorm hL)

private theorem tail_probability_power_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {d : A → ℝ} (hd : Measurable d) {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q)
    {K : ℝ≥0∞}
    (h : (∫⁻ x, ENNReal.ofReal (|d x| ^ s) ∂μ) ≤ ENNReal.ofReal (q ^ s * q) * K) :
    μ {x | q < |d x|} ≤ ENNReal.ofReal q * K := by
  let f := fun x => ENNReal.ofReal (|d x| ^ s)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (((Real.continuous_rpow_const hs.le).comp continuous_abs).measurable.comp hd)
  rcases hq.eq_or_lt with hq0 | hq0
  · have h0 : (∫⁻ x, f x ∂μ) = 0 := by
      simpa only [hq0.symm, mul_zero, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] using h
    have ha := (lintegral_eq_zero_iff hf).mp h0
    have hSub : {x | q < |d x|} ⊆ {x | f x ≠ 0} := by
      intro x hx
      change q < |d x| at hx
      rw [← hq0] at hx
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'
    have hz : μ {x | f x ≠ 0} = 0 := ae_iff.mp ha
    exact (measure_mono hSub).trans (by rw [hz]; exact bot_le)
  · have hSub : {x | q < |d x|} ⊆ {x | ENNReal.ofReal (q ^ s) ≤ f x} := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hq (show q < |d x| from hx).le hs.le)
    have hLe : ENNReal.ofReal (q ^ s) * μ {x | q < |d x|} ≤ (∫⁻ x, f x ∂μ) :=
      (mul_le_mul_right (measure_mono hSub) _).trans (mul_meas_ge_le_lintegral hf _)
    apply (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hq0 _)).ne' ENNReal.ofReal_ne_top).mp
    refine hLe.trans (h.trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hq _), mul_assoc]

private theorem clipped_sequence_envelope {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {d : ℕ → A → ℝ} (hd : ∀ n, Measurable (d n))
    {q : ℕ → ℝ} (hq : Summable q) (hq0 : ∀ n, 0 ≤ q n)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hBad : ∀ n, μ {x | q n < |d n x|} ≤ ENNReal.ofReal (q n) * ENNReal.ofReal K)
    {T : A → ℝ≥0∞} (hT : ∀ x, T x ≤ 1)
    (hStrong : ∀ᵐ x ∂μ, Summable (fun n => |d n x|) →
      T x ≤ ENNReal.ofReal (L * ∑' n, |d n x|)) :
    ∃ w : A → ℝ≥0∞, Measurable w ∧ (∀ᵐ x ∂μ, T x ≤ w x) ∧
      (∫⁻ x, w x ∂μ) ≤ ENNReal.ofReal ((L + K) * ∑' n, q n) := by
  let B : Set A := ⋃ n, {x | q n < |d n x|}
  have hB : MeasurableSet B := MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hd n))
  let z : ℝ≥0∞ := ENNReal.ofReal (L * ∑' n, q n)
  let w := fun x => z + B.indicator (fun _ => (1 : ℝ≥0∞)) x
  have hm : Measurable w :=
    (measurable_const : Measurable (fun _ : A => z)).add
      ((measurable_const : Measurable (fun _ : A => (1 : ℝ≥0∞))).indicator hB)
  have hw : ∀ᵐ x ∂μ, T x ≤ w x := by
    filter_upwards [hStrong] with x hx
    by_cases hxb : x ∈ B
    · simp only [w, indicator_of_mem hxb]
      exact (hT x).trans (le_add_of_nonneg_left bot_le)
    · have hqB (n : ℕ) : |d n x| ≤ q n := le_of_not_gt fun hn => hxb (mem_iUnion.mpr ⟨n, hn⟩)
      have hs := hq.of_nonneg_of_le (fun n => abs_nonneg (d n x)) hqB
      rw [show w x = z from by simp [w, hxb]]
      exact (hx hs).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hs.tsum_le_tsum hqB hq) hL))
  have hMeasure : μ B ≤ ENNReal.ofReal ((∑' n, q n) * K) := by
    calc
      _ ≤ ∑' n, μ {x | q n < |d n x|} := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (q n) * ENNReal.ofReal K := ENNReal.tsum_le_tsum hBad
      _ = _ := by rw [ENNReal.tsum_mul_right, ofReal_tsum_nonneg hq0 hq,
        ENNReal.ofReal_mul (tsum_nonneg hq0)]
  refine ⟨w, hm, hw, ?_⟩
  change (∫⁻ x, z + B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) ≤ _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator hB, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
  refine (add_le_add (le_refl z) hMeasure).trans_eq ?_
  dsimp [z]
  rw [← ENNReal.ofReal_add (mul_nonneg hL (tsum_nonneg hq0)) (mul_nonneg (tsum_nonneg hq0) hK)]
  congr 1
  ring

private theorem first_moment_sequence_envelope {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {d : ℕ → A → ℝ} (hd : ∀ n, Measurable (d n))
    {q : ℕ → ℝ} (hq : Summable q) (hq0 : ∀ n, 0 ≤ q n)
    {L K : ℝ} (hL : 0 ≤ L)
    (hMom : ∀ n, (∫⁻ x, ENNReal.ofReal |d n x| ∂μ) ≤ ENNReal.ofReal (q n) * ENNReal.ofReal K)
    {T : A → ℝ≥0∞}
    (hStrong : ∀ᵐ x ∂μ, Summable (fun n => |d n x|) →
      T x ≤ ENNReal.ofReal (L * ∑' n, |d n x|)) :
    ∃ w : A → ℝ≥0∞, Measurable w ∧ (∀ᵐ x ∂μ, T x ≤ w x) ∧
      (∫⁻ x, w x ∂μ) ≤ ENNReal.ofReal ((L * K) * ∑' n, q n) := by
  let g := fun x => ∑' n, ENNReal.ofReal |d n x|
  have hm : ∀ n, Measurable (fun x => ENNReal.ofReal |d n x|) :=
    fun n => ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hd n))
  have hg : Measurable g := Measurable.tsum hm
  have hSum : (∫⁻ x, g x ∂μ) ≤ ENNReal.ofReal (∑' n, q n) * ENNReal.ofReal K := by
    calc
      _ = ∑' n, ∫⁻ x, ENNReal.ofReal |d n x| ∂μ := lintegral_tsum (fun n => (hm n).aemeasurable)
      _ ≤ ∑' n, ENNReal.ofReal (q n) * ENNReal.ofReal K := ENNReal.tsum_le_tsum hMom
      _ = _ := by rw [ENNReal.tsum_mul_right, ofReal_tsum_nonneg hq0 hq]
  let w := fun x => ENNReal.ofReal L * g x
  refine ⟨w, measurable_const.mul hg, ?_, ?_⟩
  · have hFin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hSum
    filter_upwards [ae_lt_top hg hFin, hStrong] with x hx hy
    let f : ℕ → ℝ≥0 := fun n => ⟨|d n x|, abs_nonneg _⟩
    have hF (n : ℕ) : (f n : ℝ≥0∞) = ENNReal.ofReal |d n x| := by
      rw [show ENNReal.ofReal |d n x| = ((Real.toNNReal |d n x| : ℝ≥0) : ℝ≥0∞) from rfl]
      congr 1
      exact NNReal.eq (Real.coe_toNNReal _ (abs_nonneg _)).symm
    have hs : Summable (fun n => |d n x|) :=
      (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := f)).mp (by simpa only [hF] using hx.ne)
    have hd' : g x = ENNReal.ofReal (∑' n, |d n x|) := ofReal_tsum_nonneg (fun _ => abs_nonneg _) hs
    simpa only [w, hd', ← ENNReal.ofReal_mul hL] using hy hs
  · change (∫⁻ x, ENNReal.ofReal L * g x ∂μ) ≤ _
    rw [lintegral_const_mul _ hg]
    refine (mul_le_mul_right hSum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (tsum_nonneg hq0), ← ENNReal.ofReal_mul hL]
    congr 1
    ring

set_option maxHeartbeats 1300000 in
private theorem causal_filter_beta_anchor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (he : ∀ t, Measurable (e t))
    (hI : iIndepFun e P) {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hLaw : ∀ t, P.map (e t) = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ u, (∫ x : ℝ, |f (x - u) - f x|) ≤ L * |u|)
    {θ a : ℕ → ℝ} (ha : Summable (fun j => |a j|)) (hInv : PowerSeries.mk θ * PowerSeries.mk a = 1)
    {s K D : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hθ : Summable (fun j => |θ j| ^ s))
    (hMean : (∫⁻ ω, ENNReal.ofReal (|e 0 ω| ^ s) ∂P) ≤ ENNReal.ofReal K)
    (t : ℤ) {l : ℕ} (hl : 0 < l) (m : ℝ) {q : ℕ → ℝ}
    (hq : Summable q) (hq₀ : ∀ n, 0 ≤ q n)
    (hRate : (s = 1 ∧ ∀ n, (∑' j, |θ (j + (n + l))| ^ s) ≤ D * q n) ∨
      (∀ n, (∑' j, |θ (j + (n + l))| ^ s) = q n ^ s * q n)) :
    let Y := fun k ω => m + linearFilter θ e k ω
    betaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)) ≤
      2 * (L * (∑' j, |a j|) * (D * K) + (L * ∑' j, |a j|) + K) * ∑' n, q n := by
  intro Y
  classical
  let r := t + (l : ℤ)
  let A := {j : ℤ // j < r} → ℝ
  let S : Ω → A := fun ω j => e j.1 ω
  let U : Ω → (ℕ → ℝ) := fun ω n => e (r + n) ω
  let X : A → ({j : ℤ // j ≤ t} → ℝ) :=
    fun x j => x ⟨j.1, by have := j.2; dsimp [r]; omega⟩
  let sep : A × (ℕ → ℝ) → ℤ → ℝ := fun p j =>
    if h : j < r then p.1 ⟨j,h⟩ else p.2 (j - r).toNat
  let F : A × (ℕ → ℝ) → (ℕ → ℝ) :=
    fun p n => m + ∑' j : ℕ, θ j * sep p (r + n - j)
  let c : A → ℕ → ℝ := fun x n => m + ∑ j ∈ Finset.range (l - 1),
    θ (n + 1 + j) * x ⟨r - 1 - j, by omega⟩
  let d : ℕ → A → ℝ := fun n x => ∑' j : ℕ, θ (j + (n + l)) *
    x ⟨t - j, by dsimp [r]; omega⟩
  let G : A × (ℕ → ℝ) → (ℕ → ℝ) := fun p n => c p.1 n +
    ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * p.2 ij.2
  have hS : Measurable S := measurable_pi_iff.mpr fun j => he j.1
  have hU : Measurable U := measurable_pi_iff.mpr fun n => he (r+n)
  have hX : Measurable X := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hSep (j : ℤ) : Measurable (fun p : A × (ℕ → ℝ) => sep p j) := by
    by_cases h : j < r
    · simp only [sep, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [sep, dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd
  have hF : Measurable F := measurable_pi_iff.mpr fun n =>
    measurable_const.add (Measurable.tsum (fun j => measurable_const.mul (hSep _)))
  have hc (n : ℕ) : Measurable (fun x : A => c x n) :=
    measurable_const.add (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _))
  have hd (n : ℕ) : Measurable (d n) :=
    Measurable.tsum (fun j => measurable_const.mul (measurable_pi_apply _))
  have hG : Measurable G := measurable_pi_iff.mpr fun n => ((hc n).comp measurable_fst).add
    (Finset.measurable_sum _ fun ij _ => measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))
  have hsep (ω : Ω) (j : ℤ) : sep (S ω, U ω) j = e j ω := by
    by_cases h : j < r
    · exact dite_eq_left h
    · simp only [sep, dite_eq_right h, U]
      congr 1
      omega
  have hFY (ω : Ω) (n : ℕ) : F (S ω, U ω) n = Y (r + n) ω := by
    simp only [F, hsep, Y, linearFilter]
  have hSepInd {u v : ℤ} (huv : u < v) : Indep (pastSigma e u) (futureSigma e v) P := by
    simp only [pastSigma, futureSigma, iSup_subtype]
    apply indep_iSup_of_disjoint (fun j => (he j).comap_le) hI.iIndep
    exact disjoint_left.mpr fun j hj hj' =>
      (not_le_of_gt huv) ((show v ≤ j from hj').trans (show j ≤ u from hj))
  have hISU : IndepFun S U P := by
    refine indep_of_indep_of_le (hSepInd (u := r-1) (v := r) (by omega)) ?_ ?_
    · apply Measurable.comap_le
      let _ : MeasurableSpace Ω := pastSigma e (r - 1)
      exact measurable_pi_iff.mpr fun j => pastSigma_measurable (Y := e) (by have := j.2; omega)
    · apply Measurable.comap_le
      let _ : MeasurableSpace Ω := futureSigma e r
      exact measurable_pi_iff.mpr fun n => futureSigma_measurable (Y := e) (by omega)
  have hIG : IndepFun (X ∘ S) (fun ω => G (S ω, U ω)) P := by
    refine indep_of_indep_of_le (hSepInd (u := t) (v := t+1) (by omega)) ?_ ?_
    · apply Measurable.comap_le
      let _ : MeasurableSpace Ω := pastSigma e t
      exact measurable_pi_iff.mpr fun j => pastSigma_measurable (Y := e) j.2
    · apply Measurable.comap_le
      let _ : MeasurableSpace Ω := futureSigma e (t+1)
      refine measurable_pi_iff.mpr fun n => ?_
      change Measurable (fun ω => (m + ∑ j ∈ Finset.range (l-1),
        θ (n+1+j) * e (r - 1 - j) ω) + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * e (r + ij.2) ω)
      refine (measurable_const.add (Finset.measurable_sum _ fun j hj => measurable_const.mul ?_)).add
        (Finset.measurable_sum _ fun ij _ => measurable_const.mul (futureSigma_measurable (Y := e) ?_))
      · exact futureSigma_measurable (Y := e) (by have := Finset.mem_range.mp hj; dsimp [r]; omega)
      · dsimp [r]
        omega
  let μ := P.map S
  let ν₀ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have : IsProbabilityMeasure μ := prob_measure_map hS
  have : IsProbabilityMeasure ν₀ := by
    dsimp only [ν₀]
    rw [← hLaw 0]
    exact prob_measure_map (he 0)
  let ν := Measure.infinitePi (fun _ : ℕ => ν₀)
  have hNu : P.map U = ν := by
    have hi : iIndepFun (fun n : ℕ => e (r+n)) P := hI.precomp (g := fun n : ℕ => r + n)
      (by intro i j h; exact_mod_cast (add_left_cancel h : (i : ℤ) = (j : ℤ)))
    have h := hi.map_fun_eq_infinitePi_map₀ hU.aemeasurable
    simpa only [U, ν, ν₀, hLaw] using h
  have hLawProd : P.map (fun ω => (S ω, U ω)) = μ.prod ν := by
    rw [← hNu]
    exact (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hU.aemeasurable).mp hISU
  have hPastMap : sigmaLE Y t ≤ MeasurableSpace.comap (X ∘ S) inferInstance := by
    apply iSup₂_le
    intro k hk
    have hqk (j : ℕ) : k - (j : ℤ) ≤ t := by exact (sub_le_self _ (Nat.cast_nonneg j)).trans hk
    let z : ({j : ℤ // j ≤ t} → ℝ) → ℝ :=
      fun u => m + ∑' j : ℕ, θ j * u ⟨k-j, hqk j⟩
    have hz : Measurable z := measurable_const.add
      (Measurable.tsum fun j => measurable_const.mul (measurable_pi_apply _))
    have hm : Measurable[MeasurableSpace.comap (X ∘ S) inferInstance] (X ∘ S) :=
      Measurable.of_comap_le le_rfl
    exact (hz.comp hm).comap_le
  have hFutureMap : sigmaGE Y (t+l) ≤ MeasurableSpace.comap (fun ω => F (S ω,U ω)) inferInstance := by
    apply iSup₂_le
    intro k hk
    have hK : k = r + ((k-r).toNat : ℤ) := by
      have hk' : r ≤ k := hk
      omega
    rw [hK]
    rw [show Y (r + ((k-r).toNat : ℤ)) =
      (fun ω => F (S ω, U ω) (k-r).toNat) from (funext fun ω => hFY ω (k-r).toNat).symm]
    have hm : Measurable[MeasurableSpace.comap (fun ω => F (S ω, U ω)) inferInstance]
        (fun ω => F (S ω, U ω)) := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply ((k-r).toNat)).comp hm).comap_le
  let uTail : ℕ → A → ℝ := fun j x => x ⟨t-j, by dsimp [r]; omega⟩
  have huTail (j : ℕ) : Measurable (uTail j) := measurable_pi_apply _
  have hMomTail (j : ℕ) : (∫⁻ x, ENNReal.ofReal (|uTail j x| ^ s) ∂μ) ≤ ENNReal.ofReal K := by
    let v := fun y : ℝ => ENNReal.ofReal (|y| ^ s)
    have hv : Measurable v :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_rpow_const hs₀.le).comp continuous_abs).measurable
    change (∫⁻ x, v (uTail j x) ∂μ) ≤ _
    rw [← lintegral_map hv (huTail j), show μ.map (uTail j) = P.map (e 0) by
      change (P.map S).map (uTail j) = _
      rw [Measure.map_map (huTail j) hS]
      exact (hLaw (t - (j : ℤ))).trans (hLaw 0).symm, lintegral_map hv (he 0)]
    exact hMean
  have hMom (n : ℕ) := ae_absolute_summability_and_power_moment hs₀ hs₁
    ((summable_nat_add_iff (n+l)).mpr hθ) huTail ENNReal.ofReal_ne_top hMomTail
  have hSumm : ∀ᵐ x ∂μ, ∀ n : ℕ, Summable (fun j => |θ (j + (n+l)) * uTail j x|) :=
    ae_all_iff.mpr fun n => (hMom n).1
  have hFEq {x : A} (hx : ∀ n : ℕ, Summable (fun j => |θ (j + (n+l)) * uTail j x|))
      (u : ℕ → ℝ) (n : ℕ) :
      F (x,u) n = c x n + d n x + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2 := by
    let z := fun j : ℕ => θ j * sep (x,u) (r + n - j)
    have hTail (j : ℕ) : z (j+(n+l)) = θ (j+(n+l)) * uTail j x := by
      dsimp only [z]
      have heq : r + (n : ℤ) - ((j+(n+l) : ℕ) : ℤ) = t - (j : ℤ) := by dsimp [r]; omega
      rw [heq]
      simp only [sep, dite_eq_left (by dsimp [r]; omega : t - (j : ℤ) < r), uTail]
    have hsZ : Summable z := (summable_nat_add_iff (n+l)).mp
      ((summable_abs_iff.mp (hx n)).congr fun j => (hTail j).symm)
    have hFront : ∑ j ∈ Finset.range (n+1), z j =
        ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      dsimp only [z]
      simp only [sep, dite_eq_right (by omega : ¬ r + (n : ℤ) - (j : ℤ) < r)]
      congr 2
      omega
    have hGap : ∑ j ∈ Finset.range (l - 1), z (n+1+j) =
        ∑ j ∈ Finset.range (l - 1), θ (n+1+j) * x ⟨r - 1 - j, by omega⟩ := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [z]
      have heq : r + (n : ℤ) - ((n+1+j : ℕ) : ℤ) = r - 1 - (j : ℤ) := by omega
      rw [heq]
      simp only [sep, dite_eq_left (by omega : r - 1 - (j : ℤ) < r)]
    change m + ∑' j, z j = _
    rw [← hsZ.sum_add_tsum_nat_add (n+l)]
    simp_rw [hTail]
    rw [show n + l = (n+1) + (l-1) by omega, Finset.sum_range_add, hFront, hGap]
    dsimp only [c, d, uTail]
    simp_rw [show ∀ j : ℕ, j + (n + 1 + (l - 1)) = j + (n + l) by intro j; omega]
    abel
  let TV := fun x => tvDist (ν.map (fun u => F (x,u))) (ν.map (fun u => G (x,u)))
  let C := L * ∑' j, |a j|
  have hC : 0 ≤ C := mul_nonneg hL (tsum_nonneg fun _ => abs_nonneg _)
  have hTVone (x : A) : TV x ≤ 1 := by
    have hfx : Measurable (fun u => F (x,u)) := hF.comp (measurable_const.prodMk measurable_id)
    have hgx : Measurable (fun u => G (x,u)) := hG.comp (measurable_const.prodMk measurable_id)
    have := prob_measure_map (P := ν) hfx
    have := prob_measure_map (P := ν) hgx
    exact tvDist_le_one _ _
  have hStrong : ∀ᵐ x ∂μ, Summable (fun n => |d n x|) →
      TV x ≤ ENNReal.ofReal (C * ∑' n, |d n x|) := by
    filter_upwards [hSumm] with x hx hDsum
    have hEq : (fun u => F (x,u)) =
        fun u n => c x n + d n x + ∑ ij ∈ Finset.antidiagonal n, θ ij.1 * u ij.2 := by
      funext u n
      exact hFEq hx u n
    dsimp only [TV]
    rw [hEq]
    have h := tvDist_shifted_triangular hf hf₀ hL hLip ha hInv (c x) (fun n => d n x) hDsum
    simpa only [C, mul_assoc] using h
  let W := C * (D * K) + C + K
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hTailNonneg : (0 : ℝ) ≤ ∑' n, q n := tsum_nonneg hq₀
  have hEnv : ∃ w : A → ℝ≥0∞, Measurable w ∧ (∀ᵐ x ∂μ, TV x ≤ w x) ∧
      (∫⁻ x, w x ∂μ) ≤ ENNReal.ofReal (W * ∑' n, q n) := by
    rcases hRate with ⟨hs, hsRate⟩ | hsRate
    · have hh (n : ℕ) : (∫⁻ x, ENNReal.ofReal |d n x| ∂μ) ≤ ENNReal.ofReal (q n) * ENNReal.ofReal (D*K) := by
        have h := (hMom n).2
        change (∫⁻ x, ENNReal.ofReal (|d n x| ^ s) ∂μ) ≤ _ at h
        simp_rw [show ∀ x, |d n x| ^ s = |d n x| by intro x; rw [hs, Real.rpow_one]] at h
        refine h.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal (hsRate n)) _).trans_eq ?_)
        rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hD]
        ring
      obtain ⟨w, hwm, hw, hwL⟩ := first_moment_sequence_envelope hd hq hq₀ hC hh hStrong
      exact ⟨w, hwm, hw, hwL.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by dsimp [W]; linarith) hTailNonneg))⟩
    · have hB (n : ℕ) : μ {x | q n < |d n x|} ≤ ENNReal.ofReal (q n) * ENNReal.ofReal K := by
        apply tail_probability_power_bound (hd n) hs₀ (hq₀ n)
        rw [← hsRate n]
        exact (hMom n).2
      obtain ⟨w, hwm, hw, hwL⟩ := clipped_sequence_envelope hd hq hq₀ hC hK hB hTVone hStrong
      exact ⟨w, hwm, hw, hwL.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by dsimp [W]; linarith [mul_nonneg hC (mul_nonneg hD hK)]) hTailNonneg))⟩
  obtain ⟨w, hwm, hw, hwL⟩ := hEnv
  have hbeta := beta_bound_of_product_paths hS hU hLawProd hX hF hG hIG hPastMap hFutureMap hwm hw
  have hle := hbeta.trans (mul_le_mul_right hwL (2 : ℝ≥0∞))
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa only [W, C, mul_assoc] using hle)

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 14.26.
The absolute regularity and strong mixing bounds for an invertible causal
linear process with a translation-Lipschitz innovation density. The
coefficient tail uses the subadditive moment bound when the innovation
moment exponent is below one. -/
theorem theorem_14_26 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (hMeas : ∀ t, Measurable (e t))
    (hInd : iIndepFun e P) (r : ℝ) (hr : 0 < r)
    (hMoment : MemLp (e 0) (ENNReal.ofReal r) P)
    (f : ℝ → ℝ) (hf : Measurable f) (hNonneg : ∀ x, 0 ≤ f x)
    (hLaw : ∀ t, P.map (e t) = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (C : ℝ) (hC : 0 ≤ C)
    (hLipschitz : ∀ u : ℝ, (∫ x : ℝ, |f (x - u) - f x|) ≤ C * |u|)
    (θ : ℕ → ℝ) (hθ : Summable (fun j => |θ j|))
    (hRoot : ∀ z : ℂ, ‖z‖ ≤ 1 → (∑' j : ℕ, (θ j : ℂ) * z ^ j) ≠ 0)
    (hSub : r < 1 → Summable (fun j => |θ j| ^ r)) (μ : ℝ) :
    let tail := fun k : ℕ =>
      if 1 ≤ r then (∑' j : ℕ, |θ (j + k)|) ^ (r / (1 + r))
      else (∑' j : ℕ, |θ (j + k)| ^ r) ^ (1 / (1 + r))
    let Y := fun t ω => μ + linearFilter θ e t ω
    let α := fun l : ℕ => sSup (Set.range fun t : ℤ =>
      alphaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)))
    let β := fun l : ℕ => sSup (Set.range fun t : ℤ =>
      betaMixCoeff P (sigmaLE Y t) (sigmaGE Y (t + l)))
    Summable (fun k : ℕ => tail (k + 1)) →
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ l : ℕ, 0 < l → α l ≤ 4 * β l ∧ 4 * β l ≤ B * ∑' k : ℕ, tail (k + l)) ∧
      Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) := by

  intro tail Y α β hTail
  obtain ⟨a, ha, hInv⟩ := real_causal_inverse_unweighted θ hθ hRoot
  let s := min r 1
  have hs : 0 < s := lt_min hr one_pos
  have hs₁ : s ≤ 1 := min_le_right r 1
  have hθs : Summable (fun j => |θ j| ^ s) := by
    by_cases hge : 1 ≤ r
    · simpa only [s, min_eq_right hge, Real.rpow_one] using hθ
    · simpa only [s, min_eq_left (le_of_not_ge hge)] using hSub (lt_of_not_ge hge)
  have hMomS := hMoment.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_left r 1))
  let I := ∫⁻ ω, ENNReal.ofReal (|e 0 ω| ^ s) ∂P
  have hI : I < ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top hMomS.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofReal hs.le, Real.enorm_eq_ofReal_abs] at h
    simpa only [I, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le] using h
  let K := I.toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hKI : I ≤ ENNReal.ofReal K := le_of_eq (ENNReal.ofReal_toReal hI.ne).symm
  let D := max 1 (∑' j, |θ j|)
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hTail₀ (n : ℕ) : 0 ≤ tail n := by
    unfold tail
    split <;> exact Real.rpow_nonneg (tsum_nonneg fun j => by positivity) _
  let L := C * ∑' j, |a j|
  have hL : 0 ≤ L := mul_nonneg hC (tsum_nonneg fun _ => abs_nonneg _)
  let B := 8 * (L * (D * K) + L + K)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRate (l : ℕ) :
      (s = 1 ∧ ∀ n, (∑' j, |θ (j + (n + l))| ^ s) ≤ D * tail (n + l)) ∨
      (∀ n, (∑' j, |θ (j + (n + l))| ^ s) = tail (n + l) ^ s * tail (n + l)) := by
    have hDen : 0 < 1 + r := by linarith
    by_cases hge : 1 ≤ r
    · left
      have hS : s = 1 := min_eq_right hge
      refine ⟨hS, fun n => ?_⟩
      let x := ∑' j, |θ (j + (n + l))|
      let p := r / (1 + r)
      have hx : 0 ≤ x := tsum_nonneg fun _ => abs_nonneg _
      have hp : 0 ≤ p := (div_pos hr hDen).le
      have hp₁ : p ≤ 1 := (div_le_one hDen).mpr (by linarith)
      have hxD : x ≤ D := by
        calc
          x ≤ ∑' j, |θ j| := by
            rw [← hθ.sum_add_tsum_nat_add (n + l)]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ D := le_max_right _ _
      unfold tail
      simp only [hge, ite_true, hS, Real.rpow_one]
      change x ≤ D * x ^ p
      by_cases h₁ : x ≤ 1
      · have hxp : x ≤ x ^ p := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hx h₁ hp hp₁
        exact hxp.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx _) hD₁)
      · exact hxD.trans (le_mul_of_one_le_right hD (Real.one_le_rpow (le_of_not_ge h₁) hp))
    · right
      intro n
      have hsR : s = r := min_eq_left (le_of_not_ge hge)
      unfold tail
      simp only [hge, ite_false, hsR]
      let x := ∑' j, |θ (j + (n + l))| ^ r
      let p := 1 / (1 + r)
      have hx : 0 ≤ x := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
      have hp : 0 < p := div_pos one_pos hDen
      change x = (x ^ p) ^ r * x ^ p
      rcases hx.eq_or_lt with hx₀ | hx₀
      · rw [← hx₀, Real.zero_rpow hp.ne', Real.zero_rpow hr.ne', zero_mul]
      · rw [← Real.rpow_mul hx, ← Real.rpow_add hx₀]
        have hv : p * r + p = 1 := by dsimp [p]; field_simp; ring
        rw [hv, Real.rpow_one]
  have hY (t : ℤ) : Measurable (Y t) :=
    measurable_const.add (Measurable.tsum fun j => measurable_const.mul (hMeas (t-j)))
  have hβ (l : ℕ) (hl : 0 < l) : 4 * β l ≤ B * ∑' j, tail (j + l) := by
    have hSumm : Summable (fun n : ℕ => tail (n + l)) :=
      (summable_nat_add_iff l).mpr ((summable_nat_add_iff 1).mp hTail)
    have hSup : β l ≤ 2 * (L * (D * K) + L + K) * ∑' n, tail (n + l) := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨t, rfl⟩
      exact causal_filter_beta_anchor e hMeas hInd hf hNonneg hLaw hC hLipschitz
        ha hInv hs hs₁ hK hD hθs hKI t hl μ hSumm (fun n => hTail₀ (n+l)) (hRate l)
    exact (mul_le_mul_of_nonneg_left hSup (by norm_num)).trans_eq (by dsimp [B]; ring)
  exact ⟨B, hB, mixing_decay_of_beta_tail hY tail hTail hβ⟩

end Hansen_METRICS.Ch14
