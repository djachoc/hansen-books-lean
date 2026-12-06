import Hansen_METRICS.Ch07.EdgeworthSignedCentralExpansion
import Hansen_METRICS.Ch07.EdgeworthSmoothMomentInputs
import Hansen_METRICS.Ch07.EdgeworthLocalMeasurableExtension
import Hansen_METRICS.Ch07.EdgeworthNormalizedPerturbation
import Hansen_METRICS.Ch07.EdgeworthProductSmoothing
import Hansen_METRICS.Ch07.EdgeworthCDFWindowTails
import Hansen_METRICS.Ch07.EdgeworthActualLogWindow
import Hansen_METRICS.Ch07.EdgeworthUniformCDFTransfer
import Hansen_METRICS.Ch07.EdgeworthTruncation

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Polynomial StatLean.HypothesisTesting Asymptotics
open scoped ContDiff Topology InnerProductSpace

namespace Hansen_METRICS.Ch07

/-- ECON Theorem 7.15. The two-term uniform Edgeworth expansion for an aligned smooth
function of an actual iid sample, under the fourth-moment and Cramér
conditions. -/
theorem edgeworth_iid_smooth_function_two_terms
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin (d+1))}
    (hXm : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hId : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hFour : MemLp (X 0) 4 P)
    (hMean : (∫ y, y ∂P.map (X 0)) = 0)
    (hIso : ∀ u v, (∫ y, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂P.map (X 0)) = ⟪u,v⟫_ℝ)
    (hCramer : VecCramerCondition (P.map (X 0)))
    {F : EuclideanSpace ℝ (Fin (d+1)) → ℝ}
    (hF : ContDiffAt ℝ 4 F 0) (hF₀ : F 0 = 0)
    (hLin : ∀ z, fderiv ℝ F 0 z = z 0) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x, p₂.eval (-x) = -p₂.eval x) ∧
      (fun n : ℕ => ⨆ x : ℝ,
        |P.real {w | Real.sqrt (n : ℝ) * F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i w) ≤ x} -
          (cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹*p₁.eval x*gaussianPDFReal 0 1 x +
            (n : ℝ)⁻¹*p₂.eval x*gaussianPDFReal 0 1 x)|) =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ := P.map (X 0)
  let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
  let h := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
  let b := fun n : ℕ => (edgeworthSmoothingBandwidth n)^2/2
  let ν₀ := fun n : ℕ => edgeworthGaussianSmoothingLaw (E := E) (b n)
  let ν := fun n : ℕ => if n = 0 then Measure.dirac (0 : E) else ν₀ n
  let Q := fun n : ℕ => P.prod (ν n)
  let T := fun n (w : Ω) => ∑ i ∈ Finset.range n, edgeworthClippedNormalizedRow n (X i w)
  let U := fun n (w : Ω) => h n • ∑ i ∈ Finset.range n, X i w
  let V := fun n (w : Ω × E) => T n w.1+w.2
  have hnPos (n : ℕ) (hn : 0 < n) : 0 < h n := by dsimp [h]; positivity
  have hS₁ (n : ℕ) (hn : 0 < n) : h n ≤ 1 := by
    have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hn)
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hN)
  have hS₂ (n : ℕ) : (h n)^2 = (n : ℝ)⁻¹ := by
    dsimp [h]
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hb (n : ℕ) (hn : 0 < n) : 0 < b n := by
    have hN : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    dsimp [b,edgeworthSmoothingBandwidth]
    positivity
  have hνEq (n : ℕ) (hn : 0 < n) : ν n = ν₀ n := ite_eq_right hn.ne'
  let (n : ℕ) : IsProbabilityMeasure (ν n) := by
    by_cases hn : n = 0
    · simpa only [ν,hn,ite_true] using
        (Measure.dirac.isProbabilityMeasure : IsProbabilityMeasure (Measure.dirac (0 : E)))
    · rw [hνEq n (Nat.pos_of_ne_zero hn)]
      exact edgeworth_gaussian_smoothing_law_isProbability (hb n (Nat.pos_of_ne_zero hn))
  let (n : ℕ) : IsProbabilityMeasure (Q n) := inferInstanceAs (IsProbabilityMeasure (P.prod (ν n)))
  let (n : ℕ) : IsFiniteMeasure (Q n) := inferInstance
  have hT (n : ℕ) : Measurable (T n) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (edgeworth_measurable_clipped_normalized_row n).comp (hXm i)
  have hV (n : ℕ) : Measurable (V n) := (hT n).comp measurable_fst |>.add measurable_snd
  have hVlaw (n : ℕ) (hn : 0 < n) : (Q n).map (V n) = (P.map (T n)) ∗ ν₀ n := by
    let : IsProbabilityMeasure (ν₀ n) := edgeworth_gaussian_smoothing_law_isProbability (hb n hn)
    dsimp only [Q]
    rw [hνEq n hn]
    exact edgeworth_smoothing_product_law P (ν₀ n) (hT n)
  obtain ⟨hMom,hL₃,hI₁,hZero,hI₂⟩ := edgeworth_smooth_iid_moment_inputs hFour hMean
  obtain ⟨r,hr,G,hGm,hGD,hG₀,hGL,hSame⟩ := edgeworth_measurable_local_extension hF
  have hGl : ∀ z, fderiv ℝ G 0 z = z 0 := by simpa only [hGL] using hLin
  have hGz : G 0 = 0 := hG₀.trans hF₀
  obtain ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,eC,heC,hCentral⟩ :=
    edgeworth_smooth_signed_comparator_central μ hGm hGD hGz hGl
  obtain ⟨eS,heS,hSigned⟩ := edgeworth_smoothed_sum_uniform_signed_events hInd hId
    hMom hL₃ hI₁ hZero hI₂ hIso hCramer
  obtain ⟨eT,heT₀,heT,hEnd⟩ := edgeworth_cdf_comparator_log_window_tails p₁ p₂
  obtain ⟨K,hK,hKMod⟩ := edgeworth_gaussian_cdf_comparator_lipschitz p₁ p₂
  obtain ⟨D,hD,hDClose⟩ := edgeworth_normalized_statistic_gaussian_perturbation (hF.of_le (by norm_num))
  let Ustat := fun n (w : Ω × E) => F (h n • U n w.1)/(h n)
  let Vstat := fun n (w : Ω × E) => G (h n • V n w)/(h n)
  let CDF := fun n (x : ℝ) => cdf (gaussianReal 0 1) x+
    h n*p₁.eval x*gaussianPDFReal 0 1 x+(n : ℝ)⁻¹*p₂.eval x*gaussianPDFReal 0 1 x
  let Clip := fun n : ℕ => {w | ∃ i < n, Real.sqrt (n : ℝ) < ‖X i w‖}
  let Noise := fun n : ℕ => {w : Ω × E | ((n : ℝ)⁻¹)^2 ≤ ‖w.2‖}
  let Far := fun n : ℕ => {w : Ω × E | R n ≤ ‖V n w‖}
  let Bad := fun n => (Prod.fst ⁻¹' Clip n ∪ Noise n) ∪ Far n
  let rem := fun n => (eS n+eC n)+2*eT n
  let rad := fun n : ℕ => D*((n : ℝ)⁻¹)^2
  have hSmoothed : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |(Q n).real {w | Vstat n w ≤ x}-CDF n x| ≤ rem n := by
    filter_upwards [hCentral,eventually_gt_atTop (0 : ℕ)] with n hc hn
    let hQcdf := fun x : ℝ => (Q n).real {w | Vstat n w ≤ x}
    have hMono : Monotone hQcdf := by
      intro x y hxy
      exact measureReal_mono (μ := Q n)
        (show {w | Vstat n w ≤ x} ⊆ {w | Vstat n w ≤ y} from fun _ hw => hw.trans hxy)
    have h0 (x : ℝ) : 0 ≤ hQcdf x := measureReal_nonneg
    have h1 (x : ℝ) : hQcdf x ≤ 1 := by
      calc
        hQcdf x ≤ (Q n).real univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    have hR : 0 ≤ R n := Real.sqrt_nonneg _
    have hEnd' := hEnd n (h n) ((n : ℝ)⁻¹)
      (by rw [abs_of_nonneg (hnPos n hn).le]; exact hS₁ n hn)
      (by rw [← hS₂,abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hnPos n hn).le (hS₁ n hn))
    refine edgeworth_uniform_from_central_window (e := eS n+eC n) hMono h0 h1 hR (heT₀ n)
      (fun x hLo hHi => ?_) hEnd'.1 hEnd'.2
    let S := {z : E | G (h n • z)/(h n) ≤ x}
    have hmScale : Measurable (fun z : E => h n • z) := by fun_prop
    have hS : MeasurableSet S := measurableSet_le
      ((hGm.comp hmScale).div_const (h n)) measurable_const
    have hEvent : hQcdf x = ((P.map (T n)) ∗ ν₀ n).real S := by
      change (Q n).real (V n ⁻¹' S) = _
      rw [measureReal_def,measureReal_def,← Measure.map_apply (hV n) hS,hVlaw n hn]
    rw [hEvent]
    let J := ∫ z in S, edgeworthHermiteComparator μ (h n) z
    have hDiff : |((P.map (T n)) ∗ ν₀ n).real S-J| ≤ eS n := hSigned n hn S hS
    have hCent : |J-CDF n x| ≤ eC n := by
      change |J-(cdf (gaussianReal 0 1) x+h n*p₁.eval x*gaussianPDFReal 0 1 x+
        (n : ℝ)⁻¹*p₂.eval x*gaussianPDFReal 0 1 x)| ≤ eC n
      rw [← hS₂ n]
      exact hc x (abs_le.2 ⟨hLo,hHi⟩)
    calc
      _ = |(((P.map (T n)) ∗ ν₀ n).real S-J)+(J-CDF n x)| := by
        rw [sub_add_sub_cancel]
      _ ≤ |((P.map (T n)) ∗ ν₀ n).real S-J|+|J-CDF n x| := abs_add_le _ _
      _ ≤ _ := add_le_add hDiff hCent
  have hClip : Tendsto (fun n : ℕ => (n : ℝ)*P.real (Clip n)) atTop (𝓝 0) := by
    apply edgeworth_sample_truncation_tail (v := fun i w => ‖X i w‖) ((hXm 0).norm) (fun _ => norm_nonneg _)
    · exact hFour.integrable_norm_pow'
    · exact fun i => (hId i).comp measurable_norm
  have hClipQ : Tendsto (fun n : ℕ => (n : ℝ)*(Q n).real (Prod.fst ⁻¹' Clip n)) atTop (𝓝 0) := by
    refine hClip.congr' (Eventually.of_forall fun n => ?_)
    have hCylinder : (Prod.fst ⁻¹' Clip n : Set (Ω × E)) = Clip n ×ˢ (univ : Set E) := by
      ext w; simp
    simp [Q,hCylinder,Measure.prod_prod,measureReal_def]
  have hNoise : Tendsto (fun n : ℕ => (n : ℝ)*(Q n).real (Noise n)) atTop (𝓝 0) := by
    refine (edgeworth_product_smoothing_exception_rate (E := E) P).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [Q]
    rw [hνEq n hn]
  have hFar : Tendsto (fun n : ℕ => (n : ℝ)*(Q n).real (Far n)) atTop (𝓝 0) := by
    refine (edgeworth_smoothed_sum_log_window hInd hId hMom hL₃ hI₁ hZero hI₂ hIso hCramer).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let S := {z : E | R n ≤ ‖z‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
    change (n : ℝ)*((P.map (T n)) ∗ ν₀ n).real S = (n : ℝ)*(Q n).real (V n ⁻¹' S)
    rw [measureReal_def,measureReal_def,← Measure.map_apply (hV n) hS,hVlaw n hn]
  have hBadRate : Tendsto (fun n : ℕ => (n : ℝ)*(Q n).real (Bad n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) _
      (by simpa only [add_zero] using (hClipQ.add hNoise).add hFar)
    refine Eventually.of_forall fun n => ?_
    have h := (measureReal_union_le (μ := Q n) (Prod.fst ⁻¹' Clip n ∪ Noise n) (Far n)).trans
      (add_le_add (measureReal_union_le (μ := Q n) (Prod.fst ⁻¹' Clip n) (Noise n)) le_rfl)
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq (by ring)
  have hSmall : Tendsto (fun n : ℕ => h n*(1+R n)) atTop (𝓝 0) := by
    simpa only [h,R,pow_one,div_eq_mul_inv,Real.sqrt_eq_rpow,mul_comm] using
      edgeworth_logarithmic_window_rate (by norm_num : (0 : ℝ) ≤ 8)
        (by norm_num : (0 : ℝ) < 1/2) 1
  have hClose : ∀ᶠ n : ℕ in atTop, ∀ w ∉ Bad n, |Ustat n w-Vstat n w| ≤ rad n := by
    filter_upwards [hDClose,hSmall.eventually_lt_const hr,eventually_gt_atTop (0 : ℕ)] with n hd hs hn w hw
    have hclip : w.1 ∉ Clip n := fun hx => hw (Or.inl (Or.inl hx))
    have hnoise : ‖w.2‖ ≤ ((n : ℝ)⁻¹)^2 := (lt_of_not_ge (fun hx => hw (Or.inl (Or.inr hx)))).le
    have hfar : ‖V n w‖ < R n := lt_of_not_ge (fun hx => hw (Or.inr hx))
    have hsame : T n w.1 = U n w.1 :=
      edgeworth_clipped_sum_eq_of_no_exception (fun i => X i w.1) n hclip
    have hVnorm : ‖h n • V n w‖ < r := by
      rw [norm_smul,Real.norm_of_nonneg (hnPos n hn).le]
      exact (mul_le_mul_of_nonneg_left (by linarith [hfar.le] : ‖V n w‖ ≤ 1+R n)
        (hnPos n hn).le).trans_lt hs
    have huv : ‖U n w.1 - V n w‖ ≤ ((n : ℝ)⁻¹)^2 := by
      dsimp only [V]
      rw [hsame,sub_add_cancel_left,norm_neg]
      exact hnoise
    have h := hd (U n w.1) (V n w) hfar.le huv
    simpa only [Ustat,Vstat,rad,hSame _ hVnorm] using h
  have hMod : ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, |u-v| ≤ rad n →
      |CDF n u-CDF n v| ≤ K*rad n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn u v huv
    have ha : |h n| ≤ 1 := by rw [abs_of_nonneg (hnPos n hn).le]; exact hS₁ n hn
    have hb : |(n : ℝ)⁻¹| ≤ 1 := by
      rw [← hS₂ n,abs_of_nonneg (sq_nonneg (h n))]
      exact pow_le_one₀ (hnPos n hn).le (hS₁ n hn)
    exact (hKMod _ _ ha hb u v).trans (mul_le_mul_of_nonneg_left huv hK)
  have hRateR : Tendsto (fun n : ℕ => (n : ℝ)*rem n) atTop (𝓝 0) := by
    have hRate := (heS.add heC).add (heT.const_mul 2)
    simp only [mul_zero,add_zero] at hRate
    refine hRate.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [rem]
    ring
  have hRateM : Tendsto (fun n : ℕ => (n : ℝ)*(K*rad n)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hScaled := hi.const_mul (K*D)
    simp only [mul_zero] at hScaled
    refine hScaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [rad]
    field_simp [hN]
  have hDone := edgeworth_uniform_remove_smoothing_sequence Q Ustat Vstat CDF Bad
    rad rem (fun n => K*rad n) (Eventually.of_forall fun _ => by dsimp [rad]; positivity)
    hClose hSmoothed hMod hRateR hRateM hBadRate
  refine ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hDone.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 1
  funext x
  let S := {w : Ω | Real.sqrt (n : ℝ)*F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i w) ≤ x}
  have hStat : {w : Ω × E | Ustat n w ≤ x} = S ×ˢ (univ : Set E) := by
    ext w
    change F (h n • (h n • ∑ i ∈ Finset.range n, X i w.1))/(h n) ≤ x ↔
      Real.sqrt (n : ℝ)*F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i w.1) ≤ x ∧ w.2 ∈ univ
    rw [smul_smul,← pow_two,hS₂]
    simp only [h,inv_inv,div_eq_mul_inv,mem_univ,and_true,mul_comm]
  rw [hStat]
  change |(P.prod (ν n)).real (S ×ˢ (univ : Set E))-CDF n x| = |P.real S-CDF n x|
  simp [measureReal_def,Measure.prod_prod]

end Hansen_METRICS.Ch07
