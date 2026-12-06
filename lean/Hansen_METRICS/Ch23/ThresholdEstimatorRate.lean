import Hansen_METRICS.Ch23.ThresholdShellSample
import Hansen_METRICS.Ch23.ThresholdDyadicRate
import Hansen_METRICS.Ch23.ThresholdUniformNoiseTail
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem threshold_profile_shell_budget {n : ℕ} (hn : 0 < n)
    {d s L A D r R : ℝ} (hd : 0 < d) (hs : 0 < s) (_hL : 0 < L) (_hD : 0 ≤ D)
    (hr : 0 < r) (hSmall : 32 * D * L^2 * r ≤ s) (hLarge : 4*D*A^2/s < R)
    (hR : R ≤ (n : ℝ)*d^2*r) :
    2*D*(A^2 + (((Real.sqrt n)⁻¹*d)*((n : ℝ)*(2*L*r)))^2) <
      3*(s*((n : ℝ)*d^2*r))/4 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hRoot := Real.sqrt_pos.mpr hn'
  have hEq : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
    apply (inv_mul_eq_iff_eq_mul₀ hRoot.ne').2
    exact (Real.mul_self_sqrt hn'.le).symm
  have hIdentity : (((Real.sqrt n)⁻¹*d)*((n : ℝ)*(2*L*r)))^2 =
      4*L^2*r*((n : ℝ)*d^2*r) := by
    calc
      _ = (((Real.sqrt n)⁻¹ * (n : ℝ)) * (2*d*L*r))^2 := by ring
      _ = (Real.sqrt n)^2 * (2*d*L*r)^2 := by rw [hEq, mul_pow]
      _ = _ := by rw [Real.sq_sqrt hn'.le]; ring
  have hA : 4*D*A^2 < s*((n : ℝ)*d^2*r) := by
    have hu := (div_lt_iff₀ hs).1 (hLarge.trans_le hR)
    simpa only [mul_comm R s, mul_comm ((n : ℝ)*d^2*r) s] using hu
  have hSmall' := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ (n : ℝ)*d^2*r by positivity)
  rw [hIdentity]
  linarith only [hA, hSmall']

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Once the local signal, noise, and nuisance mark moments have their
bandwidth bounds, the actual profiled minimizer localizes at the
shrinking-effect threshold rate. -/
theorem threshold_profiled_cutoff_local_rate {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (hZero : ∀ t, Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) e = 0)
    {γ₀ : ℝ} {Γ : Set ℝ} (hΓ : IsCompact Γ) (hγ : γ₀ ∈ Γ)
    (a : E[k₁]) (c : E[k₂]) (d h : ℕ → ℝ)
    (hd : ∀ n > 0, 0 < d n ∧ d n ≤ 1) (hh : ∀ n > 0, 0 < h n)
    (hScale : ∀ (n : ℕ), 0 < n → (n : ℝ)*(d n)^2*h n = 1)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ n i ξ, y n i ξ = thresholdFit a (d n • c) (x₁ (X i ξ)) (x₂ (X i ξ))
      (q (X i ξ)) γ₀ + e (X i ξ))
    (γhat : ℕ → Ξ → ℝ) (hCons : TendstoInMeasure μ γhat atTop (fun _ => γ₀))
    {C : ℝ} (hC : 0 ≤ C) :
    let D (n : ℕ) (ξ : Ξ) (t : ℝ) := thresholdDesign (n := n)
      (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) t
    let F (n : ℕ) (ξ : Ξ) (t : ℝ) := profiledThresholdLoss n
      (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) (fun i => y n i ξ) t
    let signal := fun ω => (inner ℝ c (x₂ ω))^2
    let noise := fun ω => e ω * inner ℝ c (x₂ ω)
    let weight := fun ω => (‖x₁ ω‖ + ‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
    (∀ n, ∀ᵐ ξ ∂μ, γhat n ξ ∈ Γ ∧ IsMinOn (F n ξ) Γ (γhat n ξ)) →
    Tendsto (fun n => μ.real {ξ | ∃ t ∈ Γ, ¬(((D n ξ t)ᵀ * D n ξ t).PosDef ∧
        ‖(((n : ℝ)⁻¹ • ((D n ξ t)ᵀ * D n ξ t))⁻¹)‖ ≤ C)}) atTop (𝓝 0) →
    MemLp signal 2 P → MemLp noise 2 P → MemLp weight 2 P → Measurable noise →
    (P[noise | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0) →
    (∃ s > 0, ∃ L > 0, ∃ M ≥ 0, ∃ ρ > 0, ∀ r > 0, r < ρ →
      let Lbin := thresholdLocalBin q γ₀ r (-1) 0
      let Rbin := thresholdLocalBin q γ₀ r 0 1
      let Bin := thresholdLocalBin q γ₀ r (-2) 2
      2*s*r ≤ (∫ ω in Lbin, signal ω ∂P) ∧ 2*s*r ≤ (∫ ω in Rbin, signal ω ∂P) ∧
      (∫ ω in Lbin, (signal ω)^2 ∂P) ≤ L*r ∧
      (∫ ω in Rbin, (signal ω)^2 ∂P) ≤ L*r ∧
      (∫ ω in Bin, (noise ω)^2 ∂P) ≤ M*r ∧
      (∫ ω in Bin, weight ω ∂P) ≤ L*r ∧
      (∫ ω in Bin, (weight ω)^2 ∂P) ≤ L*r) →
    ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop, μ.real {ξ | R*h n ≤ |γhat n ξ - γ₀|} < ε := by
  dsimp only
  intro hFit hGlim hS₂ hN₂ hW₂ hNm hZ hLocal ε hε
  let D (n : ℕ) (ξ : Ξ) (t : ℝ) := thresholdDesign (n := n)
    (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) t
  let F (n : ℕ) (ξ : Ξ) (t : ℝ) := profiledThresholdLoss n
    (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) (fun i => y n i ξ) t
  let GoodG (n : ℕ) (ξ : Ξ) (t : ℝ) := ((D n ξ t)ᵀ * D n ξ t).PosDef ∧
    ‖(((n : ℝ)⁻¹ • ((D n ξ t)ᵀ * D n ξ t))⁻¹)‖ ≤ C
  let bG (n : ℕ) := {ξ | ∃ t ∈ Γ, ¬GoodG n ξ t}
  change Tendsto (fun n => μ.real (bG n)) atTop (𝓝 0) at hGlim
  obtain ⟨l, u, hI⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨hΓ.bddBelow, hΓ.bddAbove⟩
  have hlu : l ≤ u := (hI hγ).1.trans (hI hγ).2
  obtain ⟨Cₑ, hCₑ, hEbound⟩ := threshold_uniform_noise_score_tail X hX hind hid hLaw
    x₁ x₂ q e hx₁ hx₂ hq he h₁ h₂ he₄ hZero hlu
  let A := max 1 (4*Cₑ.toReal/ε)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let score (n : ℕ) (ξ : Ξ) (t : ℝ) :=
    ‖(Real.sqrt n)⁻¹ • ((D n ξ t)ᵀ *ᵥ fun i : Fin n => e (X i.val ξ))‖
  let bE (n : ℕ) := {ξ | ∃ t ∈ Icc l u, A ≤ score n ξ t}
  have hBoundE (n : ℕ) : μ (bE n) ≤ ENNReal.ofReal (ε/4) := by
    refine (hEbound n hA).trans ?_
    rw [← ENNReal.ofReal_toReal hCₑ.ne, ← ENNReal.ofReal_div_of_pos hA]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hA).2
    have hu := (div_le_iff₀ hε).1 (le_max_right 1 (4*Cₑ.toReal/ε))
    linarith only [hu]
  obtain ⟨s, hs, L, hL, M, hM, ρ, hρ, hLo⟩ := hLocal
  let dimension := ((k₁+k₂ : ℕ) : ℝ)^2*C
  have hDim : 0 ≤ dimension := mul_nonneg (sq_nonneg _) hC
  let cutoff := min (min ρ 1) (s/(32*dimension*L^2+1))
  have hcutoff : 0 < cutoff := lt_min (lt_min hρ one_pos) (by
    exact div_pos hs (add_pos_of_nonneg_of_pos (by positivity) one_pos))
  obtain ⟨K, hK, hShell⟩ := threshold_sample_shell_probability P μ X hX hind hid hLaw
    x₁ x₂ q e hq γ₀ a c (A := A) (C := C) hs hL hM
  let C₁ := L/s^2
  let C₂ := L/L^2
  let K₁ := K.toReal/(s/8)
  let θ := ENNReal.ofReal (Real.sqrt 2)⁻¹
  let T := (1-θ)⁻¹
  have hθ : θ < 1 := by
    have hroot : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    dsimp only [θ]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2
      ((inv_lt_one₀ ((zero_lt_one : (0 : ℝ) < 1).trans hroot)).2 hroot)
  have hT : T ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ne_of_gt (tsub_pos_of_lt hθ))
  have hRateLim : Tendsto (fun m : ℝ => ((C₁+C₁+C₂+K₁)/Real.sqrt m) * T.toReal) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using
      ((hInv.const_mul (C₁+C₁+C₂+K₁)).mul_const T.toReal)
  have hRtail := hRateLim.eventually (Iio_mem_nhds (show 0 < ε/4 by positivity))
  obtain ⟨R, hR₁, hRlarge, hRtail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_gt_atTop (4*dimension*A^2/s)).and hRtail)).exists
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hRT : ENNReal.ofReal ((C₁+C₁+C₂+K₁)/Real.sqrt R) * T ≤ ENNReal.ofReal (ε/4) := by
    rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hRtail.le
  let bC (n : ℕ) := {ξ | cutoff ≤ |γhat n ξ - γ₀|}
  have hClim : Tendsto (fun n => μ.real (bC n)) atTop (𝓝 0) := by
    simpa only [bC, Real.dist_eq] using
      (tendstoInMeasure_iff_measureReal_dist.1 hCons) cutoff hcutoff
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hGlim.eventually (Iio_mem_nhds (show 0 < ε/4 by positivity)),
    hClim.eventually (Iio_mem_nhds (show 0 < ε/4 by positivity))] with n hn hGn hCn
  have hGn' : μ (bG n) < ENNReal.ofReal (ε/4) :=
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
      (by simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε/4)] using hGn)
  have hCn' : μ (bC n) < ENNReal.ofReal (ε/4) :=
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
      (by simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε/4)] using hCn)
  let badFit := {ξ | ¬(γhat n ξ ∈ Γ ∧ IsMinOn (F n ξ) Γ (γhat n ξ))}
  have hFitNull : μ badFit = 0 := ae_iff.mp (hFit n)
  let E := badFit ∪ (bG n ∪ bE n ∪ bC n)
  let r (j : ℕ) := (R*h n)*2^j
  let B (j : ℕ) := {ξ | r j < cutoff ∧ ((D n ξ γ₀)ᵀ * D n ξ γ₀).PosDef ∧
    ∃ t ∈ Icc (-2 : ℝ) 2, 1 ≤ |t| ∧ GoodG n ξ (γ₀+r j*t) ∧
      score n ξ (γ₀+r j*t) ≤ A ∧ F n ξ (γ₀+r j*t) ≤ F n ξ γ₀}
  have hr (j : ℕ) : 0 < r j := mul_pos (mul_pos hR (hh n hn)) (pow_pos (by norm_num) _)
  have hPow (j : ℕ) : (n : ℝ)*(d n)^2*r j = R*(2 : ℝ)^j := by
    change (n : ℝ)*(d n)^2*((R*h n)*2^j) = _
    calc
      _ = ((n : ℝ)*(d n)^2*h n)*(R*2^j) := by ring
      _ = _ := by rw [hScale n hn, one_mul]
  have hCover : {ξ | R*h n ≤ |γhat n ξ-γ₀|} ⊆ E ∪ ⋃ j, B j := by
    intro ξ hξ
    by_cases hb : ξ ∈ E
    · exact Or.inl hb
    right
    have hf : γhat n ξ ∈ Γ ∧ IsMinOn (F n ξ) Γ (γhat n ξ) := by
      by_contra hnfit
      exact hb (Or.inl hnfit)
    have hNear : |γhat n ξ - γ₀| < cutoff := lt_of_not_ge fun h => hb (Or.inr (Or.inr h))
    obtain ⟨j, hJ₁, hJ₂⟩ := threshold_dyadic_shell (mul_pos hR (hh n hn)) hξ
    change r j ≤ |γhat n ξ - γ₀| at hJ₁
    have hj' : |γhat n ξ - γ₀| < 2*r j := by
      unfold r
      rw [pow_succ] at hJ₂
      linarith only [hJ₂]
    let t := (γhat n ξ - γ₀)/r j
    have habs : |t| = |γhat n ξ-γ₀|/r j := by
      dsimp only [t]
      rw [abs_div, abs_of_pos (hr j)]
    have ht₁ : 1 ≤ |t| := by
      rw [habs, le_div_iff₀ (hr j), one_mul]
      exact hJ₁
    have ht₂ : |t| ≤ 2 := by
      rw [habs, div_le_iff₀ (hr j), mul_comm]
      simpa only [mul_comm] using hj'.le
    have hEval : γ₀ + r j*t = γhat n ξ := by
      unfold t
      rw [mul_div_cancel₀ _ (hr j).ne']
      ring
    have hG (t : ℝ) (ht : t ∈ Γ) : GoodG n ξ t := by
      by_contra hNo
      exact hb (Or.inr (Or.inl (Or.inl ⟨t, ht, hNo⟩)))
    have hEst : score n ξ (γhat n ξ) ≤ A := le_of_lt <| lt_of_not_ge fun hh =>
      hb (Or.inr (Or.inl (Or.inr ⟨γhat n ξ, hI hf.1, hh⟩)))
    apply mem_iUnion.mpr
    refine ⟨j, hJ₁.trans_lt hNear, (hG γ₀ hγ).1, t, abs_le.mp ht₂, ht₁, ?_⟩
    rw [hEval]
    exact ⟨hG (γhat n ξ) hf.1, hEst, hf.2 hγ⟩
  have hTail (j : ℕ) : μ (B j) ≤ ENNReal.ofReal ((C₁+C₁+C₂)/(R*2^j) + K₁/Real.sqrt (R*2^j)) := by
    by_cases hSmall : r j < cutoff
    · have hr₁ : r j ≤ 1 := hSmall.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hrρ : r j < ρ := hSmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨hLeft,hRight,hL₂,hR₂,hNₘ,hW,hW₂'⟩ := hLo (r j) (hr j) hrρ
      have hRad : 32*dimension*L^2*r j ≤ s := by
        have hj := hSmall.le.trans (min_le_right _ _)
        have h := (le_div_iff₀ (add_pos_of_nonneg_of_pos (show 0 ≤ 32*dimension*L^2 by positivity) one_pos)).1 hj
        nlinarith only [h, (hr j).le]
      have hRL : R ≤ (n : ℝ)*(d n)^2*r j := by
        rw [hPow]
        exact le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
      have hNuis := threshold_profile_shell_budget hn (hd n hn).1 hs hL hDim
        (hr j) hRad hRlarge hRL
      have hShell' := hShell (hd n hn).1 hn (y n) (hy n) (hr j) hr₁ hS₂ hN₂ hW₂ hNm hZ
        hLeft hRight hL₂ hR₂ hNₘ hW hW₂' hNuis
      have hB := (measure_mono (μ := μ) (show B j ⊆ _ from fun ξ hξ => by
        rcases hξ with ⟨_, h0, t, ht, ht₁, ⟨hp, hi⟩, he', hO⟩
        exact ⟨h0,t,ht,ht₁,⟨hp,hi,he'⟩,hO⟩)).trans hShell'
      rw [hPow] at hB
      have hSlope : R*2^j ≤ (n : ℝ)*r j := by
        rw [← hPow]
        have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        have hD := pow_le_pow_left₀ (hd n hn).1.le (hd n hn).2 2
        simpa only [one_pow, mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hN) (hr j).le
      have hPosR : 0 < R*(2 : ℝ)^j := by positivity
      refine hB.trans ?_
      rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_div_of_pos
        (show 0 < (s/8)*Real.sqrt (R*2^j) by positivity)]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hr' := hr j
      have hp₁ : 0 ≤ L/(s^2*(n : ℝ)*r j) := by positivity
      have hp₂ : 0 ≤ L/(L^2*(n : ℝ)*r j) := by positivity
      have hp₃ : 0 ≤ K.toReal/((s/8)*Real.sqrt (R*2^j)) := by positivity
      rw [← ENNReal.ofReal_add hp₁ hp₁,
        ← ENNReal.ofReal_add (add_nonneg hp₁ hp₁) hp₂,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hp₁ hp₁) hp₂) hp₃]
      apply ENNReal.ofReal_le_ofReal
      have h1 : L/(s^2*(n : ℝ)*r j) ≤ C₁/(R*2^j) := by
        rw [mul_assoc, ←div_div]
        exact div_le_div_of_nonneg_left (by positivity) hPosR hSlope
      have h2 : L/(L^2*(n : ℝ)*r j) ≤ C₂/(R*2^j) := by
        rw [mul_assoc, ←div_div]
        exact div_le_div_of_nonneg_left (by positivity) hPosR hSlope
      rw [show K.toReal / ((s/8)*Real.sqrt (R*2^j)) = K₁ / Real.sqrt (R*2^j) from (div_div _ _ _).symm,
        add_div, add_div]
      linarith only [h1,h2]
    · have hEmpty : B j = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        exact fun _ h => hSmall h.1
      simp [hEmpty]
  have hTotal := threshold_dyadic_rate_budget μ hCover (by positivity : 0 ≤ C₁+C₁+C₂)
    (by positivity : 0 ≤ K₁) hR₁ hTail
  have hE' : μ E ≤ μ (bG n) + μ (bE n) + μ (bC n) := by
    refine (measure_union_le _ _).trans ?_
    rw [hFitNull, zero_add]
    exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
  have hSmall : μ {ξ | R*h n ≤ |γhat n ξ-γ₀|} < ENNReal.ofReal ε := by
    refine hTotal.trans_lt ?_
    change μ E + (ENNReal.ofReal ((C₁+C₁+C₂+K₁)/Real.sqrt R) * T) < _
    refine (add_le_add hE' hRT).trans_lt ?_
    have hGoodSum : μ (bG n) + μ (bE n) + μ (bC n) + ENNReal.ofReal (ε/4) <
        ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) := by
      refine ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top ?_ le_rfl
      refine ENNReal.add_lt_add ?_ hCn'
      exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) hGn' (hBoundE n)
    refine hGoodSum.trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa [measureReal_def, ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hSmall

end Hansen_METRICS.Ch23
