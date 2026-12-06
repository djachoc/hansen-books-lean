import Hansen_METRICS.Ch16.EngleGrangerLagGramTruncation

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Combine the clipped sample, deterministic population
approximation and negligible tail for normalized rectangular lag designs. -/
theorem engleGranger_gram_truncation_assemble {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m q : ℕ → ℕ}
    (B T : (n : ℕ) → Ω → Matrix (Fin (m n)) (Fin (q n)) ℝ)
    (V G : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ) (C : ℝ)
    (hV : TendstoInMeasure P (fun n ω => ‖(B n ω)ᴴ * B n ω - V n‖) atTop (fun _ => 0))
    (hG : Tendsto (fun n => ‖V n - G n‖) atTop (𝓝 0))
    (hC : ∀ n, ‖G n‖ ≤ C)
    (hT : TendstoInMeasure P (fun n ω => ‖(T n ω)ᴴ * T n ω‖) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ‖(B n ω + T n ω)ᴴ * (B n ω+ T n ω) - G n‖)
      atTop (fun _ => 0) := by
  let J (n : ℕ) (ω : Ω) := (B n ω)ᴴ * B n ω
  let E (n : ℕ) (ω : Ω) := J n ω - V n
  let F (n : ℕ) := V n - G n
  have hG' := adf_tendstoInMeasure_seq_zero (P := P) hG
  have hC0 : 0 ≤ C := (norm_nonneg (G 0)).trans (hC 0)
  have hB : ADFBoundedInProb P (fun n ω => ‖J n ω‖) := by
    apply (((adf_boundedInProb_of_zero hV).add (adf_boundedInProb_of_zero hG')).add
      (adf_boundedInProb_const C)).mono
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    change |‖J n ω‖| ≤ |‖E n ω‖ + ‖F n‖ + C|
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hC0)]
    have h₁ := norm_add_le (E n ω + F n) (G n)
    have he : E n ω + F n + G n = J n ω := by dsimp [E,F]; abel
    rw [he] at h₁
    exact h₁.trans (add_le_add (norm_add_le (E n ω) (F n)) (hC n))
  have hCross := engleGranger_gram_tail_tendstoInMeasure B T hB hT
  have h := adf_tendstoInMeasure_zero_add (adf_tendstoInMeasure_zero_add hCross hV) hG'
  refine adf_tendstoInMeasure_zero_of_abs_le h (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
  let D := (B n ω + T n ω)ᴴ * (B n ω + T n ω) - J n ω
  let U := (B n ω + T n ω)ᴴ * (B n ω + T n ω) - G n
  change |‖U‖| ≤ |‖D‖+‖E n ω‖+‖F n‖|
  rw [abs_of_nonneg (norm_nonneg U),
    abs_of_nonneg (add_nonneg (add_nonneg (norm_nonneg D) (norm_nonneg (E n ω))) (norm_nonneg (F n)))]
  have h₁ := norm_add_le (D + E n ω) (F n)
  have he : D + E n ω + F n = U := by dsimp [D,E,F,U]; abel
  rw [he] at h₁
  exact h₁.trans (add_le_add_left (norm_add_le D (E n ω)) ‖F n‖)

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

theorem engleGranger_population_cutoff_error_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {f B T : E → ℝ} (hf : Measurable f) (hB : Measurable B) (hT : Measurable T)
    (hSplit : ∀ x, f x = B x + T x)
    {h : ℕ} {r : ℝ} (hr : 2 < r)
    (hBz : (∫ ω, B (Y 0 ω) ∂P) = 0) (hTz : (∫ ω, T (Y 0 ω) ∂P) = 0)
    (hB₀ : MemLp (fun ω => B (Y 0 ω)) (ENNReal.ofReal r) P)
    (hBh : MemLp (fun ω => B (Y h ω)) (ENNReal.ofReal r) P)
    (hT₀ : MemLp (fun ω => T (Y 0 ω)) (ENNReal.ofReal r) P)
    (hTh : MemLp (fun ω => T (Y h ω)) (ENNReal.ofReal r) P)
    (hf₀ : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (hfh : MemLp (fun ω => f (Y h ω)) (ENNReal.ofReal r) P)
    {K₀ K k : ℝ} (_hK₀ : 0 ≤ K₀) (hk : 0 ≤ k)
    (hBn : lpNorm (fun ω => B (Y 0 ω)) (ENNReal.ofReal r) P ≤ K)
    (hfN : lpNorm (fun ω => f (Y h ω)) (ENNReal.ofReal r) P ≤ K₀)
    (hTn₀ : lpNorm (fun ω => T (Y 0 ω)) (ENNReal.ofReal r) P ≤ k)
    (hTnh : lpNorm (fun ω => T (Y h ω)) (ENNReal.ofReal r) P ≤ k) :
    |(∫ ω, B (Y 0 ω) * B (Y h ω) ∂P) - ∫ ω, f (Y 0 ω) * f (Y h ω) ∂P| ≤
      8*(K+K₀)*k*(Ch14.alphaMix P Y h)^(1-2/r) := by
  let M := (Ch14.alphaMix P Y h)^(1-2/r)
  have hM : 0 ≤ M := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hRawP : Integrable (fun ω => f (Y 0 ω) * f (Y h ω)) P := (hf₀.mono_exponent hp2).integrable_mul (hfh.mono_exponent hp2)
  have hBP : Integrable (fun ω => B (Y 0 ω) * B (Y h ω)) P := (hB₀.mono_exponent hp2).integrable_mul (hBh.mono_exponent hp2)
  have hTP1 : Integrable (fun ω => B (Y 0 ω) * T (Y h ω)) P := (hB₀.mono_exponent hp2).integrable_mul (hTh.mono_exponent hp2)
  have hTP2 : Integrable (fun ω => T (Y 0 ω) * f (Y h ω)) P := (hT₀.mono_exponent hp2).integrable_mul (hfh.mono_exponent hp2)
  have h1 := engleGranger_abs_centered_lag_moment_le hY hB hT hr hB₀ hTh hBz
  have h2 := engleGranger_abs_centered_lag_moment_le hY hT hf hr hT₀ hfh hTz
  have hEq : (∫ ω, B (Y 0 ω) * B (Y h ω) ∂P) - (∫ ω, f (Y 0 ω) * f (Y h ω) ∂P) =
      -((∫ ω, B (Y 0 ω) * T (Y h ω) ∂P) + ∫ ω, T (Y 0 ω) * f (Y h ω) ∂P) := by
    rw [← integral_sub hBP hRawP,← integral_add hTP1 hTP2,← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    calc
      _ = B (Y 0 ω) * B (Y h ω) - (B (Y 0 ω) + T (Y 0 ω)) * f (Y h ω) := by rw [← hSplit]
      _ = B (Y 0 ω) * (B (Y h ω) - f (Y h ω)) - T (Y 0 ω) * f (Y h ω) := by ring
      _ = _ := by simp only [hSplit (Y h ω)]; ring
  rw [hEq,abs_neg]
  refine (abs_add_le _ _).trans ?_
  have h1' : |∫ ω, B (Y 0 ω) * T (Y h ω) ∂P| ≤ 8*K*k*M := by
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hM)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hBn (by norm_num)) hTnh
      lpNorm_nonneg (by linarith only [hBn, (lpNorm_nonneg : 0 ≤ lpNorm (fun ω => B (Y 0 ω)) (ENNReal.ofReal r) P)])
  have h2' : |∫ ω, T (Y 0 ω) * f (Y h ω) ∂P| ≤ 8*k*K₀*M := by
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hM)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hTn₀ (by norm_num)) hfN
      lpNorm_nonneg (by positivity)
  exact (add_le_add h1' h2').trans_eq (by change 8*K*k*M + 8*k*K₀*M = 8*(K+K₀)*k*M; ring)

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def egLagDesign {Ω : Type*} (u : ℤ → Ω → ℝ) (n q : ℕ) (ω : Ω) :
    Matrix (Fin (n+q)) (Fin q) ℝ :=
  (Real.sqrt n)⁻¹ • engleGrangerPaddedLagMatrix (engleGrangerPadSample (fun t => u t ω) n) n q

private theorem egLagDesign_gram {Ω : Type*} (u : ℤ → Ω → ℝ) (n q : ℕ) (ω : Ω) :
    (egLagDesign u n q ω)ᴴ * egLagDesign u n q ω = fun i j =>
      engleGrangerLagAverage u u n ((i.val:ℤ)-j.val).natAbs ω := by
  have hpow : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [egLagDesign, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow]
  exact engleGranger_padded_lag_gram_eq_lag_average u n q ω

set_option maxHeartbeats 500000 in
/-- ECON Theorem 16.20. For any centered scalar mark of the stationary
strongly mixing vector process, the normalized padded growing-lag
Gram converges to its population Toeplitz counterpart. -/
theorem engleGranger_scalar_padded_lag_gram_consistent {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r : ℝ} (hr : 2 < r)
    (hMix : Summable (fun h : ℕ => (Ch14.alphaMix P Y h)^(1-2/r)))
    {f : E → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (h0 : (∫ ω, f (Y 0 ω) ∂P) = 0)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) :
    let X (t : ℤ) (ω : Ω) := f (Y t ω)
    let Γ (h : ℕ) := ∫ ω, X 0 ω * X h ω ∂P
    TendstoInMeasure P (fun n ω => ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from
      fun i j => let h := ((i.val:ℤ)-j.val).natAbs
        engleGrangerLagAverage X X n h ω - Γ h)‖) atTop (fun _ => 0) := by
  intro X Γ
  obtain ⟨κ,hκ,_,hL0,hRateB,hRateT⟩ := engleGranger_truncation_rates q hr hRate
  let L (n : ℕ) := (n:ℝ)^κ
  let p₀ := ENNReal.ofReal r
  let T (n : ℕ) := engleGrangerStationaryTail P Y f (L n)
  let B (n : ℕ) (x : E) := f x - T n x
  let T' (n : ℕ) (t : ℤ) (ω : Ω) := T n (Y t ω)
  let B' (n : ℕ) (t : ℤ) (ω : Ω) := B n (Y t ω)
  let K₀ := lpNorm (X 0) p₀ P
  let K := K₀+1
  let k (n : ℕ) := lpNorm (T' n 0) p₀ P
  let M (h : ℤ) := (Ch14.alphaMix P Y h.natAbs)^(1-2/r)
  have hM0 (h : ℤ) : 0 ≤ M h := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hM : Summable M := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [M,Int.natAbs_natCast] using hMix
    · simpa only [M,Int.natAbs_neg,Int.natAbs_natCast] using hMix
  have hr1 : 1 < r := by linarith
  have hp1 : (1:ℝ≥0∞) ≤ p₀ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr1.le
  have hK₀ : 0 ≤ K₀ := lpNorm_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : ∀ n, 0 ≤ L n := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLp : ∀ᶠ n in atTop, 0 < L n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) κ
  have hCut (n : ℕ) := engleGranger_stationary_tail_marks hY hS hf hr1 hF h0 (hL n)
  have hRaw (t : ℤ) : MemLp (X t) p₀ P ∧ lpNorm (X t) p₀ P = K₀ ∧
      (∫ ω, X t ω ∂P) = 0 := by
    have h := (Ch14.strictlyStationary_identDistrib hY hS t).comp hf
    refine ⟨h.memLp_iff.mpr hF,?_,h.integral_eq.trans h0⟩
    change lpNorm (f ∘ Y t) (ENNReal.ofReal r) P = lpNorm (f ∘ Y 0) (ENNReal.ofReal r) P
    simp only [← toReal_eLpNorm,h.eLpNorm_eq]
  have hklim : Tendsto k atTop (𝓝 0) :=
    (engleGranger_centered_tail_lpNorm_tendsto (hf.comp (hY 0)) hr1 hF).comp hL0
  have hKsmall : ∀ᶠ n in atTop, k n ≤ 1 := by
    have h := hklim.eventually (Iio_mem_nhds zero_lt_one)
    exact h.mono fun _ hn => hn.le
  have hBnorm : ∀ᶠ n in atTop, ∀ t : ℤ, lpNorm (B' n t) p₀ P ≤ K := by
    filter_upwards [hKsmall] with n hn t
    obtain ⟨hTp,_,_,_,hTnorm,_,_,_⟩ := (hCut n).2.2 t
    have h := lpNorm_sub_le ((hRaw t).1) (g := T' n t) hp1
    refine h.trans ?_
    rw [(hRaw t).2.1,show lpNorm (T' n t) p₀ P = k n from hTnorm]
    exact add_le_add_right hn K₀
  have hq0 := engleGranger_order_div_tendsto q hq hRate
  have hRateB' : Tendsto (fun n => (q n:ℝ)*(2*L n)/Real.sqrt n) atTop (𝓝 0) := by
    have h := hRateB.const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    dsimp [L]
    ring
  let ΓB (n h : ℕ) := ∫ ω, B' n 0 ω * B' n h ω ∂P
  let ΓT (n h : ℕ) := (n:ℝ)⁻¹ * (n-h:ℕ) * ΓB n h
  let Pop (n : ℕ) : Matrix (Fin (q n)) (Fin (q n)) ℝ :=
    fun i j => Γ ((i.val:ℤ)-j.val).natAbs
  let PopT (n : ℕ) : Matrix (Fin (q n)) (Fin (q n)) ℝ :=
    fun i j => ΓT n ((i.val:ℤ)-j.val).natAbs
  let AX (n : ℕ) := egLagDesign X n (q n)
  let AB (n : ℕ) := egLagDesign (B' n) n (q n)
  let AT (n : ℕ) := egLagDesign (T' n) n (q n)
  have hClipped : TendstoInMeasure P (fun n ω => ‖(AB n ω)ᴴ * AB n ω-PopT n‖)
      atTop (fun _ => 0) := by
    simp_rw [AB,egLagDesign_gram]
    apply engleGranger_truncated_toeplitz_centered_tendstoInMeasure hY hS hr hK hMix B (fun n => 2*L n)
      _ q hq hRateB'
    filter_upwards [hBnorm,hL0.eventually_ge_atTop 1] with n hBn hLn
    refine ⟨(hCut n).2.1,by linarith,fun t => ?_⟩
    obtain ⟨_,hP,_,hMean,_,_,_,hBound⟩ := (hCut n).2.2 t
    exact ⟨hMean,fun ω => hBound (Y t ω),hP,hBn t⟩
  have hTail : TendstoInMeasure P (fun n ω => ‖(AT n ω)ᴴ * AT n ω‖) atTop (fun _ => 0) := by
    simp_rw [AT,egLagDesign_gram]
    exact engleGranger_centered_tail_toeplitz_tendstoInMeasure hY hS hr hMix hf hF h0 q hq L hLp hL0 hRateT
  have hΓ (h : ℤ) : |Γ h.natAbs| ≤ (8*K₀*K₀) * M h := by
    have hh := engleGranger_abs_centered_lag_moment_le hY hf hf hr hF (hRaw (h.natAbs:ℤ)).1 h0
    change |Γ h.natAbs| ≤ 8*K₀*lpNorm (X (h.natAbs:ℤ)) p₀ P*M h at hh
    rwa [(hRaw (h.natAbs:ℤ)).2.1] at hh
  let a (n : ℕ) := 8*(K+K₀)*k n
  have hΓB : ∀ᶠ n in atTop, 0 ≤ a n ∧ ∀ h : ℤ, |ΓB n h.natAbs - Γ h.natAbs| ≤ a n * M h := by
    filter_upwards [hBnorm] with n hBn
    have hk : 0 ≤ k n := lpNorm_nonneg
    refine ⟨by dsimp [a]; positivity,fun h => ?_⟩
    obtain ⟨hTp0,hBp0,hTz0,hBz0,hTnorm0,_,_,_⟩ := (hCut n).2.2 0
    obtain ⟨hTp,hBp,_,_,hTnorm,_,_,_⟩ := (hCut n).2.2 (h.natAbs:ℤ)
    have hBsign := (hCut n).2.1
    have hTsign := (hCut n).1
    exact engleGranger_population_cutoff_error_le (B := B n) (T := T n) hY hf hBsign hTsign
      (fun x => by change f x = (f x - T n x) + T n x; ring) hr hBz0 hTz0 hBp0 hBp hTp0 hTp hF (hRaw (h.natAbs:ℤ)).1
      hK₀ hk (hBn 0) (hRaw (h.natAbs:ℤ)).2.1.le le_rfl hTnorm.le
  have ha : Tendsto a atTop (𝓝 0) := by
    have hh := hklim.const_mul (8*(K+K₀))
    rw [mul_zero] at hh
    exact hh
  have hPop0 := engleGranger_population_taper_tendsto (Γ := Γ) ΓB q a
    (C := 8*K₀*K₀) (show 0 ≤ 8*K₀*K₀ by positivity) (M := M)
    hM hM0 hΓ hΓB ha hq0
  have hPop : Tendsto (fun n => ‖PopT n-Pop n‖) atTop (𝓝 0) := hPop0
  let D₀ := (8*K₀*K₀) * (∑' h : ℤ, M h)
  have hPopBound (n : ℕ) : ‖Pop n‖ ≤ D₀ := by
    let A := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
    have hA (i j : Fin (q n)) : ((i.val:ℤ)-j.val) ∈ A := by
      simp only [A,Finset.mem_Icc]
      have hi := i.isLt
      have hj := j.isLt
      omega
    refine (engleGranger_toeplitz_norm_le_band (fun h => Γ h.natAbs) (q n) A hA).trans ?_
    calc
      _ ≤ ∑ h ∈ A, (8*K₀*K₀)*M h := Finset.sum_le_sum fun h _ => hΓ h
      _ = _ * (∑ h ∈ A, M h) := (Finset.mul_sum _ _ _).symm
      _ ≤ D₀ := mul_le_mul_of_nonneg_left (hM.sum_le_tsum A (fun h _ => hM0 h)) (by positivity)
  have hAssembled := engleGranger_gram_truncation_assemble (m := fun n => n+q n)
    (q := q) AB AT PopT Pop D₀ hClipped hPop hPopBound hTail
  have hSplit (n : ℕ) (ω : Ω) : AX n ω = AB n ω + AT n ω := by
    ext i j
    dsimp [AX,AB,AT,egLagDesign,engleGrangerPaddedLagMatrix,engleGrangerPadSample,X,B',B,T']
    split_ifs <;> ring
  convert hAssembled using 1
  funext n ω
  rw [← hSplit]
  have hX := egLagDesign_gram X n (q n) ω
  rw [show (AX n ω)ᴴ * AX n ω = _ from hX]
  rfl
end Hansen_METRICS.Ch16
