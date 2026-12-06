import Hansen_METRICS.Ch16.EngleGrangerScalarLagGram
import Hansen_METRICS.Ch16.EngleGrangerBoundedDavydov

noncomputable section

open MeasureTheory Set Function
open scoped Topology

namespace Hansen_METRICS.Ch16

private def egReversePath {E : Type*} (x : ℤ → E) : ℤ → E := fun t => x (-t)

/-- ECON Theorem 16.20. Reversing a stationary two-sided process preserves its stationary law property. -/
theorem engleGranger_strictlyStationary_reverse {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hS : Ch14.StrictlyStationary P Y) :
    Ch14.StrictlyStationary P (fun t => Y (-t)) := by
  let V := egReversePath (E := E)
  have hV : Measurable V := measurable_pi_iff.2 (fun t => measurable_pi_apply (-t))
  have hLaw : Ch14.processLaw P (fun t => Y (-t)) = (Ch14.processLaw P Y).map V := by
    unfold Ch14.processLaw
    rw [Measure.map_map hV (measurable_pi_iff.2 hY)]
    rfl
  have he : Ch14.timeShift ∘ V = V ∘ Ch14.timeShiftBy (-1) := by
    funext x t
    change x (-(t+1)) = x (-t-1)
    congr 1
    ring
  refine ⟨Ch14.measurable_timeShift,?_⟩
  rw [hLaw,Measure.map_map Ch14.measurable_timeShift hV,he,
    ← Measure.map_map hV (Ch14.measurable_timeShiftBy (-1)),(Ch14.strictlyStationary_shiftBy hS (-1)).map_eq]

private theorem egReversePast {Ω E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω → E) (t : ℤ) :
    Ch14.pastSigma (fun s => Y (-s)) t = Ch14.futureSigma Y (-t) := by
  unfold Ch14.pastSigma Ch14.futureSigma
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => ?_)
  · exact le_iSup_of_le ⟨-s.1,by have := s.2; omega⟩ le_rfl
  · have h := le_iSup (fun i : {i : ℤ // i ≤ t} => MeasurableSpace.comap (Y (-i.1)) inferInstance)
      ⟨-s.1,by have := s.2; omega⟩
    simpa only [neg_neg] using h

private theorem egReverseFuture {Ω E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω → E) (t : ℤ) :
    Ch14.futureSigma (fun s => Y (-s)) t = Ch14.pastSigma Y (-t) := by
  have h := egReversePast (fun s => Y (-s)) (-t)
  simpa only [neg_neg] using h.symm

/-- ECON Theorem 16.20. Reverse time exchanges the two mixing histories
without changing the strong mixing coefficient. -/
theorem engleGranger_alphaMix_reverse {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℤ → Ω → E) (l : ℕ) :
    Ch14.alphaMix P (fun t => Y (-t)) l = Ch14.alphaMix P Y l := by
  unfold Ch14.alphaMix
  congr 1
  ext z
  change (∃ (t : ℤ) (A B : Set Ω),
    MeasurableSet[Ch14.pastSigma (fun s => Y (-s)) (t-(l:ℤ))] A ∧
    MeasurableSet[Ch14.futureSigma (fun s => Y (-s)) t] B ∧
    z = |P.real (A ∩ B)-P.real A*P.real B|) ↔
    (∃ (t : ℤ) (A B : Set Ω), MeasurableSet[Ch14.pastSigma Y (t-(l:ℤ))] A ∧
    MeasurableSet[Ch14.futureSigma Y t] B ∧ z = |P.real (A ∩ B)-P.real A*P.real B|)
  constructor
  · rintro ⟨t,A,B,hA,hB,rfl⟩
    rw [egReversePast] at hA
    rw [egReverseFuture] at hB
    refine ⟨-(t-(l:ℤ)),B,A,?_,hA,by rw [inter_comm,mul_comm]⟩
    rw [show -(t-(l:ℤ))-(l:ℤ) = -t by ring]
    exact hB
  · rintro ⟨t,A,B,hA,hB,rfl⟩
    refine ⟨-(t-(l:ℤ)),B,A,?_,?_,by rw [inter_comm,mul_comm]⟩
    · rw [egReversePast,show -(-(t-(l:ℤ))-(l:ℤ)) = t by ring]
      exact hB
    · rw [egReverseFuture,neg_neg]
      exact hA

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

private theorem memLp_mul_of_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} {f g : Ω → ℝ} (hf : Measurable f) (hg : MemLp g p P)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ ω, |f ω| ≤ B) :
    MemLp (f*g) p P ∧ lpNorm (f*g) p P ≤ B*lpNorm g p P := by
  have hDom : MemLp (B • |g|) p P := hg.abs.const_smul B
  have hMeas : AEStronglyMeasurable (f*g) P := hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hLe (ω : Ω) : ‖(f*g) ω‖ ≤ (B • |g|) ω := by
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Pi.smul_apply, Pi.abs_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h ω) (abs_nonneg _)
  refine ⟨hDom.of_le hMeas (ae_of_all _ fun ω => (hLe ω).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)), ?_⟩
  calc
    _ ≤ lpNorm (B • |g|) p P := lpNorm_mono_real hDom hLe
    _ = _ := by
      rw [lpNorm_const_smul]
      change ‖B‖ * lpNorm (fun ω => |g ω|) p P = B * lpNorm g p P
      rw [Real.norm_of_nonneg hB, lpNorm_fun_abs hg.aestronglyMeasurable]

/-- ECON Theorem 16.20. Bilateral strong-mixing weight with the exponent from Theorem 16.4. -/
def engleGrangerScalarLagL1Weight {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℤ → Ω → E) (r : ℝ) (t : ℤ) : ℝ :=
  (Ch14.alphaMix P Y t.natAbs)^(1-2/r)

private theorem gramMixWeight_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℤ → Ω → E) (r : ℝ) (t : ℤ) :
    0 ≤ engleGrangerScalarLagL1Weight P Y r t := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _

private theorem gramMixWeight_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℤ → Ω → E) {r : ℝ} (hr : 2 < r) (t : ℤ) :
    engleGrangerScalarLagL1Weight P Y r t ≤ 1 := by
  apply Real.rpow_le_one (Ch14.alphaMix_nonneg _ _ _) (Ch14.NeweyWestAux.alphaMix_le_one _ _ _)
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < r)).2 hr.le)

private theorem gram_davydov_bound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {s t : ℤ} (hst : s ≤ t) {r : ℝ} (hr : 2 < r) {F G : Ω → ℝ}
    (hF : Measurable[Ch14.pastSigma Y s] F) (hG : Measurable[Ch14.futureSigma Y t] G)
    {M N : ℝ} (hM : 0 ≤ M) (_hN : 0 ≤ N)
    (hFp : MemLp F (ENNReal.ofReal r) P) (hGp : MemLp G (ENNReal.ofReal r) P)
    (hFn : lpNorm F (ENNReal.ofReal r) P ≤ M) (hGn : lpNorm G (ENNReal.ofReal r) P ≤ N) :
    |cov[F,G; P]| ≤ 8*M*N*engleGrangerScalarLagL1Weight P Y r (t-s) := by
  have htr : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hpow : r⁻¹ + r⁻¹ < 1 := by
    rw [← two_mul, ← div_eq_mul_inv]
    exact (div_lt_one hr0).2 hr
  let l := (t-s).natAbs
  have hl : t-(l:ℤ) = s := by
    change t-((t-s).natAbs:ℤ) = s
    rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hst)]
    omega
  have hF' : Measurable[Ch14.pastSigma Y (t - (l : ℤ))] F := hl.symm ▸ hF
  have h := Ch14.abs_covariance_le_alphaMix hY hF' hG htr htr hpow hFp hGp
  have he : 1-r⁻¹-r⁻¹ = 1-2/r := by rw [div_eq_mul_inv]; ring
  rw [he] at h
  refine h.trans ?_
  change _ ≤ 8*M*N*(Ch14.alphaMix P Y l)^(1-2/r)
  have hAlpha : 0 ≤ (Ch14.alphaMix P Y l)^(1-2/r) := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hFn (by norm_num)) hGn
    lpNorm_nonneg (mul_nonneg (by norm_num) hM)) hAlpha

private theorem gram_covariance_eq_sub_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hXY : Integrable (X*Y) P) :
    cov[X,Y;P] = (∫ ω, X ω*Y ω ∂P) - (∫ ω, X ω ∂P)*(∫ ω, Y ω ∂P) := by
   simp_rw [covariance, sub_mul, mul_sub]
   repeat rw [integral_sub]
   · simp_rw [integral_mul_const, integral_const_mul, integral_const, probReal_univ,one_smul]
     simp
   · exact hY.const_mul _
   · exact integrable_const _
   · exact hXY
   · exact hX.mul_const _
   · exact hXY.sub (hX.mul_const _)
   · exact (hY.const_mul _).sub (integrable_const _)

private theorem gram_half_moment_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} (hr : 0 < r) {F G : Ω → ℝ} (hF : MemLp F (ENNReal.ofReal r) P)
    (hG : MemLp G (ENNReal.ofReal r) P) :
    MemLp (F*G) (ENNReal.ofReal (r/2)) P ∧
      lpNorm (F*G) (ENNReal.ofReal (r/2)) P ≤ lpNorm F (ENNReal.ofReal r) P * lpNorm G (ENNReal.ofReal r) P := by
  let _ : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r) (ENNReal.ofReal (r/2)) := by
    constructor
    have hh : 0 < r / 2 := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_inv_of_pos hh,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hr.ne']
    norm_num
  refine ⟨hF.mul hG, ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm (r := ENNReal.ofReal (r/2)) hF.aestronglyMeasurable hG.aestronglyMeasurable)
  simpa only [ENNReal.toReal_mul,toReal_eLpNorm,smul_eq_mul] using h

private theorem gram_davydov_bound_half_bounded {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {s t : ℤ} (hst : s ≤ t) {r L K : ℝ} (hr : 2 < r) {F G : Ω → ℝ}
    (hF : Measurable[Ch14.pastSigma Y s] F) (hG : Measurable[Ch14.futureSigma Y t] G)
    (hFb : ∀ ω, |F ω| ≤ L^2) (hGp : MemLp G (ENNReal.ofReal (r/2)) P)
    (hGn : lpNorm G (ENNReal.ofReal (r/2)) P ≤ K*K) :
    |cov[F,G; P]| ≤ 8*(L*K)^2*engleGrangerScalarLagL1Weight P Y r (t-s) := by
  let l := (t-s).natAbs
  have hl : t-(l:ℤ) = s := by
    change t-((t-s).natAbs:ℤ) = s
    rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hst)]
    omega
  have hF' : Measurable[Ch14.pastSigma Y (t - (l : ℤ))] F := hl.symm ▸ hF
  have h := engleGranger_abs_covariance_le_mixing_bounded_left hY hF' hG
    (show 1 < r/2 by linarith) (sq_nonneg L) hFb hGp
  have he : 1-(r/2)⁻¹ = 1-2/r := by field_simp [show r ≠ 0 by linarith]
  rw [he] at h
  refine h.trans ?_
  change _ ≤ 8*(L*K)^2*(Ch14.alphaMix P Y l)^(1-2/r)
  rw [mul_pow, pow_two K, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGn (by positivity))
    (Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _)
section ShortMemory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}

/-- ECON Theorem 16.20. Covariance of two overlapping lag products when
one mark is bounded and the other has only the original r-th moment. -/
theorem engleGranger_mixed_lagProduct_cov_le_forward
    (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K L : ℝ} (hr : 2 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ t, (∫ ω, f (Y t ω) ∂P) = 0) (hg0 : ∀ t, (∫ ω, g (Y t ω) ∂P) = 0)
    (hfB : ∀ t ω, |f (Y t ω)| ≤ L)
    (hfP : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hgP : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hfN : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgN : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (h : ℕ) (x y : ℤ) (hxy : x ≤ y) :
    cov[fun ω => f (Y x ω)*g (Y (x+h) ω), fun ω => f (Y y ω)*g (Y (y+h) ω); P] ≤
      8*(L*K)^2*engleGrangerScalarLagL1Weight P Y r (y-x-h) + 64*K^4*engleGrangerScalarLagL1Weight P Y r (y-x) := by
  let φ (t : ℤ) (ω : Ω) := f (Y t ω)
  let ψ (t : ℤ) (ω : Ω) := g (Y t ω)
  let k (t : ℤ) := engleGrangerScalarLagL1Weight P Y r t
  have hfp {s t : ℤ} (hst : s ≤ t) : Measurable[Ch14.pastSigma Y t] (φ s) :=
    hf.comp (Ch14.pastSigma_measurable hst)
  have hgp {s t : ℤ} (hst : s ≤ t) : Measurable[Ch14.pastSigma Y t] (ψ s) :=
    hg.comp (Ch14.pastSigma_measurable hst)
  have hff {s t : ℤ} (hst : s ≤ t) : Measurable[Ch14.futureSigma Y s] (φ t) :=
    hf.comp (Ch14.futureSigma_measurable hst)
  have hgf {s t : ℤ} (hst : s ≤ t) : Measurable[Ch14.futureSigma Y s] (ψ t) :=
    hg.comp (Ch14.futureSigma_measurable hst)
  let A := φ x * ψ (x+h)
  let B := φ y * ψ (y+h)
  let C := φ x * φ y
  let D := ψ (x+h) * ψ (y+h)
  have hProd {F G : Ω → ℝ} (hFm : Measurable F) (hFB : ∀ ω, |F ω| ≤ L)
      (hGP : MemLp G (ENNReal.ofReal r) P) (hGN : lpNorm G (ENNReal.ofReal r) P ≤ K) :
      MemLp (F*G) (ENNReal.ofReal r) P ∧ lpNorm (F*G) (ENNReal.ofReal r) P ≤ L*K := by
    obtain ⟨hm,hn⟩ := memLp_mul_of_uniform_bound hFm hGP hL hFB
    exact ⟨hm,hn.trans (mul_le_mul_of_nonneg_left hGN hL)⟩
  have hA := hProd (hf.comp (hY x)) (hfB x) (hgP (x+h)) (hgN (x+h))
  have hB := hProd (hf.comp (hY y)) (hfB y) (hgP (y+h)) (hgN (y+h))
  have hC := hProd (hf.comp (hY x)) (hfB x) (hfP y) (hfN y)
  have hD := gram_half_moment_mul (show 0 < r by linarith) (hgP (x+h)) (hgP (y+h))
  have hDn : lpNorm D (ENNReal.ofReal (r/2)) P ≤ K*K :=
    hD.2.trans (mul_le_mul (hgN (x+h)) (hgN (y+h)) lpNorm_nonneg hK)
  have hCB (ω : Ω) : |C ω| ≤ L^2 := by
    change |f (Y x ω)*f (Y y ω)| ≤ L^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (hfB x ω) (hfB y ω) (abs_nonneg _) hL
  have hLK : 0 ≤ L*K := mul_nonneg hL hK
  have hr2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  change cov[A,B; P] ≤ _
  by_cases hSep : x+(h:ℤ) ≤ y
  · have hAP : Measurable[Ch14.pastSigma Y (x+h)] A := (hfp (by omega)).mul (hgp le_rfl)
    have hBF : Measurable[Ch14.futureSigma Y y] B := (hff le_rfl).mul (hgf (by omega))
    have hD := gram_davydov_bound hY hSep hr hAP hBF hLK hLK hA.1 hB.1 hA.2 hB.2
    calc
      _ ≤ |cov[A,B; P]| := le_abs_self _
      _ ≤ _ := hD
      _ = 8*(L*K)^2*engleGrangerScalarLagL1Weight P Y r (y-x-h) := by
        rw [show y-(x+(h:ℤ)) = y-x-h by ring]
        ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) (gramMixWeight_nonneg _ _ _ _))
  · have hCP : Measurable[Ch14.pastSigma Y y] C := (hfp hxy).mul (hfp le_rfl)
    have hDF : Measurable[Ch14.futureSigma Y (x+h)] D :=
      (hgf le_rfl).mul (hgf (by omega))
    have hMixCD := gram_davydov_bound_half_bounded hY (show y ≤ x+(h:ℤ) by omega) hr
      hCP hDF hCB hD.1 hDn
    have hCovC := gram_davydov_bound hY hxy hr (hfp le_rfl) (hff le_rfl) hK hK
      (hfP x) (hfP y) (hfN x) (hfN y)
    have hCovD := gram_davydov_bound hY (show x+(h:ℤ) ≤ y+h by omega) hr
      (hgp le_rfl) (hgf le_rfl) hK hK (hgP (x+h)) (hgP (y+h)) (hgN (x+h)) (hgN (y+h))
    have hCmean : (∫ ω, C ω ∂P) = cov[φ x,φ y; P] := by
      rw [covariance_eq_sub ((hfP x).mono_exponent hr2) ((hfP y).mono_exponent hr2)]
      change _ = _ - (∫ ω, f (Y x ω) ∂P) * _
      rw [hf0,zero_mul,sub_zero]
    have hDmean : (∫ ω, D ω ∂P) = cov[ψ (x+h),ψ (y+h); P] := by
      rw [covariance_eq_sub ((hgP (x+h)).mono_exponent hr2) ((hgP (y+h)).mono_exponent hr2)]
      change _ = _ - (∫ ω, g (Y (x+h) ω) ∂P) * _
      rw [hg0,zero_mul,sub_zero]
    have hCbound : |∫ ω, C ω ∂P| ≤ 8*K*K*k (y-x) := by
      rw [hCmean]
      exact hCovC
    have hDbound : |∫ ω, D ω ∂P| ≤ 8*K*K := by
      rw [hDmean]
      exact hCovD.trans (mul_le_of_le_one_right (by positivity) (gramMixWeight_le_one _ _ hr _))
    have hMean : (∫ ω, A ω ∂P) = (∫ ω, B ω ∂P) := by
      have hh := Ch14.NeweyWestAux.integral_pair_shift hY hS
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) x (x+h) (y-x)
      rw [show x+(y-x) = y by ring, show x+(h:ℤ)+(y-x) = y+h by ring] at hh
      exact hh.symm
    have hPair : (∫ ω, A ω*B ω ∂P) = (∫ ω, C ω*D ω ∂P) := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by dsimp [A,B,C,D]; ring
    have hAE : MemLp A 2 P := hA.1.mono_exponent hr2
    have hBE : MemLp B 2 P := hB.1.mono_exponent hr2
    rw [covariance_eq_sub hAE hBE]
    have hrHalf : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r/2) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hCd : Integrable (C*D) P :=
      ((memLp_mul_of_uniform_bound ((hf.comp (hY x)).mul (hf.comp (hY y))) hD.1
        (sq_nonneg L) hCB).1).integrable hrHalf
    have hCovEq := gram_covariance_eq_sub_integrable
      ((hC.1.mono_exponent hr2).integrable one_le_two) (hD.1.integrable hrHalf) hCd
    change cov[C,D; P] = (∫ ω, C ω*D ω ∂P) - (∫ ω, C ω ∂P)*(∫ ω, D ω ∂P) at hCovEq
    change (∫ ω, A ω*B ω ∂P) - (∫ ω, A ω ∂P)*(∫ ω, B ω ∂P) ≤ _
    rw [hPair,← hMean]
    have hMix : |cov[C,D; P]| ≤ 8*(L*K)^2*k (y-x-h) := by
      have he (z : ℤ) : k (-z) = k z := by simp [k,engleGrangerScalarLagL1Weight,Int.natAbs_neg]
      have hE : x+(h:ℤ)-y = -(y-x-h) := by ring
      rw [hE, show engleGrangerScalarLagL1Weight P Y r (-(y-x-h)) = k (y-x-h) from he _] at hMixCD
      simpa only [pow_two, mul_assoc] using hMixCD
    have hProduct : (∫ ω, C ω ∂P)*(∫ ω, D ω ∂P) ≤ 64*K^4*k (y-x) := by
      calc
        _ ≤ |(∫ ω, C ω ∂P)*(∫ ω, D ω ∂P)| := le_abs_self _
        _ = |∫ ω, C ω ∂P| * |∫ ω, D ω ∂P| := abs_mul _ _
        _ ≤ (8*K*K*k (y-x))*(8*K*K) :=
          mul_le_mul hCbound hDbound (abs_nonneg _)
            (mul_nonneg (by positivity) (gramMixWeight_nonneg _ _ _ _))
        _ = _ := by ring
    rw [hCovEq] at hMix
    have hUpper := (le_abs_self _).trans hMix
    nlinarith only [hUpper,hProduct,sq_nonneg (∫ ω, A ω ∂P)]

/-- ECON Theorem 16.20. The variance bound is uniform in the lag index:
shifting either of the bilateral mixing weights does not change its sum. -/
theorem engleGranger_mixed_lagProduct_sum_sq_le
    (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K L : ℝ} (hr : 2 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hMix : Summable (fun d : ℕ => (Ch14.alphaMix P Y d)^(1-2/r)))
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ t, (∫ ω, f (Y t ω) ∂P) = 0) (hg0 : ∀ t, (∫ ω, g (Y t ω) ∂P) = 0)
    (hfB : ∀ t ω, |f (Y t ω)| ≤ L)
    (hfP : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hgP : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hfN : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgN : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (h : ℕ) (e : ℤ) (s : Finset ℕ) :
    let m := ∫ ω, f (Y 0 ω)*g (Y (h:ℤ) ω) ∂P
    (∫ ω, (∑ i ∈ s, (f (Y ((i:ℤ)+e) ω)*g (Y ((i:ℤ)+e+h) ω)-m))^2 ∂P) ≤
      s.card * ((16*(L*K)^2 + 64*K^4) * ∑' k : ℤ, engleGrangerScalarLagL1Weight P Y r k) := by
  intro m
  let Z (i : ℕ) (ω : Ω) := f (Y ((i:ℤ)+e) ω)*g (Y ((i:ℤ)+e+h) ω)
  let A := engleGrangerScalarLagL1Weight P Y r
  let a := 8*(L*K)^2
  let b := 64*K^4
  let M (d : ℤ) := a * (A (d-h) + A (d+h)) + b*A d
  have hA : Summable A := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [A, engleGrangerScalarLagL1Weight, Int.natAbs_natCast] using hMix
    · simpa only [A, engleGrangerScalarLagL1Weight, Int.natAbs_neg, Int.natAbs_natCast] using hMix
  have hS₁ : Summable (fun d : ℤ => A (d-(h:ℤ))) := hA.comp_injective sub_left_injective
  have hS₂ : Summable (fun d : ℤ => A (d+(h:ℤ))) := hA.comp_injective (add_left_injective _)
  have hM : Summable M := ((hS₁.add hS₂).mul_left a).add (hA.mul_left b)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA0 : ∀ d, 0 ≤ A d := gramMixWeight_nonneg _ _ _
  have hM0 (d : ℤ) : 0 ≤ M d := add_nonneg (mul_nonneg ha (add_nonneg (hA0 _) (hA0 _)))
    (mul_nonneg hb (hA0 _))
  have hEven (d : ℤ) : A (-d) = A d := by simp [A,engleGrangerScalarLagL1Weight]
  have hMeans (i : ℕ) : (∫ ω, Z i ω ∂P) = m := by
    have H := Ch14.NeweyWestAux.integral_pair_shift hY hS
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) 0 h ((i:ℤ)+e)
    rw [zero_add, add_comm (h:ℤ)] at H
    exact H
  have hZ (i : ℕ) : MemLp (Z i) 2 P := by
    have hr₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_ofNat (n := 2)]
      exact ENNReal.ofReal_le_ofReal hr.le
    exact ((memLp_mul_of_uniform_bound (hf.comp (hY _)) (hgP _) hL (hfB _)).1).mono_exponent hr₂
  have hCov (i j : ℕ) : cov[Z i,Z j; P] ≤ M ((j:ℤ)-i) := by
    by_cases hij : i ≤ j
    · have hs : (i:ℤ)+e ≤ (j:ℤ)+e := by omega
      have hF := engleGranger_mixed_lagProduct_cov_le_forward hY hS hr hK hL f g hf hg hf0 hg0
        hfB hfP hgP hfN hgN h ((i:ℤ)+e) ((j:ℤ)+e) hs
      have he : ((j:ℤ)+e)-((i:ℤ)+e) = (j:ℤ)-i := by ring
      rw [he] at hF
      exact hF.trans (by dsimp [M,a,b,A]; nlinarith only [mul_nonneg ha (hA0 ((j:ℤ)-i+h))])
    · have hs : (j:ℤ)+e ≤ (i:ℤ)+e := by omega
      have hF := engleGranger_mixed_lagProduct_cov_le_forward hY hS hr hK hL f g hf hg hf0 hg0
        hfB hfP hgP hfN hgN h ((j:ℤ)+e) ((i:ℤ)+e) hs
      have he₁ : ((i:ℤ)+e)-((j:ℤ)+e)-h = -((j:ℤ)-i+h) := by ring
      have he₂ : ((i:ℤ)+e)-((j:ℤ)+e) = -((j:ℤ)-i) := by ring
      rw [he₁,he₂,show engleGrangerScalarLagL1Weight P Y r (-((j:ℤ)-i+h)) = A ((j:ℤ)-i+h) from hEven _,
        show engleGrangerScalarLagL1Weight P Y r (-((j:ℤ)-i)) = A ((j:ℤ)-i) from hEven _] at hF
      rw [covariance_comm]
      exact hF.trans (by dsimp [M,a,b,A]; nlinarith only [mul_nonneg ha (hA0 ((j:ℤ)-i-h))])
  have he₁ : ∑' d : ℤ, A (d-(h:ℤ)) = ∑' d, A d := by
    simpa only [Equiv.subRight_apply] using (Equiv.subRight (h:ℤ)).tsum_eq A
  have he₂ : ∑' d : ℤ, A (d+(h:ℤ)) = ∑' d, A d := by
    simpa only [Equiv.coe_addRight] using (Equiv.addRight (h:ℤ)).tsum_eq A
  have hBd := Ch14.NeweyWestAux.integral_sq_centered_sum_le hZ s hM0 hM (fun i _ j _ => hCov i j)
  have hTotal : (∑' k, M k) = (16*(L*K)^2 + 64*K^4) * ∑' k, A k := by
    unfold M
    rw [((hS₁.add hS₂).mul_left a).tsum_add (hA.mul_left b), tsum_mul_left, tsum_mul_left,
      hS₁.tsum_add hS₂, he₁, he₂]
    dsimp [a,b]
    ring
  simpa only [hMeans,hTotal,Z,A] using hBd

end ShortMemory

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The finite-window mixed-lag variance bound also holds
when only the right-hand mark is bounded. Reverse the sample window while
preserving the mixing coefficients and the population lag covariance. -/
theorem engleGranger_mixed_lagProduct_sum_sq_le_right {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K L : ℝ} (hr : 2 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hMix : Summable (fun d : ℕ => (Ch14.alphaMix P Y d)^(1-2/r)))
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ t, (∫ ω, f (Y t ω) ∂P) = 0) (hg0 : ∀ t, (∫ ω, g (Y t ω) ∂P) = 0)
    (hgB : ∀ t ω, |g (Y t ω)| ≤ L)
    (hfP : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hgP : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hfN : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgN : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (h N : ℕ) :
    let m := ∫ ω, f (Y 0 ω)*g (Y (h:ℤ) ω) ∂P
    (∫ ω, (∑ i ∈ Finset.range N, (f (Y (i:ℤ) ω)*g (Y ((i:ℤ)+h) ω)-m))^2 ∂P) ≤
      N * ((16*(L*K)^2 + 64*K^4) * ∑' k : ℤ, (Ch14.alphaMix P Y k.natAbs)^(1-2/r)) := by
  intro m
  let V (t : ℤ) := Y (-t)
  let e := -(h:ℤ) - ((N:ℤ)-1)
  have hMix' : Summable (fun d : ℕ => (Ch14.alphaMix P V d)^(1-2/r)) := by
    simpa only [V,engleGranger_alphaMix_reverse] using hMix
  have hR := engleGranger_mixed_lagProduct_sum_sq_le (Y := V) (fun t => hY (-t))
    (engleGranger_strictlyStationary_reverse hY hS) hr hK hL hMix' g f hg hf
    (fun t => hg0 (-t)) (fun t => hf0 (-t)) (fun t => hgB (-t)) (fun t => hgP (-t))
    (fun t => hfP (-t)) (fun t => hgN (-t)) (fun t => hfN (-t)) h e (Finset.range N)
  have hMean : (∫ ω, g (V 0 ω) * f (V (h:ℤ) ω) ∂P) = m := by
    have hs := Ch14.NeweyWestAux.integral_pair_shift hY hS
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) 0 (h:ℤ) (-(h:ℤ))
    change (∫ ω, f (Y (0-(h:ℤ)) ω)*g (Y ((h:ℤ)-(h:ℤ)) ω) ∂P) = m at hs
    simp only [zero_sub,sub_self] at hs
    change (∫ ω, g (Y (-0) ω) * f (Y (-(h:ℤ)) ω) ∂P) = m
    simp only [neg_zero,mul_comm (g (Y 0 _))] 
    exact hs
  have hSum (ω : Ω) :
      (∑ i ∈ Finset.range N, (g (V ((i:ℤ)+e) ω)*f (V ((i:ℤ)+e+h) ω)-m)) =
      (∑ i ∈ Finset.range N, (f (Y (i:ℤ) ω)*g (Y ((i:ℤ)+h) ω)-m)) := by
    let F (i : ℕ) := f (Y (i:ℤ) ω)*g (Y ((i:ℤ)+h) ω)-m
    calc
      _ = ∑ i ∈ Finset.range N, F (N-1-i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hd : ((N-1-i:ℕ):ℤ) = ((N:ℤ)-1)-(i:ℤ) := by omega
        dsimp [V,F,e]
        rw [hd,show -((i:ℤ)+(-(h:ℤ)-((N:ℤ)-1))) = ((N:ℤ)-1)-(i:ℤ)+(h:ℤ) by ring,
          show -((i:ℤ)+(-(h:ℤ)-((N:ℤ)-1))+(h:ℤ)) = ((N:ℤ)-1)-(i:ℤ) by ring, mul_comm]
      _ = _ := Finset.sum_range_reflect F N
  simpa only [hMean,hSum,Finset.card_range,engleGrangerScalarLagL1Weight,V,engleGranger_alphaMix_reverse] using hR

/-- ECON Theorem 16.20. A bounded mark in either factor gives the same
uniform first absolute moment bound for the centered lag average. -/
theorem engleGranger_mixed_lag_average_abs_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K L : ℝ} (hr : 2 < r) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hMix : Summable (fun d : ℕ => (Ch14.alphaMix P Y d)^(1-2/r)))
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ t, (∫ ω, f (Y t ω) ∂P) = 0) (hg0 : ∀ t, (∫ ω, g (Y t ω) ∂P) = 0)
    (hB : (∀ t ω, |f (Y t ω)| ≤ L) ∨ (∀ t ω, |g (Y t ω)| ≤ L))
    (hfP : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hgP : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hfN : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgN : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    {n : ℕ} (hn : 0 < n) (h : ℕ) :
    let X (t : ℤ) (ω : Ω) := f (Y t ω)
    let Z (t : ℤ) (ω : Ω) := g (Y t ω)
    let W := ∑' k : ℤ, (Ch14.alphaMix P Y k.natAbs)^(1-2/r)
    let m := ∫ ω, X 0 ω * Z (h:ℤ) ω ∂P
    (∫ ω, |engleGrangerLagAverage X Z n h ω - ((n:ℝ)⁻¹ * (n-h:ℕ))*m| ∂P)
      ≤ L * √((16*K^2+64*K^4)*W) / √(n:ℝ) := by
  intro X Z W m
  have hW : 0 ≤ W := tsum_nonneg fun _ => Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  let D := (16*(L*K)^2+64*K^4)*W
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP (i : ℤ) : MemLp (fun ω => X i ω*Z (i+h) ω) 2 P := by
    rcases hB with hB | hB
    · exact ((memLp_mul_of_uniform_bound (hf.comp (hY _)) (hgP _) hL0 (hB _)).1).mono_exponent hp2
    · have h' := ((memLp_mul_of_uniform_bound (hg.comp (hY ((i:ℤ)+h))) (hfP i) hL0
          (hB _)).1).mono_exponent hp2
      convert h' using 1
      funext ω
      exact mul_comm _ _
  have hV : (∫ ω, (∑ i ∈ Finset.range (n-h), (X i ω * Z ((i:ℤ)+h) ω-m))^2 ∂P) ≤ (n-h:ℕ)*D := by
    rcases hB with hB | hB
    · have H := engleGranger_mixed_lagProduct_sum_sq_le hY hS hr hK hL0 hMix f g hf hg
        hf0 hg0 hB hfP hgP hfN hgN h 0 (Finset.range (n-h))
      simpa only [X,Z,m,D,engleGrangerScalarLagL1Weight,W,Finset.card_range,add_zero] using H
    · exact engleGranger_mixed_lagProduct_sum_sq_le_right hY hS hr hK hL0 hMix f g hf hg
        hf0 hg0 hB hfP hgP hfN hgN h (n-h)
  have h := engleGranger_lag_average_abs_sub_le X Z hn h m D hD hP hV
  apply h.trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hL2 : 1 ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have hCmp : D ≤ L^2*((16*K^2+64*K^4)*W) := by
    dsimp only [D]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hW
    calc
      _ = 16*L^2*K^2+64*K^4 := by ring
      _ ≤ 16*L^2*K^2+L^2*(64*K^4) := add_le_add_right
        (le_mul_of_one_le_left (by positivity) hL2) _
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt hCmp).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL0])

end Hansen_METRICS.Ch16



noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Uniform first-moment lag bounds transfer to
convergence in probability of the sum of absolute lag errors. -/
theorem engleGranger_lag_band_l1_tendstoInMeasure_of_lag_weight {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (A : ℕ → Finset ℤ) (g : ℕ → ℤ → Ω → ℝ)
    (c d : ℕ → ℝ) {M : ℤ → ℝ} (hM : Summable M) (hMn : ∀ t, 0 ≤ M t)
    (hg : ∀ᶠ n in atTop, ∀ t ∈ A n, Integrable (g n t) P)
    (hD : ∀ᶠ n in atTop, 0 ≤ d n ∧ ∀ t ∈ A n,
      (∫ ω, |g n t ω| ∂P) ≤ c n + d n * M t)
    (hc : Tendsto (fun n => ((A n).card : ℝ)*c n) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∑ t ∈ A n, |g n t ω|) atTop (fun _ => 0) := by
  let E (n : ℕ) (ω : Ω) := ∑ t ∈ A n, |g n t ω|
  have hEn (n : ℕ) (ω : Ω) : 0 ≤ E n ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEint : ∀ᶠ n in atTop, Integrable (E n) P := by
    filter_upwards [hg] with n hn
    exact integrable_finsetSum _ (fun t ht => (hn t ht).abs)
  have hEbd : ∀ᶠ n in atTop,
      (∫ ω, |E n ω| ∂P) ≤ ((A n).card : ℝ)*c n + d n*(∑' t : ℤ, M t) := by
    filter_upwards [hg,hD] with n hgn hDn
    simp_rw [abs_of_nonneg (hEn n _)]
    unfold E
    rw [integral_finsetSum _ (fun t ht => (hgn t ht).abs)]
    calc
      _ ≤ ∑ t ∈ A n, (c n + d n * M t) := Finset.sum_le_sum hDn.2
      _ = ((A n).card : ℝ)*c n + d n*(∑ t ∈ A n, M t) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hM.sum_le_tsum (A n) (fun i _ => hMn i)) hDn.1) _
  have hElim : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (𝓝 0) := by
    have h := hc.add (hd.mul_const (∑' t : ℤ, M t))
    rw [zero_mul,add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (fun _ => integral_nonneg fun _ => abs_nonneg _)) hEbd
  exact adf_tendstoInMeasure_zero_of_integral hEint hElim

/-- ECON Theorem 16.20. The absolute empirical tail-tail autocovariance
sum over the growing band vanishes using only the original r-th moment. -/
theorem engleGranger_centered_tail_lag_l1_tendstoInMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r : ℝ} (hr : 2 < r)
    (hMix : Summable (fun h : ℕ => (Ch14.alphaMix P Y h)^(1-2/r)))
    {f : E → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (h0 : (∫ ω, f (Y 0 ω) ∂P) = 0)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop) (L : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n) (hLlim : Tendsto L atTop atTop)
    (hRate : Tendsto (fun n => (q n:ℝ)*(L n)^(2-2*r)) atTop (𝓝 0)) :
    let T (n : ℕ) (t : ℤ) (ω : Ω) := engleGrangerStationaryTail P Y f (L n) (Y t ω)
    TendstoInMeasure P (fun n ω => ∑ h ∈ Finset.Icc (-(q n:ℤ)) (q n:ℤ),
      |engleGrangerLagAverage (T n) (T n) n h.natAbs ω|) atTop (fun _ => 0) := by
  intro T
  let A (n : ℕ) := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let p₀ := ENNReal.ofReal r
  let M (h : ℤ) := (Ch14.alphaMix P Y h.natAbs)^(1-2/r)
  let g (n : ℕ) (h : ℤ) := engleGrangerLagAverage (T n) (T n) n h.natAbs
  let a (n : ℕ) := 2*(L n)^(1-r) * (∫ ω, |f (Y 0 ω)|^r ∂P)
  let K (n : ℕ) := lpNorm (T n 0) p₀ P
  have hM0 (h : ℤ) : 0 ≤ M h := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hM : Summable M := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [M,Int.natAbs_natCast] using hMix
    · simpa only [M,Int.natAbs_neg,Int.natAbs_natCast] using hMix
  have hr1 : 1 < r := by linarith
  have hr2 : (2 : ℝ≥0∞) ≤ p₀ := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hMarks : ∀ᶠ n in atTop,
      ∀ t : ℤ, MemLp (T n t) p₀ P ∧ (∫ ω, |T n t ω| ∂P) ≤ a n ∧
        lpNorm (T n t) p₀ P ≤ K n := by
    filter_upwards [hL] with n hn t
    obtain ⟨_,_,h⟩ := engleGranger_stationary_tail_marks hY hS hf hr1 hF h0 hn.le
    obtain ⟨hP,_,_,_,hNorm,_,hAbs,_⟩ := h t
    refine ⟨hP, ?_, hNorm.le⟩
    rw [show (∫ ω, |T n t ω| ∂P) = (∫ ω, |T n 0 ω| ∂P) from hAbs]
    exact engleGranger_centered_tail_integral_abs_le (hf.comp (hY 0)) hr1 hF hn
  have hInt : ∀ᶠ n in atTop, ∀ h ∈ A n, Integrable (g n h) P := by
    filter_upwards [hMarks] with n hN h _
    exact engleGranger_lag_average_integrable _ _ _ _ (fun t => (hN t).1.mono_exponent hr2)
      (fun t => (hN t).1.mono_exponent hr2)
  have hAbs : ∀ᶠ n in atTop, 0 ≤ 8*K n*K n ∧ ∀ h ∈ A n,
      (∫ ω, |g n h ω| ∂P) ≤ a n*a n+(8*K n*K n)*M h := by
    filter_upwards [hL,hMarks] with n hn hN
    have hK : 0 ≤ K n := lpNorm_nonneg
    have hA : 0 ≤ a n := by
      dsimp [a]
      positivity
    have hT := (engleGranger_stationary_tail_marks hY hS hf hr1 hF h0 hn.le).1
    exact ⟨by positivity,fun h _ =>
      engleGranger_lag_average_abs_tail_le hY _ _ hT hT hr hA hA hK hK
        (fun t => (hN t).1) (fun t => (hN t).1)
        (fun t => (hN t).2.1) (fun t => (hN t).2.1)
        (fun t => (hN t).2.2) (fun t => (hN t).2.2) n h.natAbs⟩
  have hKlim : Tendsto K atTop (𝓝 0) :=
    (engleGranger_centered_tail_lpNorm_tendsto (hf.comp (hY 0)) hr1 hF).comp hLlim
  have hDlim : Tendsto (fun n => 8*K n*K n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hKlim.const_mul 8).mul hKlim
  let C := (2 * ∫ ω, |f (Y 0 ω)|^r ∂P)^2
  have hc : Tendsto (fun n => ((A n).card:ℝ)*(a n*a n)) atTop (𝓝 0) := by
    have hComp := hRate.const_mul (3*C)
    rw [mul_zero] at hComp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hComp ?_ ?_
    · filter_upwards [hL] with n hn
      have hAn : 0 ≤ a n := by dsimp [a]; positivity
      positivity
    filter_upwards [hL,hq.eventually_ge_atTop 1] with n hLn hqn
    have he : a n*a n = C*(L n)^(2-2*r) := by
      dsimp only [a,C]
      rw [show 2-2*r = (1-r)+(1-r) by ring, Real.rpow_add hLn]
      ring
    have hCard : ((A n).card:ℝ) ≤ 3*(q n:ℝ) := by
      rw [engleGranger_lag_band_card]
      have h := (show (1:ℝ) ≤ (q n:ℝ) by exact_mod_cast hqn)
      linarith
    rw [he]
    calc
      _ ≤ (3*(q n:ℝ)) * (C*(L n)^(2-2*r)) :=
        mul_le_mul_of_nonneg_right hCard (by dsimp [C]; positivity)
      _ = _ := by ring
  exact engleGranger_lag_band_l1_tendstoInMeasure_of_lag_weight A g (fun n => a n*a n)
    (fun n => 8*K n*K n) hM hM0 hInt hAbs hc hDlim

end Hansen_METRICS.Ch16


noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem egSplitLagMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B T X : ℤ → Ω → ℝ} {h : ℕ} (hBT : ∀ t ω, X t ω = B t ω + T t ω)
    (hB : ∀ t, MemLp (B t) 2 P) (hT : ∀ t, MemLp (T t) 2 P) :
    (∫ ω, X 0 ω*X (h:ℤ) ω ∂P) =
      (∫ ω, B 0 ω*B (h:ℤ) ω ∂P) + (∫ ω, B 0 ω*T (h:ℤ) ω ∂P) +
      (∫ ω, T 0 ω*B (h:ℤ) ω ∂P) + (∫ ω, T 0 ω*T (h:ℤ) ω ∂P) := by
  have hBB := (hB 0).integrable_mul (hB (h:ℤ))
  have hBT' := (hB 0).integrable_mul (hT (h:ℤ))
  have hTB := (hT 0).integrable_mul (hB (h:ℤ))
  have hTT := (hT 0).integrable_mul (hT (h:ℤ))
  simp_rw [hBT,show ∀ a b c d : ℝ, (a+b)*(c+d) = a*c+a*d+b*c+b*d by intros; ring]
  rw [show (∫ ω, B 0 ω*B (h:ℤ) ω + B 0 ω*T (h:ℤ) ω + T 0 ω*B (h:ℤ) ω +
      T 0 ω*T (h:ℤ) ω ∂P) = (∫ ω, B 0 ω*B (h:ℤ) ω + B 0 ω*T (h:ℤ) ω + T 0 ω*B (h:ℤ) ω ∂P) +
        (∫ ω, T 0 ω*T (h:ℤ) ω ∂P) from integral_add ((hBB.add hBT').add hTB) hTT,
    show (∫ ω, B 0 ω*B (h:ℤ) ω + B 0 ω*T (h:ℤ) ω + T 0 ω*B (h:ℤ) ω ∂P) =
      (∫ ω, B 0 ω*B (h:ℤ) ω + B 0 ω*T (h:ℤ) ω ∂P) +
        (∫ ω, T 0 ω*B (h:ℤ) ω ∂P) from integral_add (hBB.add hBT') hTB,
    show (∫ ω, B 0 ω*B (h:ℤ) ω + B 0 ω*T (h:ℤ) ω ∂P) =
      (∫ ω, B 0 ω*B (h:ℤ) ω ∂P) + (∫ ω, B 0 ω*T (h:ℤ) ω ∂P) from integral_add hBB hBT']

private theorem egSplitLagAverage {Ω : Type*} {B T X : ℤ → Ω → ℝ} {n h : ℕ}
    (hBT : ∀ t ω, X t ω = B t ω + T t ω) (ω : Ω) :
    engleGrangerLagAverage X X n h ω = engleGrangerLagAverage B B n h ω +
      engleGrangerLagAverage B T n h ω + engleGrangerLagAverage T B n h ω +
      engleGrangerLagAverage T T n h ω := by
  simp only [engleGrangerLagAverage,hBT,add_mul,mul_add,Finset.sum_add_distrib]
  ring

private theorem egLagTaperBound (q n h : ℕ) (hn : 0 < n) (hh : h ≤ q) :
    let ρ := (n:ℝ)⁻¹ * (n-h:ℕ)
    0 ≤ ρ ∧ ρ ≤ 1 ∧ |ρ-1| ≤ (q:ℝ)/n := by
  intro ρ
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN : ((n-h:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n h
  have h0 : 0 ≤ ρ := by positivity
  have h1 : ρ ≤ 1 := by
    dsimp [ρ]
    exact (mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hn'.le)).trans_eq (inv_mul_cancel₀ hn'.ne')
  refine ⟨h0,h1,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h1),neg_sub]
  have hRest : n - ((n-h:ℕ):ℝ) ≤ q := by
    exact_mod_cast (show (n:ℤ) - ((n-h:ℕ):ℤ) ≤ (q:ℤ) by omega)
  rw [← inv_mul_cancel₀ hn'.ne', ← mul_sub,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hRest (inv_nonneg.mpr hn'.le)

/-- ECON Theorem 16.20. The sum of absolute sample autocovariance errors
for a centered stationary mark converges to zero over the whole growing
lag band under the original strong-mixing and low-moment assumptions. -/
theorem engleGranger_scalar_lag_l1_consistent {Ω E : Type*}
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
    TendstoInMeasure P (fun n ω => ∑ h ∈ Finset.Icc (-(q n:ℤ)) (q n:ℤ),
      |engleGrangerLagAverage X X n h.natAbs ω-Γ h.natAbs|) atTop (fun _ => 0) := by
  intro X Γ
  obtain ⟨κ,_,_,hL0,hRateB,hRateT⟩ := engleGranger_truncation_rates q hr hRate
  let L (n : ℕ) := (n:ℝ)^κ
  let p := ENNReal.ofReal r
  let T (n : ℕ) := engleGrangerStationaryTail P Y f (L n)
  let B (n : ℕ) (x : E) := f x - T n x
  let X' (F : E → ℝ) (t : ℤ) (ω : Ω) := F (Y t ω)
  let K₀ := lpNorm (X 0) p P
  let K := K₀+1
  let k (n : ℕ) := lpNorm (X' (T n) 0) p P
  let M (h : ℤ) := (Ch14.alphaMix P Y h.natAbs)^(1-2/r)
  let W : ℝ := ∑' h : ℤ, M h
  have hM0 (h : ℤ) : 0 ≤ M h := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _
  have hM : Summable M := by
    apply Summable.of_nat_of_neg
    · simpa only [M,Int.natAbs_natCast] using hMix
    · simpa only [M,Int.natAbs_neg,Int.natAbs_natCast] using hMix
  have hW : 0 ≤ W := tsum_nonneg hM0
  have hr1 : 1 < r := by linarith
  have hp1 : (1:ℝ≥0∞) ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr1.le
  have hp2 : (2:ℝ≥0∞) ≤ p := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hK₀ : 0 ≤ K₀ := lpNorm_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : ∀ n, 0 ≤ L n := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCut (n : ℕ) := engleGranger_stationary_tail_marks hY hS hf hr1 hF h0 (hL n)
  have hRaw (t : ℤ) : MemLp (X t) p P ∧ lpNorm (X t) p P = K₀ ∧
      (∫ ω, X t ω ∂P) = 0 := by
    have h := (Ch14.strictlyStationary_identDistrib hY hS t).comp hf
    refine ⟨h.memLp_iff.mpr hF,?_,h.integral_eq.trans h0⟩
    change lpNorm (f ∘ Y t) p P = lpNorm (f ∘ Y 0) p P
    simp only [← toReal_eLpNorm,h.eLpNorm_eq]
  have hklim : Tendsto k atTop (𝓝 0) :=
    (engleGranger_centered_tail_lpNorm_tendsto (hf.comp (hY 0)) hr1 hF).comp hL0
  have hKsmall : ∀ᶠ n in atTop, k n ≤ 1 :=
    (hklim.eventually (Iio_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  have hBnorm : ∀ᶠ n in atTop, ∀ t : ℤ, lpNorm (X' (B n) t) p P ≤ K := by
    filter_upwards [hKsmall] with n hn t
    obtain ⟨hTp,_,_,_,hTnorm,_,_,_⟩ := (hCut n).2.2 t
    have h := lpNorm_sub_le ((hRaw t).1) (g := X' (T n) t) hp1
    refine h.trans ?_
    rw [(hRaw t).2.1,show lpNorm (X' (T n) t) p P = k n from hTnorm]
    exact add_le_add_right hn K₀
  let A (n : ℕ) := Finset.Icc (-(q n:ℤ)) (q n:ℤ)
  let b (n : ℕ) := 2*L n*√((16*K^2+64*K^4)*W)/√(n:ℝ)
  let a (n : ℕ) := 2*(L n)^(1-r) * (∫ ω, |f (Y 0 ω)|^r ∂P)
  let c (n : ℕ) := 3*b n+a n*a n
  let d (n : ℕ) := 16*k n*k n+8*K₀*K₀*((q n:ℝ)/n)
  let G (n : ℕ) (h : ℤ) (ω : Ω) := engleGrangerLagAverage X X n h.natAbs ω-Γ h.natAbs
  have hInt : ∀ᶠ n in atTop, ∀ h ∈ A n, Integrable (G n h) P := by
    exact Eventually.of_forall fun n h _ =>
      (engleGranger_lag_average_integrable X X n h.natAbs (fun t => (hRaw t).1.mono_exponent hp2)
        (fun t => (hRaw t).1.mono_exponent hp2)).sub (integrable_const _)
  have hBounds : ∀ᶠ n in atTop, 0 ≤ d n ∧ ∀ h ∈ A n,
      (∫ ω, |G n h ω| ∂P) ≤ c n+d n*M h := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hL0.eventually_ge_atTop 1,hKsmall,hBnorm] with n hn hLn hk hKn
    have hk0 : 0 ≤ k n := lpNorm_nonneg
    have hBmeas : Measurable (B n) := (hCut n).2.1
    have hTmeas : Measurable (T n) := (hCut n).1
    have hL' : 1 ≤ 2*L n := by linarith
    have hT (t : ℤ) := (hCut n).2.2 t
    have hTp (t : ℤ) : MemLp (X' (T n) t) p P := (hT t).1
    have hBp (t : ℤ) : MemLp (X' (B n) t) p P := (hT t).2.1
    have hTN (t : ℤ) : lpNorm (X' (T n) t) p P = k n := (hT t).2.2.2.2.1
    have hTL (t : ℤ) : lpNorm (X' (T n) t) p P ≤ K := by
      rw [hTN]
      dsimp [K]
      linarith
    have hBz (t : ℤ) : (∫ ω, X' (B n) t ω ∂P) = 0 := (hT t).2.2.2.1
    have hTz (t : ℤ) : (∫ ω, X' (T n) t ω ∂P) = 0 := (hT t).2.2.1
    have hBB (t : ℤ) (ω : Ω) : |X' (B n) t ω| ≤ 2*L n := (hT t).2.2.2.2.2.2.2 (Y t ω)
    have hTail1 (t : ℤ) : (∫ ω, |X' (T n) t ω| ∂P) ≤ a n := by
      have hEq := (hT t).2.2.2.2.2.2.1
      rw [hEq]
      exact engleGranger_centered_tail_integral_abs_le (hf.comp (hY 0)) hr1 hF (by linarith)
    have ha : 0 ≤ a n := by dsimp [a]; positivity
    refine ⟨by dsimp [d]; positivity,?_⟩
    intro h hh
    have hq' : h.natAbs ≤ q n := by
      simp only [A,Finset.mem_Icc] at hh
      omega
    let j := h.natAbs
    let ρ := (n:ℝ)⁻¹*(n-j:ℕ)
    have ⟨hρ0,hρ1,hρdiff⟩ := egLagTaperBound (q n) n j hn hq'
    let γ (F H : E → ℝ) := ∫ ω, X' F 0 ω*X' H (j:ℤ) ω ∂P
    let C (F H : E → ℝ) (ω : Ω) := engleGrangerLagAverage (X' F) (X' H) n j ω-ρ*γ F H
    let Eₜ (ω : Ω) := engleGrangerLagAverage (X' (T n)) (X' (T n)) n j ω
    have hSbb : (∫ ω, |C (B n) (B n) ω| ∂P) ≤ b n :=
      engleGranger_mixed_lag_average_abs_le hY hS hr hK hL' hMix _ _ hBmeas hBmeas hBz hBz
        (Or.inl hBB) hBp hBp hKn hKn hn j
    have hSbt : (∫ ω, |C (B n) (T n) ω| ∂P) ≤ b n :=
      engleGranger_mixed_lag_average_abs_le hY hS hr hK hL' hMix _ _ hBmeas hTmeas hBz hTz
        (Or.inl hBB) hBp hTp hKn hTL hn j
    have hStb : (∫ ω, |C (T n) (B n) ω| ∂P) ≤ b n :=
      engleGranger_mixed_lag_average_abs_le hY hS hr hK hL' hMix _ _ hTmeas hBmeas hTz hBz
        (Or.inr hBB) hTp hBp hTL hKn hn j
    have hStt : (∫ ω, |Eₜ ω| ∂P) ≤ a n*a n+8*k n*k n*M h :=
      engleGranger_lag_average_abs_tail_le hY _ _ hTmeas hTmeas hr ha ha hk0 hk0 hTp hTp hTail1 hTail1
        (fun t => (hTN t).le) (fun t => (hTN t).le) n j
    have hPopT : |γ (T n) (T n)| ≤ 8*k n*k n*M h := by
      have h' := engleGranger_abs_centered_lag_moment_le hY hTmeas hTmeas hr (hTp 0) (hTp (j:ℤ)) (hTz 0)
      rw [hTN,hTN] at h'
      exact h'
    have hPop : |Γ j| ≤ 8*K₀*K₀*M h := by
      have h' := engleGranger_abs_centered_lag_moment_le hY hf hf hr hF (hRaw (j:ℤ)).1 h0
      rw [(hRaw (j:ℤ)).2.1] at h'
      exact h'
    let D := (ρ-1)*Γ j-ρ*γ (T n) (T n)
    have hD : |D| ≤ 8*K₀*K₀*((q n:ℝ)/n)*M h+8*k n*k n*M h := calc
      _ ≤ |ρ-1| * |Γ j| + ρ * |γ (T n) (T n)| := by
        dsimp only [D]
        rw [sub_eq_add_neg]
        have hPos : |ρ| = ρ := abs_of_nonneg hρ0
        simpa only [abs_neg,abs_mul,hPos] using
          abs_add_le ((ρ-1)*Γ j) (-(ρ*γ (T n) (T n)))
      _ ≤ (((q n:ℝ)/n)*(8*K₀*K₀*M h))+1*(8*k n*k n*M h) :=
        add_le_add (mul_le_mul hρdiff hPop (abs_nonneg _) (by positivity))
          (mul_le_mul hρ1 hPopT (abs_nonneg _) zero_le_one)
      _ = _ := by ring
    have hbt (t : ℤ) (ω : Ω) : X t ω = X' (B n) t ω+X' (T n) t ω := by dsimp [X',X,B]; ring
    have hXg := egSplitLagMoment (h := j) hbt (fun t => (hBp t).mono_exponent hp2)
      (fun t => (hTp t).mono_exponent hp2)
    have hXg' : Γ j = γ (B n) (B n)+γ (B n) (T n)+γ (T n) (B n)+γ (T n) (T n) := hXg
    have hG (ω : Ω) : G n h ω = C (B n) (B n) ω+C (B n) (T n) ω+C (T n) (B n) ω+Eₜ ω+D := by
      change engleGrangerLagAverage X X n j ω-Γ j = _
      rw [egSplitLagAverage hbt]
      dsimp only [C,Eₜ,D]
      rw [hXg']
      ring
    have hCi {F H : E → ℝ} (hF : ∀ t, MemLp (X' F t) p P) (hH : ∀ t, MemLp (X' H t) p P) :
        Integrable (fun ω => |C F H ω|) P :=
      ((engleGranger_lag_average_integrable _ _ _ _ (fun t => (hF t).mono_exponent hp2)
        (fun t => (hH t).mono_exponent hp2)).sub (integrable_const _)).abs
    have hEi : Integrable (fun ω => |Eₜ ω|) P :=
      (engleGranger_lag_average_integrable _ _ _ _ (fun t => (hTp t).mono_exponent hp2)
        (fun t => (hTp t).mono_exponent hp2)).abs
    have hi₁ := hCi hBp hBp
    have hi₂ := hCi hBp hTp
    have hi₃ := hCi hTp hBp
    have hi₄ := ((hi₁.add hi₂).add hi₃).add hEi
    have hAbs (ω : Ω) : |G n h ω| ≤ |C (B n) (B n) ω|+|C (B n) (T n) ω| +
        |C (T n) (B n) ω|+|Eₜ ω|+|D| := by
      rw [hG]
      apply (abs_add_le _ _).trans (add_le_add_left ?_ _)
      apply (abs_add_le _ _).trans (add_le_add_left ?_ _)
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have h' := integral_mono ((engleGranger_lag_average_integrable X X n j
      (fun t => (hRaw t).1.mono_exponent hp2) (fun t => (hRaw t).1.mono_exponent hp2)).sub
      (integrable_const (Γ j))).abs (hi₄.add (integrable_const |D|)) hAbs
    simp only [integral_add' hi₄ (integrable_const |D|),integral_add' ((hi₁.add hi₂).add hi₃) hEi,
      integral_add' (hi₁.add hi₂) hi₃,integral_add' hi₁ hi₂,integral_const] at h'
    simp only [probReal_univ,one_smul] at h'
    exact h'.trans (by dsimp [c,d]; linarith only [hSbb,hSbt,hStb,hStt,hD])
  have hq0 := engleGranger_order_div_tendsto q hq hRate
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,mul_zero,zero_add] using ((hklim.const_mul 16).mul hklim).add (hq0.const_mul (8*K₀*K₀))
  have hLimits : Tendsto (fun n => ((A n).card:ℝ)*c n) atTop (𝓝 0) := by
    let C₁ := 2*√((16*K^2+64*K^4)*W)
    let C₂ := (2*(∫ ω, |f (Y 0 ω)|^r ∂P))^2
    have hh := (hRateB.const_mul (9*C₁)).add (hRateT.const_mul (3*C₂))
    simp only [mul_zero,add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · exact Eventually.of_forall fun n => by dsimp [c,b,a]; positivity
    · filter_upwards [hL0.eventually_ge_atTop 1,hq.eventually_ge_atTop 1] with n hLn hqn
      have hp : 0 < L n := by linarith
      have hCard : ((A n).card:ℝ) ≤ 3*(q n:ℝ) := by
        rw [engleGranger_lag_band_card]
        have h' : 1 ≤ (q n:ℝ) := by exact_mod_cast hqn
        linarith
      have he : a n*a n = C₂*(L n)^(2-2*r) := by
        dsimp only [a,C₂]
        rw [show 2-2*r = (1-r)+(1-r) by ring,Real.rpow_add hp]
        ring
      have hc : 0 ≤ c n := by dsimp [c,b,a]; positivity
      refine (mul_le_mul_of_nonneg_right hCard hc).trans_eq ?_
      dsimp only [c]
      rw [he]
      dsimp only [b,C₁,L]
      ring
  exact engleGranger_lag_band_l1_tendstoInMeasure_of_lag_weight A G c d hM hM0 hInt hBounds hLimits hd

end Hansen_METRICS.Ch16
