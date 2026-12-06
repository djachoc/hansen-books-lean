import Hansen_METRICS.Ch14.NeweyWestScores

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
def engleGrangerTruncatedCovarianceWeight {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℤ → Ω → E) (r : ℝ) (t : ℤ) : ℝ :=
  (Ch14.alphaMix P Y t.natAbs)^(1-2/r)

private theorem gramMixWeight_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℤ → Ω → E) (r : ℝ) (t : ℤ) :
    0 ≤ engleGrangerTruncatedCovarianceWeight P Y r t := Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _

private theorem gramMixWeight_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℤ → Ω → E) {r : ℝ} (hr : 2 < r) (t : ℤ) :
    engleGrangerTruncatedCovarianceWeight P Y r t ≤ 1 := by
  apply Real.rpow_le_one (Ch14.alphaMix_nonneg _ _ _) (Ch14.NeweyWestAux.alphaMix_le_one _ _ _)
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < r)).2 hr.le)

private theorem gram_davydov_bound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    {s t : ℤ} (hst : s ≤ t) {r : ℝ} (hr : 2 < r) {F G : Ω → ℝ}
    (hF : Measurable[Ch14.pastSigma Y s] F) (hG : Measurable[Ch14.futureSigma Y t] G)
    {M N : ℝ} (hM : 0 ≤ M) (_hN : 0 ≤ N)
    (hFp : MemLp F (ENNReal.ofReal r) P) (hGp : MemLp G (ENNReal.ofReal r) P)
    (hFn : lpNorm F (ENNReal.ofReal r) P ≤ M) (hGn : lpNorm G (ENNReal.ofReal r) P ≤ N) :
    |cov[F,G; P]| ≤ 8*M*N*engleGrangerTruncatedCovarianceWeight P Y r (t-s) := by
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

section ShortMemory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}

/-- ECON Theorem 16.20. The covariance of two bounded lag products is
controlled by shifted summable mixing weights. The bound grows as the
square of the truncation cutoff at fixed marginal `L^r` norms. -/
theorem engleGranger_truncated_lagProduct_cov_le_forward
    (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K L : ℝ} (hr : 2 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ t, (∫ ω, f (Y t ω) ∂P) = 0) (hg0 : ∀ t, (∫ ω, g (Y t ω) ∂P) = 0)
    (hfB : ∀ t ω, |f (Y t ω)| ≤ L) (hgB : ∀ t ω, |g (Y t ω)| ≤ L)
    (hfP : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hgP : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hfN : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgN : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (h : ℕ) (x y : ℤ) (hxy : x ≤ y) :
    cov[fun ω => f (Y x ω)*g (Y (x+h) ω), fun ω => f (Y y ω)*g (Y (y+h) ω); P] ≤
      8*(L*K)^2*engleGrangerTruncatedCovarianceWeight P Y r (y-x-h) + 64*K^4*engleGrangerTruncatedCovarianceWeight P Y r (y-x) := by
  let φ (t : ℤ) (ω : Ω) := f (Y t ω)
  let ψ (t : ℤ) (ω : Ω) := g (Y t ω)
  let k (t : ℤ) := engleGrangerTruncatedCovarianceWeight P Y r t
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
  have hD := hProd (hg.comp (hY (x+h))) (hgB (x+h)) (hgP (y+h)) (hgN (y+h))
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
      _ = 8*(L*K)^2*engleGrangerTruncatedCovarianceWeight P Y r (y-x-h) := by
        rw [show y-(x+(h:ℤ)) = y-x-h by ring]
        ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) (gramMixWeight_nonneg _ _ _ _))
  · have hCP : Measurable[Ch14.pastSigma Y y] C := (hfp hxy).mul (hfp le_rfl)
    have hDF : Measurable[Ch14.futureSigma Y (x+h)] D :=
      (hgf le_rfl).mul (hgf (by omega))
    have hMixCD := gram_davydov_bound hY (show y ≤ x+(h:ℤ) by omega) hr
      hCP hDF hLK hLK hC.1 hD.1 hC.2 hD.2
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
    have hCovEq := covariance_eq_sub (hC.1.mono_exponent hr2) (hD.1.mono_exponent hr2)
    change cov[C,D; P] = (∫ ω, C ω*D ω ∂P) - (∫ ω, C ω ∂P)*(∫ ω, D ω ∂P) at hCovEq
    change (∫ ω, A ω*B ω ∂P) - (∫ ω, A ω ∂P)*(∫ ω, B ω ∂P) ≤ _
    rw [hPair,← hMean]
    have hMix : |cov[C,D; P]| ≤ 8*(L*K)^2*k (y-x-h) := by
      have he (z : ℤ) : k (-z) = k z := by simp [k,engleGrangerTruncatedCovarianceWeight,Int.natAbs_neg]
      have hE : x+(h:ℤ)-y = -(y-x-h) := by ring
      rw [hE, show engleGrangerTruncatedCovarianceWeight P Y r (-(y-x-h)) = k (y-x-h) from he _] at hMixCD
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
theorem engleGranger_truncated_lagProduct_sum_sq_le
    (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r K L : ℝ} (hr : 2 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hMix : Summable (fun d : ℕ => (Ch14.alphaMix P Y d)^(1-2/r)))
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ t, (∫ ω, f (Y t ω) ∂P) = 0) (hg0 : ∀ t, (∫ ω, g (Y t ω) ∂P) = 0)
    (hfB : ∀ t ω, |f (Y t ω)| ≤ L) (hgB : ∀ t ω, |g (Y t ω)| ≤ L)
    (hfP : ∀ t, MemLp (fun ω => f (Y t ω)) (ENNReal.ofReal r) P)
    (hgP : ∀ t, MemLp (fun ω => g (Y t ω)) (ENNReal.ofReal r) P)
    (hfN : ∀ t, lpNorm (fun ω => f (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (hgN : ∀ t, lpNorm (fun ω => g (Y t ω)) (ENNReal.ofReal r) P ≤ K)
    (h : ℕ) (e : ℤ) (s : Finset ℕ) :
    let m := ∫ ω, f (Y 0 ω)*g (Y (h:ℤ) ω) ∂P
    (∫ ω, (∑ i ∈ s, (f (Y ((i:ℤ)+e) ω)*g (Y ((i:ℤ)+e+h) ω)-m))^2 ∂P) ≤
      s.card * ((16*(L*K)^2 + 64*K^4) * ∑' k : ℤ, engleGrangerTruncatedCovarianceWeight P Y r k) := by
  intro m
  let Z (i : ℕ) (ω : Ω) := f (Y ((i:ℤ)+e) ω)*g (Y ((i:ℤ)+e+h) ω)
  let A := engleGrangerTruncatedCovarianceWeight P Y r
  let a := 8*(L*K)^2
  let b := 64*K^4
  let M (d : ℤ) := a * (A (d-h) + A (d+h)) + b*A d
  have hA : Summable A := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [A, engleGrangerTruncatedCovarianceWeight, Int.natAbs_natCast] using hMix
    · simpa only [A, engleGrangerTruncatedCovarianceWeight, Int.natAbs_neg, Int.natAbs_natCast] using hMix
  have hS₁ : Summable (fun d : ℤ => A (d-(h:ℤ))) := hA.comp_injective sub_left_injective
  have hS₂ : Summable (fun d : ℤ => A (d+(h:ℤ))) := hA.comp_injective (add_left_injective _)
  have hM : Summable M := ((hS₁.add hS₂).mul_left a).add (hA.mul_left b)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA0 : ∀ d, 0 ≤ A d := gramMixWeight_nonneg _ _ _
  have hM0 (d : ℤ) : 0 ≤ M d := add_nonneg (mul_nonneg ha (add_nonneg (hA0 _) (hA0 _)))
    (mul_nonneg hb (hA0 _))
  have hEven (d : ℤ) : A (-d) = A d := by simp [A,engleGrangerTruncatedCovarianceWeight]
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
      have hF := engleGranger_truncated_lagProduct_cov_le_forward hY hS hr hK hL f g hf hg hf0 hg0
        hfB hgB hfP hgP hfN hgN h ((i:ℤ)+e) ((j:ℤ)+e) hs
      have he : ((j:ℤ)+e)-((i:ℤ)+e) = (j:ℤ)-i := by ring
      rw [he] at hF
      exact hF.trans (by dsimp [M,a,b,A]; nlinarith only [mul_nonneg ha (hA0 ((j:ℤ)-i+h))])
    · have hs : (j:ℤ)+e ≤ (i:ℤ)+e := by omega
      have hF := engleGranger_truncated_lagProduct_cov_le_forward hY hS hr hK hL f g hf hg hf0 hg0
        hfB hgB hfP hgP hfN hgN h ((j:ℤ)+e) ((i:ℤ)+e) hs
      have he₁ : ((i:ℤ)+e)-((j:ℤ)+e)-h = -((j:ℤ)-i+h) := by ring
      have he₂ : ((i:ℤ)+e)-((j:ℤ)+e) = -((j:ℤ)-i) := by ring
      rw [he₁,he₂,show engleGrangerTruncatedCovarianceWeight P Y r (-((j:ℤ)-i+h)) = A ((j:ℤ)-i+h) from hEven _,
        show engleGrangerTruncatedCovarianceWeight P Y r (-((j:ℤ)-i)) = A ((j:ℤ)-i) from hEven _] at hF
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
