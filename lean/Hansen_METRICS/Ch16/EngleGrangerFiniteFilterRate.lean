import Hansen_METRICS.Ch16.EngleGrangerPopulationPredictorLimit
import Hansen_METRICS.Ch16.EngleGrangerFiniteFilterReadout
import Hansen_METRICS.Ch16.EngleGrangerFiniteFilterCovariance
import Hansen_METRICS.Ch16.ADFProbabilityTools

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem egFiniteFilter_all_abs {q : ℕ} (a : Fin q → ℝ) :
    (∑' j : ℤ, |engleGrangerBilateralFiniteFilter a j|) = 1+∑ i : Fin q, |a i| := by
  simpa only [mul_one,abs_one] using
    (engleGranger_bilateral_finite_filter_sum a (fun _ => 1)).2.2

private theorem egFiniteFilter_tail_abs {q : ℕ} (a : Fin q → ℝ) (K : ℕ) :
    (∑' j : ℤ, if (K:ℤ) < j then |engleGrangerBilateralFiniteFilter a j| else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin q => K ≤ i.val), |a i| := by
  let g (j : ℤ) : ℝ := if (K:ℤ) < j then 1 else 0
  have he : (fun j : ℤ => if (K:ℤ) < j then |engleGrangerBilateralFiniteFilter a j| else 0) =
      (fun j : ℤ => |engleGrangerBilateralFiniteFilter a j * g j|) := by
    funext j
    by_cases h : (K:ℤ) < j <;> simp [g,h]
  rw [he,(engleGranger_bilateral_finite_filter_sum a g).2.2]
  have hg0 : g 0 = 0 := by simp [g,not_lt_of_ge (Nat.cast_nonneg K : (0:ℤ) ≤ K)]
  rw [hg0,abs_zero,zero_add,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ((K:ℤ) < (i.val:ℤ)+1) ↔ K ≤ i.val := by omega
  by_cases h : K ≤ i.val <;> simp [g,hi,h]

private theorem egFiniteFilter_covariance_tail_weighted {γ : ℤ → ℝ}
    (hγ : Summable (fun j : ℤ => |γ j|)) (hW : Summable (fun j : ℤ => |(j:ℝ)*γ j|))
    (s : ℕ) :
    (∑' k : ℕ, |γ ((k:ℤ)+1+s)|) ≤ ((s:ℝ)+1)⁻¹*(∑' j : ℤ, |(j:ℝ)*γ j|) := by
  let e (k : ℕ) := (k:ℤ)+1+s
  have he : Function.Injective e := by
    intro i j h
    change (i:ℤ)+1+s = (j:ℤ)+1+s at h
    omega
  have h0 : Summable (fun k : ℕ => |γ (e k)|) := hγ.comp_injective he
  have h1 : Summable (fun k : ℕ => |(e k:ℝ)*γ (e k)|) := hW.comp_injective he
  have hc : 0 < (s:ℝ)+1 := by positivity
  change (∑' k : ℕ, |γ (e k)|) ≤ _
  calc
    _ ≤ ∑' k : ℕ, ((s:ℝ)+1)⁻¹ * |(e k:ℝ)*γ (e k)| := by
      apply h0.tsum_le_tsum _ (h1.mul_left _)
      intro k
      have hek : (s:ℝ)+1 ≤ (e k:ℝ) := by dsimp [e]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [abs_mul,abs_of_nonneg ((by positivity : 0 ≤ (s:ℝ)+1).trans hek),← mul_assoc]
      apply le_mul_of_one_le_left (abs_nonneg _)
      exact (le_inv_mul_iff₀ hc).2 (by simpa only [mul_one] using hek)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hW (fun _ => abs_nonneg _) he) (by positivity)

private theorem egFiniteFilter_covariance_positive_le {γ : ℤ → ℝ}
    (hγ : Summable (fun j : ℤ => |γ j|)) :
    (∑' k : ℕ, |γ ((k:ℤ)+1)|) ≤ ∑' j : ℤ, |γ j| := by
  convert (tsum_comp_le_tsum_of_inj hγ (fun _ => abs_nonneg _)
    (i := fun k : ℕ => (k:ℤ)+1) (by intro i j h; change (i:ℤ)+1 = (j:ℤ)+1 at h; omega)) using 1
  rfl

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.20. Bounded directional weighted moments and an
increasing lag order imply negligibility of the finite
predictor's unexplained positive-lag cross covariances. -/
theorem engleGranger_finite_filter_covariance_tail_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (γ : ℕ → Ω → ℤ → ℝ) (a : (n : ℕ) → Ω → Fin (q n) → ℝ)
    (C M : ℕ → Ω → ℝ) (hC : ADFBoundedInProb P C) (hM : ADFBoundedInProb P M)
    (_hC₀ : ∀ n ω, 0 ≤ C n ω) (hM₀ : ∀ n ω, 0 ≤ M n ω)
    (hγ : ∀ n ω, Summable (fun h : ℤ => |γ n ω h|))
    (hWeight : ∀ n ω, Summable (fun h : ℤ => |(h:ℝ)*γ n ω h|))
    (hΓ₀ : ∀ n ω, (∑' h : ℤ, |γ n ω h|) ≤ C n ω)
    (hΓ₁ : ∀ n ω, (∑' h : ℤ, |(h:ℝ)*γ n ω h|) ≤ C n ω)
    (hPred : ∀ n ω (h : ℤ), 0 < h → h ≤ (q n:ℤ) →
      (∑' j : ℤ, engleGrangerBilateralFiniteFilter (a n ω) j*γ n ω (h-j)) = 0)
    (hA : ∀ n ω, ∑ j : Fin (q n), (((j.val:ℝ)+1)*a n ω j)^2 ≤ (M n ω)^2) :
    TendstoInMeasure P (fun n ω =>
      ∑' k : ℕ, |∑' j : ℤ, engleGrangerBilateralFiniteFilter (a n ω) j*γ n ω ((k:ℤ)+1-j)|)
      atTop (fun _ => 0) := by
  let K (n : ℕ) := q n/2
  let Q (n : ℕ) := q n-K n
  have hKle (n : ℕ) : K n ≤ q n := Nat.div_le_self _ _
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hq.eventually_ge_atTop (2*N)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).2 (by omega)
  have hQ : Tendsto Q atTop atTop := tendsto_atTop_mono (fun n => by
    dsimp [Q,K]
    omega) hK
  let L (n : ℕ) (ω : Ω) := 1+M n ω*engleGrangerPredictorTailDecay 0
  let D (n : ℕ) := ((Q n:ℝ)+1)⁻¹
  let B (n : ℕ) := engleGrangerPredictorTailDecay (K n)
  have hL : ADFBoundedInProb P L := (adf_boundedInProb_const 1).add (hM.mul (adf_boundedInProb_const _))
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D,← Nat.cast_succ,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hQ)))
  have hB : Tendsto B atTop (𝓝 0) := engleGranger_predictor_tail_decay_tendsto.comp hK
  have hDet (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) :
      TendstoInMeasure P (fun n (_ : Ω) => d n) atTop (fun _ => 0) := by
    rw [adf_tendstoInMeasure_zero_iff]
    intro ε hε η hη
    filter_upwards [Metric.tendsto_nhds.mp hd ε hε] with n hn
    rw [Real.dist_eq,sub_zero] at hn
    have he : {ω : Ω | ε ≤ |d n|} = ∅ := by ext ω; simp [hn.not_ge]
    rw [he,measure_empty]
    exact bot_le
  have h1 := adf_tendstoInMeasure_zero_mul (hL.mul hC) (hDet D hD)
  have h2 := adf_tendstoInMeasure_zero_mul (hM.mul hC) (hDet B hB)
  apply adf_tendstoInMeasure_zero_of_abs_le (adf_tendstoInMeasure_zero_add h1 h2)
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  let f := engleGrangerBilateralFiniteFilter (a n ω)
  have hf : Summable (fun j : ℤ => |f j|) := by
    simpa only [f,mul_one] using (engleGranger_bilateral_finite_filter_sum (a n ω) (fun _ => 1)).1
  have hTail := engleGranger_finite_filter_covariance_tail_bound (q := q n) (K := K n)
    (hKle n) hf (hγ n ω) (fun j hj => engleGranger_bilateral_finite_filter_neg _ hj)
    (fun j hj => engleGranger_bilateral_finite_filter_tail _ hj) (hPred n ω)
  have hFull : (∑' j : ℤ, |f j|) ≤ L n ω := by
    rw [egFiniteFilter_all_abs]
    apply add_le_add (le_refl 1)
    simpa only [Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)] using
      engleGranger_weighted_predictor_l1_tails_explicit (hM₀ n ω) (q n) 0 (a n ω) (hA n ω)
  have hCoeff : (∑' j : ℤ, if (K n:ℤ) < j then |f j| else 0) ≤ M n ω*B n := by
    rw [egFiniteFilter_tail_abs]
    exact engleGranger_weighted_predictor_l1_tails_explicit (hM₀ n ω) (q n) (K n) (a n ω) (hA n ω)
  have hCov : (∑' k : ℕ, |γ n ω ((k:ℤ)+1+((q n:ℤ)-K n))|) ≤ D n*C n ω := by
    rw [← Int.ofNat_sub (hKle n)]
    exact (egFiniteFilter_covariance_tail_weighted (hγ n ω) (hWeight n ω) (Q n)).trans
      (mul_le_mul_of_nonneg_left (hΓ₁ n ω) (by positivity))
  have hCov₀ := (egFiniteFilter_covariance_positive_le (hγ n ω)).trans (hΓ₀ n ω)
  have hCap : L n ω ≥ 0 := add_nonneg zero_le_one (mul_nonneg (hM₀ n ω) (engleGranger_predictor_tail_decay_nonneg 0))
  have hCoeffCap : 0 ≤ M n ω*B n := mul_nonneg (hM₀ n ω) (engleGranger_predictor_tail_decay_nonneg _)
  rw [abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
  calc
    _ ≤ _ := hTail
    _ ≤ (L n ω)*(D n*C n ω)+(M n ω*B n)*C n ω := add_le_add
      (mul_le_mul hFull hCov (tsum_nonneg fun _ => abs_nonneg _) hCap)
      (mul_le_mul hCoeff hCov₀ (tsum_nonneg fun _ => abs_nonneg _) hCoeffCap)
    _ ≤ |(L n ω*C n ω)*D n+(M n ω*C n ω)*B n| := by
      convert le_abs_self ((L n ω*C n ω)*D n+(M n ω*C n ω)*B n) using 1; ring

end Hansen_METRICS.Ch16
