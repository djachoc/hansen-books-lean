import Hansen_METRICS.Ch16.ADFLagCross
import Hansen_METRICS.Ch16.JohansenLinearInnovations

/-! Square-root normalized affine score weights for stationary states. -/

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The finite affine-weighted summation-by-parts identity. -/
theorem johansen_affine_weighted_difference_sum (a b : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a+b*(i:ℝ))*(v (i+1)-v i)) =
      (a+b*(n:ℝ))*v n-a*v 0-b*(∑ i ∈ range n, v (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i : ℕ => (a+b*(i:ℝ))*(v (i+1)-v i)),ih,
      sum_range_succ (fun i : ℕ => v (i+1)),Nat.cast_succ]
    ring

private theorem johansen_invSqrt_sq (n : ℕ) :
    ((Real.sqrt (n:ℝ))⁻¹)^2 = (n:ℝ)⁻¹ := by
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem johansen_invSqrt_le_one {n : ℕ} (hn : 0 < n) :
    |(Real.sqrt (n:ℝ))⁻¹| ≤ 1 := by
  have h : (1:ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ h

/-- ECON Theorem 16.22. A normalized affine-weighted scalar innovation sum is bounded in
probability under the stationary ergodic MDS second-moment hypotheses. -/
theorem johansen_affine_innovation_sum_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (s : ℤ) (a b : ℝ) :
    ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ i ∈ range n, (a + b*((i:ℝ)/(n:ℝ)))*e (s+i) ω) := by
  let κ (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  have hOne : ∀ᶠ n in atTop, (κ n)^2 * ∑ i ∈ range n, ((fun _ : ℕ => (1:ℝ)) i)^2 ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [κ,johansen_invSqrt_sq,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [inv_mul_cancel₀ hn']
  have hTwo : ∀ᶠ n in atTop, (κ n*(n:ℝ)⁻¹)^2*∑ i ∈ range n, (i:ℝ)^2 ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ i ∈ range n, (i:ℝ)^2 ≤ (n:ℝ)^3 := by
      calc
        _ ≤ ∑ _ ∈ range n, (n:ℝ)^2 :=
          sum_le_sum fun i hi => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_range.mp hi).le) _
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    calc
      _ ≤ (κ n*(n:ℝ)⁻¹)^2*(n:ℝ)^3 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = 1 := by
        rw [mul_pow,johansen_invSqrt_sq]
        field_simp [hn'.ne']
  have h₁ := adf_boundedInProb_weighted_innovation hM s id κ (fun _ => 1) hOne
  have h₂ := adf_boundedInProb_weighted_innovation hM s id (fun n => κ n*(n:ℝ)⁻¹)
    (fun i => (i:ℝ)) hTwo
  apply ((h₁.const_mul a).add (h₂.const_mul b)).mono
  refine .of_forall fun n => .of_forall fun ω => le_of_eq ?_
  apply congrArg abs
  have hSum : (∑ i ∈ range n, (a+b*((i:ℝ)/(n:ℝ)))*e (s+i) ω) =
      a*(∑ i ∈ range n, e (s+i) ω)+(b/(n:ℝ))*(∑ i ∈ range n, (i:ℝ)*e (s+i) ω) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hSum]
  simp only [id,one_mul,div_eq_mul_inv]
  ring

private theorem johansen_average_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (v : ℕ → Ω → ℝ) (hV : ∀ i, MemLp (v i) 2 P)
    {M : ℝ} (hM : ∀ i, ∫ ω, (v i ω)^2 ∂P ≤ M) {n : ℕ} (hn : 0 < n) :
    (∫ ω, ((n:ℝ)⁻¹*∑ i ∈ range n, v (i+1) ω)^2 ∂P) ≤ M := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hBound (ω : Ω) : ((n:ℝ)⁻¹*∑ i ∈ range n, v (i+1) ω)^2 ≤
      (n:ℝ)⁻¹*∑ i ∈ range n, (v (i+1) ω)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => v (i+1) ω)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    calc
      _ = ((n:ℝ)⁻¹)^2 * (∑ i ∈ range n, v (i+1) ω)^2 := by rw [mul_pow]
      _ ≤ ((n:ℝ)⁻¹)^2 * ((n:ℝ)*∑ i ∈ range n, (v (i+1) ω)^2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by field_simp [hn'.ne']
  refine (integral_mono (((memLp_finsetSum _ fun i _ => hV (i+1)).const_mul _).integrable_sq)
    ((integrable_finsetSum _ fun i _ => (hV (i+1)).integrable_sq).const_mul _) hBound).trans ?_
  rw [integral_const_mul,integral_finsetSum _ fun i _ => (hV (i+1)).integrable_sq]
  calc
    _ ≤ (n:ℝ)⁻¹ * ∑ _ ∈ range n, M :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hM (i+1)) (inv_nonneg.mpr hn'.le)
    _ = M := by rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn'.ne',one_mul]

/-- ECON Theorem 16.22. The same affine-weight tightness holds for a centered scalar
Beveridge-Nelson state with a uniformly square-integrable correction. -/
theorem johansen_affine_bn_state_sum_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hE : StationaryErgodicMDS P (scalarAsVector e) F) (s : ℤ)
    (Y V : ℕ → Ω → ℝ) (hBN : ∀ i, Y i =ᵐ[P] fun ω => e (s+i) ω + V (i+1) ω-V i ω)
    (hV : ∀ i, MemLp (V i) 2 P) {M : ℝ} (hM : ∀ i, ∫ ω, (V i ω)^2 ∂P ≤ M) (a b : ℝ) :
    ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ i ∈ range n, (a+b*((i:ℝ)/(n:ℝ)))*Y i ω) := by
  let κ (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  let avg (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ * ∑ i ∈ range n, V (i+1) ω
  have hκ : ∀ᶠ n in atTop, |κ n| ≤ 1 :=
    (eventually_gt_atTop 0).mono fun _ hn => johansen_invSqrt_le_one hn
  have hI := johansen_affine_innovation_sum_bounded hE s a b
  have hB := (adf_boundedInProb_scaled (f:=V) hV hM hκ).const_mul (a+b)
  have hZero := (adf_boundedInProb_scaled (f:=fun _ => V 0) (fun _ => hV 0)
    (fun _ => hM 0) hκ).const_mul a
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => sq_nonneg (V 0 ω)).trans (hM 0)
  have hAvg : ADFBoundedInProb P (fun n ω => κ n*avg n ω) := by
    apply adf_boundedInProb_scaled
    · intro n
      exact (memLp_finsetSum _ fun i _ => hV (i+1)).const_mul _
    · intro n
      by_cases hn : 0 < n
      · exact johansen_average_sq_integral_le V hV hM hn
      · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
        simpa only [hn',avg,Nat.cast_zero,inv_zero,zero_mul,zero_pow two_ne_zero,integral_zero] using hM0
    · exact hκ
  apply (((hI.add hB).sub hZero).sub (hAvg.const_mul b)).mono
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [ae_all_iff.mpr hBN] with ω hw
  apply le_of_eq
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hAff := johansen_affine_weighted_difference_sum a (b/(n:ℝ)) (fun i => V i ω) n
  have hTerm (i : ℕ) : (a+b*((i:ℝ)/(n:ℝ)))*Y i ω =
      (a+b*((i:ℝ)/(n:ℝ)))*e (s+i) ω +
        (a+(b/(n:ℝ))*(i:ℝ))*(V (i+1) ω-V i ω) := by
    rw [hw i]
    ring
  simp_rw [hTerm]
  rw [sum_add_distrib,hAff]
  have hbn : b/(n:ℝ)*(n:ℝ) = b := div_mul_cancel₀ _ hn'
  rw [hbn]
  let I := ∑ i ∈ range n, (a+b*((i:ℝ)/(n:ℝ)))*e (s+i) ω
  change |κ n*(I+((a+b)*V n ω-a*V 0 ω-b/(n:ℝ)*∑ i ∈ range n,V (i+1) ω))| =
    |κ n*I+(a+b)*(κ n*V n ω)-a*(κ n*V 0 ω)-b*(κ n*avg n ω)|
  apply congrArg abs
  simp only [avg,div_eq_mul_inv]
  ring

end Hansen_METRICS.Ch16
