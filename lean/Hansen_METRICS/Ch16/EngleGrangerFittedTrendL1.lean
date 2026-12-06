import Hansen_METRICS.Ch16.EngleGrangerLagColumnNorm
import Hansen_METRICS.Ch16.ADFLagMoments

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The sum of each lag column is the difference
of the residual levels at its own two endpoints. -/
theorem engleGranger_lag_column_sum_endpoints {q N : ℕ} (Y : ℤ → ℝ) (j : Fin q) :
    let s : ℤ := (q:ℤ)-j.val-1
    (∑ i : Fin N, adfLagMatrix q N Y i j) = Y (s+N)-Y s := by
  intro s
  have he (i : Fin N) : adfLagMatrix q N Y i j = Y (s+(i.val:ℤ)+1)-Y (s+i.val) := by
    unfold adfLagMatrix
    push_cast
    congr 2 <;> dsimp [s] <;> ring
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Y (s+(i:ℤ)+1)-Y (s+i))]
  have hs := Finset.sum_range_sub (fun i : ℕ => Y (s+(i:ℤ))) N
  simpa only [Nat.cast_succ,add_assoc,Nat.cast_zero,add_zero] using hs

/-- ECON Theorem 16.20. In the induced absolute-column norm, subtracting a
trend slope from all lag columns costs at most its product with the largest
lag endpoint change, plus the squared slope term. -/
theorem engleGranger_affine_lag_gram_max_column_le {q N : ℕ}
    (Y : ℤ → ℝ) (a b : ℝ) {M : ℝ}
    (hEnds : ∀ j : Fin q, let s : ℤ := (q:ℤ)-j.val-1; |Y (s+N)-Y s| ≤ M) (j : Fin q) :
    let A := adfLagMatrix q N Y
    let B := adfLagMatrix q N (fun t => Y t+a+b*t)
    (∑ i, |(Bᵀ*B-Aᵀ*A) i j|) ≤ (q:ℝ)*(2* |b| * M+(N:ℝ)*b^2) := by
  intro A B
  have hB (k : Fin N) (i : Fin q) : B k i = A k i+b := by
    simp only [A,B,adfLagMatrix,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast]
    ring
  have hEntry (i j : Fin q) : (Bᵀ*B-Aᵀ*A) i j =
      b*(∑ k, A k i)+b*(∑ k, A k j)+(N:ℝ)*b^2 := by
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,hB,← Finset.sum_sub_distrib]
    have he (k : Fin N) : (A k i+b)*(A k j+b)-A k i*A k j =
        b*A k i+b*A k j+b^2 := by ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hAbs (i : Fin q) : |∑ k, A k i| ≤ M := by
    rw [show (∑ k, A k i) = _ from engleGranger_lag_column_sum_endpoints Y i]
    exact hEnds i
  calc
    _ ≤ ∑ i : Fin q, (|b| * M+|b| * M+(N:ℝ)*b^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hEntry]
      apply (abs_add_le _ _).trans
      have h := abs_add_le (b*(∑ k, A k i)) (b*(∑ k, A k j))
      simp only [abs_mul] at h
      rw [abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)*b^2)]
      exact add_le_add_left (h.trans (add_le_add (mul_le_mul_of_nonneg_left (hAbs i) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hAbs j) (abs_nonneg _)))) _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Removing the first-stage fitted trend contributes
a vanishing induced ℓ¹ perturbation when the normalized slope and the
normalized level endpoint changes are bounded in probability. -/
theorem engleGranger_lag_gram_affine_l1_perturbation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (q : ℕ → ℕ) (W : ℕ → Ω → ℤ → ℝ) (a b M : ℕ → Ω → ℝ)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0))
    (hb : ADFBoundedInProb P (fun n ω => Real.sqrt n*b n ω))
    (hM : ADFBoundedInProb P M)
    (hEnds : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ j : Fin (q n), let s := (q n:ℤ)-j.val-1;
      |W n ω (s+(n-q n:ℕ))-W n ω s| ≤ Real.sqrt n* |M n ω|) :
    TendstoInMeasure P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (W n ω)
      let B := adfLagMatrix (q n) (n-q n) (fun t => W n ω t-a n ω-(t:ℝ)*b n ω)
      engleGrangerLagColumnNorm ((n:ℝ)⁻¹ • (Bᵀ*B-Aᵀ*A))) atTop (fun _ => 0) := by
  let e (n : ℕ) (ω : Ω) := Real.sqrt n*b n ω
  let K (n : ℕ) (ω : Ω) := 2* |e n ω| * |M n ω|+(e n ω)^2
  have hAb {Z : ℕ → Ω → ℝ} (h : ADFBoundedInProb P Z) :
      ADFBoundedInProb P (fun n ω => |Z n ω|) :=
    h.mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs])
  have hK : ADFBoundedInProb P K := by
    simpa only [K,e,pow_two] using
      (((adf_boundedInProb_const 2).mul (hAb hb)).mul (hAb hM)).add (hb.mul hb)
  have h : TendstoInMeasure P (fun n ω => K n ω*((q n:ℝ)/n)) atTop (fun _ => 0) :=
    adf_tendstoInMeasure_zero_mul hK (adf_tendstoInMeasure_seq_zero hRate)
  apply adf_tendstoInMeasure_zero_of_abs_le h
  filter_upwards [eventually_gt_atTop (0:ℕ),hEnds] with n hn hEnd
  filter_upwards [hEnd] with ω hω
  let A := adfLagMatrix (q n) (n-q n) (W n ω)
  let B := adfLagMatrix (q n) (n-q n) (fun t => W n ω t-a n ω-(t:ℝ)*b n ω)
  let D := (n:ℝ)⁻¹ • (Bᵀ*B-Aᵀ*A)
  have hN : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hS : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K n ω := by dsimp [K]; positivity
  change |engleGrangerLagColumnNorm D| ≤ |K n ω*((q n:ℝ)/n)|
  rw [abs_of_nonneg (by unfold engleGrangerLagColumnNorm; positivity),
    abs_of_nonneg (mul_nonneg hK0 (by positivity))]
  apply engleGranger_lag_column_norm_le _ (by positivity)
  intro j
  have hRaw := engleGranger_affine_lag_gram_max_column_le (W n ω) (-a n ω) (-b n ω) hω j
  let B' := adfLagMatrix (q n) (n-q n) (fun t => W n ω t+(-a n ω)+(-b n ω)*t)
  have hB : B' = B := by
    dsimp only [B',B]
    congr 1
    funext t
    ring
  change (∑ i, |(B'ᵀ*B'-Aᵀ*A) i j|) ≤ _ at hRaw
  rw [hB,abs_neg,neg_sq] at hRaw
  dsimp only [D]
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hN,← Finset.mul_sum]
  have hSq : (e n ω)^2 = (n:ℝ)*(b n ω)^2 := by
    rw [show e n ω = Real.sqrt n*b n ω from rfl,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  have hAbs : |b n ω| * Real.sqrt n = |e n ω| := by
    rw [show e n ω = Real.sqrt n*b n ω from rfl,abs_mul,abs_of_nonneg hS,mul_comm]
  have hNq : ((n-q n:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (q n)
  calc
    _ ≤ (n:ℝ)⁻¹*((q n:ℝ)*(2* |b n ω| * (Real.sqrt n* |M n ω|)+((n-q n:ℕ):ℝ)*(b n ω)^2)) :=
      mul_le_mul_of_nonneg_left hRaw hN
    _ ≤ (n:ℝ)⁻¹*((q n:ℝ)*(2* |b n ω| * (Real.sqrt n* |M n ω|)+(n:ℝ)*(b n ω)^2)) := by
      gcongr
    _ = _ := by
      rw [← hSq,show 2* |b n ω| * (Real.sqrt n* |M n ω|) = 2*(|b n ω| * Real.sqrt n)* |M n ω| by ring,hAbs]
      dsimp only [K]
      rw [div_eq_mul_inv]
      ring

end Hansen_METRICS.Ch16
