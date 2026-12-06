
import Hansen_METRICS.Ch16.GrangerVECMRecurrence
import Hansen_METRICS.Ch16.GrangerStationary
import Hansen_METRICS.Ch16.GrangerForwardTransients

/-! Forward causal representation for the stationary state of a finite VECM. -/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem granger_rotated_coeff_finite {m p : ℕ}
    (M L : Matrix (Fin m) (Fin m) ℝ)
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ} (hG : ∀ j, p ≤ j → G j = 0)
    (j : ℕ) (hj : p+1 < j) : grangerRotatedCoefficients M L G j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
  have hk : p ≤ k := by omega
  have hk' : p ≤ k+1 := by omega
  simp [grangerRotatedCoefficients, grangerDifferenceFactor, grangerCurrent, grangerDelay,
    hG k hk, hG (k+1) hk']

set_option maxHeartbeats 1300000 in
private theorem granger_rotated_finite_recurrence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ*Bp = 0)
    (Y e : ℤ → TimeSeriesL2 P m) (a : EuclideanSpace ℝ (Fin m))
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ} (hG : ∀ j, p ≤ j → G j = 0)
    (hR : satisfiesVECM P Y e A B G a)
    (t : ℤ) :
    let H := grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
    (∑ j ∈ range (p+2), woldApply (H j) (V (t-j))) = constantTimeSeriesL2 P a + e t := by
  intro H V
  let I := Finset.Icc (t - (p:ℤ) - 2) t
  let Ycut (s : ℤ) := if s ∈ I then Y s else 0
  let lag (X : ℤ → TimeSeriesL2 P m) (s : ℤ) :=
    ∑ j ∈ range p, woldApply (G j) (X (s-j-1) - X (s-j-2))
  have lag_hasSum (X : ℤ → TimeSeriesL2 P m) (s : ℤ) :
      HasSum (fun j : ℕ => woldApply (G j) (X (s-j-1)-X (s-j-2))) (lag X s) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [hG j (not_lt.mp (mem_range.not.mp hj)), granger_wold_zero]
  let ac := constantTimeSeriesL2 P a
  let ecut (s : ℤ) := Ycut s - Ycut (s-1) -
    woldApply (A*Bᵀ) (Ycut (s-1)) - ac - lag Ycut s
  have hRcut : satisfiesVECM P Ycut ecut A B G a := by
    intro s
    convert lag_hasSum Ycut s using 1
    change _ - (_ - lag Ycut s) = lag Ycut s
    dsimp only [ac]
    abel_nf
  have hC : Summable (fun j => ‖G j‖) := by
    apply summable_of_ne_finset_zero (s := range p)
    intro j hj
    rw [hG j (not_lt.mp (mem_range.not.mp hj)), norm_zero]
  let D := ∑ s ∈ I, ‖Y s‖
  have hD : 0 ≤ D := sum_nonneg fun _ _ => norm_nonneg _
  have hYcutBound (s : ℤ) : ‖Ycut s‖ ≤ D := by
    change ‖if s ∈ I then Y s else 0‖ ≤ D
    by_cases hs : s ∈ I
    · rw [ite_eq_left hs]
      exact single_le_sum (fun _ _ => norm_nonneg _) hs
    · rw [ite_eq_right hs, norm_zero]
      exact hD
  have hVcutBound : ∃ K : ℝ, ∀ s,
      ‖grangerRotatedState (grangerProjection B) (grangerProjection Bp) Ycut s‖ ≤ K := by
    refine ⟨‖grangerProjection B‖*D + ‖grangerProjection Bp‖*(D+D), fun s => ?_⟩
    exact (norm_add_le _ _).trans <| add_le_add
      ((granger_wold_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hYcutBound s) (norm_nonneg _)))
      ((granger_wold_norm _ _).trans <| mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hYcutBound s) (hYcutBound (s-1))))
        (norm_nonneg _))
  have hy (s : ℤ) (hlo : t-(p:ℤ)-2 ≤ s) (hhi : s ≤ t) : Ycut s = Y s := by
    have hs : s ∈ I := Finset.mem_Icc.mpr ⟨hlo,hhi⟩
    exact ite_eq_left hs
  have hlag : lag Ycut t = lag Y t := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [hy (t-j-1) (by omega) (by omega), hy (t-j-2) (by omega) (by omega)]
  have hecut : ecut t = e t := by
    have hLagR := (lag_hasSum Y t).unique (hR t)
    dsimp only [ecut]
    rw [hy t (by omega) (by omega), hy (t-1) (by omega) (by omega), hlag, hLagR]
    dsimp only [ac]
    abel_nf
  have hsv := granger_rotated_recurrence hr A B Bp hB hBp hOrth Ycut ecut a hC hRcut hVcutBound t
  rw [← hecut, ← hsv.tsum_eq]
  have hF (j : ℕ) (hj : j < p+2) :
      grangerRotatedState (grangerProjection B) (grangerProjection Bp) Ycut (t-j) = V (t-j) := by
    change woldApply _ (Ycut (t-j)) + woldApply _ (Ycut (t-j)-Ycut (t-j-1)) = _
    rw [hy (t-j) (by omega) (by omega), hy (t-j-1) (by omega) (by omega)]
    rfl
  rw [tsum_eq_sum (s := range (p+2))]
  · exact sum_congr rfl fun j hj => by rw [hF j (mem_range.mp hj)]
  · intro j hj
    rw [granger_rotated_coeff_finite _ _ hG j (by have h := not_lt.mp (mem_range.not.mp hj); omega),
      granger_wold_zero]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. Under root separation, the constant-deterministic finite VECM's rotated
stationary state differs from a causal stationary process by an absolutely
summable forward L² remainder. Its inverse has the exact transfer function. -/
theorem granger_finite_vecm_causal_plus_transient_with_recurrence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ*A = 0) (hOrthB : Bᵀ*Bp = 0)
    (Y e : ℤ → TimeSeriesL2 P m) (a : EuclideanSpace ℝ (Fin m))
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ} (hG : ∀ j, p ≤ j → G j = 0)
    (hR : satisfiesVECM P Y e A B G a) (he : StrictStationaryL2 e)
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hComplement : IsUnit (Apᵀ * (1 - ∑' j, G j) * Bp)) :
    let H := grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
    ∃ (C : ℕ → Matrix (Fin m) (Fin m) ℝ) (S : ℤ → TimeSeriesL2 P m),
      Summable (fun j => ‖C j‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → grangerEval C z = (grangerEval H z)⁻¹) ∧
      (∀ t : ℤ, HasSum (fun j : ℕ =>
        woldApply (C j) (constantTimeSeriesL2 P a + e (t-j))) (S t)) ∧
      StrictStationaryL2 S ∧
      (∀ t : ℤ, (∑ j ∈ range (p+2), woldApply (H j) (S (t-j))) = constantTimeSeriesL2 P a + e t) ∧
      Summable (fun n : ℕ => ‖V (n:ℤ) - S (n:ℤ)‖) := by
  intro H V
  have hC : Summable (fun j => ‖G j‖) := by
    apply summable_of_ne_finset_zero (s := range p)
    intro j hj
    rw [hG j (not_lt.mp (mem_range.not.mp hj)), norm_zero]
  have hH : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (grangerEval H z).det :=
    granger_rotated_invertible hr A B Ap Bp hA hB hBp hOrthA hOrthB hC hRoot hComplement
  let f (t : ℤ) : TimeSeriesL2 P m := constantTimeSeriesL2 P a + e t
  have he' : StrictStationaryL2 f :=
    granger_stationary_affine e he (1 : Matrix (Fin m) (Fin m) ℝ) a f (fun t => by
      change constantTimeSeriesL2 P a + e t = woldApply 1 (e t) + constantTimeSeriesL2 P a
      rw [granger_wold_one, add_comm])
  have hF : ∀ j, p+1 < j → H j = 0 :=
    granger_rotated_coeff_finite (grangerProjection B) (A*Bᵀ) hG
  have hRec (t : ℤ) : (∑ j ∈ range (p+1+1), woldApply (H j) (V (t-j))) = f t :=
    granger_rotated_finite_recurrence hr A B Bp hB hBp hOrthB Y e a hG hR t
  obtain ⟨C,S,hC,hEval,hRep,hStat,hSrec,hErr⟩ :=
    granger_finite_causal_plus_transient_with_recurrence (q := p+1) H hF hH V f he' hRec
  refine ⟨C,S,hC,hEval,fun t => hRep t,hStat,hSrec,hErr⟩

/-- ECON Theorem 16.22. Forward causal representation of the rotated VECM state. -/
theorem granger_finite_vecm_causal_plus_transient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ*A = 0) (hOrthB : Bᵀ*Bp = 0)
    (Y e : ℤ → TimeSeriesL2 P m) (a : EuclideanSpace ℝ (Fin m))
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ} (hG : ∀ j, p ≤ j → G j = 0)
    (hR : satisfiesVECM P Y e A B G a) (he : StrictStationaryL2 e)
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hComplement : IsUnit (Apᵀ * (1 - ∑' j, G j) * Bp)) :
    let H := grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
    ∃ (C : ℕ → Matrix (Fin m) (Fin m) ℝ) (S : ℤ → TimeSeriesL2 P m),
      Summable (fun j => ‖C j‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → grangerEval C z = (grangerEval H z)⁻¹) ∧
      (∀ t : ℤ, HasSum (fun j : ℕ =>
        woldApply (C j) (constantTimeSeriesL2 P a + e (t-j))) (S t)) ∧
      StrictStationaryL2 S ∧
      Summable (fun n : ℕ => ‖V (n:ℤ) - S (n:ℤ)‖) := by
  intro H V
  obtain ⟨C,S,hC,hEval,hRep,hStat,_,hErr⟩ :=
    granger_finite_vecm_causal_plus_transient_with_recurrence hr A B Ap Bp
      hA hB hBp hOrthA hOrthB Y e a hG hR he hRoot hComplement
  exact ⟨C,S,hC,hEval,hRep,hStat,hErr⟩

end Hansen_METRICS.Ch16
