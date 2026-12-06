import Hansen_METRICS.Ch16.GrangerSeries
import Hansen_METRICS.Ch16.GrangerStationary
import Hansen_METRICS.Ch16.VectorAutoregression

/-! The two-sided stationary solution selected by the uniform square
integrability premise of the vector unit-root VAR. -/

noncomputable section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private def vectorARCoefficient {m p : ℕ}
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (j : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (if j = 0 then 1 else 0) - ∑ i, if j = i.val + 1 then D i else 0

private theorem vectorARCoefficient_norm_summable {m p : ℕ}
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    Summable (fun j => ‖vectorARCoefficient D j‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range (p + 1))
  intro j hj
  have hj' : p + 1 ≤ j := Nat.le_of_not_lt (fun h => hj (Finset.mem_range.mpr h))
  have h0 : j ≠ 0 := by omega
  have hi (i : Fin p) : j ≠ i.val + 1 := by have := i.isLt; omega
  simp [vectorARCoefficient, h0, hi]

private theorem vectorARCoefficient_hasSum {m p : ℕ}
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    HasSum (fun j => z^j • (vectorARCoefficient D j).map Complex.ofReal)
      (1 - ∑ i, z^(i.val+1) • (D i).map Complex.ofReal) := by
  have h0 : HasSum (fun j : ℕ => (if j = 0 then 1 else 0 : Matrix (Fin m) (Fin m) ℂ)) 1 :=
    hasSum_ite_eq _ _
  have h1 (i : Fin p) : HasSum (fun j : ℕ => if j = i.val+1 then
      z^(i.val+1) • (D i).map Complex.ofReal else 0) (z^(i.val+1) • (D i).map Complex.ofReal) :=
    hasSum_ite_eq _ _
  refine (h0.sub (hasSum_sum fun i _ => h1 i)).congr_fun ?_
  intro j
  have hMap (A : Fin p → Matrix (Fin m) (Fin m) ℝ) :
      (∑ i, A i).map Complex.ofReal = ∑ i, (A i).map Complex.ofReal :=
    map_sum (Complex.ofRealHom.mapMatrix : Matrix (Fin m) (Fin m) ℝ →+* _) A _
  simp only [vectorARCoefficient, granger_complex_sub,
    hMap, smul_sub, Finset.smul_sum]
  congr 1
  · split_ifs with h
    · simp [h]
    · simp [Matrix.map_zero]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · simp only [h]
    · simp [Matrix.map_zero]

private theorem vectorARCoefficient_recurrence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p : ℕ} (D : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (U E : ℤ → TimeSeriesL2 P m) (t : ℤ) (h : U t =
      E t + ∑ i, woldApply (D i) (U (t-i.val-1))) :
    HasSum (fun j : ℕ => woldApply (vectorARCoefficient D j) (U (t-j))) (E t) := by
  have h0 : HasSum (fun j : ℕ => if j = 0 then U t else 0) (U t) := hasSum_ite_eq _ _
  have hi (i : Fin p) : HasSum (fun j : ℕ => if j = i.val + 1 then
      woldApply (D i) (U (t-i.val-1)) else 0) (woldApply (D i) (U (t-i.val-1))) :=
    hasSum_ite_eq _ _
  have hEq : U t - ∑ i, woldApply (D i) (U (t-i.val-1)) = E t := by rw [h]; abel
  rw [← hEq]
  refine (h0.sub (hasSum_sum fun i _ => hi i)).congr_fun ?_
  intro j
  have hSub (A B : Matrix (Fin m) (Fin m) ℝ) :
      woldApply (A - B) (U (t-j)) =
        woldApply A (U (t-j)) - woldApply B (U (t-j)) :=
    map_sub (grangerWoldCoefficientCLM (U (t-j))) A B
  simp only [vectorARCoefficient, hSub]
  congr 1
  · split_ifs with h'
    · simp [h', granger_wold_one]
    · simp [granger_wold_zero]
  · rw [show ∀ (A : Fin p → Matrix (Fin m) (Fin m) ℝ),
        woldApply (∑ i, A i) (U (t-j)) = ∑ i, woldApply (A i) (U (t-j)) from
          fun A => map_sum (grangerWoldCoefficientCLM (U (t-j))) A _]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h'
    · have ht : t - (j : ℤ) = t - i.val - 1 := by omega
      rw [ht]
    · simp [granger_wold_zero]

set_option maxHeartbeats 1000000 in
/-- A uniform square-integrability bound on bilateral differences selects
the stationary causal vector VAR solution and its long-run multiplier. -/
theorem vectorVAR_stationary_differences {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C) :
    ∃ (U E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ),
      (∀ t : ℤ, U t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω) ∧
      (∀ t : ℤ, E t =ᵐ[P] e t) ∧
      StrictStationaryL2 U ∧ Summable (fun j => ‖θ j‖) ∧
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (θ j) (E (t-j))) (U t)) ∧
      (∑' j, θ j) = (1 - ∑ i, D i)⁻¹ := by
  obtain ⟨C, hC, hBound⟩ := hBound
  let δ : VectorSeries Ω m := fun t ω => Y t ω - Y (t-1) ω
  have hδ (t : ℤ) : MemLp (δ t) 2 P :=
    memLp_iff.mpr (lt_of_le_of_lt (hBound t) hC)
  let U : ℤ → TimeSeriesL2 P m := fun t => (hδ t).toLp (δ t)
  let E : ℤ → TimeSeriesL2 P m := fun t => (hM.square_integrable t).toLp (e t)
  have hU (t : ℤ) : U t =ᵐ[P] δ t := (hδ t).coeFn_toLp
  have hE (t : ℤ) : E t =ᵐ[P] e t := (hM.square_integrable t).coeFn_toLp
  have hUbound : ∃ b : ℝ, ∀ t, ‖U t‖ ≤ b := by
    refine ⟨C.toReal, fun t => ?_⟩
    rw [Lp.norm_def, eLpNorm_congr_ae (hU t)]
    exact ENNReal.toReal_mono hC.ne (hBound t)
  have hStatE : StrictStationaryL2 E := granger_path_to_finite E e hE hM.stationary
  have hDisk (z : ℂ) (hz : ‖z‖ ≤ 1) : IsUnit (grangerEval (vectorARCoefficient D) z).det := by
    rw [grangerEval, (vectorARCoefficient_hasSum D z).tsum_eq, ← Matrix.isUnit_iff_isUnit_det]
    exact hAR.1 z hz
  have hRec (t : ℤ) : U t = E t + ∑ i, woldApply (D i) (U (t-i.val-1)) := by
    apply Lp.ext
    have hTerm (i : Fin p) : woldApply (D i) (U (t-i.val-1)) =ᵐ[P]
        fun ω => WithLp.toLp 2 (D i *ᵥ (δ (t-i.val-1) ω).ofLp) := by
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)).coeFn_compLp
        (U (t-i.val-1)), hU (t-i.val-1)] with ω h₁ h₂
      change (woldApply (D i) (U (t-i.val-1))) ω = _ at h₁
      rw [h₁, h₂]
      rfl
    filter_upwards [hU t, hE t, hAR.2 t, Lp.coeFn_add (E t)
      (∑ i, woldApply (D i) (U (t-i.val-1))),
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin p => woldApply (D i) (U (t-i.val-1))),
      ae_all_iff.mpr hTerm] with ω h₁ h₂ h₃ h₄ h₅ h₆
    change U t ω = (E t + ∑ i, woldApply (D i) (U (t-i.val-1))) ω
    rw [h₁, h₄]
    change δ t ω = E t ω + (∑ i, woldApply (D i) (U (t-i.val-1))) ω
    rw [h₂, h₅, Finset.sum_apply]
    rw [show δ t ω = _ from h₃]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [h₆ i]
    have ht : t - (i.val : ℤ) - 1 - 1 = t - i.val - 2 := by omega
    dsimp only [δ]
    rw [ht]
  obtain ⟨θ, hθ, hInv, hRep, hStat⟩ := granger_stable_filter (vectorARCoefficient D)
    (vectorARCoefficient_norm_summable D) hDisk U E hUbound hStatE
    (fun t => vectorARCoefficient_recurrence D U E t (hRec t))
  refine ⟨U, E, θ, hU, hE, hStat, hθ, hRep, ?_⟩
  let A := 1 - ∑ i, D i
  have hMap : A.map Complex.ofReal = grangerEval (vectorARCoefficient D) 1 := by
    rw [grangerEval, (vectorARCoefficient_hasSum D 1).tsum_eq]
    simp only [A, granger_complex_sub, granger_complex_one, one_pow, one_smul]
    congr 1
    exact map_sum (Complex.ofRealHom.mapMatrix : Matrix (Fin m) (Fin m) ℝ →+* _) D _
  have hMul : A * (∑' j, θ j) = 1 := by
    apply Matrix.map_injective Complex.ofReal_injective
    change (A * (∑' j, θ j)).map Complex.ofReal =
      (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
    have hAtOne : grangerEval θ 1 = (grangerEval (vectorARCoefficient D) 1)⁻¹ :=
      hInv 1 (by simp)
    rw [granger_complex_mul, hMap, ← granger_eval_one hθ.of_norm, hAtOne, granger_complex_one]
    exact Matrix.mul_nonsing_inv _ (hDisk 1 (by simp))
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_isUnit_left (hMul ▸ isUnit_one))
  change (∑' j, θ j) = A⁻¹
  rw [← Matrix.nonsing_inv_mul_cancel_left A (∑' j, θ j) hA, hMul, Matrix.mul_one]

/-- The finite sample correction to the level in a stable vector difference
autoregression. -/
def vectorVARLevelCorrection {Ω : Type*} {m p : ℕ} (Y : VectorSeries Ω m)
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ j, Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)
    (∑ i ∈ Finset.range (j.val+1), (Y (t-i) ω - Y (t-i-1) ω))

/-- The appropriately transformed level plus the finite correction has
increments equal to the innovations. -/
theorem vectorVARLevelCorrection_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {Y e : VectorSeries Ω m} {D : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hAR : stableVectorDifferenceAR P Y e D) :
    let J := fun t ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ∑ j, D j) (Y t ω) +
      vectorVARLevelCorrection Y D t ω
    ∀ t : ℤ, ∀ᵐ ω ∂P, J t ω - J (t-1) ω = e t ω := by
  intro J t
  filter_upwards [hAR.2 t] with ω hω
  let d (s : ℤ) := Y s ω - Y (s-1) ω
  let A (j : Fin p) := Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.range k, d (t-(i : ℤ))) -
          (∑ i ∈ Finset.range k, d (t-1-(i : ℤ))) = d t - d (t-(k : ℤ)) := by
    have hstep (i : ℕ) : d (t-1-(i : ℤ)) = d (t-((i+1 : ℕ) : ℤ)) := by
      congr 1
      omega
    simp_rw [hstep]
    rw [← neg_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i : ℕ => d (t-i)) k]
    simp
  have hCorrection : vectorVARLevelCorrection Y D t ω - vectorVARLevelCorrection Y D (t-1) ω =
      ∑ j, A j (d t - d (t-(j.val : ℤ)-1)) := by
    unfold vectorVARLevelCorrection
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change A j (∑ i ∈ Finset.range (j.val+1), d (t-(i : ℤ))) -
      A j (∑ i ∈ Finset.range (j.val+1), d (t-1-(i : ℤ))) = _
    rw [← map_sub, hsum]
    congr 3
    omega
  have hRec : d t = e t ω + ∑ j : Fin p, A j (d (t-j.val-1)) := by
    change d t = _ at hω
    rw [hω]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : t - (j.val : ℤ) - 1 - 1 = t - j.val - 2 := by omega
    dsimp only [d, A]
    rw [hj]
    rfl
  have hD : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ∑ j, D j) =
      1 - ∑ j, A j := by simp only [A, map_sub, map_one, map_sum]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ∑ j, D j) (Y t ω) +
    vectorVARLevelCorrection Y D t ω) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - ∑ j, D j) (Y (t-1) ω) +
        vectorVARLevelCorrection Y D (t-1) ω) = _
  rw [add_sub_add_comm, ← map_sub, hCorrection, hD]
  change (1 - ∑ j, A j) (d t) + ∑ j, A j (d t - d (t-(j.val : ℤ)-1)) = _
  simp only [sub_apply, one_apply_eq_self, sum_apply, map_sub, Finset.sum_sub_distrib]
  calc
    _ = d t - ∑ j, A j (d (t-j.val-1)) := by abel
    _ = _ := by rw [hRec, add_sub_cancel_right]

end Hansen_METRICS.Ch16
