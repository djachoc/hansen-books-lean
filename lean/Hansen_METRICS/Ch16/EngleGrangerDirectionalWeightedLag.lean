import Hansen_METRICS.Ch16.EngleGrangerVectorInteriorLagL1

noncomputable section

open MeasureTheory Matrix WithLp
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem egWeightedDirectionCovarianceEntry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : VectorSeries Ω m}
    (hMom : ∀ t i, MemLp (fun ω => (u t ω).ofLp i) 2 P) (c : Fin m → ℝ) (h : ℤ) :
    (∫ ω, engleGrangerDirection c (u 0 ω) * engleGrangerDirection c (u h ω) ∂P) =
      ∑ a, ∑ b, (c a*c b) * seriesLagCovariance P u (-h) a b := by
  let F (a b : Fin m) (ω : Ω) := (c a*c b) * ((u 0 ω).ofLp a * (u h ω).ofLp b)
  have hI (a b : Fin m) : Integrable (F a b) P := by
    have hMab : Integrable (fun ω => (u 0 ω).ofLp a * (u h ω).ofLp b) P :=
      (hMom 0 a).integrable_mul (hMom h b)
    exact hMab.const_mul _
  calc
    _ = ∫ ω, ∑ a, ∑ b, F a b ω ∂P := by
      apply integral_congr_ae
      refine ae_of_all _ (fun ω => ?_)
      change (∑ a, c a * (u 0 ω).ofLp a) * (∑ b, c b * (u h ω).ofLp b) = ∑ a, ∑ b, F a b ω
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      dsimp [F]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, ∫ ω, F a b ω ∂P := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hI a b))]
      exact Finset.sum_congr rfl (fun a _ => integral_finsetSum _ (fun b _ => hI a b))
    _ = _ := by simp only [F,integral_const_mul,seriesLagCovariance,neg_neg]

private theorem egAbsLagCovarianceEntryNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |A i j| ≤ ‖A‖ := by
  let e := EuclideanSpace.single j (1:ℝ)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hEval : (L e).ofLp i = A i j := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) e).ofLp i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [e,Matrix.mulVec,dotProduct]
  have hNorm : ‖e‖ = 1 := by simp [e,PiLp.norm_single]
  calc
    _ = ‖(L e).ofLp i‖ := by rw [hEval,Real.norm_eq_abs]
    _ ≤ ‖L e‖ := PiLp.norm_apply_le (L e) i
    _ ≤ ‖L‖*‖e‖ := L.le_opNorm _
    _ = _ := by rw [hNorm,mul_one]; rfl

/-- ECON Theorem 16.20. The weighted vector autocovariance envelope
controls all fitted directions with an explicit quadratic dependence on
the coefficient norm. -/
theorem engleGranger_direction_weighted_autocovariances {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (hW : Summable fun h : ℤ => (|(h:ℝ)|+1)^2*‖seriesLagCovariance P u h‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Fin m → ℝ,
      let γ (h : ℤ) := engleGrangerDirectionAutocovariance P u c h.natAbs
      Summable (fun h => |γ h|) ∧ Summable (fun h : ℤ => |(h:ℝ)*γ h|) ∧
      (∑' h, |γ h|) ≤ K*(∑ i, |c i|)^2 ∧ (∑' h : ℤ, |(h:ℝ)*γ h|) ≤ K*(∑ i, |c i|)^2 := by
  let M (h : ℤ) := (|(h:ℝ)|+1)^2*‖seriesLagCovariance P u (-(h.natAbs:ℤ))‖
  have hM0 : ∀ h, 0 ≤ M h := fun h => by dsimp [M]; positivity
  have hMs : Summable M := by
    have h' : Summable (fun n : ℕ => (|(n:ℝ)|+1)^2*‖seriesLagCovariance P u (-(n:ℤ))‖) := by
      have hs := hW.comp_injective (i := fun n : ℕ => -(n:ℤ)) (by
        intro x y h
        change -(x:ℤ) = -(y:ℤ) at h
        omega)
      simpa only [Function.comp_def,Int.cast_neg,Int.cast_natCast,abs_neg] using hs
    apply Summable.of_nat_of_neg
    · simpa only [M,Int.cast_natCast,Int.natAbs_natCast] using h'
    · simpa only [M,Int.cast_neg,Int.cast_natCast,abs_neg,Int.natAbs_neg,Int.natAbs_natCast] using h'
  let K := ∑' h, M h
  refine ⟨K,tsum_nonneg hM0,?_⟩
  intro c γ
  let L : ℝ := ∑ i, |c i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hM.order.le
  have hMom (t : ℤ) (i : Fin m) : MemLp (fun ω => (u t ω).ofLp i) 2 P := by
    have hr : 0 < r := by linarith [hM.order]
    have hU : MemLp (u t) (ENNReal.ofReal r) P := by
      apply (integrable_norm_rpow_iff (hM.measurable t).aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
      simpa only [ENNReal.toReal_ofReal hr.le] using hM.moments t
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hU).mono_exponent hp2
  have hBound (h : ℤ) : |γ h| ≤ L^2*‖seriesLagCovariance P u (-(h.natAbs:ℤ))‖ := by
    change |∫ ω, engleGrangerDirection c (u 0 ω) * engleGrangerDirection c (u (h.natAbs:ℤ) ω) ∂P| ≤ _
    rw [egWeightedDirectionCovarianceEntry hMom]
    let A := seriesLagCovariance P u (-(h.natAbs:ℤ))
    calc
      _ ≤ ∑ i, ∑ j, |c i| * |c j| * |A i j| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum fun i _ => by
          simpa only [abs_mul,A] using Finset.abs_sum_le_sum_abs (fun j => (c i*c j)*A i j) Finset.univ
      _ ≤ ∑ i, ∑ j, |c i| * |c j| * ‖A‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (egAbsLagCovarianceEntryNorm A i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum,L]; ring
  have h1 (h : ℤ) : |γ h| ≤ L^2*M h := by
    apply (hBound h).trans
    dsimp only [M]
    have hh : 1 ≤ (|(h:ℝ)|+1)^2 := by nlinarith only [abs_nonneg (h:ℝ),sq_nonneg (|(h:ℝ)|)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hh) (sq_nonneg _)
  have h2 (h : ℤ) : |(h:ℝ)*γ h| ≤ L^2*M h := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hBound h) (abs_nonneg _)).trans ?_
    dsimp only [M]
    have hh : |(h:ℝ)| ≤ (|(h:ℝ)|+1)^2 := by nlinarith only [abs_nonneg (h:ℝ),sq_nonneg (|(h:ℝ)|)]
    rw [show |(h:ℝ)| * (L^2*‖seriesLagCovariance P u (-(h.natAbs:ℤ))‖) =
      (L^2* |(h:ℝ)|)*‖seriesLagCovariance P u (-(h.natAbs:ℤ))‖ by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg L)) (norm_nonneg _)
  have hSum₁ := Summable.of_nonneg_of_le (fun h => abs_nonneg _) h1 (hMs.mul_left (L^2))
  have hSum₂ := Summable.of_nonneg_of_le (fun h => abs_nonneg _) h2 (hMs.mul_left (L^2))
  refine ⟨hSum₁,hSum₂,?_,?_⟩
  · exact (hSum₁.tsum_le_tsum h1 (hMs.mul_left (L^2))).trans_eq (by rw [tsum_mul_left,show K = _ from rfl,mul_comm])
  · exact (hSum₂.tsum_le_tsum h2 (hMs.mul_left (L^2))).trans_eq (by rw [tsum_mul_left,show K = _ from rfl,mul_comm])

end Hansen_METRICS.Ch16

noncomputable section

open MeasureTheory Matrix WithLp
open scoped ENNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- The long-run covariance in the fitted scalar direction. -/
def engleGrangerDirectionLongRun {m : ℕ} (Ω : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) : ℝ :=
  c ⬝ᵥ (Ω *ᵥ c)

theorem engleGranger_direction_longRun_continuous {m : ℕ} (Ω : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (engleGrangerDirectionLongRun Ω) := by
  unfold engleGrangerDirectionLongRun
  simp only [Matrix.mulVec,dotProduct]
  apply continuous_finsetSum
  intro i _
  refine (continuous_apply i).mul (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_apply j)

theorem engleGranger_direction_longRun_pos {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℝ}
    (hΩ : Ω.PosDef) {c : Fin m → ℝ} (hc : c ≠ 0) :
    0 < engleGrangerDirectionLongRun Ω c := by
  simpa only [engleGrangerDirectionLongRun,star_trivial] using hΩ.dotProduct_mulVec_pos hc

/-- ECON Theorem 16.20. The sum of the directional population covariances
is the long-run covariance quadratic form in the corresponding direction. -/
theorem engleGranger_direction_autocovariance_tsum_eq_longRun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (hW : Summable fun h : ℤ => (|(h:ℝ)|+1)^2*‖seriesLagCovariance P u h‖)
    (c : Fin m → ℝ) :
    (∑' h : ℤ, engleGrangerDirectionAutocovariance P u c h.natAbs) =
      engleGrangerDirectionLongRun (seriesLongRunCovariance P u) c := by
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hM.order.le
  have hMom (t : ℤ) (i : Fin m) : MemLp (fun ω => (u t ω).ofLp i) 2 P := by
    have hr : 0 < r := by linarith [hM.order]
    have hU : MemLp (u t) (ENNReal.ofReal r) P := by
      apply (integrable_norm_rpow_iff (hM.measurable t).aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
      simpa only [ENNReal.toReal_ofReal hr.le] using hM.moments t
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hU).mono_exponent hp2
  let F (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    engleGrangerDirection c z.1 * engleGrangerDirection c z.2
  have hm : Measurable (engleGrangerDirection c) := by
    unfold engleGrangerDirection
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
  have hF : Measurable F := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hShift (h : ℤ) : engleGrangerDirectionAutocovariance P u c h.natAbs =
      ∫ ω, engleGrangerDirection c (u 0 ω)*engleGrangerDirection c (u (-h) ω) ∂P := by
    by_cases hh : h ≤ 0
    · change (∫ ω, engleGrangerDirection c (u 0 ω)*engleGrangerDirection c (u (h.natAbs:ℤ) ω) ∂P) = _
      rw [show (h.natAbs:ℤ) = -h by omega]
    · have ht : (h.natAbs:ℤ) = h := by omega
      have hT := Ch14.NeweyWestAux.integral_pair_shift hM.measurable (stationaryMixingIncrements_strictlyStationary hM) hF
        (-h) 0 h
      unfold engleGrangerDirectionAutocovariance
      simpa only [F,neg_add_cancel,zero_add,ht,mul_comm (engleGrangerDirection c (u (-h) _))] using hT
  let V := WithLp.toLp 2 c
  let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => engleGrangerDirectionLongRun A c
      map_add' := by intro A B; simp [engleGrangerDirectionLongRun,Matrix.add_mulVec,dotProduct_add]
      map_smul' := by intro x A; simp [engleGrangerDirectionLongRun,Matrix.smul_mulVec,dotProduct_smul] }
  have hL : Continuous L := by
    have ha : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => (A,V)) :=
      continuous_id.prodMk continuous_const
    have hc := (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).comp ha
    have h := (innerSL ℝ V).continuous.comp hc
    convert h using 1
    ext A
    rw [show L A = engleGrangerDirectionLongRun A c from rfl]
    exact (Matrix.inner_toEuclideanCLM A V V).symm
  have hPoint (h : ℤ) :
      engleGrangerDirectionAutocovariance P u c h.natAbs = L (seriesLagCovariance P u h) := by
    rw [hShift,egWeightedDirectionCovarianceEntry hMom]
    simp only [neg_neg]
    change (∑ i, ∑ j, c i*c j*seriesLagCovariance P u h i j) = _
    change _ = c ⬝ᵥ (seriesLagCovariance P u h *ᵥ c)
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : Summable (seriesLagCovariance P u) := by
    apply Summable.of_norm_bounded hW
    intro h
    have hh : 1 ≤ (|(h:ℝ)|+1)^2 := by nlinarith [abs_nonneg (h:ℝ),sq_nonneg (|(h:ℝ)|)]
    exact le_mul_of_one_le_left (norm_nonneg _) hh
  simp_rw [hPoint]
  exact (hS.hasSum.map L.toAddMonoidHom hL).tsum_eq

end Hansen_METRICS.Ch16
