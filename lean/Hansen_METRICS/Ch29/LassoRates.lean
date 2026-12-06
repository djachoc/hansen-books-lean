import Hansen_METRICS.Ch29.LassoBounds
import Hansen_METRICS.Ch29.SparseAssumptions
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal

namespace Hansen_METRICS.Ch29

private theorem coordinate_score {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    (designMap Xᵀ e).ofLp j = ∑ i : Fin n, X i j * e.ofLp i := rfl

private theorem badScore_eq_iUnion {n d : ℕ} [Nonempty (Fin d)] (t : ℝ) :
    {z : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin n) |
      t < linfNorm (designMap z.1ᵀ z.2)} =
    ⋃ j : Fin d, {z | t < |∑ i : Fin n, z.1 i j * z.2.ofLp i|} := by
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  unfold linfNorm
  rw [lt_ciSup_iff (Set.finite_range _).bddAbove]
  simp only [coordinate_score]

set_option maxHeartbeats 800000 in
private theorem score_tail {n d : ℕ} [Nonempty (Fin d)] (X : Matrix (Fin n) (Fin d) ℝ)
    (κ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure κ]
    (σ2 : ℝ≥0)
    (hindep : iIndepFun (fun i : Fin n => fun e : EuclideanSpace ℝ (Fin n) => e.ofLp i) κ)
    (hsg : ∀ i : Fin n, HasSubgaussianMGF (fun e : EuclideanSpace ℝ (Fin n) => e.ofLp i) σ2 κ)
    (hnorm : ∀ j : Fin d, ∑ i : Fin n, (X i j) ^ 2 = n) {t : ℝ} (ht : 0 ≤ t) :
    κ {e | t < linfNorm (designMap Xᵀ e)} ≤
      ENNReal.ofReal (2 * d * Real.exp (-t ^ 2 / (2 * (n : ℝ) * (σ2 : ℝ)))) := by
  let rate := Real.exp (-t ^ 2 / (2 * (n : ℝ) * (σ2 : ℝ)))
  let col := fun (j : Fin d) (e : EuclideanSpace ℝ (Fin n)) =>
    ∑ i : Fin n, X i j * e.ofLp i
  have hSG (j : Fin d) : HasSubgaussianMGF (col j) (n * σ2) κ := by
    have hind := hindep.comp (fun (i : Fin n) (x : ℝ) => X i j * x)
      (fun _ => measurable_const.mul (measurable_id : Measurable (id : ℝ → ℝ)))
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (h_indep := hind)
      (fun i _ => (hsg i).const_mul (X i j))
    let a : Fin n → ℝ≥0 := fun i => ⟨(X i j) ^ 2, sq_nonneg (X i j)⟩
    have heq : (∑ i : Fin n, a i * σ2) = (n : ℝ≥0) * σ2 := by
      apply NNReal.eq
      push_cast
      change (∑ i : Fin n, (X i j) ^ 2 * (σ2 : ℝ)) = (n : ℝ) * σ2
      rw [← Finset.sum_mul, hnorm]
    exact heq ▸ hsum
  have hTail (j : Fin d) : κ {e | t < |col j e|} ≤ ENNReal.ofReal (2 * rate) := by
    have hp := (hSG j).measure_ge_le ht
    have hm := (hSG j).neg.measure_ge_le ht
    simp only [NNReal.coe_mul, NNReal.coe_natCast] at hp hm
    have hp' : κ {e | t ≤ col j e} ≤ ENNReal.ofReal rate := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top κ _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [measureReal_def, rate, mul_assoc] using hp
    have hm' : κ {e | t ≤ -col j e} ≤ ENNReal.ofReal rate := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top κ _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [measureReal_def, rate, mul_assoc, Pi.neg_apply] using hm
    have hsubset : {e | t < |col j e|} ⊆ {e | t ≤ col j e} ∪ {e | t ≤ -col j e} := by
      intro e he
      have he' : t < |col j e| := he
      change t ≤ col j e ∨ t ≤ -col j e
      rcases le_or_gt 0 (col j e) with h | h
      · exact Or.inl (by simpa only [abs_of_nonneg h] using he'.le)
      · exact Or.inr (by simpa only [abs_of_neg h] using he'.le)
    calc
      _ ≤ κ {e | t ≤ col j e} + κ {e | t ≤ -col j e} :=
        (measure_mono hsubset).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal rate + ENNReal.ofReal rate := add_le_add hp' hm'
      _ = _ := by
        have hr : 0 ≤ rate := (Real.exp_pos _).le
        rw [← ENNReal.ofReal_add hr hr, ← two_mul rate]
  have heq : {e | t < linfNorm (designMap Xᵀ e)} = ⋃ j : Fin d, {e | t < |col j e|} := by
    ext e
    simp only [mem_ofPred_eq, mem_iUnion, linfNorm]
    rw [lt_ciSup_iff (Set.finite_range _).bddAbove]
    simp only [col, coordinate_score]
  rw [heq]
  calc
    _ ≤ ∑' j : Fin d, κ {e | t < |col j e|} := measure_iUnion_le _
    _ ≤ ∑' _j : Fin d, ENNReal.ofReal (2 * rate) := ENNReal.tsum_le_tsum hTail
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [rate]
      ring

/-- ECON Theorem 29.3. The Lasso prediction and coefficient errors on the
restricted-eigenvalue and score event, with its explicit probability bound.
The design law and Gaussian or sub-Gaussian error kernel encode conditional
independence and a uniform conditional variance proxy. -/
theorem theorem_29_3 {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (ν : Measure (Matrix (Fin n) (Fin d) ℝ)) [IsProbabilityMeasure ν]
    (K : Kernel (Matrix (Fin n) (Fin d) ℝ) (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel K]
    (σ2 : ℝ≥0) (hσ : 0 < σ2)
    (hNoise : ∀ᵐ X ∂ν,
      iIndepFun (fun i : Fin n => fun e : EuclideanSpace ℝ (Fin n) => e.ofLp i) (K X) ∧
      (∀ i : Fin n, HasSubgaussianMGF
        (fun e : EuclideanSpace ℝ (Fin n) => e.ofLp i) σ2 (K X)) ∧
      (∀ j : Fin d, ∑ i : Fin n, (X i j) ^ 2 = n))
    (β : EuclideanSpace ℝ (Fin d)) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    let S := coefficientSupport β
    let s : ℝ := S.card
    let lam := C * Real.sqrt ((n : ℝ) * Real.log d)
    let G : Set (Matrix (Fin n) (Fin d) ℝ) := {X | RestrictedEigenvalue X S (c ^ 2) 3}
    let E : Set (Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {z | z.1 ∈ G ∧ linfNorm (designMap z.1ᵀ z.2) ≤ lam / 4}
    ν G - ENNReal.ofReal (2 * (d : ℝ) ^ (1 - C ^ 2 / (32 * (σ2 : ℝ)))) ≤ (ν ⊗ₘ K) E ∧
    ∀ z ∈ E, ∀ b,
      IsLassoEstimator z.1 (designMap z.1 β + z.2) (lam / (2 * (n : ℝ))) b →
      let Δ := b - β
      (1 / (n : ℝ)) * ‖designMap z.1 Δ‖ ^ 2 ≤ 9 * C ^ 2 / (4 * c ^ 2) * (s * Real.log d / n) ∧
      l1Norm Δ ≤ 6 * C / c ^ 2 * s * Real.sqrt (Real.log d / n) ∧
      ‖Δ‖ ≤ 3 * C / (2 * c ^ 2) * Real.sqrt (s * Real.log d / n) := by
  let S := coefficientSupport β
  let s : ℝ := S.card
  let lam := C * Real.sqrt ((n : ℝ) * Real.log d)
  let G : Set (Matrix (Fin n) (Fin d) ℝ) := {X | RestrictedEigenvalue X S (c ^ 2) 3}
  let E : Set (Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {z | z.1 ∈ G ∧ linfNorm (designMap z.1ᵀ z.2) ≤ lam / 4}
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlog := Real.log_pos hdR
  have hσR : 0 < (σ2 : ℝ) := hσ
  have hp : 0 < lam := mul_pos hC (Real.sqrt_pos.mpr (mul_pos hnR hlog))
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  constructor
  · let bad : Set (Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin n)) :=
      {z | lam / 4 < linfNorm (designMap z.1ᵀ z.2)}
    have hbad : MeasurableSet bad := by
      dsimp [bad]
      rw [badScore_eq_iUnion]
      exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (by fun_prop))
    have hGT : (ν ⊗ₘ K) (Prod.fst ⁻¹' G) = ν G := by
      have hG : MeasurableSet G := measurableSet_restrictedEigenvalue measurable_id S _ _
      rw [← Measure.map_apply measurable_fst hG]
      exact congrArg (fun m : Measure (Matrix (Fin n) (Fin d) ℝ) => m G)
        (Measure.fst_compProd ν K)
    have hpart : Prod.fst ⁻¹' G ⊆ E ∪ bad := by
      intro z hz
      by_cases h : lam / 4 < linfNorm (designMap z.1ᵀ z.2)
      · exact Or.inr h
      · exact Or.inl ⟨hz, le_of_not_gt h⟩
    have hexp : -(lam / 4) ^ 2 / (2 * (n : ℝ) * (σ2 : ℝ)) =
        -(C ^ 2 / (32 * (σ2 : ℝ))) * Real.log d := by
      dsimp [lam]
      field_simp [hnR.ne', hσR.ne']
      rw [Real.sq_sqrt (mul_nonneg hnR.le hlog.le)]
      ring
    have hpow : 2 * (d : ℝ) * Real.exp (-(lam / 4) ^ 2 /
        (2 * (n : ℝ) * (σ2 : ℝ))) = 2 * (d : ℝ) ^ (1 - C ^ 2 / (32 * (σ2 : ℝ))) := by
      have hd0 : (0 : ℝ) < d := by linarith
      rw [hexp, Real.rpow_def_of_pos hd0]
      calc
        _ = 2 * (Real.exp (Real.log d) *
            Real.exp (-(C ^ 2 / (32 * (σ2 : ℝ))) * Real.log d)) := by
          rw [Real.exp_log hd0, mul_assoc]
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring
    have hb : (ν ⊗ₘ K) bad ≤ ENNReal.ofReal (2 * (d : ℝ) ^
        (1 - C ^ 2 / (32 * (σ2 : ℝ)))) := by
      rw [Measure.compProd_apply hbad, ← hpow]
      calc
        _ ≤ ∫⁻ _X, ENNReal.ofReal (2 * (d : ℝ) * Real.exp (-(lam / 4) ^ 2 /
            (2 * (n : ℝ) * (σ2 : ℝ)))) ∂ν :=
          lintegral_mono_ae <| hNoise.mono fun X hX =>
            score_tail X (K X) σ2 hX.1 hX.2.1 hX.2.2 (by positivity)
        _ = _ := by simp
    have hu := (measure_mono hpart).trans (measure_union_le (μ := ν ⊗ₘ K) E bad)
    rw [hGT] at hu
    exact tsub_le_iff_right.mpr (hu.trans (add_le_add le_rfl hb))
  · intro z hz b hb
    change z.1 ∈ G ∧ linfNorm (designMap z.1ᵀ z.2) ≤ lam / 4 at hz
    let l := lam / (2 * (n : ℝ))
    have hl : 0 < l := div_pos hp (by positivity)
    have hScore : (2 / (n : ℝ)) * linfNorm (designMap z.1ᵀ z.2) ≤ l := by
      apply (mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ 2 / (n : ℝ))).trans_eq
      dsimp [l]
      ring
    have hSupp : ∀ j ∉ S, β.ofLp j = 0 := by
      intro j hj
      simpa [S, coefficientSupport] using hj
    have h := lasso_event_bounds z.1 β b z.2 S hSupp hn (sq_pos_of_pos hc) hl hz.1 hScore hb
    have hr : 0 ≤ Real.log d / n := div_nonneg hlog.le hnR.le
    have hl' : l = (C / 2) * Real.sqrt (Real.log d / n) := by
      have hsqrt : Real.sqrt ((n : ℝ) * Real.log d) =
          n * Real.sqrt (Real.log d / n) := by
        calc
          _ = Real.sqrt ((n : ℝ) ^ 2 * (Real.log d / n)) := by congr 1; field_simp
          _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]
      dsimp [l, lam]
      rw [hsqrt]
      field_simp
    have hs : 0 ≤ s := Nat.cast_nonneg _
    rcases h with ⟨h₁, h₂, h₃⟩
    refine ⟨h₁.trans_eq ?_, h₂.trans_eq ?_, h₃.trans_eq ?_⟩
    · rw [hl', mul_pow, Real.sq_sqrt hr]
      ring
    · rw [hl']
      ring
    · rw [show s * Real.log d / n = s * (Real.log d / n) by ring, Real.sqrt_mul hs, hl']
      ring

end Hansen_METRICS.Ch29
