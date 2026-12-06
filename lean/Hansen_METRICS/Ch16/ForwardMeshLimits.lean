import Hansen_METRICS.Ch16.ForwardMeshProbability
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Measurability and uniform probability control of matrix forward sums. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- Each fixed forward mesh is measurable on the product of the two path Borel spaces. -/
theorem measurable_unitForwardSum {a b : ℕ} (k : ℕ) :
    Measurable (fun z : UnitPath a × UnitPath b => unitForwardSum k z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hX (s : UnitTime) := (lp.evalCLM ℝ (fun _ : UnitTime × Fin a => ℝ) ∞
    (s,i)).continuous.measurable.comp
    (measurable_fst : Measurable (Prod.fst : UnitPath a × UnitPath b → UnitPath a))
  have hY (s : UnitTime) := (lp.evalCLM ℝ (fun _ : UnitTime × Fin b => ℝ) ∞
    (s,j)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : UnitPath a × UnitPath b → UnitPath b))
  apply Finset.measurable_sum
  intro t _
  exact (hX (unitTimeGrid k t.castSucc)).mul
    ((hY (unitTimeGrid k t.succ)).sub (hY (unitTimeGrid k t.castSucc)))

/-- Each fixed forward mesh on empirical paths is a measurable matrix statistic. -/
theorem measurable_coarse_forward_sample {Ω : Type*} [MeasurableSpace Ω] {a b : ℕ}
    (X : VectorSeries Ω a) (e : VectorSeries Ω b) (hX : ∀ t, Measurable (X t))
    (he : ∀ t, Measurable (e t)) (n k : ℕ) :
    Measurable (fun w => unitForwardSum k (seriesStepPath n (fun t => X t w))
      (normalizedPartialSumPath e n w)) := by
  have hV (s : UnitTime) : Measurable (fun w => (Real.sqrt n)⁻¹ •
      vectorPartialSum e (seriesGridIndex n s).val w) := by
    exact (Finset.measurable_sum Finset.univ
      (fun (i : Fin (seriesGridIndex n s).val) _ => he ((i.val:ℤ)+1))).const_smul
        ((Real.sqrt n)⁻¹ : ℝ)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hA (s : UnitTime) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
    (hX (seriesGridIndex n s).val)
  have hB (s : UnitTime) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hV s)
  apply Finset.measurable_sum
  intro t _
  exact (hA (unitTimeGrid k t.castSucc)).mul
    ((hB (unitTimeGrid k t.succ)).sub (hB (unitTimeGrid k t.castSucc)))

private theorem matrix_norm_small_of_entrywise {a b : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ A : Matrix (Fin a) (Fin b) ℝ,
      (∀ i j, |A i j| < r) → ‖A‖ < ε := by
  let f : (Fin a → Fin b → ℝ) → Matrix (Fin a) (Fin b) ℝ := Matrix.of
  have hf : Continuous f := continuous_pi fun i => continuous_apply i
  obtain ⟨r,hr,hball⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε hε
  refine ⟨r,hr,?_⟩
  intro A hA
  have hB : dist (fun i j => A i j) 0 < r := by
    apply (dist_pi_lt_iff hr).2
    intro i
    apply (dist_pi_lt_iff hr).2
    intro j
    simpa [Real.dist_eq] using hA i j
  have h := @hball (fun i j => A i j) hB
  have hEq : f (fun i j => A i j) = A := by ext; rfl
  have hz : f 0 = 0 := by ext; rfl
  simpa only [hEq, hz, dist_zero_right] using h

set_option maxHeartbeats 2300000 in
/-- Uniform equicontinuity and bounded moments make the difference from a
coarse forward mesh uniformly small in probability. -/
theorem forward_mesh_approximation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℕ}
    (F : Filtration ℤ mΩ) (e : VectorSeries Ω b)
    (hAd : Adapted F e) (hMom : ∀ t, MemLp (e t) 2 P)
    (hZero : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0)
    {C : ℝ} (hC : 0 ≤ C) (hCov : ∀ t, (∫ ω, ‖e t ω‖^2 ∂P) ≤ C)
    (X : ℕ → VectorSeries Ω a) (hX : ∀ n, Adapted F (X n))
    (hOsc : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {w | ∃ s t : UnitTime, dist s t < δ ∧ ∃ i : Fin a,
        ε < |seriesStepPath n (fun r => X n r w) (s,i) -
          seriesStepPath n (fun r => X n r w) (t,i)|} ≤ ENNReal.ofReal η) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ᶠ n in atTop,
      P {w | ε ≤ dist (unitForwardSum n (seriesStepPath n (fun t => X n t w))
          (normalizedPartialSumPath e n w))
        (unitForwardSum k (seriesStepPath n (fun t => X n t w))
          (normalizedPartialSumPath e n w))} ≤ ENNReal.ofReal η := by
  intro ε η hε hη
  obtain ⟨r,hr,hSmall⟩ := matrix_norm_small_of_entrywise (a := a) (b := b) hε
  let D : ℝ := (a : ℝ) * b + 1
  let η₁ := η / (2*D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  let A := Real.sqrt (η₁*r^2/(C+1))
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hCA : C*A^2/r^2 ≤ η₁ := by
    rw [show A^2 = η₁*r^2/(C+1) from Real.sq_sqrt (by positivity)]
    have h₁ : C + 1 ≠ 0 := by positivity
    calc
      _ = C/(C+1)*η₁ := by field_simp [hr.ne',h₁]
      _ ≤ 1*η₁ := by
        refine mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) hη₁.le
      _ = _ := one_mul _
  obtain ⟨δ,hδ,hMod⟩ := hOsc A η₁ hA hη₁
  obtain ⟨N,hN⟩ := exists_nat_gt (2/δ)
  have hNpos : 0 < N := Nat.cast_pos.mp ((show 0 < 2/δ by positivity).trans hN)
  refine ⟨N, fun k hk => ?_⟩
  filter_upwards [hMod, eventually_ge_atTop N] with n hMod' hn
  have hWidth (m : ℕ) (hm : N ≤ m) : 1/(m : ℝ) < δ/2 := by
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (hNpos.trans_le hm)
    have hnm := hN.trans_le (Nat.cast_le.mpr hm)
    apply (div_lt_iff₀ hm').2
    have h := (div_lt_iff₀ hδ).1 hnm
    nlinarith only [h]
  let S (m : ℕ) (w : Ω) := unitForwardSum m (seriesStepPath n (fun t => X n t w))
    (normalizedPartialSumPath e n w)
  let E (p : Fin a × Fin b) := {w : Ω | r ≤ |S n w p.1 p.2 - S k w p.1 p.2|}
  have hE (p : Fin a × Fin b) : P (E p) ≤ ENNReal.ofReal (2*η₁) := by
    have hw : 1/(k : ℝ)+1/(n : ℝ) < δ := by linarith only [hWidth k hk, hWidth n hn]
    refine (forwardMesh_coordinate_probability F e hAd hMom hZero hCov (X n) (hX n)
      p.1 p.2 (hNpos.trans_le hn) (hNpos.trans_le hk) hr hA.le hw).trans ?_
    calc
      _ ≤ ENNReal.ofReal η₁ + ENNReal.ofReal η₁ := add_le_add hMod' (ENNReal.ofReal_le_ofReal hCA)
      _ = _ := by rw [← ENNReal.ofReal_add hη₁.le hη₁.le, two_mul]
  have hSub : {w | ε ≤ dist (S n w) (S k w)} ⊆ ⋃ p, E p := by
    intro w hw
    by_contra h
    have hentry (i : Fin a) (j : Fin b) : |(S n w - S k w) i j| < r := by
      exact lt_of_not_ge fun hbad => h (mem_iUnion.2 ⟨(i,j),hbad⟩)
    change ε ≤ dist (S n w) (S k w) at hw
    exact (not_le_of_gt (hSmall _ hentry)) (by simpa only [dist_eq_norm] using hw)
  calc
    _ ≤ P (⋃ p, E p) := measure_mono hSub
    _ ≤ ∑' p, P (E p) := measure_iUnion_le E
    _ ≤ ∑' _p : Fin a × Fin b, ENNReal.ofReal (2*η₁) := ENNReal.tsum_le_tsum hE
    _ = ENNReal.ofReal ((a:ℝ)*b*(2*η₁)) := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg a), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [η₁]; field_simp [hD.ne']; dsimp [D]; nlinarith)

end Hansen_METRICS.Ch16
