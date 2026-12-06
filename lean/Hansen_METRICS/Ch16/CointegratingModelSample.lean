import Hansen_METRICS.Ch16.CointegratingFiniteFWL
import Hansen_METRICS.Ch16.MixingFunctionalLimit

noncomputable section

open Function Filter MeasureTheory Set Matrix
open scoped Matrix ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.19. The real sample response equals its cointegrating
design times the structural coefficients plus the contemporaneous error. -/
theorem cointegrating_sample_model_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (Y u : VectorSeries Ω (m+1)) (beta : Fin m → ℝ) (mu drift : ℝ) (trend : Bool)
    (hDrift : trend = false → drift = 0)
    (hRelation : ∀ t, ∀ᵐ ω ∂P,
      (Y t ω).ofLp 0 = mu+drift*(t : ℝ) +
        (∑ j : Fin m, beta j * (Y t ω).ofLp j.succ) + (u t ω).ofLp 0) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (i : Fin n),
      let D := cointegratingDeterministicDesign n trend
      let X := cointegratingStochasticDesign n (fun t => Y t ω)
      let A := Matrix.fromCols D X
      let a : Fin (if trend then 2 else 1) → ℝ := fun j => if j.val = 0 then mu else drift
      (Y ((i.val:ℤ)+1) ω).ofLp 0 = (A *ᵥ Sum.elim a beta) i + (u ((i.val:ℤ)+1) ω).ofLp 0 := by
  filter_upwards [ae_all_iff.mpr hRelation] with ω hω n i
  intro D X A a
  rw [hω ((i.val:ℤ)+1)]
  have hA : A *ᵥ Sum.elim a beta = D *ᵥ a + X *ᵥ beta :=
    Matrix.fromCols_mulVec_sumElim _ _ _ _
  rw [hA]
  have hX : (X *ᵥ beta) i = ∑ j : Fin m, beta j * (Y ((i.val:ℤ)+1) ω).ofLp j.succ := by
    simp [Matrix.mulVec,dotProduct,X,cointegratingStochasticDesign,mul_comm]
  have hD : (D *ᵥ a) i = mu + drift * (((i.val:ℤ)+1):ℝ) := by
    subst D a
    cases trend
    · have hd := hDrift rfl
      simp [Matrix.mulVec,dotProduct,cointegratingDeterministicDesign,hd]
    · simp [Matrix.mulVec,dotProduct,cointegratingDeterministicDesign,Fin.sum_univ_two]
      ring
  rw [Pi.add_apply,hD,hX]
  push_cast
  ring

/-- ECON Theorem 16.19. Each common-trend level is its initial level,
the deterministic drift, and the cumulative short-run increments. -/
theorem cointegrating_commonLevel_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (Y u : VectorSeries Ω (m+1)) (drift : Fin m → ℝ)
    (hCommon : ∀ t, ∀ᵐ ω ∂P, ∀ j : Fin m,
      (Y t ω).ofLp j.succ - (Y (t-1) ω).ofLp j.succ = drift j + (u t ω).ofLp j.succ) :
    ∀ᵐ ω ∂P, ∀ (t : ℕ) (j : Fin m),
      (Y (t:ℤ) ω).ofLp j.succ =
        (Y 0 ω).ofLp j.succ+(t:ℝ)*drift j+(vectorPartialSum u t ω).ofLp j.succ := by
  filter_upwards [ae_all_iff.mpr hCommon] with ω hω
  have hS (t : ℕ) (j : Fin (m+1)) :
      (vectorPartialSum u t ω).ofLp j =
        ∑ i ∈ Finset.range t, (u ((i:ℤ)+1) ω).ofLp j := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin t, u ((i.val:ℤ)+1) ω) = _
    rw [map_sum]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (u ((i:ℤ)+1) ω).ofLp j) t
  intro t j
  induction t with
  | zero => simp [hS]
  | succ t ih =>
    have hstep := hω ((t:ℤ)+1) j
    rw [add_sub_cancel_right,sub_eq_iff_eq_add] at hstep
    have hC : ((t+1:ℕ):ℤ) = (t:ℤ)+1 := by simp
    rw [hC,hstep,ih,hS,hS,Finset.sum_range_succ,Nat.cast_succ]
    ring

end Hansen_METRICS.Ch16
