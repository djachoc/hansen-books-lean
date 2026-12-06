import Hansen_METRICS.Ch16.VectorAutoregression
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import StatLean.AsymptoticStatistics.EmpiricalProcess.Donsker
import Mathlib.MeasureTheory.Measure.Continuity

noncomputable section

open Filter Matrix MeasureTheory Set AsymptoticStatistics
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- The normalized Johansen pencil has roots in the unit interval. Its
response block bounds the number of nonzero roots, even when deterministic
terms make the lagged-level block wider than the response block. -/
theorem johansen_pencil_range_and_rank {n m k : ℕ}
    (U₀ : Matrix (Fin n) (Fin m) ℝ) (U₁ : Matrix (Fin n) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ)
    (hV : Vᵀ * (U₁ᵀ * U₁) * V = 1)
    (hP : (U₁ᵀ * U₀ * (U₀ᵀ * U₀)⁻¹ * U₀ᵀ * U₁) * V =
      (U₁ᵀ * U₁) * V * diagonal lam) :
    (∀ j, 0 ≤ lam j ∧ lam j ≤ 1) ∧ Fintype.card {j // lam j ≠ 0} ≤ m := by
  classical
  let P := U₀ * (U₀ᵀ * U₀)⁻¹ * U₀ᵀ
  let G := U₁ᵀ * U₁
  let Q := U₁ᵀ * P * U₁
  have hQ : Q * V = G * V * diagonal lam := by
    simpa only [Q, P, G, Matrix.mul_assoc] using hP
  have hD : Vᵀ * Q * V = diagonal lam := by
    rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show Vᵀ * G * V = 1 from hV, Matrix.one_mul]
  have hGram : (U₀ᵀ * U₀).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self U₀
  have hPpd : P.PosSemidef := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hGram.inv.mul_mul_conjTranspose_same U₀
  have hPid : P * P = P := by
    by_cases hdet : IsUnit (U₀ᵀ * U₀).det
    · simp only [P]
      calc
        U₀ * (U₀ᵀ * U₀)⁻¹ * U₀ᵀ * (U₀ * (U₀ᵀ * U₀)⁻¹ * U₀ᵀ) =
            U₀ * ((U₀ᵀ * U₀)⁻¹ * (U₀ᵀ * U₀)) * (U₀ᵀ * U₀)⁻¹ * U₀ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    · simp [P, Matrix.nonsing_inv_apply_not_isUnit _ hdet]
  have hPcomp : (1 - P).PosSemidef := by
    have hSym : Pᵀ = P := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (show Pᴴ = P from hPpd.1)
    have hSquare : (1 - P)ᵀ * (1 - P) = 1 - P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hSym, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
        Matrix.one_mul, hPid, sub_self, sub_zero]
    have hPos := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSquare] at hPos
  have hQpd : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPpd.conjTranspose_mul_mul_same U₁
  have hRem : (G - Q).PosSemidef := by
    simpa only [G, Q, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using
      hPcomp.conjTranspose_mul_mul_same U₁
  have hDpd : (diagonal lam).PosSemidef := by
    have h := hQpd.conjTranspose_mul_mul_same V
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hD] at h
  have hDrem : (1 - diagonal lam).PosSemidef := by
    have h := hRem.conjTranspose_mul_mul_same V
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      show Vᵀ * G * V = 1 from hV, hD] at h
  refine ⟨fun j => ⟨by simpa using hDpd.diag_nonneg (i := j), ?_⟩, ?_⟩
  · have hj : 0 ≤ (1 - diagonal lam : Matrix (Fin k) (Fin k) ℝ) j j :=
      hDrem.diag_nonneg
    simpa using hj
  · rw [← Matrix.rank_diagonal, ← hD]
    calc
      _ ≤ Q.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = ((U₁ᵀ * U₀) * ((U₀ᵀ * U₀)⁻¹ * U₀ᵀ * U₁)).rank := by
        simp only [Q, P, Matrix.mul_assoc]
      _ ≤ (U₁ᵀ * U₀).rank := Matrix.rank_mul_le_left _ _
      _ ≤ m := (Matrix.rank_mul_le_right _ _).trans
        (by simpa using Matrix.rank_le_card_width U₀)

/-- In the exact finite-sample pencil, the additional deterministic
regressors can add zero roots only. -/
theorem johansen_sample_deterministic_root_zero {m : ℕ} (n p : ℕ)
    (model : JohansenDeterministic) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (lam : Fin (m+model.longColumns) → ℝ) (horder : Antitone lam)
    (V : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ)
    (hV : Vᵀ * (johansenSamplePencil n p model Y).2 * V = 1)
    (hP : (johansenSamplePencil n p model Y).1 * V =
      (johansenSamplePencil n p model Y).2 * V * diagonal lam) :
    (∀ j, 0 ≤ lam j ∧ lam j ≤ 1) ∧ ∀ j, m ≤ j.val → lam j = 0 := by
  classical
  unfold johansenSamplePencil at hV hP
  obtain ⟨hrange, hcard⟩ := johansen_pencil_range_and_rank _ _ V lam hV hP
  refine ⟨hrange, fun j hj => ?_⟩
  by_contra hne
  have hpos : 0 < lam j := lt_of_le_of_ne (hrange j).1 (Ne.symm hne)
  let into : Fin (m+1) → {i // lam i ≠ 0} :=
    fun i =>
      let f : Fin (m+model.longColumns) := ⟨i.val, by omega⟩
      ⟨f, (hpos.trans_le (horder (show f ≤ j by
        exact Fin.le_iff_val_le_val.mpr (by dsimp [f]; omega)))).ne'⟩
  have hinj : Function.Injective into := by
    intro i i' h
    exact Fin.ext (congrArg (fun x => x.val.val) h)
  have hc := Fintype.card_le_of_injective into hinj
  rw [Fintype.card_fin] at hc
  omega

/-- Quantitative log approximation used for the small Johansen roots. -/
theorem johansen_log_root_bound {x : ℝ} (hhalf : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have hx' : 0 < 1 - x := by linarith
  have hlo := Real.log_le_sub_one_of_pos hx'
  have hhi := Real.one_sub_inv_le_log_of_pos hx'
  have h := (div_le_iff₀ hx').2 (show x ^ 2 ≤ (2 * x ^ 2) * (1 - x) by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)])
  have hrewrite : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
    field_simp [hx'.ne']
    ring
  constructor
  · linarith
  · linarith

/-- Uniform finite-sample error bound when replacing the small-root trace
statistic by the sum of its scaled generalized eigenvalues. -/
theorem johansen_log_trace_error {k : ℕ} (n : ℕ) (s : Finset (Fin k))
    (lam : Fin k → ℝ) (hsmall : ∀ j ∈ s, 0 ≤ lam j ∧ lam j ≤ 1 / 2) :
    0 ≤ -(n : ℝ) * (∑ j ∈ s, Real.log (1 - lam j)) - (n : ℝ) * ∑ j ∈ s, lam j ∧
      -(n : ℝ) * (∑ j ∈ s, Real.log (1 - lam j)) - (n : ℝ) * ∑ j ∈ s, lam j ≤
        (2 * n : ℝ) * ∑ j ∈ s, (lam j) ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have heq : -(n : ℝ) * (∑ j ∈ s, Real.log (1 - lam j)) -
      (n : ℝ) * ∑ j ∈ s, lam j =
      (n : ℝ) * ∑ j ∈ s, (-Real.log (1 - lam j) - lam j) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [heq]
  constructor
  · exact mul_nonneg hn (Finset.sum_nonneg fun j hj =>
      (johansen_log_root_bound (hsmall j hj).2).1)
  · have hsum := Finset.sum_le_sum fun j hj =>
      (johansen_log_root_bound (hsmall j hj).2).2
    rw [← Finset.mul_sum] at hsum
    exact (mul_le_mul_of_nonneg_left hsum hn).trans_eq (by ring)

/-- An outer weak limit for the scaled sum of the small roots is also the
outer weak limit of the Johansen log trace. No measurability assumptions
on the chosen generalized eigenvalue representatives are needed. -/
theorem johansen_log_trace_outer_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ}
    (s : Finset (Fin k)) (lam : ℕ → Ω → Fin k → ℝ)
    (hNonneg : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ i ∈ s, 0 ≤ lam n ω i)
    (hLim : WeakConvergesOuter (fun _ => P)
      (fun n ω => (n : ℝ) * ∑ i ∈ s, lam n ω i) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => -(n : ℝ) * ∑ i ∈ s, Real.log (1 - lam n ω i)) ν := by
  let X (n : ℕ) (ω : Ω) := (n : ℝ) * ∑ i ∈ s, lam n ω i
  let Y (n : ℕ) (ω : Ω) := -(n : ℝ) * ∑ i ∈ s, Real.log (1 - lam n ω i)
  refine hLim.slutsky_of_tendstoInOuterProbability_dist ?_
  intro δ hδ
  change Tendsto (fun n => P.real {ω | δ ≤ dist (X n ω) (Y n ω)}) atTop (𝓝 0)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg, ?_⟩
  intro η hη
  let C (j : ℕ) := Ici (j : ℝ)
  have hEmpty : (⋂ j, C j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j, hj⟩ := exists_nat_gt x
    exact hj.not_ge (mem_iInter.mp hx j)
  have hTail : Tendsto (fun j => ν (C j)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := ν), ← hEmpty]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun a b hab => Ici_subset_Ici.mpr (by exact_mod_cast hab))
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨j, hj, hνj⟩ : ∃ j : ℕ, 0 < j ∧ ν (C j) < ENNReal.ofReal η := by
    exact ((eventually_gt_atTop (0 : ℕ)).and
      (hTail.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη)))).exists
  let A (n : ℕ) := {ω | X n ω ∈ C j}
  have hBound := limsup_outerMeasureStar_preimage_isClosed_le hLim
    (isClosed_Ici (a := (j : ℝ)))
  have hEventually : ∀ᶠ n in atTop, P.outerMeasureStar (A n) < ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (hBound.trans_lt hνj)
  let maxN : ℝ := max (2 * j) (2 * (j : ℝ) ^ 2 / δ)
  have hBig : ∀ᶠ n : ℕ in atTop, maxN < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop maxN
  filter_upwards [hEventually, hNonneg, hBig] with n hB hn hN
  have hJ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hBound₁ : (2 * (j : ℝ)) < n := (le_max_left _ _).trans_lt hN
  have hN' : 0 < (n : ℝ) := (by positivity : (0 : ℝ) < 2 * j).trans hBound₁
  have hBound₂ : 2 * (j : ℝ) ^ 2 / n < δ := by
    apply (div_lt_iff₀ hN').mpr
    have h := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
    simpa only [mul_comm] using h
  have hSub : ∀ᵐ ω ∂P, ω ∈ {ω | δ ≤ dist (X n ω) (Y n ω)} → ω ∈ A n := by
    filter_upwards [hn] with ω hw hbad
    by_contra hX
    have hX' : X n ω < j := lt_of_not_ge hX
    let q := ∑ i ∈ s, lam n ω i
    have hq₀ : 0 ≤ q := Finset.sum_nonneg hw
    have hq : q ≤ 1 / 2 := by
      apply le_of_mul_le_mul_left _ hN'
      have hlt : (n : ℝ) * q < j := hX'
      linarith
    have hErr := johansen_log_trace_error n s (lam n ω) (fun i hi =>
      ⟨hw i hi, (Finset.single_le_sum hw hi).trans hq⟩)
    change 0 ≤ Y n ω - X n ω ∧ _ at hErr
    have hDist : dist (X n ω) (Y n ω) ≤ (2 * n : ℝ) * q ^ 2 := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg hErr.1]
      exact hErr.2.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg hw) (by positivity))
    have hRatio : q ≤ (j : ℝ) / n := by
      apply (le_div_iff₀ hN').mpr
      exact (by simpa only [X, q, mul_comm] using hX'.le)
    have hSmall : (2 * n : ℝ) * q ^ 2 < δ := by
      calc
        _ ≤ (2 * n : ℝ) * ((j : ℝ) / n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hRatio 2) (by positivity)
        _ = 2 * (j : ℝ) ^ 2 / n := by field_simp [hN'.ne']
        _ < _ := hBound₂
    exact (not_lt_of_ge hbad) (hDist.trans_lt hSmall)
  have hMass := (measure_mono_ae hSub).trans_lt
    ((AsymptoticStatistics.EmpiricalProcess.measure_le_outerMeasureStar _ _).trans_lt hB)
  simpa only [measureReal_def, ENNReal.toReal_ofReal hη.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hMass

end Hansen_METRICS.Ch16
