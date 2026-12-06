import Hansen_METRICS.Ch16.TimeSeriesModels
import Hansen_METRICS.Ch16.WoldRepresentation
import Hansen_METRICS.Ch16.StableARMATransfer
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section

open Filter MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

private def lpCoordinate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) : TimeSeriesL2 P m →L[ℝ] Lp ℝ 2 P :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).compLpL 2 P

private theorem lpCoordinate_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) (X : TimeSeriesL2 P m) :
    ∀ᵐ ω ∂P, lpCoordinate i X ω = (X ω).ofLp i :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem memLp_coordinate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) (X : TimeSeriesL2 P m) :
    MemLp (fun ω => (X ω).ofLp i) 2 P :=
  (memLp_congr_ae (lpCoordinate_ae i X)).1 (Lp.memLp (lpCoordinate i X))

private theorem innovationCrossMoment_eq_inner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (X Y : TimeSeriesL2 P m) (i j : Fin m) :
    innovationCrossMoment X Y i j = ⟪lpCoordinate i X, lpCoordinate j Y⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold innovationCrossMoment
  apply integral_congr_ae
  filter_upwards [lpCoordinate_ae i X, lpCoordinate_ae j Y] with ω hX hY
  simp only [Real.inner_apply, hX, hY]

private theorem innovationCrossMoment_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {X Y : ℕ → TimeSeriesL2 P m} {u v : TimeSeriesL2 P m}
    (hX : HasSum X u) (hY : HasSum Y v) (i j : Fin m) :
    innovationCrossMoment u v i j = ∑' a, ∑' b, innovationCrossMoment (X a) (Y b) i j := by
  simp only [innovationCrossMoment_eq_inner]
  have ha := (hX.mapL (lpCoordinate i)).mapL (innerSLFlip ℝ (lpCoordinate j v))
  have hb (a : ℕ) := (hY.mapL (lpCoordinate j)).mapL (innerSL ℝ (lpCoordinate i (X a)))
  have hba (a : ℕ) : (∑' b, ⟪lpCoordinate i (X a), lpCoordinate j (Y b)⟫) =
      ⟪lpCoordinate i (X a), lpCoordinate j v⟫ := (hb a).tsum_eq
  simp_rw [hba]
  exact ha.tsum_eq.symm

/-- Applying two coefficient matrices transforms the innovation cross moment. -/
theorem innovationCrossMoment_woldApply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (X Y : TimeSeriesL2 P m) :
    innovationCrossMoment (woldApply A X) (woldApply B Y) =
      A * innovationCrossMoment X Y * Bᵀ := by
  ext i j
  unfold innovationCrossMoment
  calc
    (∫ ω, (woldApply A X ω).ofLp i * (woldApply B Y ω).ofLp j ∂P) =
        ∫ ω, (∑ a, A i a * (X ω).ofLp a) * (∑ b, B j b * (Y ω).ofLp b) ∂P := by
      apply integral_congr_ae
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp X,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B).coeFn_compLp Y] with ω hX hY
      change (woldApply A X ω) = _ at hX
      change (woldApply B Y ω) = _ at hY
      rw [hX, hY, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
      rfl
    _ = (A * Matrix.of (fun i j => ∫ ω, (X ω).ofLp i * (Y ω).ofLp j ∂P) * Bᵀ) i j := by
      have hEn (a b : Fin m) :
          Integrable (fun ω => (A i a * (X ω).ofLp a) * (B j b * (Y ω).ofLp b)) P :=
        ((memLp_coordinate a X).const_mul _).integrable_mul ((memLp_coordinate b Y).const_mul _)
      have hd (ω : Ω) : (∑ a, A i a * (X ω).ofLp a) * (∑ b, B j b * (Y ω).ofLp b) =
          ∑ a, ∑ b, (A i a * (X ω).ofLp a) * (B j b * (Y ω).ofLp b) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      simp_rw [hd]
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hEn a b))]
      simp_rw [integral_finsetSum _ (fun b _ => hEn _ b)]
      conv_lhs =>
        enter [2, a, 2, b]
        rw [show (fun ω => (A i a * (X ω).ofLp a) * (B j b * (Y ω).ofLp b)) =
          (fun ω => (A i a * B j b) * ((X ω).ofLp a * (Y ω).ofLp b)) from funext (fun _ => by ring),
          integral_const_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem hasSum_matrix_entry {ι : Type*} {m : ℕ}
    {f : ι → Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hf : HasSum f A) (i j : Fin m) : HasSum (fun x => f x i j) (A i j) :=
  hf.map (Matrix.entryLinearMap ℝ ℝ i j) (continuous_id.matrix_elem i j)

private theorem movingAverage_lag_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (U E : ℤ → TimeSeriesL2 P m) (psi : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ t, U t =ᵐ[P] u t)
    (hWhite : ∀ t s, innovationCrossMoment (E t) (E s) =
      if t = s then innovationCrossMoment (E 0) (E 0) else 0)
    (hRep : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (psi j) (E (t-j))) (U t))
    (h : ℤ) :
    let f (p : ℕ × ℕ) := psi p.1 * innovationCrossMoment (E 0) (E 0) * (psi p.2)ᵀ
    let lag (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
    Summable f → seriesLagCovariance P u h = ∑' p : {p // lag p = h}, f p.1 := by
  intro f lag hF
  ext i j
  have hae : seriesLagCovariance P u h i j = innovationCrossMoment (U 0) (U (-h)) i j := by
    apply integral_congr_ae
    filter_upwards [hU 0, hU (-h)] with ω h0 hh
    rw [h0, hh]
  let s : Set (ℕ × ℕ) := {p | lag p = h}
  let g (p : ℕ × ℕ) := s.indicator (fun q => f q i j) p
  have hEntry : Summable (fun p => f p i j) := (hasSum_matrix_entry hF.hasSum i j).summable
  have hG : Summable g := hEntry.indicator s
  have hTerm (a b : ℕ) :
      innovationCrossMoment (woldApply (psi a) (E (0 - a)))
        (woldApply (psi b) (E (-h - b))) i j = g (a,b) := by
    rw [innovationCrossMoment_woldApply, hWhite]
    have ht : (0 : ℤ) - (a : ℤ) = -h - (b : ℤ) ↔ lag (a,b) = h := by
      change 0 - (a : ℤ) = -h - (b : ℤ) ↔ (a : ℤ) - (b : ℤ) = h
      omega
    by_cases hp : lag (a,b) = h
    · have hs : (a,b) ∈ s := hp
      rw [ite_eq_left (ht.mpr hp)]
      simp [g, hs, f]
    · have hs : (a,b) ∉ s := hp
      rw [ite_eq_right (fun he => hp (ht.mp he))]
      simp [g, hs]
  have hFiber : Summable (fun p : {p // lag p = h} => f p.1) :=
    hF.subtype (fun p => lag p = h)
  calc
    _ = ∑' a, ∑' b, g (a,b) := by
      rw [hae, innovationCrossMoment_tsum (hRep 0) (hRep (-h))]
      simp_rw [hTerm]
    _ = ∑' p, g p :=
      (hG.tsum_prod' fun a => hG.comp_injective (show Function.Injective (fun b => (a,b)) from
        fun _ _ hb => congrArg Prod.snd hb)).symm
    _ = ∑' p : {p // lag p = h}, f p.1 i j := (tsum_subtype s _).symm
    _ = _ := (hasSum_matrix_entry hFiber.hasSum i j).tsum_eq

private theorem summable_fiber_sums {ι κ V : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] {f : ι → V} (hf : Summable (fun p => ‖f p‖)) (lag : ι → κ) :
    Summable (fun h => ‖∑' p : {p // lag p = h}, f p.1‖) ∧
      (∑' h, ∑' p : {p // lag p = h}, f p.1) = ∑' p, f p := by
  have hNormLag : Summable (fun h => ∑' p : {p // lag p = h}, ‖f p.1‖) :=
    (hf.hasSum.tsum_fiberwise lag).summable
  exact ⟨hNormLag.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h =>
    norm_tsum_le_tsum_norm (hf.subtype (fun p => lag p = h))),
    (hf.of_norm.hasSum.tsum_fiberwise lag).tsum_eq⟩

private theorem summable_norm_matrix_transpose {m : ℕ}
    {psi : ℕ → Matrix (Fin m) (Fin m) ℝ} (h : Summable (fun n => ‖psi n‖)) :
    Summable (fun n => ‖(psi n)ᵀ‖) :=
  h.congr fun n => by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- The absolutely summable moving-average covariance and its long-run sum. -/
theorem movingAverage_longRunCovariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (U E : ℤ → TimeSeriesL2 P m) (psi : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ t, U t =ᵐ[P] u t)
    (hWhite : ∀ t s, innovationCrossMoment (E t) (E s) =
      if t = s then innovationCrossMoment (E 0) (E 0) else 0)
    (hAbs : Summable (fun j => ‖psi j‖))
    (hRep : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (psi j) (E (t-j))) (U t)) :
    Summable (fun h : ℤ => ‖seriesLagCovariance P u h‖) ∧
    seriesLongRunCovariance P u =
      (∑' j, psi j) * innovationCrossMoment (E 0) (E 0) * (∑' j, psi j)ᵀ := by
  classical
  let S := innovationCrossMoment (E 0) (E 0)
  let f (p : ℕ × ℕ) := psi p.1 * S * (psi p.2)ᵀ
  let lag (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  have hLeft : Summable (fun j => ‖psi j * S‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)
      (hAbs.mul_right ‖S‖)
  have hRight : Summable (fun j => ‖(psi j)ᵀ‖) := summable_norm_matrix_transpose hAbs
  have hFnorm : Summable (fun p => ‖f p‖) :=
    Summable.mul_norm (f := fun j : ℕ => psi j * S) (g := fun j : ℕ => (psi j)ᵀ) hLeft hRight
  have hF : Summable f := Summable.of_norm (f := f) hFnorm
  have hLag (h : ℤ) : seriesLagCovariance P u h = ∑' p : {p // lag p = h}, f p.1 := by
    exact movingAverage_lag_covariance u U E psi hU hWhite hRep h hF
  have hFiber := summable_fiber_sums (f := f) hFnorm lag
  constructor
  · exact hFiber.1.congr fun h => congrArg norm (hLag h).symm
  · calc
      seriesLongRunCovariance P u = ∑' h : ℤ, ∑' p : {p // lag p = h}, f p.1 := by
        unfold seriesLongRunCovariance
        exact tsum_congr hLag
      _ = ∑' p, f p := hFiber.2
      _ = (∑' j, psi j * S) * (∑' j, (psi j)ᵀ) :=
        (tsum_mul_tsum_of_summable_norm (f := fun j : ℕ => psi j * S)
          (g := fun j : ℕ => (psi j)ᵀ) hLeft hRight).symm
      _ = _ := by rw [Summable.tsum_mul_right S (Summable.of_norm (f := psi) hAbs), Matrix.transpose_tsum]

/-- Summing the stable ARMA coefficient equation gives the transfer at one. -/
theorem arma_summed_transfer {m p q : ℕ} (psi : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ)
    (B : Fin (q+1) → Matrix (Fin m) (Fin m) ℝ)
    (hAbs : Summable (fun n => ‖psi n‖))
    (hA : IsUnit (∑ j, A j))
    (hConv : ∀ n : ℕ, (∑ j, if j.val ≤ n then A j * psi (n-j.val) else 0) =
      if hn : n < q+1 then B ⟨n,hn⟩ else 0) :
    (∑' n, psi n) = (∑ j, A j)⁻¹ * (∑ j, B j) := by
  let f (j : Fin (p+1)) (n : ℕ) := if j.val ≤ n then A j * psi (n-j.val) else 0
  let g (n : ℕ) := if hn : n < q+1 then B ⟨n,hn⟩ else 0
  have hfShift (j : Fin (p+1)) (n : ℕ) : f j (n + j.val) = A j * psi n := by
    simp [f]
  have hfSum (j : Fin (p+1)) : Summable (f j) := by
    apply (summable_nat_add_iff j.val).1
    simpa only [hfShift] using hAbs.of_norm.mul_left (A j)
  have hf (j : Fin (p+1)) : (∑' n, f j n) = A j * (∑' n, psi n) := by
    rw [← (hfSum j).sum_add_tsum_nat_add j.val]
    have hZero : ∑ n ∈ Finset.range j.val, f j n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [f, not_le.mpr (Finset.mem_range.mp hn)]
    simp only [hZero, zero_add, hfShift]
    exact hAbs.of_norm.tsum_mul_left (A j)
  have hg : (∑' n, g n) = ∑ j, B j := by
    rw [tsum_eq_sum (s := Finset.range (q+1))]
    · rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt
    · intro n hn
      exact dite_eq_right (fun h => hn (Finset.mem_range.mpr h))
  have hMul : (∑ j, A j) * (∑' n, psi n) = ∑ j, B j := by
    calc
      _ = ∑ j, ∑' n, f j n := by rw [Finset.sum_mul]; simp_rw [hf]
      _ = ∑' n, g n := by
        rw [← Summable.tsum_finsetSum (fun j _ => hfSum j)]
        exact tsum_congr hConv
      _ = _ := hg
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  calc
    _ = ((∑ j, A j)⁻¹ * (∑ j, A j)) * (∑' n, psi n) := by
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, hMul]

/-- In the scalar case the stable ARMA long-run variance is positive exactly
when the moving-average polynomial is nonzero at one. -/
theorem scalar_arma_long_run_variance_positive {a b sigma : ℝ} (ha : a ≠ 0) (hs : 0 < sigma) :
    0 < (b / a)^2 * sigma ↔ b ≠ 0 := by
  constructor
  · intro h hz
    simp [hz] at h
  · intro hb
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hb ha)) hs


/-- A real, finite matrix lag polynomial evaluated at a complex argument.
The constants and signs are included in the supplied coefficients. -/
def matrixLagPolynomial {m p : ℕ} (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ)
    (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ j, z^j.val • (A j).map Complex.ofReal

private theorem differentiable_matrixLagPolynomial {m p : ℕ} (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ) :
    Differentiable ℂ (matrixLagPolynomial A) := by
  unfold matrixLagPolynomial
  fun_prop

/-- The transfer series of stable real finite ARMA polynomials is
geometrically summable on the complex unit disk. -/
theorem stable_arma_polynomial_series {m p q : ℕ}
    (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ)
    (B : Fin (q+1) → Matrix (Fin m) (Fin m) ℝ)
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (matrixLagPolynomial A z)) :
    ∃ r : ℝ≥0, 1 < r ∧ ∃ psi : ℕ → Matrix (Fin m) (Fin m) ℂ,
      Summable (fun n => ‖psi n‖ * (r : ℝ) ^ n) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n => z^n • psi n)
        ((matrixLagPolynomial A z)⁻¹ * matrixLagPolynomial B z) :=
  stable_transfer_series _ _ (differentiable_matrixLagPolynomial A)
    (differentiable_matrixLagPolynomial B) hStable

private theorem isUnit_lagPolynomial_sum {m p : ℕ} (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ)
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (matrixLagPolynomial A z)) :
    IsUnit (∑ j, A j) := by
  have hOne := hStable 1 (by simp)
  have heq : matrixLagPolynomial A 1 =
      (Complex.ofRealHom.mapMatrix : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ) (∑ j, A j) := by
    rw [map_sum]
    simp only [matrixLagPolynomial, one_pow, one_smul]
    rfl
  rw [heq] at hOne
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hOne
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hc := (Complex.ofRealHom.map_det (∑ j, A j)).symm
  exact (isUnit_iff_ne_zero.mp hdet) (by rw [hc, h, map_zero])

/-- ECON Result (16.5 long-run variance of ARMA differences).
For an absolutely summable moving average, the long-run covariance is
the innovation covariance multiplied on both sides by the summed coefficients.
For stable finite ARMA polynomials, the polynomial convolution identity
evaluates that coefficient sum as the AR inverse times the MA polynomial at one. -/
theorem result_16_5_long_run_variance_arma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (U E : ℤ → TimeSeriesL2 P m) (psi : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ t, U t =ᵐ[P] u t)
    (hWhite : ∀ t s, innovationCrossMoment (E t) (E s) =
      if t = s then innovationCrossMoment (E 0) (E 0) else 0)
    (hAbs : Summable (fun j => ‖psi j‖))
    (hRep : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (psi j) (E (t-j))) (U t)) :
    let P1 := ∑' j, psi j
    let S := innovationCrossMoment (E 0) (E 0)
    Summable (fun h : ℤ => ‖seriesLagCovariance P u h‖) ∧
    seriesLongRunCovariance P u = P1 * S * P1ᵀ ∧
    (∀ {p q : ℕ} (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ)
      (B : Fin (q+1) → Matrix (Fin m) (Fin m) ℝ),
      (∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (matrixLagPolynomial A z)) →
      (∀ n : ℕ, (∑ j, if j.val ≤ n then A j * psi (n-j.val) else 0) =
        if hn : n < q+1 then B ⟨n,hn⟩ else 0) →
      seriesLongRunCovariance P u =
        ((∑ j, A j)⁻¹ * (∑ j, B j)) * S * ((∑ j, A j)⁻¹ * (∑ j, B j))ᵀ) := by
  have hc := movingAverage_longRunCovariance u U E psi hU hWhite hAbs hRep
  refine ⟨hc.1, hc.2, ?_⟩
  intro p q A B hStable hConv
  rw [hc.2, arma_summed_transfer psi A B hAbs (isUnit_lagPolynomial_sum A hStable) hConv]

/-- ECON Result (16.5 long-run variance of ARMA differences). Scalar case:
for a stable ARMA difference a(L)ΔY = b(L)e with σ² > 0 the long-run variance
is ω² = σ² b(1)² / a(1)², and it is strictly positive if and only if
b(1) ≠ 0. -/
theorem result_16_5_long_run_variance_arma_scalar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (u : VectorSeries Ω 1)
    (U E : ℤ → TimeSeriesL2 P 1) (psi : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (hU : ∀ t, U t =ᵐ[P] u t)
    (hWhite : ∀ t s, innovationCrossMoment (E t) (E s) =
      if t = s then innovationCrossMoment (E 0) (E 0) else 0)
    (hAbs : Summable (fun j => ‖psi j‖))
    (hRep : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (psi j) (E (t-j))) (U t))
    {p q : ℕ} (A : Fin (p+1) → Matrix (Fin 1) (Fin 1) ℝ)
    (B : Fin (q+1) → Matrix (Fin 1) (Fin 1) ℝ)
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (matrixLagPolynomial A z))
    (hConv : ∀ n : ℕ, (∑ j, if j.val ≤ n then A j * psi (n-j.val) else 0) =
      if hn : n < q+1 then B ⟨n,hn⟩ else 0)
    (hS : 0 < innovationCrossMoment (E 0) (E 0) 0 0) :
    seriesLongRunCovariance P u 0 0 =
        ((∑ j, B j) 0 0 / (∑ j, A j) 0 0)^2 * innovationCrossMoment (E 0) (E 0) 0 0 ∧
      (0 < seriesLongRunCovariance P u 0 0 ↔ (∑ j, B j) 0 0 ≠ 0) := by
  obtain ⟨-, -, h3⟩ := result_16_5_long_run_variance_arma u U E psi hU hWhite hAbs hRep
  have hΩ := h3 A B hStable hConv
  have ha : (∑ j, A j) 0 0 ≠ 0 := by
    have h1 := hStable 1 (by simp)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero] at h1
    intro h0
    apply h1
    simp only [matrixLagPolynomial, one_pow, one_smul, Matrix.sum_apply, Matrix.map_apply]
    rw [← Complex.ofReal_sum]
    simp only [Matrix.sum_apply] at h0
    rw [h0, Complex.ofReal_zero]
  have hInv : ((∑ j, A j)⁻¹) 0 0 = ((∑ j, A j) 0 0)⁻¹ := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
    simp [Ring.inverse_eq_inv]
  have hEntry : seriesLongRunCovariance P u 0 0 =
      ((∑ j, B j) 0 0 / (∑ j, A j) 0 0)^2 * innovationCrossMoment (E 0) (E 0) 0 0 := by
    rw [hΩ]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, hInv]
    ring
  refine ⟨hEntry, ?_⟩
  rw [hEntry]
  constructor
  · intro h hb
    simp [hb] at h
  · intro hb
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hb ha)) hS

end Hansen_METRICS.Ch16

