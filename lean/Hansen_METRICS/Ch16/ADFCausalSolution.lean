import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_METRICS.Ch16.ADFCausalMoments
import Hansen_METRICS.Ch16.ADFLevelCorrection

/-! # ECON Theorem 16.14: the stationary causal solution and transient homogeneous parts

A solution of the stable differenced autoregression equals the stationary causal solution
plus a homogeneous solution that decays geometrically along every path. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set StatLean.TimeSeries Hansen_METRICS.Ch14
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem adf_arPoly_coeff {q : ℕ} (β : Fin q → ℝ) (k : ℕ) :
    (arPoly β).coeff k =
      (if k = 0 then (1 : ℝ) else 0) - ∑ i : Fin q, if k = (i : ℕ) + 1 then β i else 0 := by
  simp [arPoly, Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite]

/-- ECON Theorem 16.14. The autoregressive lag polynomial applied to a sequence. -/
theorem adf_arPoly_apply {q N : ℕ} (β : Fin q → ℝ) (hN : q ≤ N) (G : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N+1), (arPoly β).coeff k * G k =
      G 0 - ∑ i : Fin q, β i * G (i.val+1) := by
  simp_rw [adf_arPoly_coeff, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm (s := Finset.range (N+1)) (t := Finset.univ)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

/-- ECON Theorem 16.14. Homogeneous solutions of a stable autoregression decay geometrically,
with a bound linear in the initial values. -/
theorem adf_homogeneous_geometric {q : ℕ} {β : Fin q → ℝ} (hβ : NoRootClosedDisc β) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ,
      (∀ m, q ≤ m → x m = ∑ j : Fin q, β j * x (m - (j.val+1))) →
      ∀ n, |x n| ≤ C * (∑ l ∈ Finset.range q, |x l|) * r ^ n := by
  obtain ⟨C₀, hC₀, r₀, hr₀, hr₁, hψ⟩ := exists_geometric_bound_armaPsi (0 : Fin 0 → ℝ) hβ
  set r := max r₀ (1/2) with hrdef
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hr₁ (by norm_num)
  set A := ∑ k ∈ Finset.range (q+1), |(arPoly β).coeff k| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r, hr, hr1, C₀ * ((r^q)⁻¹ * (q * A)), by positivity, fun x hx n => ?_⟩
  set S := ∑ l ∈ Finset.range q, |x l| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set w : ℕ → ℝ := fun m => ∑ k ∈ Finset.range (m+1), (arPoly β).coeff k * x (m - k) with hwdef
  have hw0 : ∀ m, q ≤ m → w m = 0 := by
    intro m hm
    have h := adf_arPoly_apply β hm (fun k => x (m - k))
    simp only [Nat.sub_zero] at h
    change ∑ k ∈ Finset.range (m+1), (arPoly β).coeff k * x (m - k) = 0
    rw [h, hx m hm, sub_self]
  have hwle : ∀ m, m < q → |w m| ≤ A * S := by
    intro m hm
    calc |w m| ≤ ∑ k ∈ Finset.range (m+1), |(arPoly β).coeff k * x (m - k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (m+1), |(arPoly β).coeff k| * S := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => |x l|)
            (fun l _ => abs_nonneg _) (Finset.mem_range.2 (by omega))) (abs_nonneg _)
      _ = (∑ k ∈ Finset.range (m+1), |(arPoly β).coeff k|) * S := (Finset.sum_mul _ _ _).symm
      _ ≤ A * S := mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by omega)) (fun _ _ _ => abs_nonneg _)) hS0
  have hrep : x n = ∑ k ∈ Finset.range (n+1), armaPsi β (0 : Fin 0 → ℝ) k * w (n - k) := by
    let Ap : PowerSeries ℝ := ((arPoly β : Polynomial ℝ) : PowerSeries ℝ)
    have hc : PowerSeries.constantCoeff Ap ≠ 0 := by
      change PowerSeries.constantCoeff ((arPoly β : Polynomial ℝ) : PowerSeries ℝ) ≠ 0
      rw [Polynomial.constantCoeff_coe, adf_arPoly_coeff]
      simp
    have hma : (maPoly (0 : Fin 0 → ℝ)) = 1 := by simp [maPoly]
    let X := PowerSeries.mk x
    have hX : ((maPoly (0 : Fin 0 → ℝ) : Polynomial ℝ) : PowerSeries ℝ) * Ap⁻¹ * (Ap * X) = X := by
      rw [hma, Polynomial.coe_one, one_mul, ← mul_assoc, PowerSeries.inv_mul_cancel Ap hc, one_mul]
    have hcoef := congrArg (PowerSeries.coeff n) hX
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoef
    rw [← hcoef]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  have hterm : ∀ k ∈ Finset.range (n+1), |armaPsi β (0 : Fin 0 → ℝ) k * w (n-k)| ≤
      C₀ * (r^q)⁻¹ * r^n * |w (n-k)| := by
    intro k _
    rw [abs_mul]
    by_cases hq : q ≤ n - k
    · rw [hw0 _ hq, abs_zero, mul_zero, mul_zero]
    · have h1 : |armaPsi β (0 : Fin 0 → ℝ) k| ≤ C₀ * r^k :=
        (hψ k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ (le_max_left _ _) k) hC₀)
      have h2 : r^k ≤ (r^q)⁻¹ * r^n := by
        rw [le_inv_mul_iff₀ (pow_pos hr q), ← pow_add]
        exact pow_le_pow_of_le_one hr.le hr1.le (by omega)
      calc |armaPsi β (0 : Fin 0 → ℝ) k| * |w (n-k)| ≤ (C₀ * r^k) * |w (n-k)| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (C₀ * ((r^q)⁻¹ * r^n)) * |w (n-k)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₀) (abs_nonneg _)
        _ = _ := by ring
  have hrefl : ∑ k ∈ Finset.range (n+1), |w (n-k)| = ∑ m ∈ Finset.range (n+1), |w m| := by
    have h := Finset.sum_range_reflect (fun m => |w m|) (n+1)
    simpa only [Nat.add_sub_cancel] using h
  have hsumw : ∑ m ∈ Finset.range (n+1), |w m| ≤ q * (A * S) := by
    calc ∑ m ∈ Finset.range (n+1), |w m| ≤
          ∑ m ∈ Finset.range (n+1), (if m < q then A * S else 0) := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs with hm
          · exact hwle m hm
          · rw [hw0 m (by omega), abs_zero]
      _ = ∑ m ∈ (Finset.range (n+1)).filter (· < q), A * S := (Finset.sum_filter _ _).symm
      _ = ((Finset.range (n+1)).filter (· < q)).card * (A * S) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q * (A * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA0 hS0)
          have hsub : (Finset.range (n+1)).filter (· < q) ⊆ Finset.range q := by
            intro m hm
            simp only [Finset.mem_filter] at hm
            exact Finset.mem_range.2 hm.2
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range q).le
  rw [hrep]
  calc |∑ k ∈ Finset.range (n+1), armaPsi β (0 : Fin 0 → ℝ) k * w (n - k)| ≤
        ∑ k ∈ Finset.range (n+1), |armaPsi β (0 : Fin 0 → ℝ) k * w (n - k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n+1), C₀ * (r^q)⁻¹ * r^n * |w (n-k)| := Finset.sum_le_sum hterm
    _ = C₀ * (r^q)⁻¹ * r^n * ∑ m ∈ Finset.range (n+1), |w m| := by
        rw [← Finset.mul_sum, hrefl]
    _ ≤ C₀ * (r^q)⁻¹ * r^n * (q * (A * S)) :=
        mul_le_mul_of_nonneg_left hsumw (by positivity)
    _ = C₀ * ((r^q)⁻¹ * (q * A)) * S * r^n := by ring

/-- ECON Theorem 16.14. The stationary causal difference process. -/
def adfCausalDifference {Ω : Type*} {q : ℕ} (β : Fin q → ℝ) (e : ℤ → Ω → ℝ) : ℤ → Ω → ℝ :=
  linearFilter (armaPsi β (0 : Fin 0 → ℝ)) e

/-- ECON Theorem 16.14. Cumulated level of a difference sequence, equal to zero at date zero. -/
def adfCumLevel (D : ℤ → ℝ) (t : ℤ) : ℝ :=
  (∑ k ∈ Finset.range t.toNat, D ((k : ℤ)+1)) - ∑ k ∈ Finset.range (-t).toNat, D (-(k : ℤ))

/-- ECON Theorem 16.14. The cumulated level has the given differences. -/
theorem adfCumLevel_sub (D : ℤ → ℝ) (t : ℤ) : adfCumLevel D t - adfCumLevel D (t-1) = D t := by
  unfold adfCumLevel
  rcases le_or_gt 1 t with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = (m : ℤ) + 1 := ⟨(t-1).toNat, by omega⟩
    have h1 : ((m : ℤ)+1).toNat = m+1 := by omega
    have h2 : ((m : ℤ)+1-1).toNat = m := by omega
    have h3 : (-((m : ℤ)+1)).toNat = 0 := by omega
    have h4 : (-((m : ℤ)+1-1)).toNat = 0 := by omega
    rw [h1, h2, h3, h4, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = -(m : ℤ) := ⟨(-t).toNat, by omega⟩
    have h1 : (-(m : ℤ)).toNat = 0 := by omega
    have h2 : (-(m : ℤ)-1).toNat = 0 := by omega
    have h3 : (-(-(m : ℤ))).toNat = m := by omega
    have h4 : (-(-(m : ℤ)-1)).toNat = m+1 := by omega
    rw [h1, h2, h3, h4, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty]
    ring

/-- ECON Theorem 16.14. The causal level process, equal to zero at date zero. -/
def adfCausalLevel {Ω : Type*} {q : ℕ} (β : Fin q → ℝ) (e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  adfCumLevel (fun s => adfCausalDifference β e s ω) t

/-- ECON Theorem 16.14. The causal level process has the causal differences. -/
theorem adfCausalLevel_sub {Ω : Type*} {q : ℕ} (β : Fin q → ℝ) (e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    adfCausalLevel β e t ω - adfCausalLevel β e (t-1) ω = adfCausalDifference β e t ω :=
  adfCumLevel_sub _ t

/-- ECON Theorem 16.14. The scalar innovations are measurable, ergodic and square integrable. -/
theorem adf_scalar_innovations {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P (scalarAsVector e) F) :
    (∀ t, Measurable (e t)) ∧ ErgodicProcess P e ∧ ∀ t, MemLp (e t) 2 P := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨fun t => L.continuous.measurable.comp (hM.measurable t), ?_,
    fun t => L.comp_memLp' (hM.square_integrable t)⟩
  let v (t : ℤ) (ω : Ω) := (scalarAsVector e t ω).ofLp
  have hv (t : ℤ) : Measurable (v t) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
  have hErg : ErgodicProcess P v := hM.ergodic
  have h := theorem_14_5 hv hErg (φ := fun y : ℕ → Fin 1 → ℝ => y 0 0)
    ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
  simpa only [Nat.cast_zero, sub_zero, v, scalarAsVector, WithLp.ofLp_toLp] using h

/-- ECON Theorem 16.14. The causal solution is measurable, solves the differenced
autoregression, and differs from any solution by a geometrically decaying difference. -/
theorem adf_causal_solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e) :
    (∀ t, Measurable (adfCausalLevel β e t)) ∧ stableDifferenceAR P β (adfCausalLevel β e) e ∧
      StationaryCausalDifferenceAR P β (adfCausalLevel β e) e ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : Ω → ℝ, Measurable K ∧ (∀ ω, 0 ≤ K ω) ∧
        ∀ᵐ ω ∂P, ∀ n : ℕ, |(Y n ω - Y ((n : ℤ)-1) ω) -
          (adfCausalLevel β e n ω - adfCausalLevel β e ((n : ℤ)-1) ω)| ≤ K ω * r ^ n := by
  obtain ⟨hEm, hErg, hE₂⟩ := adf_scalar_innovations hM
  have hRoot : NoRootClosedDisc β := by
    intro z hz
    simpa [arPoly] using hD.1 z hz
  obtain ⟨_, _, _, hEq, _, _⟩ := theorem_14_25 hEm hErg ((hE₂ 0).integrable (by norm_num)) hRoot
    (0 : Fin 0 → ℝ) 0
  let Dc := adfCausalDifference β e
  have hDm (t : ℤ) : Measurable (Dc t) :=
    Measurable.tsum fun j => measurable_const.mul (hEm _)
  have hAR (t : ℤ) : ∀ᵐ ω ∂P, Dc t ω = (∑ j : Fin q, β j * Dc (t - (j.val : ℤ) - 1) ω) + e t ω := by
    filter_upwards [hEq t] with ω hω
    rw [adf_arPoly_apply β le_rfl (fun k => 0 / (1 - ∑ i, β i) +
      linearFilter (armaPsi β (0 : Fin 0 → ℝ)) e (t - (k : ℤ)) ω)] at hω
    have hma : (maPoly (0 : Fin 0 → ℝ)).coeff 0 = 1 := by simp [maPoly]
    simp only [zero_div, zero_add, Finset.sum_range_one, hma, one_mul, Nat.cast_zero,
      sub_zero] at hω
    have hidx (i : Fin q) : t - ((i.val + 1 : ℕ) : ℤ) = t - (i.val : ℤ) - 1 := by
      push_cast
      ring
    simp only [hidx] at hω
    change Dc t ω - ∑ i : Fin q, β i * Dc (t - (i.val : ℤ) - 1) ω = e t ω at hω
    linarith
  have hLm (t : ℤ) : Measurable (adfCausalLevel β e t) := by
    unfold adfCausalLevel adfCumLevel
    exact (Finset.measurable_sum _ fun k _ => hDm _).sub
      (Finset.measurable_sum _ fun k _ => hDm _)
  have hLsub (t : ℤ) (ω : Ω) : adfCausalLevel β e t ω - adfCausalLevel β e (t-1) ω = Dc t ω :=
    adfCausalLevel_sub β e t ω
  refine ⟨hLm, ⟨hD.1, fun t => ?_⟩, fun t => Eventually.of_forall fun ω => hLsub t ω, ?_⟩
  · filter_upwards [hAR t] with ω hω
    rw [hLsub t ω, hω]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hLsub (t - (j.val : ℤ) - 1) ω
    rw [show t - (j.val : ℤ) - 1 - 1 = t - (j.val : ℤ) - 2 by ring] at h
    rw [h]
  obtain ⟨r, hr, hr1, C, hC, hgeo⟩ := adf_homogeneous_geometric hRoot
  let h (t : ℤ) (ω : Ω) := (Y t ω - Y (t-1) ω) - Dc t ω
  have hhm (t : ℤ) : Measurable (h t) := ((hY t).sub (hY (t-1))).sub (hDm t)
  refine ⟨r, hr, hr1, fun ω => C * ∑ l ∈ Finset.range q, |h l ω|,
    measurable_const.mul (Finset.measurable_sum _ fun l _ => (hhm _).abs),
    fun ω => mul_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  filter_upwards [ae_all_iff.2 hD.2, ae_all_iff.2 hAR] with ω hY' hDc' n
  have hrec : ∀ t : ℤ, h t ω = ∑ j : Fin q, β j * h (t - (j.val : ℤ) - 1) ω := by
    intro t
    show (Y t ω - Y (t-1) ω) - Dc t ω = ∑ j : Fin q, β j * ((Y (t - (j.val : ℤ) - 1) ω -
      Y (t - (j.val : ℤ) - 1 - 1) ω) - Dc (t - (j.val : ℤ) - 1) ω)
    rw [hY' t, hDc' t]
    have h3 : ∀ j : Fin q, t - (j.val : ℤ) - 1 - 1 = t - (j.val : ℤ) - 2 := fun j => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, h3]
    ring
  have hx := hgeo (fun m => h m ω) (fun m hm => by
    rw [hrec m]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have : j.val + 1 ≤ m := by omega
    push_cast [Nat.cast_sub this]
    ring) n
  rw [hLsub]
  exact hx

/-- ECON Theorem 16.14. Two solutions of the differenced autoregression have
corrected levels that differ by a path constant. -/
theorem adf_correctedLevel_difference_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {β : Fin q → ℝ} {Y Y' e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e) (hD' : stableDifferenceAR P β Y' e) :
    ∀ᵐ ω ∂P, ∀ t : ℤ,
      ((1 - ∑ j, β j) * Y t ω + adfLevelCorrection β Y t ω) -
        ((1 - ∑ j, β j) * Y' t ω + adfLevelCorrection β Y' t ω) =
      ((1 - ∑ j, β j) * Y 0 ω + adfLevelCorrection β Y 0 ω) -
        ((1 - ∑ j, β j) * Y' 0 ω + adfLevelCorrection β Y' 0 ω) := by
  filter_upwards [ae_all_iff.mpr (adfLevelCorrection_increment hD),
    ae_all_iff.mpr (adfLevelCorrection_increment hD')] with ω h₁ h₂
  intro t
  induction t using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    have a := h₁ ((i : ℤ)+1)
    have b := h₂ ((i : ℤ)+1)
    simp only [add_sub_cancel_right] at a b
    linarith
  | pred i ih =>
    have a := h₁ (-(i : ℤ))
    have b := h₂ (-(i : ℤ))
    linarith

end Hansen_METRICS.Ch16
