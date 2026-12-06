import Hansen_PSE.Ch17.NormalReferenceAndRoughness
import Mathlib.MeasureTheory.Integral.Prod

/-!
PSE Chapter 17, Part 4a: Off-Diagonal U-Statistic Kernel Identity for Derivative Roughness.
Estimation (Section 17.10)

Establishes the exact off-diagonal expectation identity (`offDiag_expectation_eq_autocorr`)
used in the proof of `result_17_10_mse_optimal_pilot_bandwidth`: via `m`-fold integration by parts
in both arguments and Fubini swaps, `𝔼[(-1)^m b^{-(2m+1)} φ^{(2m)}((X_i - X_j) / b)]` for `i ≠ j`
equals the Gaussian-smoothed `L²` autocorrelation `∫ u, φ u * (∫ x, f^{(m)}(x) f^{(m)}(x + b u))`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Polynomial
open StatLean.NonparametricStatistics Hansen_PSE.Ch05
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch17

/-- PSE Result (17.10 MSE-optimal pilot bandwidth).
Evaluation of the `(2m)`-th derivative of `φ = gaussianPDFReal 0 1` at `0`:
`φ^{(2m)}(0) = (-1)^m * (2m - 1)!! / √(2π)`. -/
theorem iteratedDeriv_even_stdNormalPDF_zero (m : ℕ) :
    iteratedDeriv (2 * m) (gaussianPDFReal 0 1) 0 =
      (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) / Real.sqrt (2 * Real.pi) := by
  rw [iteratedDeriv_stdNormalPDF_eq_hermite (2 * m) 0]
  have hsign : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hphi0 : gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp [gaussianPDFReal_def]
  have hH0 : hermiteReal (2 * m) 0 = (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) := by
    have hdiv2 : 2 * m / 2 = m := by omega
    rw [hermiteReal_eq_explicit_sum (2 * m) 0, hdiv2]
    have hsingle : ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j / ((j ! : ℝ) * ((2 * m - 2 * j)! : ℝ)) *
          ((0 : ℝ) ^ (2 * m - 2 * j) / (2 : ℝ) ^ j) =
        (-1 : ℝ) ^ m / ((m ! : ℝ) * 1) * (1 / (2 : ℝ) ^ m) := by
      refine (Finset.sum_eq_single m (fun j hj hne => ?_) (fun hnot => ?_)).trans (by simp)
      · have hj_lt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
        have hpos_exp : 2 * m - 2 * j ≠ 0 := by omega
        simp [zero_pow hpos_exp]
      · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
    rw [hsingle, ← doubleFactorial_odd_mul_pow_mul_factorial m]
    have hm_ne : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hp_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hm_ne, hp_ne]
  rw [hsign, one_mul, hphi0, hH0, div_eq_mul_inv]

private lemma iteratedDeriv_even_stdNormalPDF_symm (m : ℕ) (z : ℝ) :
    iteratedDeriv (2 * m) (gaussianPDFReal 0 1) (-z) =
      iteratedDeriv (2 * m) (gaussianPDFReal 0 1) z := by
  rw [iteratedDeriv_stdNormalPDF_eq_hermite (2 * m) (-z),
    iteratedDeriv_stdNormalPDF_eq_hermite (2 * m) z]
  have hphi_symm : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
    simp [gaussianPDFReal_def]
  have hH_symm : hermiteReal (2 * m) (-z) = hermiteReal (2 * m) z := by
    rw [hermiteReal_eq_explicit_sum (2 * m) (-z), hermiteReal_eq_explicit_sum (2 * m) z]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : Even (2 * m - 2 * j) := ⟨m - j, by omega⟩
    rw [hev.neg_pow]
  rw [hphi_symm, hH_symm]

/-- PSE Result (17.10 MSE-optimal pilot bandwidth).
Global uniform boundedness of every derivative `φ^{(k)}` of `gaussianPDFReal 0 1`. -/
theorem exists_bound_iteratedDeriv_stdNormalPDF (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |iteratedDeriv k (gaussianPDFReal 0 1) z| ≤ M := by
  let Hk : Polynomial ℝ := (Polynomial.hermite k).map (Int.castRingHom ℝ)
  have hpow_bdd : ∀ (r : ℕ) (z : ℝ),
      |z| ^ r * gaussianPDFReal 0 1 z ≤ (r ! : ℝ) * Real.exp (1 / 2) := by
    intro r z
    have hfac : |z| ^ r / (r ! : ℝ) ≤ Real.exp |z| :=
      Real.pow_div_factorial_le_exp |z| (abs_nonneg z) r
    have hfac_pos : (0 : ℝ) < r ! := by exact_mod_cast Nat.factorial_pos r
    have hpow_le : |z| ^ r ≤ (r ! : ℝ) * Real.exp |z| :=
      ((div_le_iff₀ hfac_pos).mp hfac).trans_eq (mul_comm _ _)
    have hspi_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hspi_ge1
    have hexp_quad : |z| - z ^ 2 / 2 ≤ 1 / 2 := by
      have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
      nlinarith [sq_nonneg (|z| - 1)]
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    calc |z| ^ r * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
        ≤ |z| ^ r * (1 * Real.exp (-z ^ 2 / 2)) := by
          gcongr
      _ = |z| ^ r * Real.exp (-z ^ 2 / 2) := by ring
      _ ≤ ((r ! : ℝ) * Real.exp |z|) * Real.exp (-z ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (r ! : ℝ) * Real.exp (|z| - z ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (r ! : ℝ) * Real.exp (1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_quad) hfac_pos.le
  refine ⟨∑ i ∈ Hk.support, |Hk.coeff i| * ((i ! : ℝ) * Real.exp (1 / 2)),
    Finset.sum_nonneg fun i _ => by positivity, fun z => ?_⟩
  rw [iteratedDeriv_stdNormalPDF_eq_hermite k z]
  have hHk : hermiteReal k z = Hk.eval z := by
    simp [hermiteReal, Hk, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hHk, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), Hk.eval_eq_sum]
  calc |∑ i ∈ Hk.support, Hk.coeff i * z ^ i| * gaussianPDFReal 0 1 z
      ≤ (∑ i ∈ Hk.support, |Hk.coeff i * z ^ i|) * gaussianPDFReal 0 1 z :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (gaussianPDFReal_nonneg 0 1 z)
    _ = ∑ i ∈ Hk.support, |Hk.coeff i| * (|z| ^ i * gaussianPDFReal 0 1 z) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, mul_assoc]
    _ ≤ ∑ i ∈ Hk.support, |Hk.coeff i| * ((i ! : ℝ) * Real.exp (1 / 2)) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hpow_bdd i z) (abs_nonneg _)

private def phiScaled (k : ℕ) (b z : ℝ) : ℝ :=
  (b ^ (k + 1))⁻¹ * iteratedDeriv k (gaussianPDFReal 0 1) (z / b)

private lemma phiScaled_integrable_and_memLp2 (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (phiScaled k b) volume ∧ MemLp (phiScaled k b) 2 volume := by
  let Hk : Polynomial ℝ := (Polynomial.hermite k).map (Int.castRingHom ℝ)
  have h1 : Integrable (fun u => iteratedDeriv k (gaussianPDFReal 0 1) u) volume := by
    refine ((integrable_poly_mul_stdNormalPDF Hk).const_mul ((-1 : ℝ) ^ k)).congr
      (ae_of_all _ fun u => ?_)
    dsimp only
    rw [iteratedDeriv_stdNormalPDF_eq_hermite k u]
    have hHk : hermiteReal k u = Hk.eval u := by
      simp [hermiteReal, Hk, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hHk]; ring
  have hint : Integrable (phiScaled k b) volume := by
    unfold phiScaled
    exact ((integrable_comp_mul_right_iff _ (inv_ne_zero hb.ne')).mpr h1).const_mul _
  obtain ⟨M, _hM0, hM⟩ := exists_bound_iteratedDeriv_stdNormalPDF k
  have hmeas : Measurable (phiScaled k b) := by
    unfold phiScaled
    exact measurable_const.mul
      ((contDiff_stdNormalPDF.continuous_iteratedDeriv k le_top).measurable.comp
        (measurable_id.div_const b))
  have hsq : Integrable (fun z => (phiScaled k b z) ^ 2) volume := by
    have hbdd : ∀ᵐ z ∂volume, ‖phiScaled k b z‖ ≤ (b ^ (k + 1))⁻¹ * M :=
      ae_of_all _ fun z => by
        unfold phiScaled
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hb _))]
        exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    simpa [sq] using hint.bdd_mul (c := (b ^ (k + 1))⁻¹ * M) hmeas.aestronglyMeasurable hbdd
  exact ⟨hint, (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hsq⟩

/-- PSE Result (17.10 MSE-optimal pilot bandwidth).
Off-diagonal U-statistic kernel expectation via `m`-fold integration by parts in both coordinates:
for `i ≠ j` and `b > 0`, `𝔼[(-1)^m b^{-(2m+1)} φ^{(2m)}((X_i - X_j) / b)]` equals
`∫ u, φ u * (∫ x, f^{(m)}(x) * f^{(m)}(x + b * u))`. -/
theorem offDiag_expectation_eq_autocorr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ r, Measurable (X r))
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    {m : ℕ} (hf_smooth : ContDiff ℝ (m + 1 : ℕ) f)
    (hf_L2 : ∀ k ≤ m + 1, MemLp (iteratedDeriv k f) 2 volume)
    (hs : IsIIDSample P X (densityMeasure f))
    {i j : Fin n} (hij : i ≠ j) {b : ℝ} (hb : 0 < b) :
    ∫ ω, (-1 : ℝ) ^ m / b ^ (2 * m + 1) *
        iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P =
      ∫ u, gaussianPDFReal 0 1 u *
        (∫ x, iteratedDeriv m f x * iteratedDeriv m f (x + b * u)) := by
  let phi0 := gaussianPDFReal 0 1
  let μf := densityMeasure f
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hμf_prob : IsProbabilityMeasure μf := isProbabilityMeasure_densityMeasure hf_meas hf0 hf1
  have hf_int : Integrable f volume := by
    by_contra hni; rw [integral_undef hni] at hf1; exact zero_ne_one hf1
  let ψ : ℝ → ℝ := fun z => (-1 : ℝ) ^ m * phiScaled (2 * m) b z
  have hψ_meas : Measurable ψ := by
    dsimp [ψ, phiScaled]
    exact measurable_const.mul (measurable_const.mul
      ((contDiff_stdNormalPDF.continuous_iteratedDeriv (2 * m)
        le_top).measurable.comp (measurable_id.div_const b)))
  obtain ⟨M2m, _hM2m_nn, hM2m⟩ := exists_bound_iteratedDeriv_stdNormalPDF (2 * m)
  have hψ_bdd : ∀ z, |ψ z| ≤ (b ^ (2 * m + 1))⁻¹ * M2m := by
    intro z
    dsimp [ψ, phiScaled]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hb _))]
    exact mul_le_mul_of_nonneg_left (hM2m _) (by positivity)
  have hprod_map : P.map (fun ω => (X i ω, X j ω)) = μf.prod μf := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable).mp
      (hs.indep.indepFun hij), (hs.law i).map_eq, (hs.law j).map_eq]
  have hψ_prod_int : Integrable (fun q : ℝ × ℝ => ψ (q.1 - q.2)) (μf.prod μf) := by
    refine Integrable.of_bound
      ((hψ_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
      ((b ^ (2 * m + 1))⁻¹ * M2m) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]; exact hψ_bdd _
  have hstep1 : ∫ ω, (-1 : ℝ) ^ m / b ^ (2 * m + 1) * iteratedDeriv (2 * m) phi0 ((X i ω - X j ω) / b) ∂P =
      ∫ x, f x * (∫ y, (-1 : ℝ) ^ m * phiScaled (2 * m) b (y - x) * f y) := by
    have hlhs : (fun ω => (-1 : ℝ) ^ m / b ^ (2 * m + 1) *
        iteratedDeriv (2 * m) phi0 ((X i ω - X j ω) / b)) =
        fun ω => (fun q : ℝ × ℝ => ψ (q.1 - q.2)) (X i ω, X j ω) := by
      ext ω; dsimp [ψ, phiScaled, phi0]; ring
    have haesm_map : AEStronglyMeasurable (fun q : ℝ × ℝ => ψ (q.1 - q.2))
        (P.map (fun ω => (X i ω, X j ω))) := by
      rw [hprod_map]
      exact hψ_prod_int.aestronglyMeasurable
    rw [hlhs, ← integral_map ((hX i).prodMk (hX j)).aemeasurable haesm_map,
      hprod_map, integral_prod _ hψ_prod_int]
    have hlaw_id : HasLaw (id : ℝ → ℝ) μf μf := ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hinner : ∀ x : ℝ, ∫ y, ψ (x - y) ∂μf = ∫ y, (-1 : ℝ) ^ m * phiScaled (2 * m) b (y - x) * f y := by
      intro x
      have hg_int : Integrable (fun y => ψ (x - y) * f y) volume := by
        refine hf_int.bdd_mul (c := (b ^ (2 * m + 1))⁻¹ * M2m)
          ((hψ_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs]; exact hψ_bdd _
      rw [show (∫ y, ψ (x - y) ∂μf) = ∫ y, (fun z => ψ (x - z)) (id y) ∂μf from rfl,
        integral_comp_law_densityMeasure (g := fun z => ψ (x - z)) hlaw_id hf_meas hf0
          (hψ_meas.comp (measurable_const.sub measurable_id)) hg_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp [ψ, phiScaled]
      have hneg : (x - y) / b = -((y - x) / b) := by ring
      rw [hneg, iteratedDeriv_even_stdNormalPDF_symm m ((y - x) / b)]
    simp_rw [hinner]
    let Gx : ℝ → ℝ := fun x => ∫ y, (-1 : ℝ) ^ m * phiScaled (2 * m) b (y - x) * f y
    have hGx_eq : Gx = fun x => ∫ y, ψ (x - y) ∂μf := funext fun x => (hinner x).symm
    have hGx_meas : Measurable Gx := by
      rw [hGx_eq]
      exact ((hψ_meas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
        (ν := μf)).measurable
    have hGx_int : Integrable (fun x => Gx x * f x) volume := by
      refine hf_int.bdd_mul (c := (b ^ (2 * m + 1))⁻¹ * M2m) hGx_meas.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [hGx_eq]
      have hy_int : Integrable (fun y => ‖ψ (x - y)‖) μf :=
        (Integrable.of_bound ((hψ_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
          ((b ^ (2 * m + 1))⁻¹ * M2m)
          (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hψ_bdd _)).norm
      calc ‖∫ y, ψ (x - y) ∂μf‖
          ≤ ∫ y, ‖ψ (x - y)‖ ∂μf := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, ((b ^ (2 * m + 1))⁻¹ * M2m) ∂μf :=
            integral_mono hy_int (integrable_const _)
              (fun y => by rw [Real.norm_eq_abs]; exact hψ_bdd _)
        _ = (b ^ (2 * m + 1))⁻¹ * M2m := by simp
    change ∫ x, Gx (id x) ∂μf = ∫ x, f x * Gx x
    rw [integral_comp_law_densityMeasure hlaw_id hf_meas hf0 hGx_meas hGx_int]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [hstep1]
  have hphi_sub_mem2 : ∀ (k : ℕ) (c : ℝ),
      MemLp (fun y => phiScaled k b (y - c)) 2 volume ∧
      MemLp (fun x => phiScaled k b (c - x)) 2 volume := by
    intro k c
    have hm2 := (phiScaled_integrable_and_memLp2 k hb).2
    have hmeas_k : Measurable (phiScaled k b) := by
      unfold phiScaled
      exact measurable_const.mul
        ((contDiff_stdNormalPDF.continuous_iteratedDeriv k le_top).measurable.comp
          (measurable_id.div_const b))
    have hsq_k : Integrable (fun z => (phiScaled k b z) ^ 2) volume := hm2.integrable_sq
    have h1 : MemLp (fun y => phiScaled k b (y - c)) 2 volume := by
      have haesm1 : AEStronglyMeasurable (fun y => phiScaled k b (y - c)) volume :=
        (hmeas_k.comp (measurable_id.sub_const c)).aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq haesm1).mpr (hsq_k.comp_sub_right c)
    have h2 : MemLp (fun x => phiScaled k b (c - x)) 2 volume := by
      have haesm2 : AEStronglyMeasurable (fun x => phiScaled k b (c - x)) volume :=
        (hmeas_k.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq haesm2]
      have hneg := (integrable_comp_mul_left_iff (fun z => (phiScaled k b z) ^ 2)
        (by norm_num : (-1 : ℝ) ≠ 0)).mpr hsq_k
      refine (hneg.comp_add_left (-c)).congr (ae_of_all _ fun x => ?_)
      dsimp; congr 2; ring
    exact ⟨h1, h2⟩
  have hibp_y : ∀ x : ℝ,
      ∫ y, (-1 : ℝ) ^ m * phiScaled (2 * m) b (y - x) * f y =
        ∫ y, phiScaled m b (y - x) * iteratedDeriv m f y := by
    intro x
    have hrec : ∀ r : ℕ, r ≤ m →
        ∫ y, phiScaled (2 * m) b (y - x) * f y =
          (-1 : ℝ) ^ r * ∫ y, phiScaled (2 * m - r) b (y - x) * iteratedDeriv r f y := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr1
        rw [ih (Nat.le_of_succ_le hr1)]
        set q := 2 * m - (r + 1)
        have hq1 : q + 1 = 2 * m - r := by omega
        have du : ∀ y : ℝ,
            HasDerivAt (fun y => phiScaled q b (y - x)) (phiScaled (q + 1) b (y - x)) y := by
          intro y
          dsimp [phiScaled]
          have hd_in : HasDerivAt (fun v => (v - x) / b) b⁻¹ y := by
            simpa [one_div] using ((hasDerivAt_id y).sub_const x).div_const b
          have hd_out : HasDerivAt (iteratedDeriv q phi0)
              (iteratedDeriv (q + 1) phi0 ((y - x) / b)) ((y - x) / b) := by
            rw [iteratedDeriv_succ]
            exact ((contDiff_stdNormalPDF.differentiable_iteratedDeriv q
              (by simp)) _).hasDerivAt
          have hd_comp : HasDerivAt
              (fun v => (b ^ (q + 1))⁻¹ * iteratedDeriv q phi0 ((v - x) / b))
              ((b ^ (q + 1))⁻¹ * (iteratedDeriv (q + 1) phi0 ((y - x) / b) * b⁻¹)) y :=
            (hd_out.comp y hd_in).const_mul ((b ^ (q + 1))⁻¹)
          convert hd_comp using 1
          dsimp [phi0]
          rw [pow_succ, mul_inv]
          ring
        have dv : ∀ y : ℝ,
            HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f y) y := by
          intro y
          rw [iteratedDeriv_succ]
          exact ((hf_smooth.differentiable_iteratedDeriv r
            (by exact_mod_cast (by omega : r < m + 1))) y).hasDerivAt
        have hi1 : Integrable (fun y => phiScaled q b (y - x) * iteratedDeriv (r + 1) f y) :=
          (hphi_sub_mem2 q x).1.integrable_mul (hf_L2 (r + 1) (by omega))
        have hi2 : Integrable (fun y => phiScaled (q + 1) b (y - x) * iteratedDeriv r f y) :=
          (hphi_sub_mem2 (q + 1) x).1.integrable_mul (hf_L2 r (by omega))
        have hi3 : Integrable (fun y => phiScaled q b (y - x) * iteratedDeriv r f y) :=
          (hphi_sub_mem2 q x).1.integrable_mul (hf_L2 r (by omega))
        have hibp_step := integral_mul_deriv_eq_deriv_mul_of_integrable
          (u := fun y => phiScaled q b (y - x)) (u' := fun y => phiScaled (q + 1) b (y - x))
          (v := iteratedDeriv r f) (v' := iteratedDeriv (r + 1) f)
          (fun y _ => du y) (fun y _ => dv y) hi1 hi2 hi3
        have hibp_sym : ∫ y, phiScaled (q + 1) b (y - x) * iteratedDeriv r f y =
             -∫ y, phiScaled q b (y - x) * iteratedDeriv (r + 1) f y := by
          linarith [hibp_step]
        rw [← hq1, hibp_sym, pow_succ]
        ring
    have hm_eq := hrec m le_rfl
    have h2mm : 2 * m - m = m := by omega
    have hpull : (fun y => (-1 : ℝ) ^ m * phiScaled (2 * m) b (y - x) * f y) =
        fun y => (-1 : ℝ) ^ m * (phiScaled (2 * m) b (y - x) * f y) := by ext y; ring
    rw [hpull, integral_const_mul, hm_eq, h2mm, ← mul_assoc, ← mul_pow]
    norm_num
  simp_rw [hibp_y]
  have hprod_xy_int : Integrable
      (Function.uncurry fun x y => f x * (phiScaled m b (y - x) * iteratedDeriv m f y))
      (volume.prod volume) := by
    have hmeas_xy : AEStronglyMeasurable
        (Function.uncurry fun x y => f x * (phiScaled m b (y - x) * iteratedDeriv m f y))
        (volume.prod volume) := by
      have hm_phi : Measurable (phiScaled m b) := by
        unfold phiScaled
        exact measurable_const.mul
          ((contDiff_stdNormalPDF.continuous_iteratedDeriv m le_top).measurable.comp
            (measurable_id.div_const b))
      have hm_fm : Measurable (iteratedDeriv m f) :=
        (hf_smooth.continuous_iteratedDeriv m (by exact_mod_cast (Nat.le_succ m))).measurable
      exact ((hf_meas.comp measurable_fst).mul
        ((hm_phi.comp (measurable_snd.sub measurable_fst)).mul
          (hm_fm.comp measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff hmeas_xy]
    refine ⟨ae_of_all _ fun x =>
      ((hphi_sub_mem2 m x).1.integrable_mul (hf_L2 m (Nat.le_succ m))).const_mul (f x), ?_⟩
    set C_phi := ∫ z, (phiScaled m b z) ^ 2
    set C_fm := ∫ y, (iteratedDeriv m f y) ^ 2
    have hbound_x : ∀ x : ℝ,
        ∫ y, ‖f x * (phiScaled m b (y - x) * iteratedDeriv m f y)‖ ≤
          ((C_phi + C_fm) / 2) * f x := by
      intro x
      have hi_prod : Integrable (fun y => ‖phiScaled m b (y - x) * iteratedDeriv m f y‖) :=
        ((hphi_sub_mem2 m x).1.integrable_mul (hf_L2 m (Nat.le_succ m))).norm
      have hi_sum : Integrable (fun y => ((phiScaled m b (y - x)) ^ 2 + (iteratedDeriv m f y) ^ 2) / 2) :=
        (((hphi_sub_mem2 m x).1.integrable_sq).add ((hf_L2 m (Nat.le_succ m)).integrable_sq)).div_const 2
      have hnorm_rew : (fun y => ‖f x * (phiScaled m b (y - x) * iteratedDeriv m f y)‖) =
          fun y => f x * ‖phiScaled m b (y - x) * iteratedDeriv m f y‖ := by
        ext y; rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      rw [hnorm_rew, integral_const_mul]
      have hle_amgm : ∫ y, ‖phiScaled m b (y - x) * iteratedDeriv m f y‖ ≤ (C_phi + C_fm) / 2 := by
        calc ∫ y, ‖phiScaled m b (y - x) * iteratedDeriv m f y‖
            ≤ ∫ y, ((phiScaled m b (y - x)) ^ 2 + (iteratedDeriv m f y) ^ 2) / 2 := by
              refine integral_mono hi_prod hi_sum fun y => ?_
              rw [Real.norm_eq_abs]
              have hsq := sq_nonneg (|phiScaled m b (y - x)| - |iteratedDeriv m f y|)
              rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq
              linarith
          _ = ((∫ y, (phiScaled m b (y - x)) ^ 2) + C_fm) / 2 := by
              rw [integral_div, integral_add ((hphi_sub_mem2 m x).1.integrable_sq)
                ((hf_L2 m (Nat.le_succ m)).integrable_sq)]
          _ = (C_phi + C_fm) / 2 := by
              rw [integral_sub_right_eq_self (μ := volume) (fun z => (phiScaled m b z) ^ 2) x]
      nlinarith [hf0 x]
    have hmeas_norm_int : AEStronglyMeasurable
        (fun x => ∫ y, ‖f x * (phiScaled m b (y - x) * iteratedDeriv m f y)‖) volume :=
      hmeas_xy.norm.integral_prod_right'
    refine (hf_int.const_mul ((C_phi + C_fm) / 2)).mono' hmeas_norm_int (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbound_x x
  have hswap1 : ∫ x, f x * (∫ y, phiScaled m b (y - x) * iteratedDeriv m f y) =
      ∫ y, iteratedDeriv m f y * (∫ x, phiScaled m b (y - x) * f x) := by
    have h1 : (fun x => f x * ∫ y, phiScaled m b (y - x) * iteratedDeriv m f y) =
        fun x => ∫ y, f x * (phiScaled m b (y - x) * iteratedDeriv m f y) := by
      ext x; rw [integral_const_mul]
    have h2 : (fun y => iteratedDeriv m f y * ∫ x, phiScaled m b (y - x) * f x) =
        fun y => ∫ x, f x * (phiScaled m b (y - x) * iteratedDeriv m f y) := by
      ext y
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [h1, integral_integral_swap hprod_xy_int, h2]
  rw [hswap1]
  have hibp_x : ∀ y : ℝ,
      ∫ x, phiScaled m b (y - x) * f x =
        ∫ x, phiScaled 0 b (y - x) * iteratedDeriv m f x := by
    intro y
    have hrec : ∀ r : ℕ, r ≤ m →
        ∫ x, phiScaled m b (y - x) * f x =
          ∫ x, phiScaled (m - r) b (y - x) * iteratedDeriv r f x := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr1
        rw [ih (Nat.le_of_succ_le hr1)]
        set q := m - (r + 1)
        have hq1 : q + 1 = m - r := by omega
        have du : ∀ x : ℝ,
            HasDerivAt (fun x => phiScaled q b (y - x)) (-phiScaled (q + 1) b (y - x)) x := by
          intro x
          dsimp [phiScaled]
          have hd_in : HasDerivAt (fun v => (y - v) / b) (-b⁻¹) x := by
            have hd_sub : HasDerivAt (fun v => y - v) (0 - 1) x :=
              (hasDerivAt_const x y).sub (hasDerivAt_id x)
            rw [zero_sub] at hd_sub
            have hd_div : HasDerivAt (fun v => (y - v) / b) ((-1) / b) x := hd_sub.div_const b
            rwa [neg_div, one_div] at hd_div
          have hd_out : HasDerivAt (iteratedDeriv q phi0)
              (iteratedDeriv (q + 1) phi0 ((y - x) / b)) ((y - x) / b) := by
            rw [iteratedDeriv_succ]
            exact ((contDiff_stdNormalPDF.differentiable_iteratedDeriv q
              (by simp)) _).hasDerivAt
          have hd_comp : HasDerivAt
              (fun v => (b ^ (q + 1))⁻¹ * iteratedDeriv q phi0 ((y - v) / b))
              ((b ^ (q + 1))⁻¹ * (iteratedDeriv (q + 1) phi0 ((y - x) / b) * (-b⁻¹))) x :=
            (hd_out.comp x hd_in).const_mul ((b ^ (q + 1))⁻¹)
          convert hd_comp using 1
          dsimp [phi0]
          rw [pow_succ, mul_inv]
          ring
        have dv : ∀ x : ℝ,
            HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x := by
          intro x
          rw [iteratedDeriv_succ]
          exact ((hf_smooth.differentiable_iteratedDeriv r
            (by exact_mod_cast (by omega : r < m + 1))) x).hasDerivAt
        have hi1 : Integrable (fun x => phiScaled q b (y - x) * iteratedDeriv (r + 1) f x) :=
          (hphi_sub_mem2 q y).2.integrable_mul (hf_L2 (r + 1) (by omega))
        have hi2 : Integrable (fun x => (-phiScaled (q + 1) b (y - x)) * iteratedDeriv r f x) := by
          refine ((hphi_sub_mem2 (q + 1) y).2.integrable_mul (hf_L2 r (by omega))).neg.congr
            (ae_of_all _ fun x => by dsimp; ring)
        have hi3 : Integrable (fun x => phiScaled q b (y - x) * iteratedDeriv r f x) :=
          (hphi_sub_mem2 q y).2.integrable_mul (hf_L2 r (by omega))
        have hibp_step := integral_mul_deriv_eq_deriv_mul_of_integrable
          (u := fun x => phiScaled q b (y - x)) (u' := fun x => -phiScaled (q + 1) b (y - x))
          (v := iteratedDeriv r f) (v' := iteratedDeriv (r + 1) f)
          (fun x _ => du x) (fun x _ => dv x) hi1 hi2 hi3
        have hneg_pull : ∫ x, (-phiScaled (q + 1) b (y - x)) * iteratedDeriv r f x =
            -∫ x, phiScaled (q + 1) b (y - x) * iteratedDeriv r f x := by
          rw [← integral_neg]
          exact integral_congr_ae (ae_of_all _ fun x => by ring)
        rw [hneg_pull] at hibp_step
        rw [← hq1]
        linarith [hibp_step]
    simpa using hrec m le_rfl
  simp_rw [hibp_x]
  let gm := iteratedDeriv m f
  have hgm_meas : Measurable gm :=
    (hf_smooth.continuous_iteratedDeriv m (by exact_mod_cast (Nat.le_succ m))).measurable
  have hgm_L2 : MemLp gm 2 volume := hf_L2 m (Nat.le_succ m)
  have hprod_yx_int : Integrable
      (Function.uncurry fun y x => gm y * (phiScaled 0 b (y - x) * gm x))
      (volume.prod volume) := by
    have hmeas_yx : AEStronglyMeasurable
        (Function.uncurry fun y x => gm y * (phiScaled 0 b (y - x) * gm x))
        (volume.prod volume) := by
      have hm_phi0 : Measurable (phiScaled 0 b) := by
        unfold phiScaled
        exact measurable_const.mul ((contDiff_stdNormalPDF.continuous).measurable.comp
          (measurable_id.div_const b))
      exact ((hgm_meas.comp measurable_fst).mul
        ((hm_phi0.comp (measurable_fst.sub measurable_snd)).mul
          (hgm_meas.comp measurable_snd))).aestronglyMeasurable
    have hphi0_nn : ∀ z, 0 ≤ phiScaled 0 b z := fun z => by
      dsimp [phiScaled]; exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 _)
    have hphi0_int1 : ∀ c : ℝ, ∫ z, phiScaled 0 b (c - z) = 1 ∧ ∫ z, phiScaled 0 b (z - c) = 1 := by
      intro c
      have hsub : ∫ z, phiScaled 0 b (z - c) = 1 := by
        rw [integral_sub_right_eq_self (μ := volume) (phiScaled 0 b) c]
        dsimp [phiScaled]
        rw [pow_one, iteratedDeriv_zero, integral_const_mul,
          Measure.integral_comp_div phi0 b, smul_eq_mul, abs_of_pos hb,
          Hansen_PSE.Ch05.theorem_5_1, mul_one, inv_mul_cancel₀ hb.ne']
      have hrefl : ∫ z, phiScaled 0 b (c - z) = ∫ z, phiScaled 0 b (z - c) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp [phiScaled]
        rw [iteratedDeriv_zero, gaussianPDFReal_def]
        dsimp only
        have hsq : -((c - z) / b - 0) ^ 2 = -((z - c) / b - 0) ^ 2 := by ring
        rw [hsq]
      exact ⟨hrefl.trans hsub, hsub⟩
    have hdom1 : Integrable (Function.uncurry fun y x => phiScaled 0 b (y - x) * (gm y) ^ 2)
        (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (Function.uncurry fun y x => phiScaled 0 b (y - x) * (gm y) ^ 2)
          (volume.prod volume) := by
        have hm_phi0 : Measurable (phiScaled 0 b) :=
          measurable_const.mul ((contDiff_stdNormalPDF.continuous).measurable.comp (measurable_id.div_const b))
        exact ((hm_phi0.comp (measurable_fst.sub measurable_snd)).mul
          ((hgm_meas.pow_const 2).comp measurable_fst)).aestronglyMeasurable
      rw [integrable_prod_iff hm1]
      refine ⟨ae_of_all _ fun y =>
        ((phiScaled_integrable_and_memLp2 0 hb).1.comp_sub_left y).mul_const (gm y ^ 2), ?_⟩
      refine hgm_L2.integrable_sq.congr (ae_of_all _ fun y => ?_)
      simp only [Function.uncurry_apply_pair]
      have hnorm : (fun x => ‖phiScaled 0 b (y - x) * gm y ^ 2‖) =
          fun x => phiScaled 0 b (y - x) * (gm y) ^ 2 := by
        ext x; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hphi0_nn _) (sq_nonneg _))]
      rw [hnorm, integral_mul_const, (hphi0_int1 y).1, one_mul]
    have hdom2 : Integrable (Function.uncurry fun y x => phiScaled 0 b (y - x) * (gm x) ^ 2)
        (volume.prod volume) := by
      have hm2_swap : Integrable (Function.uncurry fun x y => phiScaled 0 b (y - x) * (gm x) ^ 2)
          (volume.prod volume) := by
        have hm2 : AEStronglyMeasurable (Function.uncurry fun x y => phiScaled 0 b (y - x) * (gm x) ^ 2)
            (volume.prod volume) := by
          have hm_phi0 : Measurable (phiScaled 0 b) :=
            measurable_const.mul ((contDiff_stdNormalPDF.continuous).measurable.comp (measurable_id.div_const b))
          exact ((hm_phi0.comp (measurable_snd.sub measurable_fst)).mul
            ((hgm_meas.pow_const 2).comp measurable_fst)).aestronglyMeasurable
        rw [integrable_prod_iff hm2]
        refine ⟨ae_of_all _ fun x =>
          ((phiScaled_integrable_and_memLp2 0 hb).1.comp_sub_right x).mul_const (gm x ^ 2), ?_⟩
        refine hgm_L2.integrable_sq.congr (ae_of_all _ fun x => ?_)
        simp only [Function.uncurry_apply_pair]
        have hnorm : (fun y => ‖phiScaled 0 b (y - x) * gm x ^ 2‖) =
            fun y => phiScaled 0 b (y - x) * (gm x) ^ 2 := by
          ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hphi0_nn _) (sq_nonneg _))]
        rw [hnorm, integral_mul_const, (hphi0_int1 x).2, one_mul]
      exact hm2_swap.swap
    refine ((hdom1.add hdom2).div_const 2).mono' hmeas_yx (ae_of_all _ fun q => ?_)
    change ‖gm q.1 * (phiScaled 0 b (q.1 - q.2) * gm q.2)‖ ≤
      (phiScaled 0 b (q.1 - q.2) * (gm q.1) ^ 2 + phiScaled 0 b (q.1 - q.2) * (gm q.2) ^ 2) / 2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hphi0_nn _)]
    have hsq := sq_nonneg (|gm q.1| - |gm q.2|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    nlinarith [hphi0_nn (q.1 - q.2)]
  have hswap2 : ∫ y, gm y * (∫ x, phiScaled 0 b (y - x) * gm x) =
      ∫ x, gm x * (∫ y, phiScaled 0 b (y - x) * gm y) := by
    have h1 : (fun y => gm y * ∫ x, phiScaled 0 b (y - x) * gm x) =
        fun y => ∫ x, gm y * (phiScaled 0 b (y - x) * gm x) := by ext y; rw [integral_const_mul]
    have h2 : (fun x => gm x * ∫ y, phiScaled 0 b (y - x) * gm y) =
        fun x => ∫ y, gm y * (phiScaled 0 b (y - x) * gm x) := by
      ext x; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [h1, integral_integral_swap hprod_yx_int, h2]
  change ∫ y, gm y * (∫ x, phiScaled 0 b (y - x) * gm x) =
    ∫ u, phi0 u * (∫ x, gm x * gm (x + b * u))
  rw [hswap2]
  have hchange_y : ∀ x : ℝ, ∫ y, phiScaled 0 b (y - x) * gm y = ∫ u, phi0 u * gm (x + b * u) := by
    intro x
    have hsc : (∫ y, phiScaled 0 b (y - x) * gm y) =
        b * ∫ u, phiScaled 0 b ((x + u * b) - x) * gm (x + u * b) := by
      rw [Measure.integral_comp_mul_right (fun w => phiScaled 0 b ((x + w) - x) * gm (x + w)) b,
        integral_add_left_eq_self (μ := volume) (fun y => phiScaled 0 b (y - x) * gm y) x,
        smul_eq_mul, abs_of_pos (inv_pos.mpr hb), ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    rw [hsc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp [phiScaled, phi0]
    rw [pow_one, iteratedDeriv_zero, add_sub_cancel_left, mul_div_cancel_right₀ u hb.ne',
      mul_comm u b]
    field_simp [hb.ne']
  simp_rw [hchange_y]
  have hprod_xu_int : Integrable
      (Function.uncurry fun x u => phi0 u * (gm x * gm (x + b * u)))
      (volume.prod volume) := by
    have hmeas_xu : Measurable
        (Function.uncurry fun x u => phi0 u * (gm x * gm (x + b * u))) :=
      (contDiff_stdNormalPDF.continuous.measurable.comp measurable_snd).mul
        ((hgm_meas.comp measurable_fst).mul
          (hgm_meas.comp (measurable_fst.add (measurable_snd.const_mul b))))
    rw [integrable_prod_iff' hmeas_xu.aestronglyMeasurable]
    have hshift_L2 : ∀ u : ℝ, MemLp (fun x => gm (x + b * u)) 2 volume := by
      intro u
      have haesm : AEStronglyMeasurable (fun x => gm (x + b * u)) volume :=
        (hgm_meas.comp (measurable_id.add_const (b * u))).aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq haesm).mpr (hgm_L2.integrable_sq.comp_add_right (b * u))
    refine ⟨ae_of_all _ fun u => (hgm_L2.integrable_mul (hshift_L2 u)).const_mul (phi0 u), ?_⟩
    set S_gm := ∫ x, (gm x) ^ 2
    have hphi_int : Integrable phi0 volume := integrable_gaussianPDFReal 0 1
    have hmeas_norm_u : AEStronglyMeasurable
        (fun u => ∫ x, ‖phi0 u * (gm x * gm (x + b * u))‖) volume :=
      (hmeas_xu.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
    refine (hphi_int.const_mul S_gm).mono' hmeas_norm_u (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair]
    have hpull : (fun x => ‖phi0 u * (gm x * gm (x + b * u))‖) =
        fun x => phi0 u * ‖gm x * gm (x + b * u)‖ := by
      ext x; rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
    rw [hpull, integral_const_mul, mul_comm S_gm (phi0 u)]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 u)
    have hi_p : Integrable (fun x => ‖gm x * gm (x + b * u)‖) :=
      (hgm_L2.integrable_mul (hshift_L2 u)).norm
    have hi_s : Integrable (fun x => ((gm x) ^ 2 + (gm (x + b * u)) ^ 2) / 2) :=
      (hgm_L2.integrable_sq.add (hshift_L2 u).integrable_sq).div_const 2
    calc ∫ x, ‖gm x * gm (x + b * u)‖
        ≤ ∫ x, ((gm x) ^ 2 + (gm (x + b * u)) ^ 2) / 2 := by
          refine integral_mono hi_p hi_s fun x => ?_
          rw [Real.norm_eq_abs]
          have hsq := sq_nonneg (|gm x| - |gm (x + b * u)|)
          rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq
          linarith
      _ = (S_gm + ∫ x, (gm (x + b * u)) ^ 2) / 2 := by
          rw [integral_div, integral_add hgm_L2.integrable_sq (hshift_L2 u).integrable_sq]
      _ = S_gm := by
          rw [integral_add_right_eq_self (μ := volume) (fun x => (gm x) ^ 2) (b * u)]
          ring
  have h1 : (fun x => gm x * ∫ u, phi0 u * gm (x + b * u)) =
      fun x => ∫ u, phi0 u * (gm x * gm (x + b * u)) := by
    ext x; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have h2 : (fun u => phi0 u * ∫ x, gm x * gm (x + b * u)) =
      fun u => ∫ x, phi0 u * (gm x * gm (x + b * u)) := by
    ext u; rw [integral_const_mul]
  rw [h1, integral_integral_swap hprod_xu_int, h2]

end Hansen_PSE.Ch17
