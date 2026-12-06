import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Hansen_METRICS.Ch16

private def brownianGrid (n : ℕ) (i : Fin (n+1)) : ℝ≥0 := (i.val : ℝ≥0)/n

private def brownianIncrement {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (i : Fin n) (ω : Ω) : ℝ :=
  W (brownianGrid n i.succ) ω - W (brownianGrid n i.castSucc) ω

/-- ECON Theorem 16.8. The forward sum on the uniform partition defining the
Itô integral of Brownian motion against itself. -/
def brownianSelfForwardSum {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, W (brownianGrid n i.castSucc) ω * brownianIncrement W n i ω

private theorem brownianGrid_mono (n : ℕ) : Monotone (brownianGrid n) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (n : ℝ≥0))
  exact_mod_cast (Fin.le_def.mp hij)

private theorem grid_increment_variance (n : ℕ) (i : Fin n) :
    nndist (brownianGrid n i.succ : ℝ) (brownianGrid n i.castSucc : ℝ) = (n : ℝ≥0)⁻¹ := by
  apply NNReal.eq
  have hj : (i.castSucc : Fin (n+1)) ≤ i.succ := Fin.castSucc_le_succ i
  have hle : (brownianGrid n i.castSucc : ℝ) ≤ (brownianGrid n i.succ : ℝ) := brownianGrid_mono n hj
  rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  push_cast
  simp only [brownianGrid, NNReal.coe_div, NNReal.coe_natCast, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  ring

private theorem normalized_brownian_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {n : ℕ} (hn : 0 < n) (i : Fin n) :
    HasLaw (fun ω => Real.sqrt n * brownianIncrement W n i ω) (gaussianReal 0 1) P := by
  have h := hW.hasLaw_sub (brownianGrid n i.succ) (brownianGrid n i.castSucc)
  change HasLaw (fun ω => brownianIncrement W n i ω)
    (gaussianReal 0 (nndist (brownianGrid n i.succ : ℝ) (brownianGrid n i.castSucc : ℝ))) P at h
  rw [grid_increment_variance n i] at h
  have hg : HasLaw (fun x : ℝ => Real.sqrt n * x)
      (gaussianReal 0 1) (gaussianReal 0 ((n : ℝ≥0)⁻¹)) := by
    refine ⟨(by fun_prop : Measurable (fun x : ℝ => Real.sqrt n * x)).aemeasurable, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (Nat.cast_nonneg _),
      NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one, mul_inv_cancel₀ hn']
  exact hg.fun_comp h

private theorem standard_normal_square_mean :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  simpa only [variance_id_gaussianReal, NNReal.coe_one, integral_id_gaussianReal,
    zero_pow (by decide : 2 ≠ 0), sub_zero, Pi.pow_apply, id_eq] using h.symm

private theorem square_memLp_of_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (h : MemLp X 4 P) : MemLp (fun x => (X x)^2) 2 P := by
  apply (memLp_two_iff_integrable_sq (h.aestronglyMeasurable.pow 2)).2
  have heq (x : Ω) : ‖X x‖^4 = ((X x)^2)^2 := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, Real.norm_eq_abs, sq_abs]
  change Integrable (fun x => ((X x)^2)^2) P
  simpa only [heq] using h.integrable_norm_pow (p := 4) (by decide)

private theorem standard_normal_square_memLp :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) :=
  square_memLp_of_fourth_moment (memLp_id_gaussianReal 4)

private theorem quadratic_variation_squared_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) :
    Tendsto (fun (n : ℕ) => ∫ ω,
      ((∑ i : Fin n, (brownianIncrement W n i ω)^2) - 1)^2 ∂P)
      atTop (𝓝 0) := by
  let c := variance (fun x : ℝ => x^2) (gaussianReal 0 1)
  have hEq (n : ℕ) (hn : 0 < n) :
      (∫ ω, ((∑ i : Fin n, (brownianIncrement W n i ω)^2) - 1)^2 ∂P) = c/n := by
    let Y (i : Fin n) (ω : Ω) := Real.sqrt n * brownianIncrement W n i ω
    let g (i : Fin n) (ω : Ω) := (Y i ω)^2
    let f (i : Fin n) (ω : Ω) := (brownianIncrement W n i ω)^2
    have hLaw (i : Fin n) : HasLaw (Y i) (gaussianReal 0 1) P :=
      normalized_brownian_increment hW hn i
    have hm (i : Fin n) : MemLp (g i) 2 P :=
      (hLaw i).memLp_comp standard_normal_square_memLp
    have hMeas : Measurable (fun x : ℝ => x^2) := by fun_prop
    have hMean (i : Fin n) : (∫ ω, g i ω ∂P) = 1 := by
      rw [show g i = (fun x : ℝ => x^2) ∘ Y i from rfl,
        (hLaw i).integral_comp hMeas.aestronglyMeasurable,
        standard_normal_square_mean]
    have hgLaw (i : Fin n) : HasLaw (g i) ((gaussianReal 0 1).map (fun x : ℝ => x^2)) P := by
      have hh : HasLaw (fun x : ℝ => x^2) _ (gaussianReal 0 1) := ⟨hMeas.aemeasurable, rfl⟩
      exact hh.fun_comp (hLaw i)
    have hVar (i : Fin n) : variance (g i) P = c := by
      rw [(hgLaw i).variance_eq, variance_id_map hMeas.aemeasurable]
    have hfEq (i : Fin n) : f i = (fun ω => (n : ℝ)⁻¹ * g i ω) := by
      ext ω
      change (brownianIncrement W n i ω)^2 = (n : ℝ)⁻¹ *
        (Real.sqrt n * brownianIncrement W n i ω)^2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), one_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hfLp (i : Fin n) : MemLp (f i) 2 P := by
      rw [hfEq]
      exact (hm i).const_mul _
    have hfMean (i : Fin n) : (∫ ω, f i ω ∂P) = (n : ℝ)⁻¹ := by
      rw [hfEq]
      change (∫ ω, (n : ℝ)⁻¹ * g i ω ∂P) = _
      rw [integral_const_mul, hMean, mul_one]
    have hfVar (i : Fin n) : variance (f i) P = ((n : ℝ)⁻¹)^2 * c := by
      rw [hfEq]
      exact (variance_const_mul _ _ _).trans (congrArg (fun v : ℝ => ((n : ℝ)⁻¹)^2*v) (hVar i))
    have hfInd (i j : Fin n) (hij : i ≠ j) : f i ⟂ᵢ[P] f j :=
      ((hW.hasIndepIncrements n (brownianGrid n) (brownianGrid_mono n)).indepFun hij).comp
        hMeas hMeas
    have hSumMean : (∫ ω, (∑ i, f i) ω ∂P) = 1 := by
      simp_rw [Finset.sum_apply]
      rw [integral_finsetSum _ (fun j _ => (hfLp j).integrable (by norm_num))]
      simp only [hfMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hnR]
    have hSumVar := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => hfLp i) (fun i _ j _ hij => hfInd i j hij)
    rw [variance_eq_integral (memLp_finsetSum' _ (fun i _ => hfLp i)).aemeasurable,
      hSumMean] at hSumVar
    simp only [Finset.sum_apply, f, hfVar, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hSumVar
    rw [hSumVar]
    field_simp [hnR]
  have hEq' : (fun (n : ℕ) => ∫ ω,
      ((∑ i : Fin n, (brownianIncrement W n i ω)^2) - 1)^2 ∂P)
      =ᶠ[atTop] fun n => c/(n : ℝ) :=
    (eventually_gt_atTop 0).mono hEq
  rw [tendsto_congr' hEq']
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

private theorem sum_finite_grid_differences {n : ℕ} (q : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (q i.succ - q i.castSucc)) = q (Fin.last n) - q 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_castSucc q).symm.trans (Fin.sum_univ_succ q)
  linarith

/-- ECON Theorem 16.8. The uniform forward stochastic sums converge in mean
square and in probability to one half of the centered terminal square. -/
theorem theorem_16_8 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    Tendsto (fun n => ∫ ω,
        (brownianSelfForwardSum W n ω - (W 1 ω^2-1)/2)^2 ∂P) atTop (𝓝 0) ∧
    TendstoInMeasure P (brownianSelfForwardSum W) atTop (fun ω => (W 1 ω^2-1)/2) := by
  have hErrAE (n : ℕ) (hn : 0 < n) :
      ∀ᵐ ω ∂P, brownianSelfForwardSum W n ω - (W 1 ω^2-1)/2 =
        -(((∑ i : Fin n, (brownianIncrement W n i ω)^2)-1)/2) := by
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    have hN : brownianGrid n (Fin.last n) = 1 := by
      simp [brownianGrid, show (n : ℝ≥0) ≠ 0 by exact_mod_cast hn.ne']
    have hzero : brownianGrid n 0 = 0 := by simp [brownianGrid]
    have hId (i : Fin n) :
        2 * (W (brownianGrid n i.castSucc) ω * brownianIncrement W n i ω) =
          W (brownianGrid n i.succ) ω^2 - W (brownianGrid n i.castSucc) ω^2 -
          (brownianIncrement W n i ω)^2 := by
      unfold brownianIncrement
      ring
    have hs (i : Fin n) :
        W (brownianGrid n i.succ) ω^2 - W (brownianGrid n i.castSucc) ω^2 =
          2 * (W (brownianGrid n i.castSucc) ω * brownianIncrement W n i ω) +
          (brownianIncrement W n i ω)^2 := by linarith only [hId i]
    have ht := sum_finite_grid_differences (fun i : Fin (n+1) => W (brownianGrid n i) ω^2)
    simp only [hN, hzero, h0, zero_pow (by decide : 2 ≠ 0), sub_zero] at ht
    simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    unfold brownianSelfForwardSum
    linarith only [ht]
  have hm : Tendsto (fun (n : ℕ) => ∫ ω,
      (brownianSelfForwardSum W n ω - (W 1 ω^2-1)/2)^2 ∂P) atTop (𝓝 0) := by
    have hEq : (fun (n : ℕ) => ∫ ω, (brownianSelfForwardSum W n ω - (W 1 ω^2-1)/2)^2 ∂P)
        =ᶠ[atTop] fun n => (4 : ℝ)⁻¹ * ∫ ω, ((∑ i : Fin n, (brownianIncrement W n i ω)^2)-1)^2 ∂P := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hErrAE n hn] with ω hω
      rw [hω]
      ring
    rw [tendsto_congr' hEq]
    simpa only [mul_zero] using (quadratic_variation_squared_error hW.toIsPreBrownianReal).const_mul (4⁻¹ : ℝ)
  refine ⟨hm, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε' : 0 < ε^2 := sq_pos_of_pos hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div] using hm.div_const (ε^2))
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let f (ω : Ω) := brownianSelfForwardSum W n ω - (W 1 ω^2-1)/2
    have hLp (t : ℝ≥0) : MemLp (W t) 4 P :=
      (hW.toIsPreBrownianReal.hasLaw_eval t).memLp (memLp_id_gaussianReal 4)
    have hSq (i : Fin n) : MemLp (fun ω => (brownianIncrement W n i ω)^2) 2 P :=
      square_memLp_of_fourth_moment ((hLp _).sub (hLp _))
    have hSumLp := memLp_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => hSq i)
    have hSrc : MemLp (fun ω => -(2 : ℝ)⁻¹ *
        ((∑ i : Fin n, (brownianIncrement W n i ω)^2) - 1)) 2 P :=
      (hSumLp.sub (memLp_const (1 : ℝ))).const_mul (-(2 : ℝ)⁻¹)
    have hMem : MemLp f 2 P := by
      apply MemLp.ae_eq _ hSrc
      filter_upwards [hErrAE n hn] with ω hω
      rw [show f ω = _ from hω]
      ring
    have hI := (memLp_two_iff_integrable_sq hMem.aestronglyMeasurable).mp hMem
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P (fun ω => sq_nonneg (f ω))) hI (ε^2)
    have hsub : {ω | ε ≤ ‖f ω‖} ⊆ {ω | ε^2 ≤ (f ω)^2} := by
      intro ω hω
      change ε ≤ |f ω| at hω
      change ε^2 ≤ (f ω)^2
      rw [← sq_abs (f ω)]
      exact pow_le_pow_left₀ hε.le hω 2
    exact (measureReal_mono hsub).trans ((le_div_iff₀ hε').2 (by simpa only [mul_comm] using hmark))

end Hansen_METRICS.Ch16
