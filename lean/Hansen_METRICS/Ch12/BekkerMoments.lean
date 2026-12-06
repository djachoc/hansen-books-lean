import Hansen_METRICS.Ch12.WeakIVLimitAlgebra
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Independence.Integration

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ProbabilityTheory Topology ENNReal Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12
open Hansen_PSE.Common

/-- Conditional independence gives factorization of the first product moment. -/
theorem bekker_condExp_mul_of_condIndep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [bΩ : @StandardBorelSpace Ω mΩ] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hInd : @CondIndepFun Ω m mΩ bΩ hm ℝ ℝ _ _ f g P _)
    (hfI : Integrable f P) (hgI : Integrable g P) (hfgI : Integrable (f * g) P) :
    P[f * g | m] =ᵐ[P] P[f | m] * P[g | m] := by
  have hEq := ae_eq_of_ae_eq_trim
    ((condIndepFun_iff_map_prod_eq_prod_map_map (mΩ := mΩ) hf hg).1 hInd)
  filter_upwards [hEq, condExp_ae_eq_integral_condExpKernel hm hfI,
    condExp_ae_eq_integral_condExpKernel hm hgI, condExp_ae_eq_integral_condExpKernel hm hfgI]
    with ω hω hfω hgω hfgω
  rw [Pi.mul_apply, hfω, hgω, hfgω]
  let K := condExpKernel P m
  have hD : (K ω).map (fun y => (f y, g y)) = ((K ω).map f).prod ((K ω).map g) := by
    simpa only [K, Kernel.map_apply, Kernel.prod_apply, hf, hg, hf.prodMk hg] using hω
  have hC := (indepFun_iff_map_prod_eq_prod_map_map (μ := K ω)
      hf.aemeasurable hg.aemeasurable).2 hD
  exact hC.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Conditional mean of a quadratic form in centered, conditionally independent rows. -/
theorem bekker_conditional_quadratic_mean {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [bΩ : @StandardBorelSpace Ω mΩ] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}
    (U : Ω → Matrix (Fin n) (Fin d) ℝ)
    (hU : ∀ i j, Measurable (fun ω => U ω i j))
    (hU2 : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hInd : iCondIndepFun (mΩ := mΩ) m hm (fun i ω => U ω i) P)
    (h0 : ∀ i j, P[fun ω => U ω i j | m] =ᵐ[P] 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ)
    (hSig : ∀ i a b, P[fun ω => U ω i a * U ω i b | m] =ᵐ[P] fun _ => Sig a b)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, Measurable[m] (fun ω => A ω i j))
    (c : ℝ) (hB : ∀ i j, ∀ᵐ ω ∂P, ‖A ω i j‖ ≤ c)
    (a b : Fin d) :
    P[fun ω => ((U ω)ᵀ * A ω * U ω) a b | m] =ᵐ[P]
      fun ω => (A ω).trace * Sig a b := by
  classical
  let f (i j : Fin n) (ω : Ω) := U ω i a * U ω j b
  let g (i j : Fin n) (ω : Ω) := A ω i j * f i j ω
  have hI (i j : Fin n) : Integrable (f i j) P := (hU2 i a).integrable_mul (hU2 j b)
  have hc (i j : Fin n) :
      P[f i j | m] =ᵐ[P] fun _ => if i = j then Sig a b else 0 := by
    by_cases hij : i = j
    · subst j
      simpa [f] using hSig i a b
    have hIij := (hInd.condIndepFun hij).comp
      (measurable_pi_apply a) (measurable_pi_apply b)
    have hh := bekker_condExp_mul_of_condIndep hm (hU i a) (hU j b) hIij
      ((hU2 i a).integrable (by norm_num)) ((hU2 j b).integrable (by norm_num)) (hI i j)
    filter_upwards [hh, h0 i a, h0 j b] with ω hω hi hj
    change P[(fun ω => U ω i a) * (fun ω => U ω j b) | m] ω =
      (if i = j then Sig a b else 0)
    rw [hω, Pi.mul_apply, hi, hj]
    simp [hij]
  have hg1 (i j : Fin n) : Integrable (g i j) P := by
    refine ((hI i j).norm.const_mul c).mono' ?_ ?_
    · exact (((hA i j).mono hm le_rfl).mul ((hU i a).mul (hU j b))).aestronglyMeasurable
    · filter_upwards [hB i j] with ω hω
      simp only [g, norm_mul]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hg (i j : Fin n) : P[g i j | m] =ᵐ[P] fun ω => if i = j then A ω i j * Sig a b else 0 := by
    have hPull := condExp_stronglyMeasurable_mul_of_bound hm (hA i j).stronglyMeasurable
      (hI i j) c (hB i j)
    filter_upwards [hPull, hc i j] with ω hω hφ
    change P[g i j | m] ω = A ω i j * P[f i j | m] ω at hω
    rw [hω, hφ]
    by_cases hij : i = j <;> simp [hij]
  have hsumA (j : Fin n) :
      P[(fun ω => ∑ i, g i j ω) | m] =ᵐ[P] fun ω => A ω j j * Sig a b := by
    have hSum := condExp_finsetSum (s := Finset.univ) (fun i _ => hg1 i j) m
    filter_upwards [hSum, ae_all_iff.2 fun i => hg i j] with ω hω hGi
    rw [show (fun ω => ∑ i, g i j ω) = ∑ i, g i j by funext x; simp]
    rw [hω]
    simp [hGi]
  have hsumB :
      P[(fun ω => ∑ j, ∑ i, g i j ω) | m] =ᵐ[P] fun ω => (A ω).trace * Sig a b := by
    have hSum := condExp_finsetSum (s := Finset.univ) (f := fun j ω => ∑ i, g i j ω)
      (fun j _ => integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hg1 i j) m
    filter_upwards [hSum, ae_all_iff.2 hsumA] with ω hω hG
    rw [show (fun ω => ∑ j, ∑ i, g i j ω) = ∑ j, fun ω => ∑ i, g i j ω by funext x; simp]
    rw [hω]
    simp [hG, Matrix.trace, Matrix.diag, Finset.sum_mul]
  have hMat : (fun ω => ((U ω)ᵀ * A ω * U ω) a b) = fun ω => ∑ j, ∑ i, g i j ω := by
    funext ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, g, f]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hMat] using hsumB

/-- Vanishing second moments imply convergence to zero in probability. -/
theorem bekker_tendstoInMeasure_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P)
    (hSq : Tendsto (fun n => ∫ ω, (f n ω)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2 : 0 < ε^2 := pow_pos hε 2
  have hDiv : Tendsto (fun n => (∫ ω, (f n ω)^2 ∂P) / ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using hSq.div_const (ε^2)
  have hLim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, (f n ω)^2 ∂P) / ε^2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hDiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) (fun n => ?_)
  have hInt := (memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).1 (hf n)
  have hMarkov := meas_ge_le_lintegral_div hInt.aemeasurable.ennreal_ofReal
    (ε := ENNReal.ofReal (ε^2)) (ne_of_gt (ENNReal.ofReal_pos.mpr hε2)) ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun ω => sq_nonneg (f n ω)),
    ← ENNReal.ofReal_div_of_pos hε2] at hMarkov
  refine (measure_mono (fun ω hω => ?_)).trans hMarkov
  change ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((f n ω)^2)
  apply ENNReal.ofReal_le_ofReal
  have hAbs : ε ≤ |f n ω| := by
    simpa only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] using hω
  rw [← sq_abs (f n ω)]
  gcongr

/-- The squared integral of a finite orthogonal sum is the sum of its squared integrals. -/
theorem bekker_integral_sq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} [Fintype ι]
    (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P)
    (hOrth : ∀ i j, i ≠ j → (∫ ω, f i ω * f j ω ∂P) = 0) :
    (∫ ω, (∑ i, f i ω) ^ 2 ∂P) = ∑ i, ∫ ω, (f i ω) ^ 2 ∂P := by
  classical
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  have hI (i j : ι) : Integrable (fun ω => f i ω * f j ω) P := (hf i).integrable_mul (hf j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  exact Finset.sum_eq_single i (fun j _ hij => hOrth i j hij.symm) (by simp)

set_option maxHeartbeats 700000 in
/-- A triangular array of pairwise orthogonal coordinates with bounded second
moments has row averages converging in probability to zero. -/
theorem bekker_orthogonal_array_wlln {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : ∀ n : ℕ, Fin n → Ω → ℝ)
    (hf : ∀ n i, MemLp (f n i) 2 P)
    (hOrth : ∀ n i j, i ≠ j → (∫ ω, f n i ω * f n j ω ∂P) = 0)
    (B : ℝ) (hB : ∀ n i, (∫ ω, (f n i ω) ^ 2 ∂P) ≤ B) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i, f n i ω) atTop (fun _ => 0) := by
  let a (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ∑ i, f n i ω
  have haP (n : ℕ) : MemLp (a n) 2 P := by
    have hfP := memLp_finsetSum (μ := P) (p := 2) Finset.univ (fun i _ => hf n i)
    exact hfP.const_mul (n : ℝ)⁻¹
  have hA (n : ℕ) : (∫ ω, (a n ω) ^ 2 ∂P) ≤ B * (n : ℝ)⁻¹ := by
    change (∫ ω, ((n : ℝ)⁻¹ * ∑ i, f n i ω) ^ 2 ∂P) ≤ _
    simp only [mul_pow]
    rw [integral_const_mul, bekker_integral_sq_sum (f n) (hf n) (hOrth n)]
    have hBD : (∑ i : Fin n, ∫ ω, (f n i ω) ^ 2 ∂P) ≤ (n : ℝ) * B := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hB n i)
    refine (mul_le_mul_of_nonneg_left hBD (sq_nonneg _)).trans_eq ?_
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · field_simp
  have hNonneg (n : ℕ) : 0 ≤ ∫ ω, (a n ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hBound := ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).comp
    tendsto_natCast_atTop_atTop).const_mul B
  have hInt : Tendsto (fun n => ∫ ω, (a n ω) ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hBound) hNonneg hA
  exact bekker_tendstoInMeasure_of_sq haP hInt

/-- Bekker's unprojected reduced-form second moment converges to the
common conditional covariance under the uniform conditional fourth-moment bound. -/
theorem bekker_reduced_covariance_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (hU : ∀ n i j, Measurable (fun ω => U n ω i j))
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (fun i ω => U n ω i) P)
    (Sig : Matrix (Fin d) (Fin d) ℝ)
    (hSig : ∀ n i a b, P[fun ω => U n ω i a * U n ω i b | M n] =ᵐ[P] fun _ => Sig a b)
    (B : ℝ)
    (hI4 : ∀ n i, Integrable (fun ω => (∑ j, (U n ω i j)^2)^2) P)
    (h4 : ∀ n i, P[fun ω => (∑ j, (U n ω i j)^2)^2 | M n] ≤ᵐ[P] fun _ => B) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ((U n ω)ᵀ * U n ω)) atTop (fun _ => Sig) := by
  rw [Ch07.tendstoInMeasure_matrix_iff_entry]
  intro a b
  let c := Sig a b
  let raw (n : ℕ) (i : Fin n) (ω : Ω) := U n ω i a * U n ω i b
  let v (n : ℕ) (i : Fin n) := raw n i - fun _ => c
  let K (n : ℕ) (i : Fin n) (ω : Ω) := (∑ j, (U n ω i j)^2)^2
  have hK (n : ℕ) (i : Fin n) : (∫ ω, K n i ω ∂P) ≤ B := by
    rw [← integral_condExp (m := M n) (hM n)]
    simpa using integral_mono_ae integrable_condExp (integrable_const B) (h4 n i)
  have hrawM (n : ℕ) (i : Fin n) : Measurable (raw n i) := (hU n i a).mul (hU n i b)
  have hRawLe (n : ℕ) (i : Fin n) (ω : Ω) : (raw n i ω)^2 ≤ K n i ω := by
    have ha : (U n ω i a)^2 ≤ ∑ j, (U n ω i j)^2 :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (U n ω i j)) (Finset.mem_univ a)
    have hb : (U n ω i b)^2 ≤ ∑ j, (U n ω i j)^2 :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (U n ω i j)) (Finset.mem_univ b)
    have h := mul_le_mul ha hb (sq_nonneg (U n ω i b)) ((sq_nonneg _).trans ha)
    change (U n ω i a * U n ω i b)^2 ≤ (∑ j, (U n ω i j)^2)^2
    rw [mul_pow, pow_two (∑ j, (U n ω i j)^2)]
    exact h
  have hI2 (n : ℕ) (i : Fin n) : Integrable (fun ω => (raw n i ω)^2) P :=
    (hI4 n i).mono' ((hrawM n i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (raw n i ω))] using hRawLe n i ω)
  have hRawLp (n : ℕ) (i : Fin n) : MemLp (raw n i) 2 P :=
    (memLp_two_iff_integrable_sq (hrawM n i).aestronglyMeasurable).2 (hI2 n i)
  have hv (n : ℕ) (i : Fin n) : MemLp (v n i) 2 P := (hRawLp n i).sub (memLp_const c)
  have hvM (n : ℕ) (i : Fin n) : Measurable (v n i) := (hrawM n i).sub measurable_const
  have hMean (n : ℕ) (i : Fin n) : P[v n i | M n] =ᵐ[P] 0 := by
    have he := condExp_sub ((hRawLp n i).integrable (by norm_num)) (integrable_const c) (M n)
    filter_upwards [he, hSig n i a b] with ω hω hσ
    dsimp only [v]
    rw [hω, Pi.sub_apply, condExp_const (hM n), hσ]
    simp [c]
  have hOrth (n : ℕ) (i j : Fin n) (hij : i ≠ j) : (∫ ω, v n i ω * v n j ω ∂P) = 0 := by
    let g (x : Fin d → ℝ) := x a * x b - c
    have hg : Measurable g := ((measurable_pi_apply a).mul (measurable_pi_apply b)).sub measurable_const
    have hC : CondIndepFun (M n) (hM n) (v n i) (v n j) P :=
      ((hInd n).condIndepFun hij).comp hg hg
    have hF := bekker_condExp_mul_of_condIndep (hM n) (hvM n i) (hvM n j) hC
      ((hv n i).integrable (by norm_num)) ((hv n j).integrable (by norm_num)) ((hv n i).integrable_mul (hv n j))
    have h0 : P[v n i * v n j | M n] =ᵐ[P] (fun _ => (0 : ℝ)) := by
      filter_upwards [hF, hMean n i, hMean n j] with ω hω hi hj
      rw [hω, Pi.mul_apply, hi, hj]
      simp
    have hz := (integral_congr_ae h0)
    rw [integral_condExp (hM n), integral_zero] at hz
    exact hz
  have hBound (n : ℕ) (i : Fin n) : (∫ ω, (v n i ω)^2 ∂P) ≤ 2 * B + 2 * c^2 := by
    have hcSq : Integrable (fun _ : Ω => 2*c^2) P := integrable_const _
    have hS := (hI2 n i).const_mul 2
    have hV := (memLp_two_iff_integrable_sq (hvM n i).aestronglyMeasurable).1 (hv n i)
    calc
      _ ≤ ∫ ω, 2 * (raw n i ω)^2 + 2*c^2 ∂P := by
        apply integral_mono hV (hS.add hcSq)
        intro ω
        change (raw n i ω - c)^2 ≤ 2 * (raw n i ω)^2 + 2 * c^2
        nlinarith [sq_nonneg (raw n i ω + c)]
      _ ≤ _ := by
        rw [integral_add hS hcSq, integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
        have hB' : (∫ ω, (raw n i ω)^2 ∂P) ≤ B :=
          (integral_mono (hI2 n i) (hI4 n i) (hRawLe n i)).trans (hK n i)
        linarith
  have hW := bekker_orthogonal_array_wlln v hv hOrth (2 * B + 2 * c^2) hBound
  have hT := tendstoInMeasure_comp_continuousAt_const
    (h := fun x : ℝ => x + c) (continuousAt_id.add continuousAt_const) hW
  refine hT.congr' (eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun ω => ?_⟩)
    (ae_of_all _ fun _ => zero_add _)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul,
    sub_add_cancel, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, raw]

set_option maxHeartbeats 1000000 in
/-- Bekker's signal-error cross moments vanish when the normalized signal
energy converges in probability. The localization uses no unconditional
moment of the signal. -/
theorem bekker_signal_error_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (hU : ∀ n i j, Measurable (fun ω => U n ω i j))
    (hU2 : ∀ n i j, MemLp (fun ω => U n ω i j) 2 P)
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (fun i ω => U n ω i) P)
    (h0 : ∀ n i j, P[fun ω => U n ω i j | M n] =ᵐ[P] 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ)
    (hSig : ∀ n i a b, P[fun ω => U n ω i a * U n ω i b | M n] =ᵐ[P] fun _ => Sig a b)
    (w : ∀ n : ℕ, Ω → Fin n → ℝ) (hw : ∀ n i, Measurable[M n] (fun ω => w n ω i))
    (L : ℝ) (hW : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i, (w n ω i)^2) atTop (fun _ => L))
    (a : Fin d) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i, w n ω i * U n ω i a)
      atTop (fun _ => 0) := by
  let C := |L| + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let energy (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ∑ i, (w n ω i)^2
  let S (n : ℕ) := {ω : Ω | energy n ω ≤ C}
  have hSm (n : ℕ) : MeasurableSet[M n] (S n) := by
    have hE : Measurable[M n] (energy n) :=
      (Finset.measurable_fun_sum Finset.univ (fun i _ => (hw n i).pow_const 2)).const_mul ((n : ℝ)⁻¹)
    exact measurableSet_le hE measurable_const
  let wCap (n : ℕ) (ω : Ω) (i : Fin n) := (S n).indicator (fun w' => w n w' i) ω
  have hwCap (n : ℕ) (i : Fin n) : Measurable[M n] (fun ω => wCap n ω i) := (hw n i).indicator (hSm n)
  have hEnergy (n : ℕ) (ω : Ω) : ∑ i, (wCap n ω i)^2 ≤ (n : ℝ) * C := by
    by_cases hS : ω ∈ S n
    · by_cases hn : n = 0
      · subst n
        simp
      have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hE : (∑ i, (w n ω i)^2) / (n : ℝ) ≤ C := by
        have hh : (n : ℝ)⁻¹ * ∑ i, (w n ω i)^2 ≤ C := hS
        simpa only [div_eq_mul_inv, mul_comm] using hh
      simpa only [wCap, Set.indicator_of_mem hS, mul_comm] using (div_le_iff₀ hn').1 hE
    · simp [wCap, Set.indicator_of_notMem hS, mul_nonneg (Nat.cast_nonneg _) hC]
  have hWb (n : ℕ) (i : Fin n) (ω : Ω) : ‖wCap n ω i‖ ≤ 1 + (n : ℝ) * C := by
    have hh : (wCap n ω i)^2 ≤ (n : ℝ) * C :=
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (wCap n ω j)) (Finset.mem_univ i)).trans
        (hEnergy n ω)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|wCap n ω i| - 1), sq_abs (wCap n ω i),
      mul_nonneg (Nat.cast_nonneg n) hC]
  let A (n : ℕ) (ω : Ω) := Matrix.vecMulVec (wCap n ω) (wCap n ω)
  have hAm (n : ℕ) (i j : Fin n) : Measurable[M n] (fun ω => A n ω i j) :=
    (hwCap n i).mul (hwCap n j)
  have hAb (n : ℕ) (i j : Fin n) :
      ∀ᵐ ω ∂P, ‖A n ω i j‖ ≤ (1 + (n : ℝ) * C)^2 := by
    refine ae_of_all _ fun ω => ?_
    have hNonneg : 0 ≤ 1 + (n : ℝ) * C := by positivity
    simpa only [A, Matrix.vecMulVec_apply, norm_mul, pow_two] using
      mul_le_mul (hWb n i ω) (hWb n j ω) (norm_nonneg _) hNonneg
  let z (n : ℕ) (ω : Ω) := ∑ i, wCap n ω i * U n ω i a
  have hzP (n : ℕ) : MemLp (z n) 2 P := by
    apply memLp_finsetSum Finset.univ
    intro i _
    refine (hU2 n i a).of_le_mul (c := 1 + (n : ℝ) * C)
      (((hwCap n i).mono (hM n) le_rfl).mul (hU n i a)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (hWb n i ω) (norm_nonneg _)
  have hForm (n : ℕ) (ω : Ω) : ((U n ω)ᵀ * A n ω * U n ω) a a = (z n ω)^2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.vecMulVec_apply, z,
      pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hTrace (n : ℕ) (ω : Ω) : (A n ω).trace = ∑ i, (wCap n ω i)^2 := by
    simp [A, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, pow_two]
  have hDiag : 0 ≤ Sig a a := by
    have hs := hSig 1 0 a a
    have hI := integral_congr_ae hs
    rw [integral_condExp (hM 1), integral_const] at hI
    simp only [probReal_univ, one_smul] at hI
    rw [← hI]
    exact integral_nonneg fun ω => mul_self_nonneg (U 1 ω 0 a)
  have hSq (n : ℕ) : (∫ ω, (z n ω)^2 ∂P) ≤ ((n : ℝ) * C) * Sig a a := by
    have hCond := bekker_conditional_quadratic_mean (hM n) (U n) (hU n) (hU2 n)
      (hInd n) (h0 n) Sig (hSig n) (A n) (hAm n) _ (hAb n) a a
    simp_rw [hForm] at hCond
    rw [← integral_condExp (m := M n) (hM n)]
    have hLe : P[(fun ω => (z n ω)^2) | M n] ≤ᵐ[P] fun _ => ((n : ℝ) * C) * Sig a a := by
      filter_upwards [hCond] with ω hω
      rw [hω, hTrace]
      exact mul_le_mul_of_nonneg_right (hEnergy n ω) hDiag
    simpa using integral_mono_ae integrable_condExp (integrable_const _) hLe
  let zScaled (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * z n ω
  have hZInt (n : ℕ) : (∫ ω, (zScaled n ω)^2 ∂P) ≤ (C * Sig a a) * (n : ℝ)⁻¹ := by
    simp only [zScaled, mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hSq n) (sq_nonneg _)).trans_eq ?_
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · field_simp
  have hBound := ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).comp
    tendsto_natCast_atTop_atTop).const_mul (C * Sig a a)
  have hT : TendstoInMeasure P zScaled atTop (fun _ => 0) :=
    bekker_tendstoInMeasure_of_sq (fun n => (hzP n).const_mul ((n : ℝ)⁻¹))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hBound) (fun n => integral_nonneg fun _ => sq_nonneg _) hZInt)
  rw [tendstoInMeasure_iff_norm] at hT hW ⊢
  intro ε hε
  have hDom := (hT ε hε).add (hW 1 (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hDom)
    (fun _ => bot_le) (fun n => ?_)
  simp only [sub_zero, Real.norm_eq_abs]
  refine (measure_mono (show {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i, w n ω i * U n ω i a)|} ⊆
      {ω | ε ≤ |zScaled n ω|} ∪ {ω | 1 ≤ |energy n ω - L|} from ?_)).trans
    (measure_union_le (μ := P) _ _)
  intro ω hω
  by_cases hS : ω ∈ S n
  · left
    simpa [zScaled, z, wCap, Set.indicator_of_mem hS] using hω
  · right
    have hh : C < energy n ω := lt_of_not_ge hS
    change (1 : ℝ) ≤ |energy n ω - L|
    exact (by dsimp [C] at hh; linarith [le_abs_self L] : 1 ≤ energy n ω - L).trans (le_abs_self _)

/-- The population generalized eigenvalue in Bekker many-instrument asymptotics.
The reduced-form signal contributes a nonnegative quadratic form that vanishes
along the structural residual direction. -/
theorem bekker_population_rayleigh {d k : ℕ} (R : Matrix (Fin k) (Fin d) ℝ)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.PosSemidef)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    {α : ℝ} (hα : α < 1) {γ : Fin d → ℝ} (hγ : γ ≠ 0)
    (hRγ : R *ᵥ γ = 0) :
    minimumIVRayleigh (Rᵀ * H * R + α • Sig) ((1 - α) • Sig) = α / (1 - α) := by
  have hc : 0 < 1 - α := sub_pos.mpr hα
  have hP : (Rᵀ * H * R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same R
  have hForm (x : Fin d → ℝ) :
      (x ⬝ᵥ ((Rᵀ * H * R + α • Sig) *ᵥ x)) =
        (x ⬝ᵥ ((Rᵀ * H * R) *ᵥ x)) + α * (x ⬝ᵥ (Sig *ᵥ x)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hDen (x : Fin d → ℝ) :
      (x ⬝ᵥ (((1 - α) • Sig) *ᵥ x)) = (1 - α) * (x ⬝ᵥ (Sig *ᵥ x)) := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQ (x : Fin d → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (Sig *ᵥ x) := by
    simpa using hSig.dotProduct_mulVec_pos hx
  apply minimumIVRayleigh_eq_of_attained
  · intro x hx
    rw [hForm, hDen, le_div_iff₀ (mul_pos hc (hQ x hx))]
    have hL : α / (1 - α) * ((1 - α) * (x ⬝ᵥ (Sig *ᵥ x))) =
        α * (x ⬝ᵥ (Sig *ᵥ x)) := by field_simp
    rw [hL]
    have hn : 0 ≤ x ⬝ᵥ ((Rᵀ * H * R) *ᵥ x) := by simpa using hP.dotProduct_mulVec_nonneg x
    linarith
  · refine ⟨γ, hγ, ?_⟩
    have hz : (Rᵀ * H * R) *ᵥ γ = 0 := by
      rw [← Matrix.mulVec_mulVec, hRγ, Matrix.mulVec_zero]
    rw [hForm, hDen, hz, dotProduct_zero, zero_add]
    field_simp [(hQ γ hγ).ne']

/-- Structural residual direction annihilates the signal matrix [β, I]. -/
theorem bekker_signal_residual {k : ℕ} (β : Fin k → ℝ) :
    let R : Matrix (Fin k) (Fin (1 + k)) ℝ := Matrix.of fun i =>
      Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
    let γ : Fin (1 + k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    γ ≠ 0 ∧ R *ᵥ γ = 0 := by
  intro R γ
  constructor
  · intro h
    have hh := congrFun h (Fin.castAdd k (0 : Fin 1))
    simp [γ] at hh
  · ext i
    simp [R, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- The projected-minus-residual covariance at Bekker's population eigenvalue
is the positive-definite signal matrix. -/
theorem bekker_adjusted_bread {k : ℕ} (H S : Matrix (Fin k) (Fin k) ℝ)
    {α : ℝ} (hα : α < 1) :
    H + α • S - (α / (1 - α)) • ((1 - α) • S) = H := by
  have hα' : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
  rw [smul_smul, div_mul_cancel₀ _ hα', add_sub_cancel_right]

end Hansen_METRICS.Ch12
