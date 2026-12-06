import Hansen_METRICS.Ch12.BekkerMoments
import Hansen_METRICS.Ch12.BekkerProjection

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ProbabilityTheory Topology ENNReal Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12
open Hansen_PSE.Common

private theorem bekker_condExp_mul_group_zero {Ω ι : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ι → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (hInd : iCondIndepFun m hm x P)
    (s : Finset ι) {j : ι} (hj : j ∉ s) {h : ℝ → ℝ} (hh : Measurable h)
    (F : (↑s → ℝ) → ℝ) (hF : Measurable F)
    (hIh : Integrable (h ∘ x j) P) (hIF : Integrable (fun ω => F (fun i : s => x i ω)) P)
    (hI : Integrable (fun ω => h (x j ω) * F (fun i : s => x i ω)) P)
    (h0 : P[h ∘ x j | m] =ᵐ[P] 0) :
    P[fun ω => h (x j ω) * F (fun i : s => x i ω) | m] =ᵐ[P] 0 := by
  classical
  have hDis : Disjoint ({j} : Finset ι) s := Finset.disjoint_singleton_left.mpr hj
  let H (t : (↑({j} : Finset ι) → ℝ)) := h (t ⟨j, Finset.mem_singleton_self j⟩)
  have hH : Measurable H := hh.comp (measurable_pi_apply _)
  have hd := (hInd.condIndepFun_finset {j} s hDis hx).comp hH hF
  have hFm : Measurable (fun ω => F (fun i : s => x i ω)) :=
    hF.comp (measurable_pi_iff.mpr fun i => hx i)
  have hProd := bekker_condExp_mul_of_condIndep hm (hh.comp (hx j)) hFm hd hIh hIF hI
  filter_upwards [hProd, h0] with ω hω hz
  change P[(h ∘ x j) * (fun ω => F (fun i : s => x i ω)) | m] ω = 0
  rw [hω, Pi.mul_apply, hz]
  simp

private theorem bekker_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

/-- In a product of four coordinates, a conditionally centered coordinate
with an index distinct from the other three eliminates the conditional moment. -/
theorem bekker_condExp_quartic_zero_singleton {Ω ι : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ι → Ω → ℝ} (hx : ∀ i, Measurable (x i)) (hInd : iCondIndepFun m hm x P)
    (h4 : ∀ i, MemLp (x i) 4 P)
    {i j k ℓ : ι} (hij : i ≠ j) (hik : i ≠ k) (hiℓ : i ≠ ℓ)
    (h0 : P[x i | m] =ᵐ[P] 0) :
    P[fun ω => x i ω * x j ω * (x k ω * x ℓ ω) | m] =ᵐ[P] 0 := by
  classical
  have := bekker_four_four_two
  let s : Finset ι := {j,k,ℓ}
  have hi : i ∉ s := by simp [s, hij, hik, hiℓ]
  let j' : ↑s := ⟨j, by simp [s]⟩
  let k' : ↑s := ⟨k, by simp [s]⟩
  let ℓ' : ↑s := ⟨ℓ, by simp [s]⟩
  let F (u : ↑s → ℝ) := u j' * (u k' * u ℓ')
  have hF : Measurable F :=
    (measurable_pi_apply j').mul ((measurable_pi_apply k').mul (measurable_pi_apply ℓ'))
  have hj2 := (h4 j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hKL : MemLp (fun ω => x k ω * x ℓ ω) 2 P := (h4 k).fun_mul (h4 ℓ)
  have hIJ : MemLp (fun ω => x i ω * x j ω) 2 P := (h4 i).fun_mul (h4 j)
  have hI : Integrable (fun ω => x i ω * x j ω * (x k ω * x ℓ ω)) P := hIJ.integrable_mul hKL
  have heq : (fun ω => x i ω * x j ω * (x k ω * x ℓ ω)) =
      (fun ω => id (x i ω) * F (fun p : s => x p ω)) := by
    funext ω
    simp only [id_eq, F, j', k', ℓ', mul_assoc]
  rw [heq] at hI ⊢
  exact bekker_condExp_mul_group_zero hm hx hInd s hi measurable_id F hF
    ((h4 i).integrable (by norm_num)) (hj2.integrable_mul hKL) hI h0

set_option maxHeartbeats 650000 in
/-- Conditional pairwise orthogonality and a bound on the sum of squared
condition-measurable weights give concentration of the normalized sum. -/
theorem bekker_weighted_conditional_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (f w : ∀ n : ℕ, ι n → Ω → ℝ)
    (hf : ∀ n i, MemLp (f n i) 2 P)
    (hw : ∀ n i, Measurable[M n] (w n i))
    (D : ℝ) (hD : 0 ≤ D) (hF : ∀ n i, P[fun ω => (f n i ω)^2 | M n] ≤ᵐ[P] fun _ => D)
    (hOrth : ∀ n i j, i ≠ j → P[f n i * f n j | M n] =ᵐ[P] 0)
    (C : ℝ) (hEnergy : ∀ n, ∀ᵐ ω ∂P, ∑ i, (w n i ω)^2 ≤ (n : ℝ) * C) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i, w n i ω * f n i ω)
      atTop (fun _ => 0) := by
  classical
  let c (n : ℕ) := 1 + ‖(n : ℝ) * C‖
  have hcn (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hwb (n : ℕ) (i : ι n) : ∀ᵐ ω ∂P, ‖w n i ω‖ ≤ c n := by
    filter_upwards [hEnergy n] with ω hω
    have hsq : (w n i ω)^2 ≤ (n : ℝ) * C :=
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (w n j ω)) (Finset.mem_univ i)).trans hω
    simp only [c, Real.norm_eq_abs]
    have h := hsq.trans (le_abs_self _)
    nlinarith [sq_abs (w n i ω), sq_nonneg (|w n i ω| - 1), abs_nonneg ((n : ℝ) * C)]
  let v (n : ℕ) (i : ι n) (ω : Ω) := w n i ω * f n i ω
  have hv (n : ℕ) (i : ι n) : MemLp (v n i) 2 P := by
    refine (hf n i).of_le_mul (c := c n)
      (((hw n i).mono (hM n) le_rfl).aestronglyMeasurable.mul (hf n i).aestronglyMeasurable) ?_
    filter_upwards [hwb n i] with ω hω
    simp only [v, norm_mul]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  have hVOrth (n : ℕ) (i j : ι n) (hij : i ≠ j) : (∫ ω, v n i ω * v n j ω ∂P) = 0 := by
    have hwP : StronglyMeasurable[M n] (w n i * w n j) := ((hw n i).mul (hw n j)).stronglyMeasurable
    have hwPB : ∀ᵐ ω ∂P, ‖(w n i * w n j) ω‖ ≤ c n * c n := by
      filter_upwards [hwb n i, hwb n j] with ω hi hj
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul hi hj (norm_nonneg _) (hcn n)
    have hCond := condExp_stronglyMeasurable_mul_of_bound (hM n) hwP
      ((hf n i).integrable_mul (hf n j)) _ hwPB
    have hZero : P[(fun ω => v n i ω * v n j ω) | M n] =ᵐ[P] fun _ => (0 : ℝ) := by
      have hEq : (fun ω => v n i ω * v n j ω) = (w n i * w n j) * (f n i * f n j) := by
        funext ω
        simp only [v, Pi.mul_apply]
        ring
      rw [hEq]
      filter_upwards [hCond, hOrth n i j hij] with ω hω hf0
      rw [hω, Pi.mul_apply, hf0]
      simp
    have he := integral_congr_ae hZero
    rw [integral_condExp (hM n), integral_zero] at he
    exact he
  have hWI (n : ℕ) (i : ι n) : Integrable (fun ω => (w n i ω)^2 * D) P := by
    refine (integrable_const ((c n)^2 * D)).mono'
      (((hw n i).mono (hM n) le_rfl).pow_const 2 |>.mul_const D).aestronglyMeasurable ?_
    filter_upwards [hwb n i] with ω hω
    have hSq : ‖(w n i ω)^2‖ ≤ (c n)^2 := by
      rw [norm_pow]
      gcongr
    simpa only [norm_mul, Real.norm_eq_abs D, abs_of_nonneg hD] using (mul_le_mul_of_nonneg_right hSq hD)
  have hBound (n : ℕ) (i : ι n) :
      (∫ ω, (v n i ω)^2 ∂P) ≤ ∫ ω, (w n i ω)^2 * D ∂P := by
    have hQ := (memLp_two_iff_integrable_sq (hf n i).aestronglyMeasurable).1 (hf n i)
    have hWP : StronglyMeasurable[M n] (fun ω => (w n i ω)^2) := ((hw n i).pow_const 2).stronglyMeasurable
    have hWB : ∀ᵐ ω ∂P, ‖(w n i ω)^2‖ ≤ (c n)^2 := by
      filter_upwards [hwb n i] with ω hω
      rw [norm_pow]
      gcongr
    have hCond := condExp_stronglyMeasurable_mul_of_bound (hM n) hWP hQ _ hWB
    have hLe : P[(fun ω => (v n i ω)^2) | M n] ≤ᵐ[P] fun ω => (w n i ω)^2 * D := by
      have hEq : (fun ω => (v n i ω)^2) = (fun ω => (w n i ω)^2) * (fun ω => (f n i ω)^2) := by
        funext ω
        simp only [v, Pi.mul_apply, mul_pow]
      rw [hEq]
      filter_upwards [hCond, hF n i] with ω hω hq
      rw [hω, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    rw [← integral_condExp (m := M n) (hM n)]
    exact integral_mono_ae integrable_condExp (hWI n i) hLe
  have hAll (n : ℕ) :
      (∫ ω, (∑ i, v n i ω)^2 ∂P) ≤ (n : ℝ) * C * D := by
    rw [bekker_integral_sq_sum (v n) (hv n) (hVOrth n)]
    refine (Finset.sum_le_sum (fun i _ => hBound n i)).trans ?_
    rw [← integral_finsetSum _ (fun i _ => hWI n i)]
    have hLe : (fun ω => ∑ i, (w n i ω)^2 * D) ≤ᵐ[P] fun _ => (n : ℝ) * C * D := by
      filter_upwards [hEnergy n] with ω hω
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hω hD
    simpa using integral_mono_ae (integrable_finsetSum _ fun i _ => hWI n i) (integrable_const _) hLe
  let s (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ∑ i, v n i ω
  have hs (n : ℕ) : MemLp (s n) 2 P :=
    (memLp_finsetSum Finset.univ fun i _ => hv n i).const_mul ((n : ℝ)⁻¹)
  have hScale (n : ℕ) : (∫ ω, (s n ω)^2 ∂P) ≤ (C * D) * (n : ℝ)⁻¹ := by
    simp only [s, mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hAll n) (sq_nonneg _)).trans_eq ?_
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · field_simp
  have hBounded := ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).comp
    tendsto_natCast_atTop_atTop).const_mul (C * D)
  exact bekker_tendstoInMeasure_of_sq hs (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hBounded) (fun n => integral_nonneg fun _ => sq_nonneg _) hScale)

set_option maxHeartbeats 700000 in
abbrev BekkerPairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Strictly upper-triangular contributions of the projected quadratic form
are negligible, using each unordered pair once. -/
theorem bekker_offdiag_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (x : ∀ n : ℕ, Fin n → Ω → ℝ)
    (hx : ∀ n i, Measurable (x n i)) (h4 : ∀ n i, MemLp (x n i) 4 P)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (x n) P)
    (h0 : ∀ n i, P[x n i | M n] =ᵐ[P] 0)
    (σ : ℝ) (hσ : ∀ n i, P[fun ω => (x n i ω)^2 | M n] =ᵐ[P] fun _ => σ)
    (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n i j, Measurable[M n] (fun ω => A n ω i j))
    (C : ℝ) (hEnergy : ∀ n, ∀ᵐ ω ∂P, ∑ i, ∑ j, (A n ω i j)^2 ≤ (n : ℝ) * C) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ p : BekkerPairs n, A n ω p.1.1 p.1.2 * (x n p.1.1 ω * x n p.1.2 ω))
      atTop (fun _ => 0) := by
  classical
  have := bekker_four_four_two
  let f (n : ℕ) (p : BekkerPairs n) (ω : Ω) := x n p.1.1 ω * x n p.1.2 ω
  let w (n : ℕ) (p : BekkerPairs n) (ω : Ω) := A n ω p.1.1 p.1.2
  have hf (n : ℕ) (p : BekkerPairs n) : MemLp (f n p) 2 P := (h4 n p.1.1).fun_mul (h4 n p.1.2)
  have hSquare (n : ℕ) (p : BekkerPairs n) :
      P[(fun ω => (f n p ω)^2) | M n] ≤ᵐ[P] fun _ => σ^2 := by
    let l (ω : Ω) := (x n p.1.1 ω)^2
    let r (ω : Ω) := (x n p.1.2 ω)^2
    have hLpL : MemLp l 2 P := by
      simpa only [l, pow_two] using (h4 n p.1.1).fun_mul (h4 n p.1.1)
    have hLpR : MemLp r 2 P := by
      simpa only [r, pow_two] using (h4 n p.1.2).fun_mul (h4 n p.1.2)
    have hSqM : Measurable (fun y : ℝ => y^2) := measurable_id.pow_const 2
    have hInd' : CondIndepFun (M n) (hM n) l r P :=
      ((hInd n).condIndepFun p.property.ne).comp hSqM hSqM
    have heq := bekker_condExp_mul_of_condIndep (hM n) ((hx n _).pow_const 2) ((hx n _).pow_const 2)
      hInd' (hLpL.integrable (by norm_num)) (hLpR.integrable (by norm_num)) (hLpL.integrable_mul hLpR)
    have hProd : (fun ω => (f n p ω)^2) = l * r := by
      funext ω
      simp only [f, l, r, Pi.mul_apply, mul_pow]
    rw [hProd]
    filter_upwards [heq, hσ n p.1.1, hσ n p.1.2] with ω hω hl hr
    rw [hω, Pi.mul_apply, hl, hr]
    exact le_of_eq (pow_two σ).symm
  have hOrth (n : ℕ) (p q : BekkerPairs n) (hpq : p ≠ q) :
      P[f n p * f n q | M n] =ᵐ[P] 0 := by
    have hZ {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
        (hEq : f n p * f n q = fun ω => x n i ω * x n j ω * (x n k ω * x n l ω)) :
        P[f n p * f n q | M n] =ᵐ[P] 0 := by
      rw [hEq]
      exact bekker_condExp_quartic_zero_singleton (hM n) (hx n) (hInd n) (h4 n) hij hik hil (h0 n i)
    have hp := p.property
    have hq := q.property
    rcases lt_trichotomy p.1.2 q.1.2 with h | h | h
    · apply hZ (i := q.1.2) (j := q.1.1) (k := p.1.1) (l := p.1.2)
        hq.ne' (hp.trans h).ne' h.ne'
      funext ω
      simp only [f, Pi.mul_apply]
      ring
    · have hfirst : p.1.1 ≠ q.1.1 := by
        intro he
        exact hpq (Subtype.ext (Prod.ext he h))
      apply hZ (i := p.1.1) (j := p.1.2) (k := q.1.1) (l := q.1.2)
        hp.ne hfirst (hp.trans_eq h).ne
      rfl
    · apply hZ (i := p.1.2) (j := p.1.1) (k := q.1.1) (l := q.1.2)
        hp.ne' (hq.trans h).ne' h.ne'
      funext ω
      simp only [f, Pi.mul_apply]
      ring
  have hwEnergy (n : ℕ) : ∀ᵐ ω ∂P, ∑ p : BekkerPairs n, (w n p ω)^2 ≤ (n : ℝ) * C := by
    filter_upwards [hEnergy n] with ω hω
    have hEq : (∑ p : BekkerPairs n, (w n p ω)^2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2,
          (A n ω p.1 p.2)^2 :=
      (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        (by intro p; simp) (fun p : Fin n × Fin n => (A n ω p.1 p.2)^2)).symm
    rw [hEq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    exact (Fintype.sum_prod_type (fun p : Fin n × Fin n => (A n ω p.1 p.2)^2)).trans_le hω
  exact bekker_weighted_conditional_wlln M hM f w hf (fun n p => hA n p.1.1 p.1.2)
    (σ^2) (sq_nonneg σ) hSquare hOrth C hwEnergy

/-- The diagonal part of the projected quadratic form concentrates around the
trace times the common conditional variance. -/
theorem bekker_diag_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (x : ∀ n : ℕ, Fin n → Ω → ℝ)
    (hx : ∀ n i, Measurable (x n i)) (h4 : ∀ n i, MemLp (x n i) 4 P)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (x n) P)
    (σ : ℝ) (hσ : ∀ n i, P[fun ω => (x n i ω)^2 | M n] =ᵐ[P] fun _ => σ)
    (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ n i, P[fun ω => (x n i ω)^4 | M n] ≤ᵐ[P] fun _ => B)
    (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n i, Measurable[M n] (fun ω => A n ω i i))
    (C : ℝ) (hEnergy : ∀ n, ∀ᵐ ω ∂P, ∑ i, (A n ω i i)^2 ≤ (n : ℝ) * C) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i, A n ω i i * ((x n i ω)^2 - σ)) atTop (fun _ => 0) := by
  have := bekker_four_four_two
  let f (n : ℕ) (i : Fin n) (ω : Ω) := (x n i ω)^2 - σ
  let w (n : ℕ) (i : Fin n) (ω : Ω) := A n ω i i
  have hSqLp (n : ℕ) (i : Fin n) : MemLp (fun ω => (x n i ω)^2) 2 P := by
    simpa only [pow_two] using (h4 n i).fun_mul (h4 n i)
  have hf (n : ℕ) (i : Fin n) : MemLp (f n i) 2 P := (hSqLp n i).sub (memLp_const σ)
  have hMean (n : ℕ) (i : Fin n) : P[f n i | M n] =ᵐ[P] 0 := by
    have hc := condExp_sub ((hSqLp n i).integrable (by norm_num)) (integrable_const σ) (M n)
    filter_upwards [hc, hσ n i] with ω hω hσ'
    change P[(fun ω => (x n i ω)^2) - (fun _ => σ) | M n] ω = 0
    rw [hω, Pi.sub_apply, condExp_const (hM n), hσ']
    exact sub_self σ
  have hOrth (n : ℕ) (i j : Fin n) (hij : i ≠ j) : P[f n i * f n j | M n] =ᵐ[P] 0 := by
    let g (t : ℝ) := t^2 - σ
    have hg : Measurable g := (measurable_id.pow_const 2).sub measurable_const
    have hInd' : CondIndepFun (M n) (hM n) (f n i) (f n j) P :=
      ((hInd n).condIndepFun hij).comp hg hg
    have hE : P[f n i * f n j | M n] =ᵐ[P] P[f n i | M n] * P[f n j | M n] :=
      bekker_condExp_mul_of_condIndep (hM n) (hg.comp (hx n i)) (hg.comp (hx n j))
      hInd' ((hf n i).integrable (by norm_num)) ((hf n j).integrable (by norm_num))
      ((hf n i).integrable_mul (hf n j))
    filter_upwards [hE, hMean n i, hMean n j] with ω hω hi hj
    rw [hω, Pi.mul_apply, hi, hj]
    simp
  have hF (n : ℕ) (i : Fin n) : P[(fun ω => (f n i ω)^2) | M n] ≤ᵐ[P] fun _ => 2*B + 2*σ^2 := by
    let z (ω : Ω) := (x n i ω)^4
    have hz : Integrable z P := by
      have heq : (fun ω => (x n i ω)^2) * (fun ω => (x n i ω)^2) = z := by
        funext ω
        change (x n i ω)^2 * (x n i ω)^2 = (x n i ω)^4
        ring
      rw [← heq]
      exact (hSqLp n i).integrable_mul (hSqLp n i)
    have hFi := (memLp_two_iff_integrable_sq (hf n i).aestronglyMeasurable).1 (hf n i)
    let zBound : Ω → ℝ := (2 : ℝ) • z + fun _ => 2*σ^2
    have hComp : ∀ᵐ ω ∂P, (f n i ω)^2 ≤ zBound ω := by
      refine ae_of_all _ fun ω => ?_
      change ((x n i ω)^2 - σ)^2 ≤ 2 * (x n i ω)^4 + 2 * σ^2
      nlinarith [sq_nonneg ((x n i ω)^2 + σ)]
    have hAdd := condExp_add (hz.smul (2 : ℝ)) (integrable_const (2*σ^2)) (M n)
    have hSc := condExp_smul (m := M n) (μ := P) (2 : ℝ) z
    have hzBound : Integrable zBound P := (hz.smul (2 : ℝ)).add (integrable_const (2*σ^2))
    have hLe := condExp_mono (m := M n) hFi hzBound hComp
    filter_upwards [hLe, hAdd, hSc, hBound n i] with ω hω hAddω hScω hb
    dsimp only [zBound] at hω
    rw [hAddω, Pi.add_apply, hScω, Pi.smul_apply, condExp_const (hM n)] at hω
    apply hω.trans
    change 2 * P[z | M n] ω + 2*σ^2 ≤ 2*B + 2*σ^2
    exact add_le_add (mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 : ℝ) by norm_num)) le_rfl
  exact bekker_weighted_conditional_wlln M hM f w hf hA (2*B+2*σ^2) (by positivity) hF hOrth C hEnergy

private theorem bekker_symm_quadratic_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = A) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = (∑ i, A i i * (x i)^2) +
      2 * (∑ p : BekkerPairs n, A p.1.1 p.1.2 * (x p.1.1 * x p.1.2)) := by
  classical
  let F (p : Fin n × Fin n) := A p.1 p.2 * (x p.1 * x p.2)
  have hEt (i j : Fin n) : A j i = A i j := congrFun (congrFun hA i) j
  have hF (p : Fin n × Fin n) : F (Prod.swap p) = F p := by
    dsimp only [F, Prod.swap]
    rw [hEt, mul_comm (x p.2)]
  have hFrom : x ⬝ᵥ (A *ᵥ x) = ∑ p, F p := by
    rw [Fintype.sum_prod_type F]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, F]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let diag (p : Fin n × Fin n) := if p.1 = p.2 then F p else 0
  let upper (p : Fin n × Fin n) := if p.1 < p.2 then F p else 0
  let lower (p : Fin n × Fin n) := if p.2 < p.1 then F p else 0
  have hSplit : (∑ p, F p) = (∑ p, diag p) + (∑ p, upper p) + ∑ p, lower p := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [diag, upper, lower, h, h.ne, h.not_gt]
    · simp [diag, upper, lower, h]
    · simp [diag, upper, lower, h, h.ne', h.not_gt]
  have hUp : (∑ p, upper p) = ∑ p : BekkerPairs n, F p.1 := by
    simp only [upper, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) F
  have hLo : (∑ p, lower p) = ∑ p, upper p := by
    apply Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n))
    intro p
    change lower p = upper (Prod.swap p)
    simp [lower, upper, hF]
  have hDia : (∑ p, diag p) = ∑ i, A i i * (x i)^2 := by
    rw [Fintype.sum_prod_type diag]
    simp [diag, F, pow_two]
  rw [hFrom, hSplit, hLo, hUp, hDia]
  dsimp only [F]
  ring

/-- A symmetric weighted quadratic form concentrates around its trace times
the common conditional second moment. -/
theorem bekker_centered_symmetric_quadratic_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (x : ∀ n : ℕ, Fin n → Ω → ℝ)
    (hx : ∀ n i, Measurable (x n i)) (h4 : ∀ n i, MemLp (x n i) 4 P)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (x n) P)
    (h0 : ∀ n i, P[x n i | M n] =ᵐ[P] 0)
    (σ : ℝ) (hσ : ∀ n i, P[fun ω => (x n i ω)^2 | M n] =ᵐ[P] fun _ => σ)
    (B : ℝ) (hB : 0 ≤ B)
    (h4B : ∀ n i, P[fun ω => (x n i ω)^4 | M n] ≤ᵐ[P] fun _ => B)
    (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n i j, Measurable[M n] (fun ω => A n ω i j))
    (hAsym : ∀ n ω, (A n ω)ᵀ = A n ω)
    (C : ℝ) (hEnergy : ∀ n, ∀ᵐ ω ∂P, ∑ i, ∑ j, (A n ω i j)^2 ≤ (n : ℝ) * C) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ((fun i => x n i ω) ⬝ᵥ (A n ω *ᵥ fun j => x n j ω) - (A n ω).trace * σ))
      atTop (fun _ => 0) := by
  let d (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ∑ i, A n ω i i * ((x n i ω)^2 - σ)
  let o (n : ℕ) (ω : Ω) :=
     (n : ℝ)⁻¹ * ∑ p : BekkerPairs n, A n ω p.1.1 p.1.2 * (x n p.1.1 ω * x n p.1.2 ω)
  have hE (n : ℕ) : ∀ᵐ ω ∂P, ∑ i, (A n ω i i)^2 ≤ (n : ℝ) * C := by
    filter_upwards [hEnergy n] with ω hω
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (A n ω i j)) (Finset.mem_univ i)).trans hω
  have hd : TendstoInMeasure P d atTop (fun _ => 0) :=
    bekker_diag_wlln M hM x hx h4 hInd σ hσ B hB h4B A (fun n i => hA n i i) C hE
  have ho : TendstoInMeasure P o atTop (fun _ => 0) :=
    bekker_offdiag_wlln M hM x hx h4 hInd h0 σ hσ A hA C hEnergy
  have hPair := tendstoInMeasure_prodMk_const (X := d) (Y := o) (c₁ := 0) (c₂ := 0) hd ho
  have hCont : Continuous (fun p : ℝ × ℝ => p.1 + 2*p.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have hSum := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 + 2*p.2)
    (Z := fun n ω => (d n ω,o n ω)) (c := ((0 : ℝ), (0 : ℝ))) hCont.continuousAt hPair
  refine hSum.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => by norm_num)
  change d n ω + 2 * o n ω = (n : ℝ)⁻¹ *
    (((fun i => x n i ω) ⬝ᵥ (A n ω *ᵥ fun j => x n j ω)) - (A n ω).trace * σ)
  rw [bekker_symm_quadratic_split (A n ω) (hAsym n ω)]
  simp only [d, o, Matrix.trace, Matrix.diag, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

set_option maxHeartbeats 800000 in
private theorem bekker_condExp_linear_combination {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {m : MeasurableSpace Ω} (w : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) P)
    (g : ι → ℝ) (h : ∀ i, P[f i | m] =ᵐ[P] fun _ => g i) :
    P[(fun ω => ∑ i, w i * f i ω) | m] =ᵐ[P] fun _ => ∑ i, w i * g i := by
  have hSummable := condExp_finsetSum (s := Finset.univ)
    (f := fun i => w i • f i) (fun i _ => (hf i).smul (w i)) m
  have hTerms : ∀ i, P[w i • f i | m] =ᵐ[P] fun _ => w i * g i := by
    intro i
    filter_upwards [condExp_smul (μ := P) (w i) (f i) m, h i] with ω hc hg
    rw [hc, Pi.smul_apply, hg]
    rfl
  have hLeft : (fun ω => ∑ i, w i * f i ω) = ∑ i, w i • f i := by
    funext ω
    simp
  rw [hLeft]
  filter_upwards [hSummable, ae_all_iff.mpr hTerms] with ω he hω
  rw [he]
  simp [hω]

private theorem bekker_directional_projected_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (hU : ∀ n i j, Measurable (fun ω => U n ω i j))
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (fun i ω => U n ω i) P)
    (h0 : ∀ n i j, P[fun ω => U n ω i j | M n] =ᵐ[P] 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ)
    (hSig : ∀ n i a b, P[fun ω => U n ω i a * U n ω i b | M n] =ᵐ[P] fun _ => Sig a b)
    (B : ℝ) (hI4 : ∀ n i, Integrable (fun ω => (∑ j, (U n ω i j)^2)^2) P)
    (h4 : ∀ n i, P[fun ω => (∑ j, (U n ω i j)^2)^2 | M n] ≤ᵐ[P] fun _ => B)
    (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n i j, Measurable[M n] (fun ω => A n ω i j))
    (hAsym : ∀ n ω, (A n ω)ᵀ = A n ω)
    (C : ℝ) (hEnergy : ∀ n, ∀ᵐ ω ∂P, ∑ i, ∑ j, (A n ω i j)^2 ≤ (n : ℝ) * C)
    (v : Fin d → ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ((v ⬝ᵥ (((U n ω)ᵀ * A n ω * U n ω) *ᵥ v)) - (A n ω).trace * (v ⬝ᵥ (Sig *ᵥ v))))
      atTop (fun _ => 0) := by
  let x (n : ℕ) (i : Fin n) (ω : Ω) := U n ω i ⬝ᵥ v
  let E (n : ℕ) (i : Fin n) (ω : Ω) := ∑ j, (U n ω i j)^2
  let w := ∑ j, (v j)^2
  let σ := v ⬝ᵥ (Sig *ᵥ v)
  have hw : 0 ≤ w := Finset.sum_nonneg fun j _ => sq_nonneg (v j)
  have hx (n : ℕ) (i : Fin n) : Measurable (x n i) :=
    Finset.measurable_fun_sum Finset.univ (fun j _ => (hU n i j).mul_const (v j))
  have hxInd (n : ℕ) : iCondIndepFun (M n) (hM n) (x n) P := by
    let t (r : Fin d → ℝ) := r ⬝ᵥ v
    have ht : Measurable t := Finset.measurable_fun_sum Finset.univ (fun j _ => ((measurable_pi_apply j : Measurable (fun r : Fin d → ℝ => r j)).mul_const (v j)))
    exact Kernel.iIndepFun.comp (hInd n) (fun _ => t) (fun _ => ht)
  have hE (n : ℕ) (i : Fin n) (ω : Ω) : 0 ≤ E n i ω :=
    Finset.sum_nonneg fun j _ => sq_nonneg (U n ω i j)
  have hLe4 (n : ℕ) (i : Fin n) (ω : Ω) : (x n i ω)^4 ≤ w^2 * (E n i ω)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U n ω i) v
    change (x n i ω)^2 ≤ E n i ω * w at h
    have hs := mul_le_mul h h (sq_nonneg _) (mul_nonneg (hE n i ω) hw)
    calc
      (x n i ω)^4 = (x n i ω)^2 * (x n i ω)^2 := by ring
      _ ≤ (E n i ω * w) * (E n i ω * w) := hs
      _ = _ := by ring
  have hX4Int (n : ℕ) (i : Fin n) : Integrable (fun ω => (x n i ω)^4) P := by
    refine ((hI4 n i).const_mul (w^2)).mono' ((hx n i).pow_const 4).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (x n i ω)^4)]
      exact hLe4 n i ω
  have hx4 (n : ℕ) (i : Fin n) : MemLp (x n i) 4 P := by
    apply (integrable_norm_rpow_iff (p := (4 : ℝ≥0∞)) (hx n i).aestronglyMeasurable (by norm_num) (by norm_num)).1
    have hAbs (ω : Ω) : |x n i ω|^4 = (x n i ω)^4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    simpa [Real.rpow_natCast, Real.norm_eq_abs, hAbs] using hX4Int n i
  have hUB (n : ℕ) (i : Fin n) (j : Fin d) : MemLp (fun ω => U n ω i j) 2 P := by
    apply (memLp_two_iff_integrable_sq (hU n i j).aestronglyMeasurable).2
    refine ((hI4 n i).add (integrable_const (1 : ℝ))).mono'
      ((hU n i j).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (U n ω i j)), Pi.add_apply]
    have hj : (U n ω i j)^2 ≤ E n i ω :=
      Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) => sq_nonneg (U n ω i r)) (Finset.mem_univ j)
    change (U n ω i j)^2 ≤ (E n i ω)^2 + 1
    nlinarith [sq_nonneg (E n i ω - 1)]
  have hx0 (n : ℕ) (i : Fin n) : P[x n i | M n] =ᵐ[P] 0 := by
    have h := bekker_condExp_linear_combination v (fun j ω => U n ω i j)
      (fun j => (hUB n i j).integrable (by norm_num)) (fun _ => 0) (h0 n i)
    change P[x n i | M n] =ᵐ[P] fun _ => (0 : ℝ)
    simpa only [x, dotProduct, mul_comm, mul_zero, Finset.sum_const_zero] using h
  have hxσ (n : ℕ) (i : Fin n) : P[fun ω => (x n i ω)^2 | M n] =ᵐ[P] fun _ => σ := by
    let c (p : Fin d × Fin d) := v p.1 * v p.2
    let f (p : Fin d × Fin d) (ω : Ω) := U n ω i p.1 * U n ω i p.2
    have h := bekker_condExp_linear_combination c f (fun p => (hUB n i p.1).integrable_mul (hUB n i p.2))
      (fun p => Sig p.1 p.2) (fun p => hSig n i p.1 p.2)
    have hXEq : (fun ω => (x n i ω)^2) = fun ω => ∑ p, c p * f p ω := by
      funext ω
      rw [Fintype.sum_prod_type (fun p => c p * f p ω)]
      simp only [x, dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [c, f]
      ring
    have hSigEq : σ = ∑ p, c p * Sig p.1 p.2 := by
      rw [Fintype.sum_prod_type (fun p => c p * Sig p.1 p.2)]
      simp only [σ, dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [c]
      ring
    rw [hXEq, hSigEq]
    exact h
  have hxB (n : ℕ) (i : Fin n) :
      P[fun ω => (x n i ω)^4 | M n] ≤ᵐ[P] fun _ => w^2 * max B 0 := by
    have hDom : ∀ᵐ ω ∂P, (x n i ω)^4 ≤ (w^2 • (fun ω => (E n i ω)^2)) ω :=
      ae_of_all _ fun ω => hLe4 n i ω
    have hMono := condExp_mono (m := M n) (hX4Int n i) ((hI4 n i).smul (w^2)) hDom
    have hMul := condExp_smul (μ := P) (w^2) (fun ω => (E n i ω)^2) (M n)
    filter_upwards [hMono, hMul, h4 n i] with ω he hm hb
    rw [hm, Pi.smul_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hb.trans (le_max_left B 0)) (sq_nonneg w))
  have hLimit := bekker_centered_symmetric_quadratic_wlln M hM x hx hx4 hxInd hx0 σ hxσ
    (w^2 * max B 0) (by positivity) hxB A hA hAsym C hEnergy
  refine hLimit.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  change (n : ℝ)⁻¹ * ((fun i => x n i ω) ⬝ᵥ (A n ω *ᵥ fun i => x n i ω) - (A n ω).trace * σ) = _
  have hv : (fun i => x n i ω) = U n ω *ᵥ v := rfl
  have hDot (z : Fin n → ℝ) :
      (U n ω *ᵥ v) ⬝ᵥ z = v ⬝ᵥ ((U n ω)ᵀ *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hv, hDot, Matrix.mulVec_mulVec v (A n ω) (U n ω),
    Matrix.mulVec_mulVec v (U n ω)ᵀ (A n ω * U n ω), ← Matrix.mul_assoc]

set_option maxHeartbeats 500000 in
/-- Entrywise concentration of the centered projected covariance matrix. -/
theorem bekker_centered_projected_covariance_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (hU : ∀ n i j, Measurable (fun ω => U n ω i j))
    (M : ℕ → MeasurableSpace Ω) (hM : ∀ n, M n ≤ mΩ)
    (hInd : ∀ n, iCondIndepFun (M n) (hM n) (fun i ω => U n ω i) P)
    (h0 : ∀ n i j, P[fun ω => U n ω i j | M n] =ᵐ[P] 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (hSigSym : Sigᵀ = Sig)
    (hSig : ∀ n i a b, P[fun ω => U n ω i a * U n ω i b | M n] =ᵐ[P] fun _ => Sig a b)
    (B : ℝ) (hI4 : ∀ n i, Integrable (fun ω => (∑ j, (U n ω i j)^2)^2) P)
    (h4 : ∀ n i, P[fun ω => (∑ j, (U n ω i j)^2)^2 | M n] ≤ᵐ[P] fun _ => B)
    (A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ n i j, Measurable[M n] (fun ω => A n ω i j))
    (hAsym : ∀ n ω, (A n ω)ᵀ = A n ω)
    (C : ℝ) (hEnergy : ∀ n, ∀ᵐ ω ∂P, ∑ i, ∑ j, (A n ω i j)^2 ≤ (n : ℝ) * C) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ • ((U n ω)ᵀ * A n ω * U n ω - (A n ω).trace • Sig))
      atTop (fun _ => 0) := by
  let D (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((U n ω)ᵀ * A n ω * U n ω - (A n ω).trace • Sig)
  let q (v : Fin d → ℝ) (n : ℕ) (ω : Ω) := v ⬝ᵥ (D n ω *ᵥ v)
  have hD (n : ℕ) (ω : Ω) : (D n ω)ᵀ = D n ω := by
    simp only [D, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hAsym, hSigSym, Matrix.mul_assoc]
  have hv (v : Fin d → ℝ) : TendstoInMeasure P (q v) atTop (fun _ => 0) := by
    have h := bekker_directional_projected_wlln U hU M hM hInd h0 Sig hSig B hI4 h4 A hA hAsym C hEnergy v
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    simp only [q, D, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  change TendstoInMeasure P D atTop (fun _ => 0)
  rw [Ch07.tendstoInMeasure_matrix_iff_entry]
  intro a b
  let ea : Fin d → ℝ := Pi.single a 1
  let eb : Fin d → ℝ := Pi.single b 1
  have hPair := tendstoInMeasure_prodMk_const (X := q ea) (Y := q eb) (c₁ := 0) (c₂ := 0) (hv ea) (hv eb)
  have hTriple := tendstoInMeasure_prodMk_const (X := q (ea+eb)) (Y := fun n ω => (q ea n ω, q eb n ω))
    (c₁ := 0) (c₂ := (0,0)) (hv (ea+eb)) hPair
  let F (r : ℝ × (ℝ × ℝ)) := (r.1 - r.2.1 - r.2.2) / 2
  have hF : Continuous F := by
    fun_prop
  have h := tendstoInMeasure_comp_continuousAt_const (h := F)
    (Z := fun n ω => (q (ea+eb) n ω, q ea n ω, q eb n ω)) (c := (0,0,0)) hF.continuousAt hTriple
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => by norm_num [F])
  have he : D n ω b a = D n ω a b := congrFun (congrFun (hD n ω) a) b
  simp only [F, q, Matrix.mulVec_add, dotProduct_add, add_dotProduct, ea, eb,
    Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
  rw [he]
  ring

set_option maxHeartbeats 600000 in
/-- ECON Theorem 12.19. The instrument-projected reduced-form second moment
converges to the instrument fraction times the population covariance. -/
theorem bekker_projected_covariance_wlln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ℓ : ℕ → ℕ} {α : ℝ}
    (Z : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZ : ∀ n, Measurable (Z n))
    (hℓ : Tendsto (fun n : ℕ => (ℓ n : ℝ) / n) atTop (𝓝 α))
    (hRank : Tendsto (fun n => P {ω | (Z n ω).rank = ℓ n}) atTop (𝓝 1))
    (U : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ) (hU : ∀ n, Measurable (U n))
    (hInd : ∀ n, iCondIndepFun (MeasurableSpace.comap (Z n) inferInstance)
      (hZ n).comap_le (fun i ω => U n ω i) P)
    (h0 : ∀ n i j, P[fun ω => U n ω i j | MeasurableSpace.comap (Z n) inferInstance] =ᵐ[P] 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (hSigSym : Sigᵀ = Sig)
    (hSig : ∀ n i a b, P[fun ω => U n ω i a * U n ω i b | MeasurableSpace.comap (Z n) inferInstance]
      =ᵐ[P] fun _ => Sig a b)
    (B : ℝ) (hI4 : ∀ n i, Integrable (fun ω => (∑ j, (U n ω i j)^2)^2) P)
    (h4 : ∀ n i, P[fun ω => (∑ j, (U n ω i j)^2)^2 | MeasurableSpace.comap (Z n) inferInstance]
      ≤ᵐ[P] fun _ => B) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ • ((U n ω)ᵀ * projMat (Z n ω) * U n ω)) atTop (fun _ => α • Sig) := by
  let M (n : ℕ) := MeasurableSpace.comap (Z n) inferInstance
  have hM (n : ℕ) : M n ≤ mΩ := (hZ n).comap_le
  let A (n : ℕ) (ω : Ω) := projMat (Z n ω)
  have hA (n : ℕ) (i j : Fin n) : Measurable[M n] (fun ω => A n ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (bekker_measurable_projMat.comp (comap_measurable (Z n))))
  have hUe (n : ℕ) (i : Fin n) (j : Fin d) : Measurable (fun ω => U n ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hU n))
  have hSym (n : ℕ) (ω : Ω) : (A n ω)ᵀ = A n ω := (bekker_proj_transpose_idempotent (Z n ω)).1
  have hEnergy (n : ℕ) : ∀ᵐ ω ∂P, ∑ i, ∑ j, (A n ω i j)^2 ≤ (n : ℝ) * 1 :=
    ae_of_all _ fun ω => by simpa only [mul_one] using bekker_proj_sumsq_le (Z n ω)
  let W (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ((U n ω)ᵀ * A n ω * U n ω - (A n ω).trace • Sig)
  have hW : TendstoInMeasure P W atTop (fun _ => 0) :=
    bekker_centered_projected_covariance_wlln U hUe M hM hInd h0 Sig hSigSym hSig B hI4 h4
      A hA hSym 1 hEnergy
  let t (n : ℕ) (ω : Ω) := (A n ω).trace / n
  have ht : TendstoInMeasure P t atTop (fun _ => α) := bekker_proj_trace_tendsto Z hZ hℓ hRank
  have hPair := tendstoInMeasure_prodMk_const (X := W) (Y := t) (c₁ := 0) (c₂ := α) hW ht
  let f (q : Matrix (Fin d) (Fin d) ℝ × ℝ) := q.1 + q.2 • Sig
  have hf : Continuous f := continuous_fst.add (continuous_snd.smul continuous_const)
  have h := tendstoInMeasure_comp_continuousAt_const (h := f)
    (Z := fun n ω => (W n ω, t n ω)) (c := (0,α)) hf.continuousAt hPair
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => zero_add _)
  ext i j
  simp only [f, W, t, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  ring

end Hansen_METRICS.Ch12
