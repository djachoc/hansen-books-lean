import Hansen_METRICS.Ch16.ADFLagTransfer

/-! Removing the arbitrary initial level from integrated-design moments. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_aemeasurable_fixed_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {K : Ω → ℝ} (hK : AEMeasurable K P)
    {Z : ℕ → Ω → ℝ} (hZ : TendstoInMeasure P Z atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => K ω * Z n ω) atTop (fun _ => 0) := by
  refine TendstoInMeasure.congr_left ?_ (adf_tendstoInMeasure_fixed_mul hK.measurable_mk hZ)
  intro n
  exact hK.ae_eq_mk.symm.mono fun ω hω => congrArg (fun x : ℝ => x * Z n ω) hω


private theorem johansen_initial_gram_difference {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (u : Fin d → ℝ) (i j : Fin d) :
    let X' : Matrix (Fin n) (Fin d) ℝ := fun t k => X t k + u k
    let c := (n:ℝ)⁻¹
    (c^2 • (X'ᵀ*X') - c^2 • (Xᵀ*X)) i j =
      (c^2 * ∑ t : Fin n, X t i)*u j + u i*(c^2 * ∑ t : Fin n, X t j) + c*(u i*u j) := by
  intro X' c
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  change c^2 * (∑ t : Fin n, (X t i+u i)*(X t j+u j)) -
      c^2 * (∑ t : Fin n, X t i*X t j) = _
  simp only [add_mul,mul_add,sum_add_distrib,← sum_mul,← mul_sum,sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc : c^2*(n:ℝ) = c := by
    by_cases hn : n = 0
    · simp [hn,c]
    · have he : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [c,pow_two, mul_assoc,inv_mul_cancel₀ he,mul_one]
  linear_combination (u i*u j)*hc

private theorem johansen_initial_cross_difference {n d r : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin n) (Fin r) ℝ)
    (u : Fin d → ℝ) (i : Fin d) (j : Fin r) :
    let X' : Matrix (Fin n) (Fin d) ℝ := fun t k => X t k + u k
    let c := (n:ℝ)⁻¹
    (c • (X'ᵀ*S) - c • (Xᵀ*S)) i j = u i*(c * ∑ t : Fin n, S t j) := by
  intro X' c
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  change c * (∑ t : Fin n, (X t i+u i)*S t j) - c * (∑ t : Fin n, X t i*S t j) = _
  simp only [add_mul,sum_add_distrib,←mul_sum]
  ring

/-- ECON Theorem 16.22. A fixed, possibly anticipatory initial level has no effect on the
normalized integrated Gram and its cross products with centered series.
The result preserves the normalized mixed cross block needed for FWL. -/
theorem johansen_initial_level_moment_perturbation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d r : ℕ}
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin r) ℝ) (u : Ω → Fin d → ℝ)
    (hu : ∀ i, AEMeasurable (fun ω => u ω i) P)
    (hX : ∀ i, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, X n ω t i)
      atTop (fun _ => 0))
    (hS : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, S n ω t j)
      atTop (fun _ => 0)) :
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t k => X n ω t k + u ω k
    (∀ i j : Fin d, TendstoInMeasure P (fun (n : ℕ) ω =>
      (((n:ℝ)⁻¹)^2 • ((X' n ω)ᵀ*(X' n ω)) - ((n:ℝ)⁻¹)^2 • ((X n ω)ᵀ*(X n ω))) i j)
      atTop (fun _ => 0)) ∧
    (∀ (i : Fin d) (j : Fin r), TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((X' n ω)ᵀ*(S n ω)) - (n:ℝ)⁻¹ • ((X n ω)ᵀ*(S n ω))) i j)
      atTop (fun _ => 0)) := by
  intro X'
  constructor
  · intro i j
    have hN : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n:ℝ)⁻¹) atTop (fun _ => 0) :=
      adf_tendstoInMeasure_seq_zero (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have ha := johansen_aemeasurable_fixed_mul (hu j) (hX i)
    have hb := johansen_aemeasurable_fixed_mul (hu i) (hX j)
    have hc := johansen_aemeasurable_fixed_mul ((hu i).mul (hu j)) hN
    have h := adf_tendstoInMeasure_zero_add (adf_tendstoInMeasure_zero_add ha hb) hc
    refine TendstoInMeasure.congr_left ?_ h
    intro n
    apply ae_of_all
    intro ω
    have he := (johansen_initial_gram_difference (X n ω) (u ω) i j).symm
    calc
      _ = (((n:ℝ)⁻¹)^2 * ∑ t : Fin n, X n ω t i)*u ω j +
            u ω i*(((n:ℝ)⁻¹)^2 * ∑ t : Fin n, X n ω t j) +
              (n:ℝ)⁻¹*(u ω i*u ω j) := by
          change _ + _ + (u ω i*u ω j)*(n:ℝ)⁻¹ = _
          ring
      _ = _ := he
  · intro i j
    refine TendstoInMeasure.congr_left ?_ (johansen_aemeasurable_fixed_mul (hu i) (hS j))
    intro n
    apply ae_of_all
    intro ω
    exact (johansen_initial_cross_difference (X n ω) (S n ω) (u ω) i j).symm

end Hansen_METRICS.Ch16
