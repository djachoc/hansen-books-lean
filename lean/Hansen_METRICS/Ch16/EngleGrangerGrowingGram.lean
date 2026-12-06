import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_METRICS.AppA.FactorizationsExtremaAndNorms

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem engleGranger_norm_sq_le_sum {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, (A i j)^2 := by
  have h := (Hansen_METRICS.AppA.result_A_23_equivalence_spectral_frobenius_norms 0 0 A).2.1
  change ‖A‖ ≤ @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A at h
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at h
  have hS : 0 ≤ ∑ i : Fin q, ∑ j : Fin q, (A i j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  have h' : √(‖A‖ ^ 2) ≤ √(∑ i : Fin q, ∑ j : Fin q, (A i j)^2) := by
    rw [Real.sqrt_sq (norm_nonneg A)]
    exact h
  exact (Real.sqrt_le_sqrt_iff hS).mp h'

/-- ECON Theorem 16.20. An entrywise mean-square bound of order q/n implies
operator norm convergence when q³/n vanishes, even though the dimension changes. -/
theorem engleGranger_growing_lag_norm_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (q : ℕ → ℕ)
    (M : (n : ℕ) → Ω → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (hi : ∀ n i j, Integrable (fun ω => (M n ω i j)^2) P)
    {C : ℝ}
    (hV : ∀ n i j, (∫ ω, (M n ω i j)^2 ∂P) ≤ C * (q n : ℝ) / n)
    (hRate : Tendsto (fun (n : ℕ) => (q n : ℝ)^3 / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ‖M n ω‖) atTop (fun _ => 0) := by
  let S (n : ℕ) (ω : Ω) := ∑ i : Fin (q n), ∑ j : Fin (q n), (M n ω i j)^2
  have hSi (n : ℕ) : Integrable (S n) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi n i j
  have hSn (n : ℕ) (ω : Ω) : 0 ≤ S n ω := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSm (n : ℕ) : (∫ ω, |S n ω| ∂P) ≤ C * ((q n : ℝ)^3 / n) := by
    simp_rw [abs_of_nonneg (hSn n _)]
    unfold S
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi n i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hi n _ j)]
    calc
      _ ≤ ∑ _ : Fin (q n), ∑ _ : Fin (q n), C * (q n : ℝ) / n :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hV n i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE : Tendsto (fun n => ∫ ω, |S n ω| ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) hSm ?_
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hRate
  have hS := adf_tendstoInMeasure_zero_of_integral (Eventually.of_forall hSi) hE
  rw [adf_tendstoInMeasure_zero_iff] at hS ⊢
  intro ε hε η hη
  filter_upwards [hS (ε^2) (sq_pos_of_pos hε) η hη] with n hn
  exact (measure_mono (show {ω | ε ≤ |‖M n ω‖|} ⊆ {ω | ε^2 ≤ |S n ω|} from by
    intro ω hω
    rw [Set.mem_ofPred_eq, abs_of_nonneg (hSn n ω)]
    change ε ≤ |‖M n ω‖| at hω
    rw [abs_of_nonneg (norm_nonneg _)] at hω
    exact (sq_le_sq₀ hε.le (norm_nonneg _)).mpr hω |>.trans (engleGranger_norm_sq_le_sum _))).trans hn

/-- ECON Theorem 16.20. Perturbing a population lag Gram with a bounded
inverse yields a nonsingular sample Gram and a dimension-free inverse bound. -/
theorem engleGranger_lag_gram_inverse_perturbation {q : ℕ}
    (G A : Matrix (Fin q) (Fin q) ℝ) (hG : IsUnit G.det)
    {B : ℝ} (hB : ‖G⁻¹‖ ≤ B) (hSmall : ‖G-A‖*B ≤ 1/2) :
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ 2*B ∧ ‖A⁻¹-G⁻¹‖ ≤ 2*B^2*‖G-A‖ := by
  have hBn : 0 ≤ B := (norm_nonneg _).trans hB
  have h1 : ‖G⁻¹ * (G-A)‖ < 1 := calc
    _ ≤ ‖G⁻¹‖ * ‖G-A‖ := norm_mul_le _ _
    _ ≤ B * ‖G-A‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    _ ≤ 1/2 := by simpa only [mul_comm B] using hSmall
    _ < 1 := by norm_num
  have hEq : G * (1 - G⁻¹ * (G-A)) = A := by
    rw [mul_sub, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv _ hG, one_mul]
    abel
  have hA : IsUnit A.det := by
    rw [← hEq, Matrix.det_mul]
    exact hG.mul ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one h1))
  have hId : A⁻¹ - G⁻¹ = A⁻¹ * (G-A) * G⁻¹ := by
    rw [mul_sub, sub_mul, mul_assoc A⁻¹ G G⁻¹, Matrix.mul_nonsing_inv _ hG,
      Matrix.nonsing_inv_mul _ hA, mul_one, one_mul]
  have hdiff : ‖A⁻¹-G⁻¹‖ ≤ ‖A⁻¹‖ * (‖G-A‖ * B) := calc
    _ = ‖A⁻¹ * (G-A) * G⁻¹‖ := congrArg norm hId
    _ ≤ ‖A⁻¹ * (G-A)‖ * ‖G⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖A⁻¹‖ * ‖G-A‖) * B :=
      mul_le_mul (norm_mul_le _ _) hB (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := mul_assoc _ _ _
  have hA' : ‖A⁻¹‖ ≤ 2*B := by
    have hh := norm_add_le (A⁻¹-G⁻¹) G⁻¹
    rw [sub_add_cancel] at hh
    have hd := hdiff.trans (mul_le_mul_of_nonneg_left hSmall (norm_nonneg A⁻¹))
    linarith
  refine ⟨hA,hA',hdiff.trans ?_⟩
  calc
    _ ≤ (2*B)*(‖G-A‖*B) := mul_le_mul_of_nonneg_right hA' (mul_nonneg (norm_nonneg _) hBn)
    _ = _ := by ring

end Hansen_METRICS.Ch16