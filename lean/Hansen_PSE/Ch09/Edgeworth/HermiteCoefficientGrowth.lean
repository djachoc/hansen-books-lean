import Hansen_PSE.Ch09.Edgeworth.HermiteSection
import Hansen_PSE.Ch09.Edgeworth.HermiteEnvelope
import Hansen_PSE.Ch09.Edgeworth.OrthogonalGaussianLaw

noncomputable section

open Polynomial MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Every coefficient of a tensor Hermite section is continuous and
grows at most polynomially in the orthogonal coordinates. -/
theorem edgeworth_hermite_section_coeff_growth {d : ℕ} (k : Fin (d+1) → ℕ) (j : ℕ) :
    Continuous (fun y : Fin d → ℝ => (edgeworthHermiteSection k y).coeff j) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin d → ℝ,
      |(edgeworthHermiteSection k y).coeff j| ≤ C*(1+‖y‖)^(∑ i : Fin d, k i.succ) := by
  classical
  let p := (hermite (k 0)).map (Int.castRingHom ℝ)
  let u := fun y : Fin d → ℝ => ∏ i : Fin d, aeval (y i) (hermite (k i.succ))
  have hFormula (y : Fin d → ℝ) : (edgeworthHermiteSection k y).coeff j =
      u y*p.coeff j := by
    simp only [edgeworthHermiteSection,u,p,Polynomial.coeff_C_mul]
  have he (i : Fin d) : Continuous (fun x : ℝ => aeval x (hermite (k i.succ))) := by
    have h := ((hermite (k i.succ)).map (Int.castRingHom ℝ)).continuous
    simpa [Polynomial.aeval_def,Polynomial.eval_map] using h
  constructor
  · simp_rw [hFormula]
    apply Continuous.mul _ continuous_const
    dsimp [u]
    fun_prop
  · choose c hc h using fun i : Fin d => edgeworth_hermite_eval_growth (k i.succ)
    refine ⟨(∏ i, c i)*|p.coeff j|,
      mul_nonneg (Finset.prod_nonneg fun i _ => hc i) (abs_nonneg _),fun y => ?_⟩
    have hU : |u y| ≤ (∏ i, c i)*(1+‖y‖)^(∑ i : Fin d, k i.succ) := by
      dsimp only [u]
      rw [Finset.abs_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      have hN : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
      exact (h i (y i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hN) _) (hc i))
    rw [hFormula,abs_mul]
    exact (mul_le_mul_of_nonneg_right hU (abs_nonneg _)).trans_eq (by ring)

/-- PSE Theorem 9.11. Finite weighted sums of tensor sections have polynomially growing
and hence orthogonal-Gaussian-integrable coefficients. -/
theorem edgeworth_finite_hermite_section_coeff_growth
    {d : ℕ} {α : Type*} [Fintype α]
    (k : α → Fin (d+1) → ℕ) (c : α → ℝ) (j : ℕ) :
    let P := fun y : Fin d → ℝ => ∑ a, Polynomial.C (c a)*edgeworthHermiteSection (k a) y
    Continuous (fun y : Fin d → ℝ => (P y).coeff j) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ q : ℕ, ∀ y : Fin d → ℝ, |(P y).coeff j| ≤ C*(1+‖y‖)^q := by
  intro P
  have hCoe (y : Fin d → ℝ) :
      (P y).coeff j = ∑ a, c a*(edgeworthHermiteSection (k a) y).coeff j := by
    simp [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  constructor
  · simp_rw [hCoe]
    apply continuous_finsetSum
    intro a _
    exact continuous_const.mul (edgeworth_hermite_section_coeff_growth (k a) j).1
  · classical
    choose C hC h using fun a : α => (edgeworth_hermite_section_coeff_growth (k a) j).2
    let q := ∑ a, ∑ i : Fin d, k a i.succ
    refine ⟨∑ a, |c a| * C a,Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hC a),q,fun y => ?_⟩
    rw [hCoe]
    calc
      _ ≤ ∑ a, |c a*(edgeworthHermiteSection (k a) y).coeff j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (|c a| * C a)*(1+‖y‖)^q := by
        apply Finset.sum_le_sum
        intro a _
        have hq : (∑ i : Fin d, k a i.succ) ≤ q :=
          Finset.single_le_sum (f := fun b => ∑ i : Fin d, k b i.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        rw [abs_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left ((h a y).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hq) (hC a))) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm

end Hansen_PSE.Ch09.SmoothEdgeworth
