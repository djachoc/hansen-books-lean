import Hansen_PSE.Ch09.Edgeworth.FiniteHermiteInversion
import Hansen_PSE.Ch09.Edgeworth.HermiteMarginal

noncomputable section

open Polynomial ProbabilityTheory MeasureTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Coefficient bound for a real polynomial on all of the real line. -/
theorem edgeworth_polynomial_eval_growth (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |p.eval x| ≤ C*(1+|x|)^p.natDegree := by
  let J := Finset.range (p.natDegree+1)
  let C := ∑ j ∈ J, |p.coeff j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hC,fun x => ?_⟩
  have hx : 1 ≤ 1+|x| := le_add_of_nonneg_right (abs_nonneg x)
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ J, |p.coeff j*x^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, |p.coeff j| * (1+|x|)^p.natDegree := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [abs_mul,abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) j).trans
        (pow_le_pow_right₀ hx hj')
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem edgeworth_hermite_eval_growth (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |aeval x (hermite j)| ≤ C*(1+|x|)^j := by
  let p := (hermite j).map (Int.castRingHom ℝ)
  obtain ⟨C,hC,h⟩ := edgeworth_polynomial_eval_growth p
  have hp : p.natDegree ≤ j := by
    exact (Polynomial.natDegree_map_le (p := hermite j)).trans_eq Polynomial.natDegree_hermite
  refine ⟨C,hC,fun x => ?_⟩
  have hEval : p.eval x = aeval x (hermite j) := by
    simp [p,Polynomial.aeval_def,Polynomial.eval_map]
  rw [← hEval]
  exact (h x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hp) hC)

/-- PSE Theorem 9.11. Every fixed tensor Hermite term is dominated by a radial polynomial
of its total degree times the standard Gaussian factor. -/
theorem edgeworth_hermite_density_envelope {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι,
      |edgeworthHermiteDensity k x| ≤ C*((1+‖x‖)^(∑ i, k i)*Real.exp (-(1/2 : ℝ)*‖x‖^2)) := by
  classical
  choose c hc h using fun i : ι => edgeworth_hermite_eval_growth (k i)
  let a := (Real.sqrt (2*Real.pi))⁻¹
  let C := (∏ i, c i)*a^Fintype.card ι
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨C,mul_nonneg (Finset.prod_nonneg fun i _ => hc i) (pow_nonneg ha _),fun x => ?_⟩
  have hCoord (i : ι) : |x i| ≤ ‖x‖ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i) x
    rwa [EuclideanSpace.basisFun_inner ι ℝ x i, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i,
      one_mul,Real.norm_eq_abs] at hh
  have hHe :
      (∏ i, |aeval (x i) (hermite (k i))|) ≤ (∏ i, c i)*(1+‖x‖)^(∑ i, k i) := by
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    exact (h i (x i)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hCoord i)) _) (hc i))
  have hPDF (t : ℝ) : gaussianPDFReal 0 1 t = a * Real.exp (-(t^2/2)) := by
    simp [gaussianPDFReal,a,neg_div]
  have hGauss : (∏ i, gaussianPDFReal 0 1 (x i)) = a^Fintype.card ι *
      Real.exp (-(1/2 : ℝ)*‖x‖^2) := by
    simp_rw [hPDF]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
      EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [edgeworthHermiteDensity,Finset.abs_prod,abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),Finset.prod_mul_distrib]
  rw [hGauss]
  refine (mul_le_mul_of_nonneg_right hHe (by positivity)).trans_eq ?_
  dsimp [C]
  ring


/-- PSE Theorem 9.11. Finite weighted Hermite expansions have a common radial envelope
whenever their coefficients share deterministic absolute bounds. -/
theorem edgeworth_finite_hermite_envelope
    {ι α : Type*} [Fintype ι] [Fintype α] (k : α → ι → ℕ)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ (c : α → ℝ), (∀ a, |c a| ≤ w a) →
      ∀ x : EuclideanSpace ℝ ι, |∑ a, c a*edgeworthHermiteDensity (k a) x| ≤
        C*((1+‖x‖)^p*Real.exp (-(1/2 : ℝ)*‖x‖^2)) := by
  classical
  choose cK hK hB using fun a : α => edgeworth_hermite_density_envelope (k a)
  let C := ∑ a, w a*cK a
  let p := ∑ a, ∑ i, k a i
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hK a)
  refine ⟨C,hC,p,fun c hc x => ?_⟩
  let P := (1+‖x‖)^p*Real.exp (-(1/2 : ℝ)*‖x‖^2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  calc
    _ ≤ ∑ a, |c a*edgeworthHermiteDensity (k a) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (w a*cK a)*P := by
      apply Finset.sum_le_sum
      intro a _
      have hk : (∑ i, k a i) ≤ p :=
        Finset.single_le_sum (f := fun a => ∑ i, k a i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      have hp : (1+‖x‖)^(∑ i, k a i)*Real.exp (-(1/2 : ℝ)*‖x‖^2) ≤ P :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hk) (by positivity)
      rw [abs_mul,mul_assoc]
      exact mul_le_mul (hc a) ((hB a x).trans (mul_le_mul_of_nonneg_left hp (hK a)))
        (abs_nonneg _) (hw a)
    _ = C*P := (Finset.sum_mul _ _ _).symm

end Hansen_PSE.Ch09.SmoothEdgeworth
