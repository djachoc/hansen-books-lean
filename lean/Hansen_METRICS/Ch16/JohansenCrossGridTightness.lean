import Hansen_METRICS.Ch16.ADFLagCross

/-! Cross Gram tightness for the smaller stochastic part of a drift column. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The normalized cross Gram is tight if each separate normalized
column norm is tight. No joint weak limit for the two arrays is needed. -/
theorem johansen_cross_grid_gram_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d k : ℕ}
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (Y : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin k) ℝ)
    (hX : ∀ i, ADFBoundedInProb P (fun (n : ℕ) ω => (((n:ℝ)⁻¹)^2 • ((X n ω)ᵀ*X n ω)) i i))
    (hY : ∀ j, ADFBoundedInProb P (fun (n : ℕ) ω => (((n:ℝ)⁻¹)^2 • ((Y n ω)ᵀ*Y n ω)) j j)) :
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => (((n:ℝ)⁻¹)^2 • ((X n ω)ᵀ*Y n ω)) i j) := by
  intro i j
  apply (((hX i).add (hY j)).const_mul (1/2)).mono
  apply Eventually.of_forall
  intro n
  apply ae_of_all
  intro ω
  let c := ((n:ℝ)⁻¹)^2
  let x (t : Fin n) := X n ω t i
  let y (t : Fin n) := Y n ω t j
  have hc : 0 ≤ c := sq_nonneg _
  change |c*(∑ t,x t*y t)| ≤ |1/2*(c*(∑ t,x t*x t)+c*(∑ t,y t*y t))|
  have hP (a b : ℝ) : |a*b| ≤ (a*a+b*b)/2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have hS : |∑ t,x t*y t| ≤ ((∑ t,x t*x t)+(∑ t,y t*y t))/2 := by
    calc
      _ ≤ ∑ t,|x t*y t| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le univ (fun t => x t*y t)
      _ ≤ ∑ t,(x t*x t+y t*y t)/2 := sum_le_sum fun t _ => hP _ _
      _ = _ := by rw [← sum_div,sum_add_distrib]
  calc
    _ = c * |∑ t,x t*y t| := by rw [abs_mul,abs_of_nonneg hc]
    _ ≤ c * (((∑ t,x t*x t)+(∑ t,y t*y t))/2) := mul_le_mul_of_nonneg_left hS hc
    _ = 1/2*(c*(∑ t,x t*x t)+c*(∑ t,y t*y t)) := by ring
    _ ≤ _ := le_abs_self _

end Hansen_METRICS.Ch16
