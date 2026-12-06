import Hansen_METRICS.Ch16.JohansenAffineVectorState
import Hansen_METRICS.Ch16.ADFProbabilityTools

/-! The affine means of the observed Johansen stationary stack. -/

noncomputable section

open Finset Matrix MeasureTheory Filter ProbabilityTheory
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A summable forward transient leaves square-root-normalized affine
weighted means of a causal stationary stack bounded in probability. -/
theorem johansen_observed_affine_stack_means_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (V S : ℕ → TimeSeriesL2 P d) (hR : Summable (fun t => ‖V t-S t‖))
    (phi psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hpsi : Measurable psi)
    (hPsi₂ : ∀ t : ℤ, MemLp (fun ω => psi (fun k : ℕ => e (t-k) ω)) 2 P)
    (hPhi : ∀ t : ℕ, S t =ᵐ[P] fun ω => phi (fun k : ℕ => e ((t:ℤ)-k) ω))
    (K : Matrix (Fin d) (Fin m) ℝ)
    (hBN : ∀ t : ℤ, ∀ᵐ ω ∂P,
      (phi (fun k : ℕ => e (t-k) ω)).ofLp = K *ᵥ (e t ω).ofLp +
        (psi (fun k : ℕ => e (t-k) ω)).ofLp - (psi (fun k : ℕ => e (t-1-k) ω)).ofLp)
    (a b : ℝ) (j : Fin d) :
    ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ t : Fin n, (a+b*((t.val:ℝ)/(n:ℝ)))*(V t.val ω).ofLp j) := by
  let T (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-k) ω)
  let R (t : ℕ) := V t-S t
  have hT := johansen_affine_vector_bn_bounded hM T psi hpsi hPsi₂ K hBN 0 a b j
  have hS : ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ t ∈ range n, (a+b*((t:ℝ)/(n:ℝ)))*(S t ω).ofLp j) := by
    apply hT.mono
    apply Eventually.of_forall
    intro n
    filter_upwards [ae_all_iff.mpr hPhi] with ω hω
    apply le_of_eq
    simp only [zero_add,T,← hω]
  have hRT : ADFBoundedInProb P (fun n ω => (Real.sqrt (n:ℝ))⁻¹ *
      ∑ t ∈ range n, (a+b*((t:ℝ)/(n:ℝ)))*(R t ω).ofLp j) :=
    adf_boundedInProb_of_tendstoInMeasure (johansen_affine_transient_sum_zero R hR a b j)
  apply (hS.add hRT).mono
  apply Eventually.of_forall
  intro n
  have he (t : ℕ) : R t =ᵐ[P] fun ω => V t ω-S t ω := Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr he] with ω hω
  apply le_of_eq
  apply congrArg abs
  let f (i : ℕ) := (a+b*((i:ℝ)/(n:ℝ)))*(V i ω).ofLp j
  change (Real.sqrt (n:ℝ))⁻¹ * (∑ i : Fin n, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,← mul_add,← sum_add_distrib]
  dsimp only [f]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hω i,WithLp.ofLp_sub,Pi.sub_apply]
  ring

end Hansen_METRICS.Ch16
