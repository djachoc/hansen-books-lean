import Hansen_METRICS.Ch16.BrownianAffineRank
import Hansen_METRICS.Ch16.PathGramRank

noncomputable section

open MeasureTheory Matrix
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The Brownian residual retains positive integrated
energy after removing either an intercept or an intercept and trend. -/
theorem engleGranger_brownian_residual_energy_pos_ae {m : ℕ} {ν : Measure (UnitPath (m+1))}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (hB : IsVectorBrownianPathLaw S ν)
    (hS : S.PosDef) (trend : Bool) :
    ∀ᵐ p ∂ν, 0 < scalarPathSquareIntegral (brownianCointegratingResidual trend p).2 := by
  filter_upwards [hB.continuous_paths, brownian_ae_no_nonzero_affine_combination hB hS] with p hp hr
  let a : Fin (m+1) → ℝ := if trend then brownianTrendCoefficient p 0 else (unitPathIntegral (fun _ => 1) 0 1 p).ofLp
  let b : Fin (m+1) → ℝ := if trend then brownianTrendCoefficient p 1 else 0
  let W := removeAffinePath p a b
  let beta := (brownianCointegratingResidual trend p).1
  let V := (brownianCointegratingResidual trend p).2
  let c : Fin (m+1) → ℝ := Fin.cases 1 (fun j => -(beta j))
  have hV (t : UnitTime) : V (t,0) = ∑ i, c i * W (t,i) := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, one_mul, neg_mul, Finset.sum_neg_distrib]
    change V (t,0) = W (t,0) - ∑ j, beta j * W (t,j.succ)
    cases trend <;> rfl
  have hW (j : Fin (m+1)) : Continuous (fun t : UnitTime => W (t,j)) := by
    change Continuous (fun t : UnitTime => p (t,j)-a j-(t : ℝ)*b j)
    exact ((hp j).sub continuous_const).sub (continuous_subtype_val.mul continuous_const)
  have hCont (j : Fin 1) : Continuous (fun t : UnitTime => V (t,j)) := by
    rw [Subsingleton.elim j 0]
    simp_rw [hV]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hW i))
  have hNZ : ∃ t : UnitTime, V (t,0) ≠ 0 := by
    by_contra hNeg
    push Not at hNeg
    have hAff : ∃ A B : ℝ, ∀ t : UnitTime, (∑ i, c i*p (t,i)) = A+(t : ℝ)*B := by
      refine ⟨∑ i, c i*a i,∑ i, c i*b i,fun t => ?_⟩
      have h := hNeg t
      rw [hV] at h
      change (∑ i, c i * (p (t,i)-a i-(t : ℝ)*b i)) = 0 at h
      have hSum : (∑ i, c i*((t:ℝ)*b i)) = (t:ℝ)*∑ i, c i*b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      simp_rw [mul_sub,Finset.sum_sub_distrib] at h
      rw [hSum] at h
      linarith
    have hZero := congrFun (hr c hAff) 0
    change (1 : ℝ) = 0 at hZero
    norm_num at hZero
  have hPD : (unitPathCrossMoment V V).PosDef := by
    apply unitPathCrossMoment_posDef_of_no_linear_combination hCont
    intro d hd
    obtain ⟨t,ht⟩ := hNZ
    have he := hd t
    rw [Fin.sum_univ_one] at he
    funext i
    rw [Subsingleton.elim i 0]
    exact (mul_eq_zero.mp he).resolve_right ht
  have hOne : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h
    have he := congrFun h 0
    norm_num at he
  have hE := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hOne
  simp only [star_trivial,dotProduct,Matrix.mulVec,Fin.sum_univ_one,mul_one,one_mul,
    unitPathCrossMoment,← pow_two] at hE
  exact hE

end Hansen_METRICS.Ch16
