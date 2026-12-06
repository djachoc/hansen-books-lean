import Hansen_METRICS.Ch16.EngleGrangerFittedFirstStage
import Hansen_METRICS.Ch16.PathGramRank

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch16

private theorem egBrownianLevelEnergy_pos_of_nonzero (V : UnitPath 1)
    (hCont : Continuous (fun t : UnitTime => V (t,0))) (hNZ : ∃ t : UnitTime, V (t,0) ≠ 0) :
    0 < scalarPathSquareIntegral V := by
  have hPD : (unitPathCrossMoment V V).PosDef := by
    apply unitPathCrossMoment_posDef_of_no_linear_combination
    · intro j
      simpa only [Fin.eq_zero j] using hCont
    intro d hd
    obtain ⟨t,ht⟩ := hNZ
    have he := hd t
    rw [Fin.sum_univ_one] at he
    funext i
    rw [Fin.eq_zero i]
    exact (mul_eq_zero.mp he).resolve_right ht
  have hOne : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h
    have he := congrFun h 0
    norm_num at he
  have hE := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hOne
  simp only [star_trivial,dotProduct,Matrix.mulVec,Fin.sum_univ_one,mul_one,one_mul,
    unitPathCrossMoment,← pow_two] at hE
  exact hE

/-- ECON Theorem 16.20. The Brownian first-stage residual has strictly
positive integrated squared level under either deterministic specification. -/
theorem engleGranger_fitted_brownian_energy_pos_ae {m : ℕ} {ν : Measure (UnitPath (m+1))}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (hB : IsVectorBrownianPathLaw S ν)
    (hS : S.PosDef) (trend : Bool) :
    ∀ᵐ p ∂ν, 0 < scalarPathSquareIntegral (engleGrangerBrownianResidualPath trend p) := by
  filter_upwards [hB.continuous_paths,brownian_ae_no_nonzero_affine_combination hB hS] with p hp hAff
  let β := engleGrangerFitSolve (engleGrangerFitLimit trend p)
  let c := engleGrangerFitResidualDirection β
  let a := β (Sum.inl 0)
  let b := engleGrangerFitTime β
  let V := engleGrangerBrownianResidualPath trend p
  have hV (t : UnitTime) : V (t,0) = (∑ j, c j*p (t,j))-a-(t:ℝ)*b := by
    change (∑ j, c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (t,0)-a-(t:ℝ)*b = _
    rw [lp.coeFn_sum,Finset.sum_apply]
    rfl
  have hCont : Continuous (fun t : UnitTime => V (t,0)) := by
    simp_rw [hV]
    exact ((continuous_finsetSum _ fun j _ => continuous_const.mul (hp j)).sub continuous_const).sub
      (continuous_subtype_val.mul continuous_const)
  apply egBrownianLevelEnergy_pos_of_nonzero V hCont
  by_contra hZero
  push Not at hZero
  have he : ∃ a b : ℝ, ∀ t : UnitTime, (∑ j, c j*p (t,j)) = a+(t:ℝ)*b := by
    refine ⟨a,b,fun t => ?_⟩
    have h := hZero t
    rw [hV] at h
    linarith only [h]
  have hc := congrFun (hAff c he) 0
  change (1:ℝ) = 0 at hc
  norm_num at hc

end Hansen_METRICS.Ch16
