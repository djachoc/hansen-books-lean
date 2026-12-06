import Hansen_METRICS.Ch16.JohansenTrailingDeterministic
import Hansen_METRICS.Ch16.JohansenDeterministicGramGrid
import Hansen_METRICS.Ch16.JohansenMeasureDescent
import Hansen_METRICS.Ch16.BrownianSpatialTransform

/-! Brownian score descent to the trailing integrated coordinates. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_brownian_select_law {m d : ℕ}
    {Sigma : Matrix (Fin m) (Fin m) ℝ} (hSigma : Sigma.PosSemidef)
    {ν : Measure (UnitPath m)} (hν : IsVectorBrownianPathLaw Sigma ν)
    (f : Fin d → Fin m) :
    IsVectorBrownianPathLaw (Sigma.submatrix f f) (ν.map (selectPathCoordinates f)) := by
  let A : Matrix (Fin d) (Fin m) ℝ := fun i j => if f i=j then 1 else 0
  have hMap : (brownianSpatialMap A : UnitPath m → UnitPath d) = selectPathCoordinates f := by
    funext x
    apply lp.ext
    funext z
    rcases z with ⟨t,i⟩
    change (∑ j : Fin m, A i j*x (t,j)) = x (t,f i)
    simp only [A,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have hAS : A*Sigma = Sigma.submatrix f id := by
    funext i j
    change (∑ k, A i k*Sigma k j) = Sigma (f i) j
    simp only [A,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have hCov : A*Sigma*Aᵀ = Sigma.submatrix f f := by
    rw [hAS]
    funext i j
    change (∑ k, Sigma (f i) k*A j k) = Sigma (f i) (f j)
    simp only [A,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  have h := vectorBrownianPathLaw_map_matrix hSigma hν A
  rw [hCov,hMap] at h
  exact h

private theorem johansen_aemeasurable_deterministic_grid_score {m : ℕ}
    {ν : Measure (UnitPath m)} {Sigma : Matrix (Fin m) (Fin m) ℝ} (hν : IsVectorBrownianPathLaw Sigma ν)
    (model : JohansenDeterministic) (drift : Bool) (n : ℕ) :
    AEMeasurable (fun w => unitForwardSum n (johansenLimitRegressor model drift w) w) ν := by
  classical
  let C : Set (UnitPath m) := {w | ∀ i, Continuous (fun t : UnitTime => w (t,i))}
  let clip (w : UnitPath m) : UnitPath m := C.piecewise id (fun _ => 0) w
  have hC : MeasurableSet C := (isClosed_continuousUnitPaths m).measurableSet
  have hm : Measurable clip := measurable_id.piecewise hC measurable_const
  have hT (w : UnitPath m) : clip w ∈ measurableUnitPaths m := by
    by_cases hw : w ∈ C
    · simpa only [clip,Set.piecewise_eq_of_mem C id _ hw,id_eq] using
        (show w ∈ measurableUnitPaths m from fun j => (hw j).measurable)
    · rw [show clip w = 0 from Set.piecewise_eq_of_notMem C id _ hw]
      exact fun _ => measurable_const
  have hG := johansen_measurable_deterministic_grid_score model drift n hm hT
  apply hG.aemeasurable.congr
  filter_upwards [hν.continuous_paths] with w hw
  have hE : clip w = w := Set.piecewise_eq_of_mem C id _ hw
  rw [hE]

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. The deterministic score of the integrated coordinates is an almost
sure function of their Brownian path, even when the full innovation law
retains all coordinates. -/
theorem johansen_trailing_brownian_score {m r : ℕ} (hr : r ≤ m)
    {ν : Measure (UnitPath m)} {Sigma : Matrix (Fin m) (Fin m) ℝ} (hν : IsVectorBrownianPathLaw Sigma ν)
    (hSigma : Sigma.PosSemidef) (model : JohansenDeterministic) (drift : Bool)
    (J : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin m) ℝ)
    (hJ : TendstoInMeasure ν (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop J) :
    let f := johansenTrailingIndex hr 0
    let g := johansenTrailingIndex hr model.longColumns
    let T := selectPathCoordinates f
    let ρ := ν.map T
    IsVectorBrownianPathLaw (Sigma.submatrix f f) ρ ∧
      ∃ K : UnitPath (m-r) → Matrix (Fin (m-r+model.longColumns)) (Fin (m-r)) ℝ, Measurable K ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop K ∧
          (fun w => K (T w)) =ᵐ[ν] fun w => (J w).submatrix g f := by
  intro f g T ρ
  have hρ : IsVectorBrownianPathLaw (Sigma.submatrix f f) ρ := johansen_brownian_select_law hSigma hν f
  let _ : IsProbabilityMeasure ν := hν.probability
  let _ : IsProbabilityMeasure ρ := hρ.probability
  refine ⟨hρ,?_⟩
  let S (K : Matrix (Fin (m+model.longColumns)) (Fin m) ℝ) :=
    K.submatrix g f
  have hS : Continuous S := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply (f j)).comp (continuous_apply (g i))
  let L (n : ℕ) (w : UnitPath (m-r)) := unitForwardSum n (johansenLimitRegressor model drift w) w
  have hA (n : ℕ) : AEMeasurable (L n) ρ :=
    johansen_aemeasurable_deterministic_grid_score hρ model drift n
  let L' (n : ℕ) := (hA n).mk (L n)
  have hM (n : ℕ) : Measurable (L' n) := (hA n).measurable_mk
  have hT : Measurable T := (continuous_cointegratingSelectedPath f).measurable
  have hF (n : ℕ) (w : UnitPath m) :
      L n (T w) = S (unitForwardSum n (johansenLimitRegressor model drift w) w) := by
    change unitForwardSum n (johansenLimitRegressor model drift (selectPathCoordinates f w))
      (selectPathCoordinates f w) = _
    rw [← johansen_select_trailing_deterministic hr model drift w]
    rfl
  have hL (n : ℕ) : (fun w => L n (T w)) =ᵐ[ν] fun w => L' n (T w) :=
    (hT.quasiMeasurePreserving ν).ae ((hA n).ae_eq_mk)
  have hI : TendstoInMeasure ν (fun n w => L' n (T w)) atTop (fun w => S (J w)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ((hM n).comp hT).aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨ks,hks,hLim⟩ := (hJ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ks,hks,?_⟩
    filter_upwards [hLim,ae_all_iff.mpr hL] with w hw hEq
    refine (hS.continuousAt.tendsto.comp hw).congr ?_
    intro k
    exact (hF (ns (ks k)) w).symm.trans (hEq (ns (ks k)))
  obtain ⟨K,hK,hKlim,hEq⟩ := johansen_tendstoInMeasure_descend hT hM hI
  exact ⟨K,hK,hKlim.congr_left fun n => (hA n).ae_eq_mk.symm,hEq⟩

end Hansen_METRICS.Ch16
