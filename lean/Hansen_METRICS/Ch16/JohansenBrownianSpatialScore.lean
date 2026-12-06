import Hansen_METRICS.Ch16.JohansenMeasureDescent
import Hansen_METRICS.Ch16.VARSampleBlocks
import Hansen_METRICS.Ch16.ForwardMeshLimits

/-! Spatial projection of the Brownian score on the canonical path. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The spatially transformed innovation score is an almost-sure function
of the projected Brownian path, even for rectangular transforms. -/
theorem johansen_brownian_forward_spatial {m d : ℕ} {ν : Measure (UnitPath m)}
    {Sigma : Matrix (Fin m) (Fin m) ℝ} (hSigma : Sigma.PosSemidef) (hB : IsVectorBrownianPathLaw Sigma ν)
    (V : Matrix (Fin d) (Fin m) ℝ) (J : UnitPath m → Matrix (Fin m) (Fin m) ℝ)
    (hJ : TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J) :
    let T := brownianSpatialMap V
    let ρ := ν.map T
    IsVectorBrownianPathLaw (V*Sigma*Vᵀ) ρ ∧
      ∃ J' : UnitPath d → Matrix (Fin d) (Fin d) ℝ, Measurable J' ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n w w) atTop J' ∧
        (fun w => J' (T w)) =ᵐ[ν] fun w => V*J w*Vᵀ := by
  intro T ρ
  have hT : Continuous T := (brownianSpatialMap V).continuous
  have hρ : IsVectorBrownianPathLaw (V*Sigma*Vᵀ) ρ :=
    vectorBrownianPathLaw_map_matrix hSigma hB V
  refine ⟨hρ,?_⟩
  let _ : IsProbabilityMeasure ν := hB.probability
  let L (B : Matrix (Fin m) (Fin m) ℝ) := V*B*Vᵀ
  have hL : Continuous L :=
    ((continuous_const (y:=V)).matrix_mul continuous_id).matrix_mul continuous_const
  have hm (n : ℕ) : Measurable (fun w : UnitPath d => unitForwardSum n w w) :=
    (measurable_unitForwardSum n).comp (measurable_id.prodMk measurable_id)
  apply johansen_tendstoInMeasure_descend hT.measurable hm
  simp only [T,vectorVAR_forward_sum_spatial]
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (hL.measurable.comp ((measurable_unitForwardSum n).comp
      (measurable_id.prodMk measurable_id))).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨ks,hks,ha⟩ := (hJ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ks,hks,ha.mono fun w hw => hL.continuousAt.tendsto.comp hw⟩

end Hansen_METRICS.Ch16
