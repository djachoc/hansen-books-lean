import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Limits in probability descend to a measurable readout space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem measurableSet_cauchySeq_readout {X E : Type*} [MeasurableSpace X]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℕ → X → E) (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | CauchySeq (fun n => f n x)} := by
  have ha (x : X) : CauchySeq (fun n => f n x) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q → dist (f p x) (f q x) < (k+1:ℝ)⁻¹ := by
    rw [Metric.cauchySeq_iff]
    constructor
    · intro h k
      obtain ⟨N,hN⟩ := h ((k+1:ℝ)⁻¹) (inv_pos.mpr (by positivity))
      exact ⟨N,fun p q hp hq => hN p hp q hq⟩
    · intro h ε hε
      obtain ⟨k,hk⟩ := exists_nat_gt ε⁻¹
      have hk' : ε⁻¹ < (k+1:ℝ) := lt_trans hk (lt_add_one _)
      have hh : (k+1:ℝ)⁻¹ < ε := by
        have hp : 0 < (k+1:ℝ) := by positivity
        exact (inv_lt_comm₀ hp hε).2 hk'
      obtain ⟨N,hN⟩ := h k
      exact ⟨N,fun p hp q hq => (hN p q hp hq).trans hh⟩
  have he : {x | CauchySeq (fun n => f n x)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p : ℕ, ⋂ q : ℕ,
        {x | N ≤ p → N ≤ q → dist (f p x) (f q x) < (k+1:ℝ)⁻¹} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion,ha]
  rw [he]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
  by_cases hp : N ≤ p
  · by_cases hq : N ≤ q
    · simp only [hp,hq,true_implies]
      exact measurableSet_lt ((hf p).dist (hf q)) measurable_const
    · simp [hq]
  · simp [hp]

/-- ECON Theorem 16.22. If every observation comes from a measurable readout, its limit in
probability is a measurable function of that same readout. The pullback
limit coincides almost surely with the original limit. -/
theorem johansen_tendstoInMeasure_descend {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] [Nonempty E]
    {μ : Measure Ω} {T : Ω → X} (hT : Measurable T)
    {f : ℕ → X → E} (hf : ∀ n, Measurable (f n))
    {g : Ω → E} (hg : TendstoInMeasure μ (fun n ω => f n (T ω)) atTop g) :
    ∃ g' : X → E, Measurable g' ∧ TendstoInMeasure (μ.map T) f atTop g' ∧
      (fun ω => g' (T ω)) =ᵐ[μ] g := by
  obtain ⟨ns,_,ha⟩ := hg.exists_seq_tendsto_ae
  let G (x : X) : E := limUnder atTop (fun n => f (ns n) x)
  have hA : ∀ᵐ x ∂μ.map T, CauchySeq (fun n => f (ns n) x) :=
    (ae_map_iff hT.aemeasurable (measurableSet_cauchySeq_readout _ (fun n => hf (ns n)))).2
      (ha.mono fun _ hh => hh.cauchySeq)
  have hLim : ∀ᵐ x ∂μ.map T, Tendsto (fun n => f (ns n) x) atTop (𝓝 (G x)) :=
    hA.mono fun _ hx => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hx)
  have hG : AEMeasurable G (μ.map T) :=
    (aestronglyMeasurable_of_tendsto_ae _
      (fun n => (hf (ns n)).aestronglyMeasurable) hLim).aemeasurable
  let G' := hG.mk G
  have hG' : Measurable G' := hG.measurable_mk
  have hEq : (fun ω => G' (T ω)) =ᵐ[μ] g := by
    have hE : ∀ᵐ ω ∂μ, G' (T ω) = G (T ω) :=
      ae_of_ae_map hT.aemeasurable hG.ae_eq_mk.symm
    filter_upwards [ha,hE] with ω hω hEω
    exact hEω.trans hω.limUnder_eq
  refine ⟨G',hG',?_,hEq⟩
  have h := hg.congr_right hEq.symm
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  have hm : MeasurableSet {x | ε ≤ dist (f n x) (G' x)} :=
    measurableSet_le measurable_const ((hf n).dist hG')
  rw [Measure.map_apply hT hm]
  rfl

end Hansen_METRICS.Ch16
