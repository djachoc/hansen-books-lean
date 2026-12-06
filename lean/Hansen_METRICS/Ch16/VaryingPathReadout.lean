import Hansen_METRICS.Ch16.TrendAndKPSS
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import StatLean.AsymptoticStatistics.EmpiricalProcess.Donsker
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section

open Set Filter MeasureTheory Metric
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology NNReal ENNReal

namespace Hansen_METRICS.Ch16

/-- Continuous vector paths form a closed subset of the uniform path space. -/
theorem isClosed_continuousUnitPaths (m : ℕ) :
    IsClosed {p : UnitPath m | ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))} := by
  apply IsSeqClosed.isClosed
  intro x p hx hxp j
  have hUC : TendstoUniformly (fun (n : ℕ) (t : UnitTime) => x n (t,j))
      (fun t : UnitTime => p (t,j)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hxp ε hε] with n hn t
    rw [dist_comm] at hn
    refine lt_of_le_of_lt ?_ hn
    rw [dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p-x n) (t,j)
  exact hUC.continuous (.of_forall fun n => hx n j)

/-- Uniformly Lipschitz varying readouts preserve outer weak convergence
when they converge pointwise on a closed, full-measure set of limit paths. -/
theorem outer_weakConverges_lipschitz_readouts {Ω D E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [PseudoMetricSpace D] [BorelSpace D]
    [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ℕ → Ω → D} {ν : Measure D} [IsProbabilityMeasure ν]
    (hX : WeakConvergesOuter μ X ν) (hTight : IsTightMeasureSet ({ν} : Set (Measure D)))
    {C : Set D} (hC : IsClosed C) (hνC : ν Cᶜ = 0)
    (f : D → E) (F : ℕ → D → E) {L M : ℝ≥0}
    (hf : LipschitzWith L f) (hF : ∀ n, LipschitzWith M (F n))
    (hconv : ∀ x ∈ C, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    WeakConvergesOuter μ (fun n => F n ∘ X n) (ν.map f) := by
  apply (hX.continuous_comp hf.continuous).slutsky_of_tendstoInOuterProbability_dist
  intro η hη
  let δ : ℝ := η / (4 * ((L : ℝ) + (M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hδM : ((L : ℝ) + (M : ℝ)) * (2*δ) < η / 2 := by
    dsimp [δ]
    have hh : 0 < 4 * ((L : ℝ) + (M : ℝ) + 1) := by positivity
    rw [← mul_assoc, ← mul_div_assoc]
    apply (div_lt_iff₀ hh).2
    nlinarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J,hJ,hνJ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal (ε/2)) (by positivity)
  let K := J ∩ C
  have hK : IsCompact K := hJ.inter_right hC
  have hνK : ν Kᶜ ≤ ENNReal.ofReal (ε/2) := by
    change ν ((J ∩ C)ᶜ) ≤ _
    rw [compl_inter]
    exact (measure_union_le Jᶜ Cᶜ).trans (by simpa only [hνC, add_zero] using hνJ ν (mem_singleton ν))
  have hCover : K ⊆ ⋃ j : K, ball j.val δ := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩, mem_ball_self hδ⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun j : K => ball j.val δ) (fun _ => isOpen_ball) hCover
  have hSconv : ∀ᶠ n in atTop, ∀ j ∈ S, dist (f j.val) (F n j.val) < η / 2 := by
    apply (eventually_all_finset S).mpr
    intro j _
    filter_upwards [Metric.tendsto_nhds.mp (hconv j.val j.property.2) (η/2) (by positivity)]
      with n hn
    simpa only [dist_comm] using hn
  have hGood : ∀ᶠ n in atTop, ∀ x ∈ thickening δ K, dist (f x) (F n x) < η := by
    filter_upwards [hSconv] with n hn x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hy)
    obtain ⟨hjS,hyj⟩ := mem_iUnion.mp hj
    have hd : dist x j.val < 2*δ :=
      (dist_triangle x y j.val).trans_lt (by linarith [show dist y j.val < δ from hyj])
    have ha := hf.dist_le_mul_of_le hd.le
    have hb := (hF n).dist_le_mul_of_le (show dist j.val x ≤ 2*δ from (dist_comm x j.val) ▸ hd.le)
    have hc := dist_triangle (f x) (f j.val) (F n x)
    have hcc := dist_triangle (f j.val) (F n j.val) (F n x)
    linarith [hn j hjS, hδM]
  let V := (thickening δ K)ᶜ
  have hV : IsClosed V := isOpen_thickening.isClosed_compl
  have hνV : ν V ≤ ENNReal.ofReal (ε/2) :=
    (measure_mono (compl_subset_compl.mpr (self_subset_thickening hδ K))).trans hνK
  have hl := limsup_outerMeasureStar_preimage_isClosed_le hX hV
  have hSmall : ∀ᶠ n in atTop, (μ n).outerMeasureStar (X n ⁻¹' V) < ENNReal.ofReal ε := by
    apply eventually_lt_of_limsup_lt (hl.trans_lt (hνV.trans_lt ?_))
    exact ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)
  filter_upwards [hGood, hSmall] with n hn hs
  let A := {ω | η ≤ dist ((f ∘ X n) ω) ((F n ∘ X n) ω)}
  have hsub : A ⊆ X n ⁻¹' V := fun ω hω hω' => (not_lt_of_ge hω) (hn (X n ω) hω')
  have hmass : (μ n) A < ENNReal.ofReal ε :=
    ((measure_le_outerMeasureStar (μ n) A).trans
      (outerMeasureStar_mono (μ n) hsub)).trans_lt hs
  rw [Real.dist_eq, sub_zero]
  change |((μ n) A).toReal| < ε
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hmass

end Hansen_METRICS.Ch16

