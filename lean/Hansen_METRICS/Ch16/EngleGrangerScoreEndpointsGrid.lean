import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.PathGridReadout
import Mathlib.MeasureTheory.Order.Lattice

noncomputable section

open Filter MeasureTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- Evaluating a uniformly convergent path at moving times preserves
the value limit at every continuity point of the limiting path. -/
theorem engleGranger_path_moving_eval_tendsto {m : ℕ} {p : UnitPath m} {a : UnitTime}
    (i : Fin m) (hp : ContinuousAt (fun t : UnitTime => p (t,i)) a)
    {z : ℕ → UnitPath m} (hz : Tendsto z atTop (𝓝 p))
    {t : ℕ → UnitTime} (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun k => z k (t k,i)) atTop (𝓝 (p (a,i))) := by
  have h₁ : Tendsto (fun k => p (t k,i)) atTop (𝓝 (p (a,i))) := hp.tendsto.comp ht
  have h₂ : Tendsto (fun k => z k (t k,i)-p (t k,i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with k hk
    rw [dist_eq_norm] at hk
    rw [Real.dist_eq,sub_zero]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (z k-p) (t k,i)).trans_lt hk
  simpa only [sub_add_cancel,zero_add] using (h₂.add h₁)

/-- The uniform squared-change error over a finite collection of endpoints. -/
def engleGrangerEndpointSquareError {ι : Type*} [Fintype ι] [Nonempty ι]
    (L U : ι → UnitTime) (a b : UnitTime) (p : UnitPath 1) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j => |(p (U j,0)^2-p (L j,0)^2)-(p (b,0)^2-p (a,0)^2)|)

theorem engleGranger_endpoint_square_error_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (L U : ι → UnitTime) (a b : UnitTime) (p : UnitPath 1) (j : ι) :
    |(p (U j,0)^2-p (L j,0)^2)-(p (b,0)^2-p (a,0)^2)| ≤
      engleGrangerEndpointSquareError L U a b p :=
  Finset.le_sup' (fun j => |(p (U j,0)^2-p (L j,0)^2)-(p (b,0)^2-p (a,0)^2)|) (Finset.mem_univ j)

/-- ECON Theorem 16.20. Uniformly moving the two score endpoints
a vanishing distance incurs a negligible normalized squared-change error. -/
theorem engleGranger_endpoint_square_error_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (UnitPath 1)} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → UnitPath 1} (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hXme : ∀ n, Measurable (X n))
    (hC : ∀ᵐ p ∂ν, Continuous (fun t : UnitTime => p (t,0)))
    (q : ℕ → ℕ) (L U : ∀ n, Fin (q n+1) → UnitTime) (a b : UnitTime)
    (hL : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, dist (L n j) a < ε)
    (hU : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, dist (U n j) b < ε) :
    TendstoInMeasure P (fun n ω => engleGrangerEndpointSquareError (L n) (U n) a b (X n ω))
      atTop (fun _ => 0) := by
  let F (n : ℕ) := engleGrangerEndpointSquareError (L n) (U n) a b
  have hG (n : ℕ) : Measurable (F n) := by
    let f (j : Fin (q n+1)) (p : UnitPath 1) :=
      |(p (U n j,0)^2-p (L n j,0)^2)-(p (b,0)^2-p (a,0)^2)|
    have hf (j : Fin (q n+1)) : Measurable (f j) := by
      have hEval (t : UnitTime) : Continuous (fun p : UnitPath 1 => p (t,0)) :=
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)).continuous
      exact (((hEval (U n j)).measurable.pow_const 2).sub
        ((hEval (L n j)).measurable.pow_const 2) |>.sub
        (((hEval b).measurable.pow_const 2).sub ((hEval a).measurable.pow_const 2))).abs
    have hSup := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (q n+1))))
      Finset.univ_nonempty (f := f) (fun j _ => hf j)
    convert hSup using 1
    ext p
    simp only [F,engleGrangerEndpointSquareError,Finset.sup'_apply,f]
  have hStable : ∀ᵐ p ∂ν, ∀ (n : ℕ → ℕ) (z : ℕ → UnitPath 1), Tendsto n atTop atTop →
      Tendsto z atTop (𝓝 p) → Tendsto (fun k => F (n k) (z k)) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hC] with p hp n z hn hz
    have hAttain (k : ℕ) : ∃ j : Fin (q (n k)+1), F (n k) (z k) =
        |(z k (U (n k) j,0)^2-z k (L (n k) j,0)^2)-(z k (b,0)^2-z k (a,0)^2)| := by
      obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (q (n k)+1) =>
          |(z k (U (n k) j,0)^2-z k (L (n k) j,0)^2)-(z k (b,0)^2-z k (a,0)^2)|)
      exact ⟨j,hj⟩
    choose j hj using hAttain
    have hT (A : ∀ n, Fin (q n+1) → UnitTime) (p₀ : UnitTime)
        (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, dist (A n j) p₀ < ε) :
        Tendsto (fun k => A (n k) (j k)) atTop (𝓝 p₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hn.eventually (h ε hε)] with k hk
      exact hk (j k)
    have hLo := engleGranger_path_moving_eval_tendsto 0 hp.continuousAt hz (hT L a hL)
    have hHi := engleGranger_path_moving_eval_tendsto 0 hp.continuousAt hz (hT U b hU)
    have hA := engleGranger_path_moving_eval_tendsto 0 hp.continuousAt hz
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))
    have hB := engleGranger_path_moving_eval_tendsto 0 hp.continuousAt hz
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b))
    simp_rw [hj]
    simpa only [sub_self,abs_zero] using (((hHi.pow 2).sub (hLo.pow 2)).sub
      ((hB.pow 2).sub (hA.pow 2))).abs
  have hW := outer_weakConverges_varying_readout (G := F) hX
    ((measurable_const : Measurable (fun _ : UnitPath 1 => (0:ℝ))).aemeasurable)
    (fun n => (hG n).comp (hXme n)) (Eventually.of_forall fun _ => EventuallyEq.rfl) hStable
  rw [Measure.map_const,measure_univ,one_smul] at hW
  exact forward_tendstoInMeasure_of_outer_dirac hW

end Hansen_METRICS.Ch16
