import Hansen_METRICS.Ch16.JohansenCausalMeans

/-! Stationarity of square-integrable measurable innovation histories. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. An arbitrary measurable Euclidean function of the innovation history
has the same marginal distribution at all integer dates. -/
theorem johansen_causal_history_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} (e : VectorSeries Ω m) (he : ∀ t, Measurable (e t))
    (hErg : Ergodic seriesTimeShift (timeSeriesLaw P e))
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hphi : Measurable phi) (t : ℤ) :
    IdentDistrib (fun ω => phi (fun k : ℕ => e (t-k) ω))
      (fun ω => phi (fun k : ℕ => e (0-(k:ℤ)) ω)) P P := by
  let x (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have hx : ∀ t, Measurable (x t) := fun t => (PiLp.continuous_ofLp 2 _).measurable.comp (he t)
  let F (z : ℕ → Fin m → ℝ) := fun k => WithLp.toLp 2 (z k)
  have hF : Measurable F := measurable_pi_iff.mpr fun k =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply k)
  have hG : Measurable (phi ∘ F) := hphi.comp hF
  let W (t : ℤ) (ω : Ω) := phi (F (fun k : ℕ => x (t-k) ω))
  have hW (s : ℤ) : Measurable (W s) :=
    hG.comp (measurable_pi_iff.mpr fun k => hx (s-k))
  have hStat : Hansen_METRICS.Ch14.ErgodicProcess P W :=
    Hansen_METRICS.Ch14.theorem_14_5 hx hErg hG
  simpa only [W,F,x,WithLp.toLp_ofLp] using
    Hansen_METRICS.Ch14.strictlyStationary_identDistrib hW hStat.toMeasurePreserving t

end Hansen_METRICS.Ch16
