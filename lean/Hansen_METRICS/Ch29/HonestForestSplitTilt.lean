import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

open Filter Set
open scoped Topology

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A fixed Chernoff tilt gives a geometric lower-tail rate for every split frequency
strictly below the conditional randomization probability. -/
theorem forest_split_exponential_tilt {p r : ℝ} (hr : r < p) :
    ∃ q ∈ Ioo (0 : ℝ) 1, 1 - (1-q)*p < q^r := by
  let f (q : ℝ) := 1-(1-q)*p-q^r
  have hOne : f 1 = 0 := by simp [f]
  have hLin : HasDerivAt (fun q : ℝ => 1-(1-q)*p) p 1 := by
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun q => (1-q)*p) p 1
    simpa using ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).mul_const p))
  have hPower : HasDerivAt (fun q : ℝ => q^r) r 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := r) (Or.inl one_ne_zero))
  have hD : HasDerivAt f (p-r) 1 := hLin.sub hPower
  have hLim := hD.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  have hPos : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < slope f 1 q :=
    hLim.eventually (Ioi_mem_nhds (sub_pos.mpr hr))
  have hQ₀ : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hQ₁ : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  obtain ⟨q, hSq, hq₀, hq₁⟩ := (hPos.and (hQ₀.and hQ₁)).exists
  refine ⟨q, ⟨hq₀,hq₁⟩, ?_⟩
  have hInv : (q-1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hq₁)
  rw [slope, hOne] at hSq
  change 0 < (q-1)⁻¹ * (f q - 0) at hSq
  rw [sub_zero] at hSq
  exact sub_neg.mp ((mul_pos_iff.mp hSq).resolve_left (fun a => (not_lt_of_ge hInv.le) a.1)).2

end Hansen_METRICS.Ch29
