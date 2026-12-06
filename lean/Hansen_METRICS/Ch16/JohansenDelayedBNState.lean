import Hansen_METRICS.Ch16.JohansenObservedState
import Hansen_METRICS.Ch16.JohansenBNDelays
import Hansen_METRICS.Ch16.GrangerStationary

/-! Causal BN forms after finite lagging and shifting to the sample clock. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.22. A delayed linear stack of the observed state has a square-integrable
causal BN counterpart on the sample clock, with summable forward error. -/
theorem johansen_delayed_bn_on_sample_clock {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d q : ℕ} {ι : Type*} [Fintype ι]
    {e : VectorSeries Ω m} {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (V S : ℤ → TimeSeriesL2 P m) (hS : StrictStationaryL2 S)
    (phi psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (hm : Measurable phi) (hpsi : Measurable psi)
    (hPsi₂ : ∀ t : ℤ, MemLp (fun ω => psi (fun k : ℕ => e (t-k) ω)) 2 P)
    (hPhi : ∀ t : ℤ, S t =ᵐ[P] fun ω => phi (fun j : ℕ => e (t-j) ω))
    (hR : Summable (fun n : ℕ => ‖V (n:ℤ)-S (n:ℤ)‖))
    (K : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hBN : ∀ t : ℤ, ∀ᵐ ω ∂P, S t ω =
      K (e t ω) + psi (fun k : ℕ => e (t-k) ω) - psi (fun k : ℕ => e (t-1-k) ω))
    (lag : ι → ℕ) (hLag : ∀ i, lag i ≤ q)
    (L : ι → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let e₀ (t : ℤ) := e (t+q)
    let W (t : ℤ) : TimeSeriesL2 P d := ∑ i, (L i).compLp (V (t+q-lag i))
    let T (t : ℤ) : TimeSeriesL2 P d := ∑ i, (L i).compLp (S (t+q-lag i))
    let a := ∑ i, ‖L i‖ * ‖S 0‖
    let K₀ := ∑ i, (L i).comp K
    (∀ t : ℤ, ‖T t‖ ≤ a) ∧ Summable (fun n : ℕ => ‖W (n:ℤ)-T (n:ℤ)‖) ∧
    ∃ phi₀ psi₀ : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d),
      Measurable phi₀ ∧ Measurable psi₀ ∧
      (∀ t : ℤ, MemLp (fun ω => psi₀ (fun j : ℕ => e₀ (t-j) ω)) 2 P) ∧
      (∀ t : ℤ, T t =ᵐ[P] fun ω => phi₀ (fun j : ℕ => e₀ (t-j) ω)) ∧
      (∀ t : ℤ, ∀ᵐ ω ∂P, (phi₀ (fun j : ℕ => e₀ (t-j) ω)) =
        K₀ (e₀ t ω) + psi₀ (fun j : ℕ => e₀ (t-j) ω) - psi₀ (fun j : ℕ => e₀ (t-1-j) ω)) := by
  intro e₀ W T a K₀
  let phi₀ (x : ℕ → EuclideanSpace ℝ (Fin m)) := ∑ i, L i (phi (fun j => x (lag i+j)))
  obtain ⟨hmp,hRep,hForward⟩ := johansen_delayed_observed_state e V S phi hm hPhi hR lag hLag L
  obtain ⟨psi₀,hms,hS₂,hSBN⟩ :=
    johansen_bn_finite_delay e (fun t ω => S t ω) K psi hpsi hM.square_integrable hPsi₂ hBN lag L
  have hBound (t : ℤ) : ‖T t‖ ≤ a := by
    dsimp only [T,a]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← granger_stationary_norm S hS (t+q-lag i)]
    exact (L i).norm_compLp_le _
  have hRep₀ (t : ℤ) : T t =ᵐ[P] fun ω => phi₀ (fun j : ℕ => e₀ (t-j) ω) := by
    have ht (j : ℕ) : t+q-(j:ℤ) = t-j+q := by omega
    simpa only [T,phi₀,e₀,ht] using hRep (t+q)
  refine ⟨hBound,hForward,phi₀,psi₀,hmp,hms,?_,hRep₀,?_⟩
  · intro t
    have ht (j : ℕ) : t+q-(j:ℤ) = t-j+q := by omega
    simpa only [e₀,ht] using hS₂ (t+q)
  · intro t
    have ht (j : ℕ) : t+q-(j:ℤ) = t-j+q := by omega
    have htp (j : ℕ) : t+q-1-(j:ℤ) = t-1-j+q := by omega
    have hCoe (i : ι) := (L i).coeFn_compLp (S (t+q-lag i))
    filter_upwards [hRep₀ t,hSBN (t+q),
      Lp.coeFn_finsetSum univ (fun i => (L i).compLp (S (t+q-lag i))),
      ae_all_iff.mpr hCoe] with ω hw hbn hs hcoe
    have he : T t ω = ∑ i, L i (S (t+q-lag i) ω) := by
      change T t ω = _ at hs
      rw [hs,Finset.sum_apply]
      exact sum_congr rfl fun i _ => hcoe i
    rw [← hw,he,hbn]
    simp only [K₀,e₀,_root_.sum_apply,ContinuousLinearMap.comp_apply,ht,htp]

end Hansen_METRICS.Ch16
