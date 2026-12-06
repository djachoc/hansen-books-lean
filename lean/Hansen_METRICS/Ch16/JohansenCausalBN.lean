
import Hansen_METRICS.Ch16.JohansenPermanentLevels

/-! A measurable innovation-history version of the finite state correction. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. The finite Beveridge-Nelson state identity lifts to measurable functions
of the innovation history and preserves square integrability. -/
theorem johansen_finite_bn_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} (K : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (V E : ℤ → TimeSeriesL2 P m) (e : VectorSeries Ω m)
    (hE : ∀ t, E t =ᵐ[P] e t)
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (hm : Measurable phi) (hPhi : ∀ t : ℤ, V t =ᵐ[P] fun ω => phi (fun j : ℕ => e (t-j) ω))
    (hRec : ∀ t : ℤ, (∑ j ∈ range (q+1), woldApply (K j) (V (t-j))) = E t)
    (hD : IsUnit (∑ j ∈ range (q+1), K j)) :
    let D := ∑ j ∈ range (q+1), K j
    ∃ psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
      Measurable psi ∧ MemLp (fun ω => psi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P ∧
      ∀ t : ℤ, V t =ᵐ[P] fun ω =>
        Matrix.toEuclideanCLM (𝕜 := ℝ) D⁻¹ (e t ω) +
          psi (fun j : ℕ => e (t-j) ω) - psi (fun j : ℕ => e (t-1-j) ω) := by
  intro D
  let L (j : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (K j)
  let C := Matrix.toEuclideanCLM (𝕜 := ℝ) D⁻¹
  let Lag (j : ℕ) (t : ℤ) := ∑ i ∈ range j, V (t-i)
  let J (t : ℤ) := ∑ j ∈ range (q+1), woldApply (K j) (Lag j t)
  let U (t : ℤ) := woldApply D⁻¹ (J t)
  let psi (x : ℕ → EuclideanSpace ℝ (Fin m)) :=
    C (∑ j ∈ range (q+1), L j (∑ i ∈ range j, phi (fun k : ℕ => x (i+k))))
  have hPsi : Measurable psi := by
    apply C.continuous.measurable.comp
    refine Finset.measurable_fun_sum _ fun j _ => (L j).continuous.measurable.comp ?_
    refine Finset.measurable_fun_sum _ fun i _ => hm.comp ?_
    exact measurable_pi_iff.mpr fun k => measurable_pi_apply (i+k)
  have hLag (j : ℕ) (t : ℤ) : Lag j t =ᵐ[P] fun ω =>
      ∑ i ∈ range j, phi (fun k : ℕ => e (t-((i+k:ℕ):ℤ)) ω) := by
    filter_upwards [Lp.coeFn_finsetSum (range j) (fun i : ℕ => V (t-i)),
      ae_all_iff.mpr (fun i : ℕ => hPhi (t-i))] with ω h₀ h₁
    rw [show Lag j t ω = _ from h₀]
    rw [Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁]
    apply congrArg phi
    funext k
    rw [show t-(i:ℤ)-(k:ℤ) = t-((i+k:ℕ):ℤ) by push_cast; omega]
  have hJL (j : ℕ) (t : ℤ) : woldApply (K j) (Lag j t) =ᵐ[P] fun ω =>
      L j (∑ i ∈ range j, phi (fun k : ℕ => e (t-((i+k:ℕ):ℤ)) ω)) := by
    filter_upwards [(L j).coeFn_compLp (Lag j t),hLag j t] with ω hw hl
    exact hw.trans (congrArg (L j) hl)
  have hU (t : ℤ) : U t =ᵐ[P] fun ω => psi (fun j : ℕ => e (t-j) ω) := by
    filter_upwards [C.coeFn_compLp (J t),Lp.coeFn_finsetSum (range (q+1))
      (fun j : ℕ => woldApply (K j) (Lag j t)),ae_all_iff.mpr (fun j : ℕ => hJL j t)]
      with ω hc hs hw
    rw [show U t ω = _ from hc, show J t ω = _ from hs]
    simp only [Finset.sum_apply,psi,hw]
  refine ⟨psi,hPsi,?_,?_⟩
  · have h := (Lp.memLp (U 0)).ae_eq (hU 0)
    simpa only [zero_sub] using h
  · intro t
    have hV : V t = woldApply D⁻¹ (E t) + (U t - U (t-1)) := by
      have h := granger_finite_bn_state K V E hRec hD t
      simpa only [D,J,Lag,U,granger_wold_map_sub] using h
    filter_upwards [C.coeFn_compLp (E t),hE t,hU t,hU (t-1),
      Lp.coeFn_sub (U t) (U (t-1)),Lp.coeFn_add (woldApply D⁻¹ (E t)) (U t - U (t-1))]
      with ω hc he hu ht hs ha
    rw [hV,ha,Pi.add_apply,hs,Pi.sub_apply,hu,ht]
    change woldApply D⁻¹ (E t) ω + _ = _
    rw [show woldApply D⁻¹ (E t) ω = C (E t ω) from hc,he]
    dsimp only [C]
    abel_nf

end Hansen_METRICS.Ch16
