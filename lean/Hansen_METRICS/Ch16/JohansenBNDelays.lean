import Hansen_METRICS.Ch16.JohansenCausalBN

/-! Finite transformations of the causal Beveridge-Nelson state. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_delay_innovation_sum {E : Type*} [AddCommGroup E]
    (e : ℤ → E) (k : ℕ) (t : ℤ) :
    (∑ j ∈ range k, e (t-(j:ℤ))) - (∑ j ∈ range k, e (t-1-(j:ℤ))) =
      e t - e (t-(k:ℤ)) := by
  have h (j : ℕ) : e (t-1-(j:ℤ)) = e (t-((j+1:ℕ):ℤ)) := by
    congr 1
    omega
  simp_rw [h]
  rw [← neg_sub,← sum_sub_distrib,sum_range_sub (fun j : ℕ => e (t-j)) k]
  simp

/-- ECON Theorem 16.22. A finite collection of delays and linear coordinate projections retains
a causal Beveridge-Nelson form. The long-run coefficient uses the sum of
the projection coefficients. -/
theorem johansen_bn_finite_delay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m r d : ℕ} {ι : Type*} [Fintype ι]
    (e : VectorSeries Ω m) (Y : VectorSeries Ω r)
    (K : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin r))
    (hm : Measurable phi)
    (hE : ∀ t, MemLp (e t) 2 P)
    (hPhi₂ : ∀ t : ℤ, MemLp (fun ω => phi (fun k : ℕ => e (t-k) ω)) 2 P)
    (hY : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω =
      K (e t ω) + phi (fun k : ℕ => e (t-k) ω) - phi (fun k : ℕ => e (t-1-k) ω))
    (lag : ι → ℕ) (R : ι → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d),
      Measurable psi ∧
      (∀ t : ℤ, MemLp (fun ω => psi (fun k : ℕ => e (t-k) ω)) 2 P) ∧
      ∀ t : ℤ, ∀ᵐ ω ∂P,
        (∑ i, R i (Y (t-lag i) ω)) =
          (∑ i, R i (K (e t ω))) +
            psi (fun k : ℕ => e (t-k) ω) - psi (fun k : ℕ => e (t-1-k) ω) := by
  let v (i : ι) (x : ℕ → EuclideanSpace ℝ (Fin m)) :=
    phi (fun j => x (lag i+j)) - K (∑ j ∈ range (lag i), x j)
  let psi (x : ℕ → EuclideanSpace ℝ (Fin m)) := ∑ i, R i (v i x)
  refine ⟨psi,?_,?_,?_⟩
  · apply Finset.measurable_fun_sum
    intro i _
    apply (R i).continuous.measurable.comp
    exact (hm.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (lag i+j))).sub
      (K.continuous.measurable.comp (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j))
  · intro t
    apply memLp_finsetSum
    intro i _
    apply (R i).comp_memLp'
    have hShift : ∀ k : ℕ, t-((lag i+k:ℕ):ℤ) = t-(lag i:ℤ)-(k:ℤ) := by
      intro k
      push_cast
      omega
    have hP : MemLp (fun ω => phi (fun k : ℕ => e (t-((lag i+k:ℕ):ℤ)) ω)) 2 P := by
      simpa only [hShift] using hPhi₂ (t-lag i)
    exact hP.sub (K.comp_memLp' (memLp_finsetSum _ fun j _ => hE (t-j)))
  · intro t
    filter_upwards [ae_all_iff.mpr hY] with ω hω
    dsimp only [psi]
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hω (t-lag i)]
    have hS (s : ℤ) : (fun k : ℕ => e (s-(lag i+k:ℕ)) ω) =
        (fun k : ℕ => e (s-(lag i:ℤ)-(k:ℤ)) ω) := by
      funext k
      rw [show s-((lag i+k:ℕ):ℤ) = s-(lag i:ℤ)-(k:ℤ) by push_cast; omega]
    have hP : (fun k : ℕ => e ((t-(lag i:ℤ))-1-(k:ℤ)) ω) =
        (fun k : ℕ => e ((t-1)-(lag i:ℤ)-(k:ℤ)) ω) := by
      funext k
      rw [show (t-(lag i:ℤ))-1-(k:ℤ) = (t-1)-(lag i:ℤ)-(k:ℤ) by omega]
    have hK := congrArg K (johansen_delay_innovation_sum (fun t => e t ω) (lag i) t)
    rw [map_sub,map_sub] at hK
    have hC : K (e (t-lag i) ω) =
        K (e t ω) - K (∑ j ∈ range (lag i), e (t-j) ω) +
          K (∑ j ∈ range (lag i), e (t-1-j) ω) := by
      calc
        _ = K (e t ω)-(K (e t ω)-K (e (t-lag i) ω)) := by abel
        _ = _ := by rw [← hK]; abel
    rw [hC]
    simp only [v,hS,hP,map_add,map_sub]
    abel

end Hansen_METRICS.Ch16
