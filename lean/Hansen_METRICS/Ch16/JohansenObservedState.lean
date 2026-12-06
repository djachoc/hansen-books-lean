import Hansen_METRICS.Ch16.JohansenStationaryMoments

/-! Observed finite-lag designs inherit the causal-state transient bounds. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A finite linear combination of delayed observed coordinates is a
causal stationary history plus a summable forward transient. Choosing
the sample origin after the maximal lag removes any two-sided bound. -/
theorem johansen_delayed_observed_state {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d q : ℕ} {ι : Type*} [Fintype ι]
    (e : VectorSeries Ω m) (V S : ℤ → TimeSeriesL2 P m)
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (hm : Measurable phi)
    (hPhi : ∀ t : ℤ, S t =ᵐ[P] fun ω => phi (fun j : ℕ => e (t-j) ω))
    (hR : Summable (fun n : ℕ => ‖V (n:ℤ)-S (n:ℤ)‖))
    (lag : ι → ℕ) (hLag : ∀ i, lag i ≤ q)
    (L : ι → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let V' (t : ℤ) : TimeSeriesL2 P d := ∑ i, (L i).compLp (V (t-lag i))
    let S' (t : ℤ) : TimeSeriesL2 P d := ∑ i, (L i).compLp (S (t-lag i))
    let psi (x : ℕ → EuclideanSpace ℝ (Fin m)) := ∑ i, L i (phi (fun j => x (lag i+j)))
    Measurable psi ∧
      (∀ t : ℤ, S' t =ᵐ[P] fun ω => psi (fun k : ℕ => e (t-k) ω)) ∧
      Summable (fun n : ℕ => ‖V' ((n:ℤ)+q)-S' ((n:ℤ)+q)‖) := by
  intro V' S' psi
  refine ⟨?_,?_,?_⟩
  · apply Finset.measurable_fun_sum
    intro i _
    exact (L i).continuous.measurable.comp (hm.comp (measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (lag i+j)))
  · intro t
    have hTerm (i : ι) : (L i).compLp (S (t-lag i)) =ᵐ[P] fun ω =>
        L i (phi (fun j : ℕ => e (t-((lag i+j:ℕ):ℤ)) ω)) := by
      filter_upwards [(L i).coeFn_compLp (S (t-lag i)),hPhi (t-lag i)] with ω hω hS
      rw [hω,hS]
      have hTime (j : ℕ) : t-((lag i:ℕ):ℤ)-(j:ℤ) = t-((lag i+j:ℕ):ℤ) := by push_cast; omega
      simp only [hTime]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (L i).compLp (S (t-lag i))),
      ae_all_iff.mpr hTerm] with ω hω h
    refine hω.trans ?_
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i _ => h i
  · let a (n : ℕ) (i : ι) := ‖L i‖ * ‖V ((n:ℤ)+q-lag i)-S ((n:ℤ)+q-lag i)‖
    have hS (i : ι) : Summable (fun n => a n i) := by
      have he (n : ℕ) : (n:ℤ)+q-lag i = ((n+(q-lag i):ℕ):ℤ) := by
        rw [Nat.cast_add,Nat.cast_sub (hLag i)]
        omega
      simpa only [a,he] using (((summable_nat_add_iff (q-lag i)).mpr hR).mul_left ‖L i‖)
    have hSum : Summable (fun n => ∑ i, a n i) := summable_sum fun i _ => hS i
    refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    have hs : V' ((n:ℤ)+q)-S' ((n:ℤ)+q) =
        ∑ i, (L i).compLp (V ((n:ℤ)+q-lag i)-S ((n:ℤ)+q-lag i)) := by
      dsimp only [V',S']
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        exact (((L i).compLpₗ 2 P).map_sub _ _).symm
    rw [hs]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (L i).norm_compLp_le _)

end Hansen_METRICS.Ch16
