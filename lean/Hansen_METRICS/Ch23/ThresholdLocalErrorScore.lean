import Hansen_METRICS.Ch23.ThresholdLocalNoiseStability
import Hansen_METRICS.Ch23.ThresholdUniformNoiseTail

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators Matrix Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalized cutoff-design error score differs negligibly from the
true-cutoff score, uniformly on a shrinking compact cutoff range. -/
theorem threshold_local_error_score_difference_vanish {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (hMean : ∀ t, Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) e = 0)
    (γ : ℝ) (hAtom : P {ω | q ω = γ} = 0)
    {lo hi : ℝ} (hIn : (0 : ℝ) ∈ Icc lo hi) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) :
    let u (n : ℕ) (ξ : Ξ) (t : ℝ) := (Real.sqrt n)⁻¹ •
      ((thresholdDesign (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
           (fun r => q (X r ξ)) t)ᵀ *ᵥ fun r : Fin n => e (X r ξ))
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t : Icc lo hi, ε ≤
      ‖u n ξ (γ+h n*t.val) - u n ξ γ‖}) atTop (𝓝 0) := by
  dsimp only
  intro ε hε
  let I := Fin k₁ ⊕ Fin k₂
  let T := Icc lo hi
  let u (n : ℕ) (ξ : Ξ) (t : ℝ) := (Real.sqrt n)⁻¹ •
    ((thresholdDesign (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
      (fun r => q (X r ξ)) t)ᵀ *ᵥ fun r : Fin n => e (X r ξ))
  let Δ (n : ℕ) (ξ : Ξ) (t : T) := u n ξ (γ+h n*t.val) - u n ξ γ
  let B (j : I) (n : ℕ) := {ξ | ∃ t : T, ε ≤ |Δ n ξ t j|}
  let v (t : ℝ) (j : I) (ω : Ω) := thresholdPopulationFeature x₁ x₂ q t ω j * e ω
  let Pn (n : ℕ) (ξ : Ξ) := empiricalProcess P n (fun r : Fin n => X r.val ξ)
  have hu (n : ℕ) (ξ : Ξ) (t : ℝ) (j : I) : u n ξ t j = Pn n ξ (v t j) := by
    have hμ := congrFun (hMean t) j
    change (∫ ω, v t j ω ∂P) = 0 at hμ
    have heq : u n ξ t j = (Real.sqrt n)⁻¹ * ∑ r : Fin n, v t j (X r.val ξ) := rfl
    change _ = empiricalProcess P n (fun r : Fin n => X r.val ξ) (v t j)
    rw [heq, empiricalProcess, hμ, sub_zero, empiricalAvg, ← mul_assoc]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs := Real.sqrt_pos.mpr hn'
    congr 1
    field_simp [hs.ne', hn'.ne']
    exact (Real.sq_sqrt hn'.le).symm
  have hTail (j : I) : Tendsto (fun n => μ.real (B j n)) atTop (𝓝 0) := by
    cases j with
    | inl j =>
      have hE (n : ℕ) : B (Sum.inl j) n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ξ ⟨t, ht⟩
        have heq : u n ξ (γ+h n*t.val) (Sum.inl j) = u n ξ γ (Sum.inl j) := rfl
        change ε ≤ |u n ξ (γ+h n*t.val) (Sum.inl j) - u n ξ γ (Sum.inl j)| at ht
        simp only [heq, sub_self, abs_zero] at ht
        exact not_le_of_gt hε ht
      simpa only [hE, measureReal_empty] using tendsto_const_nhds (x := (0 : ℝ))
    | inr j =>
      let z (ω : Ω) := (x₂ ω).ofLp j * e ω
      have hCoord := (EuclideanSpace.proj j).continuous.measurable.comp hx₂
      have hm : Measurable z := hCoord.mul he
      have hz₄ : MemLp (fun ω => (x₂ ω).ofLp j) 4 P := h₂.norm.mono'
        hCoord.aestronglyMeasurable (ae_of_all _ fun ω => PiLp.norm_apply_le (x₂ ω) j)
      let _ := nlls_holder_four_four_two
      have hz₂ : MemLp z 2 P := hz₄.mul he₄
      have hzI := hz₂.integrable (by norm_num)
      let a : T := ⟨0,hIn⟩
      let f (n : ℕ) (t : T) := (thresholdLocalBin q γ (h n) lo t.val).indicator z
      have hTail := threshold_local_unscaled_score_increments_vanish X hX hind hid hLaw hq hm hz₂
        γ hAtom a h hh h0 ε hε
      let U (t : ℝ) := (q ⁻¹' Ici t).indicator z
      have huEq (t : ℝ) : v t (Sum.inr j) = U t := by
        funext ω
        by_cases ht : t ≤ q ω <;>
          simp [v, U, thresholdPopulationFeature, thresholdDesign, z, ht]
      have hFInt (n : ℕ) (t : T) : Integrable (f n t) P :=
        hzI.indicator (thresholdLocalBin_measurableSet hq _ _ _ _)
      have hUInt (t : ℝ) : Integrable (U t) P := hzI.indicator (hq measurableSet_Ici)
      have hInc (n : ℕ) (t : T) : U γ - U (γ+h n*t.val) = f n t - f n a := by
        funext ω
        have heq := threshold_local_indicator_difference q (γ := γ) (hh n) hIn.1 t.prop.1 ω
        have hhEq (s : Set Ω) : s.indicator z ω = s.indicator (fun _ => (1 : ℝ)) ω * z ω := by
          by_cases hw : ω ∈ s <;> simp [hw]
        have hU (g : ℝ) : U g ω = (if g ≤ q ω then (1 : ℝ) else 0) * z ω := by
          by_cases hw : g ≤ q ω <;> simp [U,hw]
        simp only [Pi.sub_apply, hU, f, hhEq, ← sub_mul]
        rw [heq]
      have hAbs (n : ℕ) (ξ : Ξ) (t : T) :
          |Δ n ξ t (Sum.inr j)| = |Pn n ξ (f n t) - Pn n ξ (f n a)| := by
        change |u n ξ (γ+h n*t.val) (Sum.inr j) - u n ξ γ (Sum.inr j)| = _
        rw [hu, hu, huEq, huEq, abs_sub_comm]
        have heq : Pn n ξ (U γ) - Pn n ξ (U (γ+h n*t.val)) =
            Pn n ξ (f n t) - Pn n ξ (f n a) := by
          calc
            _ = Pn n ξ (U γ - U (γ+h n*t.val)) :=
              (empiricalProcess_sub _ _ _ _ _ (hUInt _) (hUInt _)).symm
            _ = Pn n ξ (f n t - f n a) := congrArg (Pn n ξ) (hInc n t)
            _ = _ := empiricalProcess_sub _ _ _ _ _ (hFInt _ _) (hFInt _ _)
        rw [heq]
      refine hTail.congr fun n => ?_
      change μ.real {ξ | ∃ t : T, ε ≤ |Pn n ξ (f n t) - Pn n ξ (f n a)|} = μ.real (B (Sum.inr j) n)
      simp only [B, hAbs]
  have hSum : Tendsto (fun n => ∑ j : I, μ.real (B j n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset I) (fun j _ => hTail j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hSub : {ξ | ∃ t : T, ε ≤ ‖Δ n ξ t‖} ⊆ ⋃ j : I, B j n := by
    rintro ξ ⟨t,ht⟩
    by_contra hbad
    apply not_lt_of_ge ht
    refine (pi_norm_lt_iff hε).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact lt_of_not_ge (fun h => hbad (mem_iUnion.mpr ⟨j,t,h⟩))
  exact (measureReal_mono hSub).trans (measureReal_iUnion_fintype_le _)

end Hansen_METRICS.Ch23
