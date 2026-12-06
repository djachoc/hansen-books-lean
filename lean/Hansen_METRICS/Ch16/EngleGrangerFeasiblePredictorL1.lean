import Hansen_METRICS.Ch16.EngleGrangerYuleWalkerSampleL1
noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology Matrix ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The growing finite Yule-Walker estimator is
consistent in coefficient ℓ¹ when lag Gram and lag response errors vanish
and the random population inverse column bound is tight. -/
theorem engleGranger_yuleWalker_sample_l1_consistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ → ℕ}
    (A G : (n : ℕ) → Ω → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (a b : (n : ℕ) → Ω → Fin (q n) → ℝ) (B D C : ℕ → Ω → ℝ)
    (hB : ADFBoundedInProb P B) (hC : ADFBoundedInProb P C)
    (hD : TendstoInMeasure P D atTop (fun _ => 0))
    (hLag : TendstoInMeasure P (fun n ω => ∑ i, |a n ω i-b n ω i|) atTop (fun _ => 0))
    (hAss : ∀ n ω, 0 ≤ B n ω ∧ 0 ≤ D n ω ∧ IsUnit (G n ω).det ∧
      (∀ j, ∑ i, |(G n ω)⁻¹ i j| ≤ B n ω) ∧
      (∀ j, ∑ i, |(G n ω-A n ω) i j| ≤ D n ω) ∧
      (∑ i, |((G n ω)⁻¹ *ᵥ b n ω) i|) ≤ C n ω)
    (hRank : Tendsto (fun n => P {ω | ¬ IsUnit (A n ω).det}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∑ i,
      |((A n ω)⁻¹ *ᵥ a n ω) i-((G n ω)⁻¹ *ᵥ b n ω) i|) atTop (fun _ => 0) := by
  let S (n : ℕ) (ω : Ω) := ∑ i, |a n ω i-b n ω i|
  let E (n : ℕ) (ω : Ω) := 2*B n ω*(S n ω+D n ω*C n ω)
  let X (n : ℕ) (ω : Ω) := ∑ i, |((A n ω)⁻¹ *ᵥ a n ω) i-((G n ω)⁻¹ *ᵥ b n ω) i|
  have hCD := adf_tendstoInMeasure_zero_mul hC hD
  have hDC : TendstoInMeasure P (fun n ω => D n ω*C n ω) atTop (fun _ => 0) :=
    hCD.congr (fun n => ae_of_all _ fun ω => mul_comm _ _) Filter.EventuallyEq.rfl
  have hE : TendstoInMeasure P E atTop (fun _ => 0) :=
    adf_tendstoInMeasure_zero_mul ((adf_boundedInProb_const 2).mul hB)
      (adf_tendstoInMeasure_zero_add hLag hDC)
  have hBD := adf_tendstoInMeasure_zero_mul hB hD
  rw [adf_tendstoInMeasure_zero_iff] at hE hBD ⊢
  intro ε hε η hη
  have η₃ : 0 < η/3 := by positivity
  filter_upwards [hE ε hε (η/3) η₃,hBD (1/2) (by norm_num) (η/3) η₃,
    ENNReal.tendsto_nhds_zero.1 hRank (ENNReal.ofReal (η/3)) (ENNReal.ofReal_pos.2 η₃)] with n hE' hBD' hR
  have hSub : {ω | ε ≤ |X n ω|} ⊆
      ({ω | ε ≤ |E n ω|} ∪ {ω | 1/2 ≤ |B n ω*D n ω|}) ∪ {ω | ¬IsUnit (A n ω).det} := by
    intro ω hω
    change ε ≤ |X n ω| at hω
    by_cases hA : IsUnit (A n ω).det
    · by_cases hBD : B n ω*D n ω ≤ 1/2
      · obtain ⟨hB₀,hD₀,hG,hI,hDel,hPop⟩ := hAss n ω
        have hh := engleGranger_yuleWalker_sample_l1_error (A n ω) (G n ω)
          (a n ω) (b n ω) hB₀ hD₀ hG hA hI hDel hBD hPop
        change X n ω ≤ E n ω at hh
        refine Or.inl (Or.inl ?_)
        change ε ≤ |E n ω|
        have hX₀ : 0 ≤ X n ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
        rw [abs_of_nonneg hX₀] at hω
        exact hω.trans (hh.trans (le_abs_self _))
      · exact Or.inl (Or.inr ((not_le.mp hBD).le.trans (le_abs_self _)))
    · exact Or.inr hA
  calc
    _ ≤ P (({ω | ε ≤ |E n ω|} ∪ {ω | 1/2 ≤ |B n ω*D n ω|}) ∪ {ω | ¬IsUnit (A n ω).det}) := measure_mono hSub
    _ ≤ P {ω | ε ≤ |E n ω|}+P {ω | 1/2 ≤ |B n ω*D n ω|}+P {ω | ¬IsUnit (A n ω).det} :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3) := add_le_add (add_le_add hE' hBD') hR
    _ = _ := by rw [← ENNReal.ofReal_add η₃.le η₃.le,← ENNReal.ofReal_add (by positivity) η₃.le]; congr 1; ring

end Hansen_METRICS.Ch16
