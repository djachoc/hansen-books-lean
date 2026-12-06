import Hansen_METRICS.Ch16.VARSampleBlocks
import Hansen_METRICS.Ch16.VARBlockReadout
import Hansen_METRICS.Ch16.VARGridMoments

noncomputable section

open Filter Function Set MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def vectorVARScaledDesign {Ω : Type*} {m : ℕ}
    (Y : VectorSeries Ω m) (p n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin (p+1) × Fin m) ℝ :=
  fun t i => Fin.cases ((n:ℝ)⁻¹ * (Y ((t.val:ℤ)+p) ω).ofLp i.2)
    (fun j => (Real.sqrt n)⁻¹ * vectorDifferenceLag Y ((t.val:ℤ)+p+1) ω (j,i.2)) i.1

private def vectorVARSampleInnovationMatrix {Ω : Type*} {m : ℕ}
    (e : VectorSeries Ω m) (p n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ :=
  fun t i => (e ((t.val:ℤ)+p+1) ω).ofLp i

private theorem vectorVAR_normal_inputs_scaled_design {Ω : Type*} {m : ℕ}
    (Y e : VectorSeries Ω m) (p n : ℕ) (ω : Ω) :
    vectorVARNormalInputs p n Y e ω =
      let X := vectorVARScaledDesign Y p n ω
      (Xᵀ*X, Xᵀ*vectorVARSampleInnovationMatrix e p n ω) := by
  let A := vectorUnitRootDesign n p (fun t => Y t ω) * Matrix.diagonal
    (fun j : Fin (p+1) × Fin m => if j.1.val = 0 then (n:ℝ)⁻¹ else (Real.sqrt n)⁻¹)
  change (Aᵀ*A,Aᵀ*vectorVARSampleInnovationMatrix e p n ω) = _
  have hA : A = vectorVARScaledDesign Y p n ω := by
    ext t ⟨j,i⟩
    change (vectorUnitRootDesign n p (fun t => Y t ω) * Matrix.diagonal
      (fun k : Fin (p+1) × Fin m => if k.1.val = 0 then (n:ℝ)⁻¹ else (Real.sqrt n)⁻¹)) t (j,i) = _
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases with
    | zero =>
      simp [vectorUnitRootDesign,vectorVARScaledDesign,mul_comm,
        show (t.val:ℤ)+p+1-1 = (t.val:ℤ)+p by omega]
    | succ j =>
      simp [vectorUnitRootDesign,vectorVARScaledDesign,vectorDifferenceLag,mul_comm,
        show (t.val:ℤ)+p+1-(j.val+1) = (t.val:ℤ)+p+1-j.val-1 by omega]
      rw [show (t.val:ℤ)+p+1-j.val-1-1 = (t.val:ℤ)+p+1-j.val-2 by omega]
      exact Or.inl rfl
  rw [hA]

/-- ECON Theorem 16.16. Every entry of the normalized sample normal equation is measurable. -/
theorem measurable_vectorVARNormalInputs {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {Y e : VectorSeries Ω m} (hY : ∀ t, Measurable (Y t)) (he : ∀ t, Measurable (e t))
    (p n : ℕ) : Measurable (vectorVARNormalInputs p n Y e) := by
  change Measurable (fun ω => vectorVARNormalInputs p n Y e ω)
  simp_rw [vectorVAR_normal_inputs_scaled_design]
  have hA (t : Fin n) (j : Fin (p+1) × Fin m) :
      Measurable (fun ω => vectorVARScaledDesign Y p n ω t j) := by
    obtain ⟨l,i⟩ := j
    cases l using Fin.cases
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hY _)).const_mul _
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ((hY _).sub (hY _))).const_mul _
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
    (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  · exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun t _ => (hA t i).mul (hA t j)
  · exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun t _ => (hA t i).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (he ((t.val:ℤ)+p+1)))

/-- ECON Theorem 16.16. The scaled VAR normal inputs agree with the
five sample level, lag and score blocks. -/
theorem vectorVAR_normalInputs_eq_blocks {Ω : Type*} {m : ℕ} (p n : ℕ)
    (Y e : VectorSeries Ω m) (ω : Ω) :
    vectorVARNormalInputs p n Y e ω =
      (vectorVARJoinGram (vectorVARLeftGridGram n (normalizedLevelPath (fun t => Y (t+(p:ℤ))) n ω))
        (vectorVARSampleMixedGram p n Y ω) (vectorVARSampleLagGram p n Y ω),
        vectorVARJoinScore (vectorVARSampleLevelScore p n Y e ω) (vectorVARLagScore p Y e n ω)) := by
  rw [vectorVAR_normal_inputs_scaled_design]
  let X := vectorVARScaledDesign Y p n ω
  have hL (t : Fin n) (i : Fin m) :
      normalizedLevelPath (fun t => Y (t+(p:ℤ))) n ω (unitTimeGrid n t.castSucc,i) =
        (Real.sqrt n)⁻¹ * (Y ((t.val:ℤ)+p) ω).ofLp i := by
    have ht : (seriesGridIndex n (unitTimeGrid n t.castSucc)).val = t.val :=
      congrArg Fin.val (seriesGridIndex_unitTimeGrid n t.castSucc)
    change (Real.sqrt n)⁻¹ * (Y (((seriesGridIndex n (unitTimeGrid n t.castSucc)).val:ℤ)+p) ω).ofLp i = _
    rw [ht]
  have hN : (Real.sqrt n)⁻¹*(Real.sqrt n)⁻¹ = (n:ℝ)⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  refine Prod.ext ?_ ?_
  · funext i j
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    change (Xᵀ*X) (a,i) (b,j) = _
    rw [Matrix.mul_apply]
    cases a using Fin.cases <;> cases b using Fin.cases
    · simp only [vectorVARJoinGram,Fin.cases_zero,transpose_apply,X,vectorVARScaledDesign,vectorVARLeftGridGram,hL,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      calc
        _ = (n:ℝ)⁻¹*((((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) *
          (Y ((t.val:ℤ)+p) ω).ofLp i)*(Y ((t.val:ℤ)+p) ω).ofLp j) := by rw [hN]; ring
        _ = _ := by ring
    · simp only [vectorVARJoinGram,Fin.cases_zero,Fin.cases_succ,transpose_apply,X,vectorVARScaledDesign,
        vectorVARSampleMixedGram,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · simp only [vectorVARJoinGram,Fin.cases_zero,Fin.cases_succ,transpose_apply,X,vectorVARScaledDesign,
        vectorVARSampleMixedGram,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · simp only [vectorVARJoinGram,Fin.cases_succ,transpose_apply,X,vectorVARScaledDesign,
        vectorVARSampleLagGram,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← hN]
      ring
  · funext i j
    obtain ⟨a,i⟩ := i
    change (Xᵀ*vectorVARSampleInnovationMatrix e p n ω) (a,i) j = _
    rw [Matrix.mul_apply]
    cases a using Fin.cases
    · simp only [vectorVARJoinScore,Fin.cases_zero,transpose_apply,X,vectorVARScaledDesign,
        vectorVARSampleLevelScore,vectorVARSampleInnovationMatrix,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · simp only [vectorVARJoinScore,Fin.cases_succ,transpose_apply,X,vectorVARScaledDesign,
        vectorVARLagScore,WithLp.ofLp_toLp,vectorVARSampleInnovationMatrix,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring

end Hansen_METRICS.Ch16
