import Hansen_METRICS.Ch29.HonestForestResponseMoment
import Hansen_METRICS.Ch29.HonestForestWeightedMoment

noncomputable section

open Filter MeasureTheory Set Real
open scoped Classical BigOperators NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). The book's conditional residual moment bound implies
one uniform integrable moment of order 2 + δ for the actual data-and-seed
tree prediction. This also covers small samples and empty leaves. -/
theorem forest_honest_tree_joint_moment_of_conditional_bound {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d : ℕ}
    (Z : Ω → (Fin d → ℝ) × ℝ) (hZ : Measurable Z)
    (hUniform : μ.map (fun ω => (Z ω).1) =
      volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (m : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (x : Fin d → ℝ)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hMoment : let r := fun ω => |(Z ω).2 - m (Z ω).1|^(2+δ)
      Integrable r μ ∧ ∀ᵐ ω ∂μ,
        μ[r | MeasurableSpace.comap (fun ω' => (Z ω').1) inferInstance] ω ≤ M)
    (s : ℕ → ℕ)
    (tree : (n : ℕ) → (Fin (s n) → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : (n : ℕ) → Seed → Finset (Fin (s n)))
    (hHonest : ∀ n seed (v w : Fin (s n) → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I n seed, (v j).2 = (w j).2) →
      tree n v seed = tree n w seed)
    (hPred : ∀ n, Measurable (fun z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree n z.1 z.2).leafWeight (I n z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    let Q := μ.map Z
    let Kp := (2:ℝ)^(2+δ)*(M+(|m x|+(L:ℝ))^(2+δ))
    0 ≤ Kp ∧ ∀ n : ℕ,
      let ρ := (Measure.pi (fun _ : Fin (s n) => Q)).prod ν
      let T (z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed) :=
        ∑ i, (tree n z.1 z.2).leafWeight (I n z.2) (fun j => (z.1 j).1) x i*(z.1 i).2
      Integrable (fun z => |T z|^(2+δ)) ρ ∧ (∫ z, |T z|^(2+δ) ∂ρ) ≤ Kp := by
  intro Q Kp
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hp : 1 ≤ (2:ℝ)+δ := by linarith only [hδ]
  have hKp : 0 ≤ Kp := by dsimp only [Kp]; positivity
  obtain ⟨_,hR,hWeighted⟩ := forest_response_moment_law (zero_le_one.trans hp) Z hZ
    m L x hx hm hUniform M hMoment
  exact ⟨hKp,fun n => forest_honest_tree_joint_response_moment hp hKp hR hWeighted
    (tree n) (I n) x (hHonest n) (hPred n)⟩

end Hansen_METRICS.Ch29
