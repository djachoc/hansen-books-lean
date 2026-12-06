import Hansen_METRICS.Ch29.HonestForestLocalizedFeatures
import Hansen_METRICS.Ch29.HonestForestGridProbability

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

/-- The total estimation weight an honest tree assigns to a feature region. -/
def forestFeatureWeight {d s : ℕ} (tree : AxisTree d) (I : Finset (Fin s))
    (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) (A : Set (Fin d → ℝ)) : ℝ :=
  ∑ i, tree.leafWeight I X x i * A.indicator (fun _ => (1 : ℝ)) (X i)

/-- ECON Result (29.17). On a good grid the marked estimation points outside
the localization region contribute at most their weighted distance divided
by the radius. This argument sums every observation directly. -/
theorem forest_localized_weight_pointwise {d s m k : ℕ} {α p₀ ε q r : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hp₀ : 0 < p₀) (hr : 0 < r)
    (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hCut : p₀+2*(d:ℝ)/(m:ℝ) ≤ q)
    (data : Fin s → (Fin d → ℝ) × ℝ) (I : Finset (Fin s)) (tree : AxisTree d)
    (hReg : tree.regular data α k I)
    (hGood : ¬ ForestGridBad (m := m) I (fun j => (data j).1) p₀ ε)
    (hBig : ((2*k-1 : ℕ):ℝ) < (1-ε)*(I.card:ℝ)*(q-2*(d:ℝ)/(m:ℝ)))
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hCube : ∀ i, (data i).1 ∈ Icc (0 : Fin d → ℝ) 1) :
    let X := fun j => (data j).1
    1 ≤ forestFeatureWeight tree I X x (forestLocalizedFeatures x r q) +
      forestLeafDistance tree I X x / r := by
  intro X
  let A := forestLocalizedFeatures x r q
  let W := tree.leafWeight I X x
  have hW (i : Fin s) := tree.leafWeight_mem_Icc I X x i
  have hSum := (tree.regular_leafWeight data hk hReg x).1
  change (∑ i, W i) = 1 at hSum
  have hSingle (i : Fin s) : W i ≤
      W i*A.indicator (fun _ => (1:ℝ)) (X i) + W i*dist (X i) x/r := by
    by_cases hWpos : 0 < W i
    · by_cases hA : X i ∈ A
      · simp only [indicator_of_mem hA, mul_one]
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hW i).1 dist_nonneg) hr.le)
      · have hSmall := forest_leafWeight_pos_small_rectangle_of_good_grid hm hp₀ hMesh hε hCut data I
          tree hReg hGood hBig x hx i (hCube i) hWpos
        have hFar : r ≤ dist (X i) x := le_of_not_gt fun hNear => hA ⟨hCube i,hSmall,hNear⟩
        rw [indicator_of_notMem hA, mul_zero, zero_add, le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left hFar (hW i).1
    · have hZero : W i = 0 := le_antisymm (le_of_not_gt hWpos) (hW i).1
      simp [hZero]
  calc
    _ = ∑ i, W i := hSum.symm
    _ ≤ ∑ i, (W i*A.indicator (fun _ => (1:ℝ)) (X i) + W i*dist (X i) x/r) :=
      Finset.sum_le_sum fun i _ => hSingle i
    _ = _ := by
      simp only [forestFeatureWeight, forestLeafDistance, Finset.sum_add_distrib, Finset.sum_div]
      rfl

/-- ECON Result (29.17). The expected total localized weight loses at most the
fixed-seed grid exception probability and the weighted distance divided by
the radius. The bound applies with arbitrary seed-dependent estimation roles. -/
theorem forest_expected_localized_weight_lower {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d s m k : ℕ} {α p₀ ε q r N : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hp₀ : 0 < p₀) (hr : 0 < r)
    (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hCut : p₀+2*(d:ℝ)/(m:ℝ) ≤ q)
    (hBig : ((2*k-1 : ℕ):ℝ) < (1-ε)*N*(q-2*(d:ℝ)/(m:ℝ)))
    (data : Ω → Fin s → (Fin d → ℝ) × ℝ) (hData : Measurable data)
    (hIndependent : iIndepFun (fun i (ω : Ω) => (data ω i).1) μ)
    (hUniform : ∀ i, Measure.map (fun ω => (data ω i).1) μ =
      volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (hN : ∀ seed, N ≤ (I seed).card)
    (hReg : ∀ᵐ z ∂μ.prod ν, (tree (data z.1) z.2).regular (data z.1) α k (I z.2))
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : ∀ x : Fin d → ℝ, Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    let rate (c : ℝ) := c*log c-c+1
    let X (i : Fin s) (z : Ω × Seed) := (data z.1 i).1
    let W (i : Fin s) (z : Ω × Seed) := (tree (data z.1) z.2).leafWeight (I z.2) (fun j => X j z) x i
    let A := forestLocalizedFeatures x r q
    let D (z : Ω × Seed) := forestLeafDistance (tree (data z.1) z.2) (I z.2) (fun j => X j z) x
    1 ≤ (∑ i, ∫ z, W i z*A.indicator (fun _ => (1:ℝ)) (X i z) ∂μ.prod ν) +
      (Fintype.card (ForestGridIndex d m):ℝ) *
        (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε))) +
      (∫ z, D z ∂μ.prod ν)/r := by
  classical
  intro rate X W A D
  let B := {z : Ω × Seed | ForestGridBad (m := m) (I z.2) (fun j => X j z) p₀ ε}
  let bad (z : Ω × Seed) := B.indicator (fun _ => (1:ℝ)) z
  let L (i : Fin s) (z : Ω × Seed) := W i z*A.indicator (fun _ => (1:ℝ)) (X i z)
  let F (z : Ω × Seed) := ∑ i, L i z
  have hXm (i : Fin s) : Measurable (fun ω => (data ω i).1) :=
    ((measurable_pi_apply i).comp hData).fst
  have hIm (i : Fin s) : MeasurableSet {seed | i ∈ I seed} :=
    forest_measurableSet_estimateSet_mem tree I i (hPred 0)
  have hB : MeasurableSet B := forest_measurableSet_seed_gridBad (fun i ω => (data ω i).1) hXm I hIm p₀ ε
  have hGrid := forest_cube_seed_grid_bad_probability (μ := μ) (ν := ν) hm (fun i ω => (data ω i).1)
    hIndependent hXm hUniform I hIm hN hp₀.le hε
  have hWm (i : Fin s) : Measurable (W i) :=
    (forest_measurable_leafWeight tree I x i hHonest (hPred x)).comp
      ((hData.comp measurable_fst).prodMk measurable_snd)
  have hW (i : Fin s) (z : Ω × Seed) : W i z ∈ Icc (0 : ℝ) 1 :=
    (tree (data z.1) z.2).leafWeight_mem_Icc (I z.2) (fun i => X i z) x i
  have hLm (i : Fin s) : Measurable (L i) := (hWm i).mul
    ((measurable_const.indicator (forestLocalizedFeatures_measurableSet x r q)).comp
      ((hXm i).comp measurable_fst))
  have hLInt (i : Fin s) : Integrable (L i) (μ.prod ν) := by
    refine Integrable.of_bound (hLm i).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    by_cases hAz : X i z ∈ A
    · simpa [L, hAz, Real.norm_of_nonneg (hW i z).1] using (hW i z).2
    · simp [L, hAz]
  have hFInt : Integrable F (μ.prod ν) := integrable_finsetSum _ (fun i _ => hLInt i)
  have hBadInt : Integrable bad (μ.prod ν) := (integrable_const _).indicator hB
  have hCube : ∀ᵐ ω ∂μ, ∀ i : Fin s, (data ω i).1 ∈ Icc (0 : Fin d → ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    apply ae_of_ae_map (hXm i).aemeasurable
    rw [hUniform i]
    exact ae_restrict_mem measurableSet_Icc
  have hCubeProd : ∀ᵐ z ∂μ.prod ν, ∀ i, X i z ∈ Icc (0 : Fin d → ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae hCube
  have hD₀ (z : Ω × Seed) : 0 ≤ D z := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hW i z).1 dist_nonneg
  have hDInt : Integrable D (μ.prod ν) := by
    have hDM : Measurable D := Finset.measurable_sum _ fun i _ =>
      (hWm i).mul (((hXm i).comp measurable_fst).dist measurable_const)
    refine Integrable.of_bound hDM.aestronglyMeasurable (s:ℝ) ?_
    filter_upwards [hCubeProd] with z hz
    rw [Real.norm_of_nonneg (hD₀ z)]
    calc
      _ ≤ ∑ _i : Fin s, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (mul_le_of_le_one_left dist_nonneg (hW i z).2).trans
          (forest_unitCube_dist_le_one hx (hz i))
      _ = _ := by simp
  have hPoint : ∀ᵐ z ∂μ.prod ν, 1 ≤ F z + bad z + D z/r := by
    filter_upwards [hCubeProd, hReg] with z hXC hRegz
    by_cases hBad : z ∈ B
    · have hF₀ : 0 ≤ F z := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hW i z).1 (by
          by_cases hAz : X i z ∈ A <;> simp [hAz])
      change (1:ℝ) ≤ F z+B.indicator (fun _ => (1:ℝ)) z+D z/r
      rw [indicator_of_mem hBad]
      linarith only [hF₀, div_nonneg (hD₀ z) hr.le]
    · have hBig' : ((2*k-1 : ℕ):ℝ) < (1-ε)*((I z.2).card:ℝ)*(q-2*(d:ℝ)/(m:ℝ)) :=
        hBig.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hN z.2) (sub_nonneg.mpr hε.2.le)) (by linarith only [hCut, hp₀]))
      have hOk := forest_localized_weight_pointwise hm hk hp₀ hr hMesh hε hCut (data z.1)
        (I z.2) (tree (data z.1) z.2) hRegz hBad hBig' x hx hXC
      change (1:ℝ) ≤ F z+B.indicator (fun _ => (1:ℝ)) z+D z/r
      rw [indicator_of_notMem hBad, add_zero]
      exact hOk
  have hInt := integral_mono_ae (integrable_const (1 : ℝ))
    ((hFInt.add hBadInt).add (hDInt.div_const r)) hPoint
  have hFI : (∫ z, F z ∂μ.prod ν) = ∑ i, ∫ z, L i z ∂μ.prod ν :=
    integral_finsetSum _ (fun i _ => hLInt i)
  have hBI : (∫ z, bad z ∂μ.prod ν) = (μ.prod ν).real B := by
    unfold bad
    rw [integral_indicator hB, setIntegral_one_eq_measureReal]
  have hDecomp :
      (∫ z, F z + bad z + D z/r ∂μ.prod ν) =
        (∫ z, F z ∂μ.prod ν) + (∫ z, bad z ∂μ.prod ν) + (∫ z, D z ∂μ.prod ν)/r := by
    have hAdd : Integrable (fun z => F z + bad z) (μ.prod ν) := hFInt.add hBadInt
    rw [integral_add hAdd (hDInt.div_const r), integral_add hFInt hBadInt, integral_div]
  change (∫ _z : Ω × Seed, (1:ℝ) ∂μ.prod ν) ≤
    (∫ z, F z + bad z + D z/r ∂μ.prod ν) at hInt
  rw [hDecomp, hFI, hBI] at hInt
  have hOne : (∫ _z : Ω × Seed, (1:ℝ) ∂μ.prod ν) = 1 := by simp
  rw [hOne] at hInt
  exact hInt.trans (add_le_add_left (add_le_add_right hGrid _) _)

end Hansen_METRICS.Ch29
