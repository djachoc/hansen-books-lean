import Hansen_METRICS.Ch29.HonestForestCubeOccupancy
import Hansen_METRICS.Ch29.HonestForestBoxMass
import Hansen_METRICS.Ch29.HonestForestExpectedDiameter

noncomputable section

open MeasureTheory Set Real
open scoped BigOperators ENNReal Classical

namespace Hansen_METRICS.Ch29

/-- Coordinate rectangle volume between the query and a marked feature. -/
def forestRectangleMass {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∏ j, |y j-x j|

/-- Near-query features whose rectangle with the query has small volume. -/
def forestLocalizedFeatures {d : ℕ} (x : Fin d → ℝ) (r q : ℝ) : Set (Fin d → ℝ) :=
  {y | y ∈ Icc (0 : Fin d → ℝ) 1 ∧ forestRectangleMass x y ≤ q ∧ dist y x < r}

/-- The region used to localize honest leaf weights is Borel. -/
theorem forestLocalizedFeatures_measurableSet {d : ℕ} (x : Fin d → ℝ) (r q : ℝ) :
    MeasurableSet (forestLocalizedFeatures x r q) := by
  have hMass : Measurable (forestRectangleMass x) := Finset.measurable_prod _ fun j _ =>
    continuous_abs.measurable.comp (((measurable_pi_apply j) : Measurable (fun y : Fin d → ℝ => y j)).sub_const (x j))
  exact measurableSet_Icc.inter ((measurableSet_le hMass measurable_const).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const))

private theorem forestBetweenBox_closed {d : ℕ} (x y : Fin d → ℝ) :
    forestBetweenBox x y = Icc (fun j => min (x j) (y j)) (fun j => max (x j) (y j)) := by
  ext z
  exact ⟨fun hz => ⟨fun j => (hz j).1, fun j => (hz j).2⟩,
    fun hz j => ⟨hz.1 j,hz.2 j⟩⟩

private theorem forestBetweenBox_measureReal {d : ℕ} (x y : Fin d → ℝ) :
    (volume : Measure (Fin d → ℝ)).real (forestBetweenBox x y) = forestRectangleMass x y := by
  rw [forestBetweenBox_closed, measureReal_def, Real.volume_Icc_pi_toReal]
  · apply Finset.prod_congr rfl
    intro j _
    by_cases hj : x j ≤ y j
    · simp [min_eq_left hj, max_eq_right hj, abs_of_nonneg (sub_nonneg.mpr hj)]
    · have h := le_of_not_ge hj
      simp [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
  · exact fun j => (min_le_left _ _).trans (le_max_left _ _)

/-- ECON Result (29.17). On a good grid an arbitrary marked observation with
positive weight is in the small-rectangle region. The estimate subset and
the tree may be fixed after observing the covariates. -/
theorem forest_leafWeight_pos_small_rectangle_of_good_grid
    {d s m k : ℕ} {α p₀ ε q : ℝ} (hm : 0 < m) (hp₀ : 0 < p₀)
    (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hCut : p₀+2*(d:ℝ)/(m:ℝ) ≤ q)
    (data : Fin s → (Fin d → ℝ) × ℝ) (I : Finset (Fin s)) (tree : AxisTree d)
    (hReg : tree.regular data α k I)
    (hGood : ¬ ForestGridBad (m := m) I (fun j => (data j).1) p₀ ε)
    (hBig : ((2*k-1 : ℕ):ℝ) < (1-ε)*(I.card:ℝ)*(q-2*(d:ℝ)/(m:ℝ)))
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (i : Fin s) (hi : (data i).1 ∈ Icc (0 : Fin d → ℝ) 1)
    (hWeight : 0 < tree.leafWeight I (fun j => (data j).1) x i) :
    forestRectangleMass x (data i).1 ≤ q := by
  let y := (data i).1
  let lo (j : Fin d) := min (x j) (y j)
  let hi' (j : Fin d) := max (x j) (y j)
  have hLo : lo ∈ Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun j => le_min (hx.1 j) (hi.1 j), fun j => (min_le_left _ _).trans (hx.2 j)⟩
  have hHi : hi' ∈ Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun j => (hi.1 j).trans (le_max_right _ _), fun j => max_le (hx.2 j) (hi.2 j)⟩
  have hOrdered : lo ≤ hi' := fun j => (min_le_left _ _).trans (le_max_left _ _)
  let C := forestBetweenBox x y
  have hBox : C = Icc lo hi' := forestBetweenBox_closed x y
  have hInner : forestOpenBox lo hi' ⊆ C := by
    rw [hBox]
    intro z hz
    exact ⟨fun j => (hz j (mem_univ j)).1.le, fun j => (hz j (mem_univ j)).2.le⟩
  have hVol : (volume : Measure (Fin d → ℝ)).real (Icc lo hi') = forestRectangleMass x y := by
    rw [← hBox, forestBetweenBox_measureReal]
  have hOccupancy := (forest_cube_good_grid_occupancy hm I (fun j => (data j).1) hp₀
    hMesh hε hGood hLo hHi hOrdered C hInner hBox.le).2
  rw [hVol] at hOccupancy
  by_contra! h
  have hLower := hOccupancy (hCut.trans h.le)
  have hUpper : forestOccupancyCount I (fun j => (data j).1) C ≤ ((2*k-1 : ℕ):ℝ) := by
    rw [forestOccupancyCount_eq_card_filter]
    exact Nat.cast_le.mpr (tree.regular_between_card_of_leafWeight_pos data hReg x hWeight).2
  exact hBig.not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_right h.le _)
    (mul_nonneg (sub_nonneg.mpr hε.2.le) (Nat.cast_nonneg _))).trans (hLower.trans hUpper))

/-- ECON Result (29.17). The uniform probability of the localized feature
region is bounded by a constant times the prescribed power. -/
theorem forest_localized_features_mass_power_le {d N s : ℕ} (hN : d ≤ N) (hN₀ : 0 < N)
    (hs : 2 ≤ s) (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    {b η r : ℝ} (hb : 0 < b)
    (hExp₁ : 1-η ≤ b) (hExp₂ : 1-η ≤ b*((N-d:ℕ):ℝ)/(N:ℝ)) :
    (volume.restrict (Icc (0 : Fin d → ℝ) 1)).real
      (forestLocalizedFeatures x r ((s:ℝ)^(-b))) ≤
        (2*(d:ℝ)+(N:ℝ)^d*2^d)*(s:ℝ)^(-1+η) := by
  let S : ℝ := s
  let base := S^(-b/(N:ℝ))
  have hS : 1 < S := Nat.one_lt_cast.mpr (by omega)
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN₀
  have hBase : 0 < base := rpow_pos_of_pos hS₀ _
  have hBase₁ : base < 1 := rpow_lt_one_of_one_lt_of_neg hS (div_neg_of_neg_of_pos (neg_neg_of_pos hb) hNR)
  have hBaseN : base^N = S^(-b) := by
    unfold base
    rw [← rpow_natCast, ← rpow_mul hS₀.le]
    congr 1
    field_simp
  have hPow₁ : base^N ≤ S^(-1+η) := by
    rw [hBaseN]
    exact rpow_le_rpow_of_exponent_le hS.le (by linarith only [hExp₁])
  have hPow₂ : base^(N-d) ≤ S^(-1+η) := by
    unfold base
    rw [← rpow_natCast, ← rpow_mul hS₀.le]
    apply rpow_le_rpow_of_exponent_le hS.le
    have he : -b/(N:ℝ)*((N-d:ℕ):ℝ) = -(b*((N-d:ℕ):ℝ)/(N:ℝ)) := by ring
    rw [he]
    linarith only [hExp₂]
  have hInc : forestLocalizedFeatures x r ((s:ℝ)^(-b)) ⊆
      {z | z ∈ Icc (0 : Fin d → ℝ) 1 ∧ ∏ i, |z i-x i| ≤ base^N} := by
    rw [hBaseN]
    exact fun _ hy => ⟨hy.1,hy.2.1⟩
  have hBound := (measure_mono hInc).trans (forest_small_rectangle_mass hN x hx hBase hBase₁)
  have hRestr := Measure.restrict_le_self (μ := (volume : Measure (Fin d → ℝ))) (s := Icc 0 1)
    (forestLocalizedFeatures x r ((s:ℝ)^(-b)))
  have hAlt : (d:ℝ≥0∞)*ENNReal.ofReal (2*base^N) +
      ((N^d:ℕ):ℝ≥0∞)*ENNReal.ofReal (2^d*base^(N-d)) ≤
      ENNReal.ofReal ((2*(d:ℝ)+(N:ℝ)^d*2^d)*S^(-1+η)) := by
    rw [show (d:ℝ≥0∞) = ENNReal.ofReal (d:ℝ) by simp,
      show ((N^d:ℕ):ℝ≥0∞) = ENNReal.ofReal ((N:ℝ)^d) by simp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg d), ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2*(d:ℝ))*base^N + ((N:ℝ)^d*2^d)*base^(N-d) := by ring
      _ ≤ (2*(d:ℝ))*S^(-1+η) + ((N:ℝ)^d*2^d)*S^(-1+η) :=
        add_le_add (mul_le_mul_of_nonneg_left hPow₁ (by positivity))
          (mul_le_mul_of_nonneg_left hPow₂ (by positivity))
      _ = _ := by ring
  have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRestr.trans (hBound.trans hAlt))
  simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤
    (2*(d:ℝ)+(N:ℝ)^d*2^d)*S^(-1+η))] using hv

end Hansen_METRICS.Ch29
