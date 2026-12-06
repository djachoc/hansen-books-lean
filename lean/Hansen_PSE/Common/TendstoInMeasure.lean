import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Shared Piece: Convergence in Probability (`TendstoInMeasure`) Mapping and Product Lemmas.

Provides reusable continuous-mapping, pairing, and coordinate-characterization lemmas for
`MeasureTheory.TendstoInMeasure` with deterministic limits:
* `tendstoInMeasure_comp_continuousAt_const`: Continuous Mapping Theorem at a constant limit `c`
  between arbitrary pseudo-metric spaces without measurability assumptions on `h` (Theorem 7.7).
* `tendstoInMeasure_prodMk_const`: Pairing of two sequences converging in measure to constants
  `c₁` and `c₂` into `(c₁, c₂)`.
* `tendstoInMeasure_euclideanSpace_iff_coord`: Equivalence between norm convergence in measure in
  `EuclideanSpace ℝ κ` and coordinatewise convergence in measure for finite `κ` (Definition 7.9 /
  Theorem 7.6).

Reused across Chapters 7, 8, 10, 11, 13, 14, 16, and 17.
-/

noncomputable section

open Set Function Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Common

/-- PSE Theorem 7.7.
Continuous Mapping Theorem for convergence in measure to a constant: if `Z` tends in measure
along `l` to a constant `c` in a pseudo-metric space `E` and `h : E → F` is continuous at `c`,
then `fun n ω => h (Z n ω)` tends in measure along `l` to `h c`. Requires no measurability of `h`. -/
theorem tendstoInMeasure_comp_continuousAt_const
    {α ι E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {l : Filter ι} {Z : ι → α → E} {c : E} {h : E → F}
    (hh : ContinuousAt h c) (hZ : TendstoInMeasure μ Z l (fun _ => c)) :
    TendstoInMeasure μ (fun n ω => h (Z n ω)) l (fun _ => h c) := by
  rw [tendstoInMeasure_iff_dist] at hZ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hh ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hZ (δ / 2) (half_pos hδ)) (fun _ => zero_le) fun i => measure_mono fun ω hω => ?_
  by_contra hlt
  have hd : dist (Z i ω) c < δ := (not_le.mp hlt).trans (half_lt_self hδ)
  exact not_lt_of_ge hω (hball hd)

/-- PSE Theorem 7.7.
If `X` tends in measure to a constant `c₁` and `Y` tends in measure to a constant `c₂`, then the
pair `fun n ω => (X n ω, Y n ω)` tends in measure to `(c₁, c₂)`. -/
theorem tendstoInMeasure_prodMk_const
    {α ι E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {l : Filter ι} {X : ι → α → E₁} {Y : ι → α → E₂} {c₁ : E₁} {c₂ : E₂}
    (hX : TendstoInMeasure μ X l (fun _ => c₁))
    (hY : TendstoInMeasure μ Y l (fun _ => c₂)) :
    TendstoInMeasure μ (fun n ω => (X n ω, Y n ω)) l (fun _ => (c₁, c₂)) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun i => μ {ω | ε ≤ dist (X i ω) c₁} + μ {ω | ε ≤ dist (Y i ω) c₂})
      l (𝓝 0) := by
    rw [hzero]
    exact (hX ε hε).add (hY ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun i => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ dist (X i ω, Y i ω) (c₁, c₂) at hω
  rw [Prod.dist_eq, le_max_iff] at hω
  exact hω

/-- PSE Theorem 7.6.
Coordinatewise characterization of convergence in measure in finite-dimensional Euclidean space
(Definition 7.9): `X` converges in measure to `c : EuclideanSpace ℝ κ` in Euclidean norm if and
only if every coordinate `fun n ω => X n ω j` converges in measure to `c j`. -/
theorem tendstoInMeasure_euclideanSpace_iff_coord
    {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype κ]
    {l : Filter ι} {X : ι → α → EuclideanSpace ℝ κ} {c : EuclideanSpace ℝ κ} :
    TendstoInMeasure μ X l (fun _ => c) ↔
      ∀ j : κ, TendstoInMeasure μ (fun n ω => X n ω j) l (fun _ => c j) := by
  refine ⟨fun h j => tendstoInMeasure_comp_continuousAt_const
      (PiLp.continuous_apply 2 (fun _ : κ => ℝ) j).continuousAt h, fun h => ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  by_cases hκ : Fintype.card κ = 0
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ
    have hempty : ∀ i, {ω : α | ε ≤ ‖X i ω - c‖} = ∅ := by
      intro i
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      have h0 : X i ω - c = 0 := Subsingleton.elim _ _
      rw [Set.mem_ofPred_eq, h0, norm_zero]
      linarith
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hm_pos : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hκ)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card κ : ℝ) := Real.sqrt_pos.mpr hm_pos
    let δ : ℝ := ε / Real.sqrt (Fintype.card κ : ℝ)
    have hδ : 0 < δ := div_pos hε hsqrt_pos
    have hsum : Tendsto (fun i => ∑ j : κ, μ {ω | δ ≤ |X i ω j - c j|}) l (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _j : κ, (0 : ℝ≥0∞) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp (h j)) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun i => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
    rw [Set.mem_iUnion]
    by_contra hnot
    have hall : ∀ j : κ, |X i ω j - c j| < δ := fun j =>
      not_le.mp fun hj => hnot ⟨j, hj⟩
    have hsq_lt : ∑ j : κ, ‖(X i ω - c) j‖ ^ 2 < ∑ _j : κ, δ ^ 2 := by
      have : Nonempty κ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hκ)
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
      have h1 : ‖(X i ω - c) j‖ = |X i ω j - c j| := Real.norm_eq_abs _
      rw [h1]
      exact sq_lt_sq' (by linarith [abs_nonneg (X i ω j - c j)]) (hall j)
    have hnorm_sq : ‖X i ω - c‖ ^ 2 = ∑ j : κ, ‖(X i ω - c) j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : κ => ℝ) (X i ω - c)
    have hrhs_sq : (∑ _j : κ, δ ^ 2) = ε ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ, div_pow,
        Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne']
    have hε_le : ε ^ 2 ≤ ‖X i ω - c‖ ^ 2 := by
      have h1 : ε ≤ ‖X i ω - c‖ := hω
      nlinarith
    linarith

end Hansen_PSE.Common
