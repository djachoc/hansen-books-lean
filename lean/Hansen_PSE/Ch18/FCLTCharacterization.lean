import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassOuterCLT
import Mathlib.Topology.MetricSpace.Bounded

/-!
Chapter 18: Empirical Process Theory, FCLT Characterization in `ℓ^∞(Θ)`.

Formalizes Section 18.6 (`Theorem 18.3`) of Hansen (2022), *Probability and Statistics for
Economists* (van der Vaart 1998, Theorem 18.14):
(1) `FDDConvergesOuter`: outer weak convergence of every finite coordinate marginal
  `(ν_n(θ_1), ..., ν_n(θ_m))` to `(ν(θ_1), ..., ν(θ_m))`.
(2) `PartitionAsymptoticallyEquicontinuous`: finite pairwise-disjoint partition asymptotic
  equicontinuity in outer probability (`limsup P_n^*(max_j sup_{θ_1, θ_2 ∈ Θ_j} |ν_n(θ_1) - ν_n(θ_2)| > ε) ≤ η`).
(3) `partitionAEC_iff_partitionAsymptoticallyEquicontinuous`: exact equivalence with `StatLean`'s
  `PartitionAEC` (`FiniteApproximation` projection formulation).
(4) `theorem_18_3`: full `↔` characterization `WeakConvergesOuter μ ν_n ν ↔ FDDConvergesOuter μ ν_n ν ∧ PartitionAsymptoticallyEquicontinuous μ ν_n`
  for any tight Borel probability measure `ν` on `LinfT Θ`, without measurability assumptions on `ν_n`.
(5) `tightMeasure_eq_of_finiteMarginals_linfT`: uniqueness of tight Borel probability measures on
  `LinfT Θ` from finite-dimensional coordinate marginals.
(6) `theorem_18_3_partitionAEC` and `theorem_18_3_gaussian`: specializations to `PartitionAEC` and
  centered Gaussian limits `TightCenteredGaussianLaw C ν` with `FDDConverges μ ν_n C`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch18

/-- PSE Theorem 18.3 (condition 1: finite-dimensional marginal convergence).
Every finite coordinate projection `(ν_n(θ_1), ..., ν_n(θ_m))` converges weakly in outer
expectation to the corresponding marginal `(ν(θ_1), ..., ν(θ_m))` of `ν`. -/
def FDDConvergesOuter {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν_n : ℕ → Ω → LinfT Θ) (ν : Measure (LinfT Θ)) : Prop :=
  ∀ {m : ℕ} (θ : Fin m → Θ),
    WeakConvergesOuter μ (fun n ω => finiteCoordinateProjection θ (ν_n n ω))
      (ν.map (finiteCoordinateProjection θ))

/-- PSE Theorem 18.3 (condition 2: partition asymptotic equicontinuity).
For every `ε > 0` and `η > 0`, there exists a finite pairwise-disjoint partition
`Θ = ⋃_{j < J} Θ_j` (depending on `(ε, η)`) such that
`limsup_{n → ∞} P_n^*(max_j sup_{θ_1, θ_2 ∈ Θ_j} |ν_n(θ_1) - ν_n(θ_2)| > ε) ≤ η`. -/
def PartitionAsymptoticallyEquicontinuous {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν_n : ℕ → Ω → LinfT Θ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∃ (J : ℕ) (Θ_part : Fin J → Set Θ),
      (⋃ j : Fin J, Θ_part j) = Set.univ ∧
      Pairwise (Disjoint on Θ_part) ∧
      limsup (fun n => (μ n).outerMeasureStar
        {ω | ENNReal.ofReal ε <
          ⨆ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
            ENNReal.ofReal |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop ≤ ENNReal.ofReal η

/-- PSE Theorem 18.3 (oscillation event reformulation).
Equivalence of the `ℝ≥0∞` supremum oscillation event and the existential oscillation event
`{ω | ∃ j, ∃ θ₁ ∈ Θ_j, ∃ θ₂ ∈ Θ_j, ε < |ν_n(θ₁) - ν_n(θ₂)|}` for `ε > 0`. -/
lemma partitionOscillation_event_eq {Ω Θ : Type*} {J : ℕ} (Θ_part : Fin J → Set Θ)
    (z : Ω → LinfT Θ) {ε : ℝ} (hε : 0 < ε) :
    {ω : Ω | ENNReal.ofReal ε <
      ⨆ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
        ENNReal.ofReal |z ω θ₁ - z ω θ₂|} =
    {ω : Ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
      ε < |z ω θ₁ - z ω θ₂|} := by
  ext ω
  simp only [Set.mem_ofPred_eq, lt_iSup_iff]
  constructor
  · rintro ⟨j, θ₁, hθ₁, θ₂, hθ₂, hlt⟩
    have hpos : 0 < |z ω θ₁ - z ω θ₂| :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hε).trans hlt)
    exact ⟨j, θ₁, hθ₁, θ₂, hθ₂, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt⟩
  · rintro ⟨j, θ₁, hθ₁, θ₂, hθ₂, hlt⟩
    exact ⟨j, θ₁, hθ₁, θ₂, hθ₂,
      (ENNReal.ofReal_lt_ofReal_iff (hε.trans hlt)).mpr hlt⟩

private lemma outerMeasureStar_mono_local {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB : A ⊆ B) :
    μ.outerMeasureStar A ≤ μ.outerMeasureStar B :=
  outerExpectation_mono (Set.indicator_le_indicator_of_subset hAB fun _ => zero_le)

private lemma abs_outerReadout_diff_le_of_modulus_local
    {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [PseudoMetricSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : D →ᵇ ℝ) (X Y : Ω → D)
    {δ η : ℝ} (hη : 0 ≤ η)
    (hmod : ∀ ω, dist (X ω) (Y ω) ≤ δ → |f (X ω) - f (Y ω)| ≤ η) :
    |(outerExpectation μ (fun ω => ENNReal.ofReal (f (X ω) + ‖f‖))).toReal -
        (outerExpectation μ (fun ω => ENNReal.ofReal (f (Y ω) + ‖f‖))).toReal| ≤
      η + 2 * ‖f‖ * (μ.outerMeasureStar {ω | δ < dist (X ω) (Y ω)}).toReal := by
  classical
  have hone : ∀ (U V : Ω → D),
      (∀ ω, dist (U ω) (V ω) ≤ δ → f (U ω) ≤ f (V ω) + η) →
      (outerExpectation μ (fun ω => ENNReal.ofReal (f (U ω) + ‖f‖))).toReal ≤
        (outerExpectation μ (fun ω => ENNReal.ofReal (f (V ω) + ‖f‖))).toReal + η +
          2 * ‖f‖ * (μ.outerMeasureStar {ω | δ < dist (U ω) (V ω)}).toReal := by
    intro U V hUV
    set bad : Set Ω := {ω | δ < dist (U ω) (V ω)}
    set ind : Ω → ℝ≥0∞ := bad.indicator fun _ => 1
    set EU := outerExpectation μ (fun ω => ENNReal.ofReal (f (U ω) + ‖f‖))
    set EV := outerExpectation μ (fun ω => ENNReal.ofReal (f (V ω) + ‖f‖))
    set I := outerExpectation μ ind
    set err : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal η + ENNReal.ofReal (2 * ‖f‖) * ind ω
    have hmaj : ∀ ω, ENNReal.ofReal (f (U ω) + ‖f‖) ≤
        ENNReal.ofReal (f (V ω) + ‖f‖) + ENNReal.ofReal 1 * err ω := by
      intro ω
      rw [ENNReal.ofReal_one, one_mul]
      have hV_nn : 0 ≤ f (V ω) + ‖f‖ := by
        have h1 := (abs_le.mp (f.norm_coe_le_norm (V ω))).1
        linarith
      by_cases hg : dist (U ω) (V ω) ≤ δ
      · have hi : ind ω = 0 := Set.indicator_of_notMem (show ω ∉ bad from not_lt.mpr hg) _
        dsimp [err]
        rw [hi, mul_zero, add_zero, ← ENNReal.ofReal_add hV_nn hη]
        exact ENNReal.ofReal_le_ofReal (by linarith [hUV ω hg])
      · have hi : ind ω = 1 := Set.indicator_of_mem (show ω ∈ bad from lt_of_not_ge hg) _
        dsimp [err]
        rw [hi, mul_one, ← ENNReal.ofReal_add hη (by positivity),
          ← ENNReal.ofReal_add hV_nn (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hU_hi := (abs_le.mp (f.norm_coe_le_norm (U ω))).2
        have hV_lo := (abs_le.mp (f.norm_coe_le_norm (V ω))).1
        linarith
    have htri := outerExpectation_readout_triangle μ f U V 1 err hmaj
    rw [ENNReal.ofReal_one, one_mul] at htri
    have hEerr : outerExpectation μ err ≤ ENNReal.ofReal η + ENNReal.ofReal (2 * ‖f‖) * I := by
      have hs := outerExpectation_add_le (μ := μ) (fun _ => ENNReal.ofReal η)
        (fun ω => ENNReal.ofReal (2 * ‖f‖) * ind ω)
      have hc : outerExpectation μ (fun _ => ENNReal.ofReal η) = ENNReal.ofReal η := by
        rw [outerExpectation_const]; simp
      have hm : outerExpectation μ (fun ω => ENNReal.ofReal (2 * ‖f‖) * ind ω) =
          ENNReal.ofReal (2 * ‖f‖) * I := by
        have heq : (fun ω => ENNReal.ofReal (2 * ‖f‖) * ind ω) =
            ENNReal.ofReal (2 * ‖f‖) • ind := by ext; simp [smul_eq_mul]
        change outerExpectation μ (fun ω => ENNReal.ofReal (2 * ‖f‖) * ind ω) =
          ENNReal.ofReal (2 * ‖f‖) * outerExpectation μ ind
        rw [heq, outerExpectation_const_smul _ ENNReal.ofReal_ne_top, smul_eq_mul]
      have hs' : outerExpectation μ err ≤
          outerExpectation μ (fun _ => ENNReal.ofReal η) +
            outerExpectation μ (fun ω => ENNReal.ofReal (2 * ‖f‖) * ind ω) := by
        change outerExpectation μ
            ((fun _ => ENNReal.ofReal η) + fun ω => ENNReal.ofReal (2 * ‖f‖) * ind ω) ≤ _
        exact hs
      rw [hc, hm] at hs'
      exact hs'
    have hchain : EU ≤ EV + (ENNReal.ofReal η + ENNReal.ofReal (2 * ‖f‖) * I) :=
      htri.trans (add_le_add le_rfl hEerr)
    have hI_le : I ≤ 1 := by
      calc I ≤ outerExpectation μ (fun _ => 1) :=
            outerExpectation_mono fun ω => Set.indicator_le_self _ _ ω
        _ = 1 := by rw [outerExpectation_const]; simp
    have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hI_le
    have hEV_le : EV ≤ ENNReal.ofReal (2 * ‖f‖) := by
      calc EV ≤ outerExpectation μ (fun _ => ENNReal.ofReal (2 * ‖f‖)) :=
            outerExpectation_mono fun ω => ENNReal.ofReal_le_ofReal (by
              have h2 := (abs_le.mp (f.norm_coe_le_norm (V ω))).2
              linarith)
        _ = ENNReal.ofReal (2 * ‖f‖) := by rw [outerExpectation_const]; simp
    have hEV_top : EV ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEV_le
    have herr_top : ENNReal.ofReal η + ENNReal.ofReal (2 * ‖f‖) * I ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_top⟩
    have hRHS_top : EV + (ENNReal.ofReal η + ENNReal.ofReal (2 * ‖f‖) * I) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hEV_top, herr_top⟩
    have hr := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hRHS_top hchain) hRHS_top).mpr hchain
    rw [ENNReal.toReal_add hEV_top herr_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, ENNReal.toReal_ofReal (by positivity)] at hr
    change EU.toReal ≤ EV.toReal + η + 2 * ‖f‖ * I.toReal
    linarith
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := hone X Y fun ω hω => by linarith [le_abs_self (f (X ω) - f (Y ω)), hmod ω hω]
    linarith
  · have h2 := hone Y X fun ω hω => by
      have hm := hmod ω (by simpa [dist_comm] using hω)
      linarith [le_abs_self (f (Y ω) - f (X ω)), abs_sub_comm (f (X ω)) (f (Y ω)) ▸ hm]
    have hcomm : {ω | δ < dist (Y ω) (X ω)} = {ω | δ < dist (X ω) (Y ω)} := by
      ext ω; simp [dist_comm]
    rw [hcomm] at h2
    linarith

/-- PSE Theorem 18.3 (`PartitionAEC` equivalence).
Equivalence between `PartitionAEC` (`StatLean`'s `FiniteApproximation` projection formulation)
and `PartitionAsymptoticallyEquicontinuous` (PSE Theorem 18.3's finite-partition oscillation
formulation). -/
theorem partitionAEC_iff_partitionAsymptoticallyEquicontinuous
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν_n : ℕ → Ω → LinfT Θ) :
    PartitionAEC μ ν_n ↔ PartitionAsymptoticallyEquicontinuous μ ν_n := by
  classical
  constructor
  · intro hAEC ε η hε hη
    obtain ⟨a, ha⟩ := hAEC η (ε / 2) hη (half_pos hε)
    let Θ_part : Fin a.k → Set Θ := fun j => {θ : Θ | a.cell θ = j}
    refine ⟨a.k, Θ_part, ?_, ?_, ?_⟩
    · ext θ; simp [Θ_part]
    · intro j₁ j₂ hj
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro θ h₁ h₂
      exact hj (h₁.symm.trans h₂)
    · have heq_ev : ∀ n,
          {ω : Ω | ENNReal.ofReal ε <
            ⨆ (j : Fin a.k) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
              ENNReal.ofReal |ν_n n ω θ₁ - ν_n n ω θ₂|} =
          {ω : Ω | ∃ (j : Fin a.k) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
            ε < |ν_n n ω θ₁ - ν_n n ω θ₂|} :=
        fun n => partitionOscillation_event_eq Θ_part (ν_n n) hε
      simp_rw [heq_ev]
      have hsub : ∀ n,
          {ω : Ω | ∃ (j : Fin a.k) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
            ε < |ν_n n ω θ₁ - ν_n n ω θ₂|} ⊆
          {ω : Ω | ε / 2 < ‖ν_n n ω - a.project (ν_n n ω)‖} := by
        intro n ω ⟨j, θ₁, hθ₁, θ₂, hθ₂, hosc⟩
        have hc₁ : a.cell θ₁ = j := hθ₁
        have hc₂ : a.cell θ₂ = j := hθ₂
        have hp_eq : a.project (ν_n n ω) θ₁ = a.project (ν_n n ω) θ₂ := by
          simp [FiniteApproximation.project_apply, hc₁, hc₂]
        have h1 : |ν_n n ω θ₁ - a.project (ν_n n ω) θ₁| ≤ ‖ν_n n ω - a.project (ν_n n ω)‖ := by
          simpa [Real.norm_eq_abs] using
            lp.norm_apply_le_norm ENNReal.top_ne_zero (ν_n n ω - a.project (ν_n n ω)) θ₁
        have h2 : |ν_n n ω θ₂ - a.project (ν_n n ω) θ₂| ≤ ‖ν_n n ω - a.project (ν_n n ω)‖ := by
          simpa [Real.norm_eq_abs] using
            lp.norm_apply_le_norm ENNReal.top_ne_zero (ν_n n ω - a.project (ν_n n ω)) θ₂
        have htri : |ν_n n ω θ₁ - ν_n n ω θ₂| ≤
            |ν_n n ω θ₁ - a.project (ν_n n ω) θ₁| + |ν_n n ω θ₂ - a.project (ν_n n ω) θ₂| := by
          have heq : ν_n n ω θ₁ - ν_n n ω θ₂ =
              (ν_n n ω θ₁ - a.project (ν_n n ω) θ₁) -
              (ν_n n ω θ₂ - a.project (ν_n n ω) θ₂) := by linarith [hp_eq]
          rw [heq]
          exact abs_sub _ _
        change ε / 2 < ‖ν_n n ω - a.project (ν_n n ω)‖
        linarith
      have hev : ∀ᶠ n in atTop,
          (μ n).outerMeasureStar
            {ω : Ω | ∃ (j : Fin a.k) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
              ε < |ν_n n ω θ₁ - ν_n n ω θ₂|} ≤ ENNReal.ofReal η := by
        filter_upwards [ha] with n hn
        exact (outerMeasureStar_mono_local (μ n) (hsub n)).trans hn.le
      exact limsup_le_of_le isCobounded_le_of_bot hev
  · intro hPart ε η hε hη
    obtain ⟨J, Θ_part, hcov, _hdisj, hlim⟩ := hPart (η / 2) (ε / 2) (half_pos hη) (half_pos hε)
    have heq_ev : ∀ n,
        {ω : Ω | ENNReal.ofReal (η / 2) <
          ⨆ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
            ENNReal.ofReal |ν_n n ω θ₁ - ν_n n ω θ₂|} =
        {ω : Ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
          η / 2 < |ν_n n ω θ₁ - ν_n n ω θ₂|} :=
      fun n => partitionOscillation_event_eq Θ_part (ν_n n) (half_pos hη)
    simp_rw [heq_ev] at hlim
    let S : Finset (Fin J) := Finset.univ.filter fun j => (Θ_part j).Nonempty
    let e : Fin S.card ≃ S := S.equivFin.symm
    have hθ_cell : ∀ θ : Θ, ∃ i : Fin S.card, θ ∈ Θ_part (e i).1 := by
      intro θ
      have hmem : θ ∈ ⋃ j : Fin J, Θ_part j := by rw [hcov]; exact Set.mem_univ θ
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨θ, hj⟩⟩
      exact ⟨e.symm ⟨j, hjS⟩, by simpa using hj⟩
    let cell : Θ → Fin S.card := fun θ => Classical.choose (hθ_cell θ)
    have hcell_mem : ∀ θ : Θ, θ ∈ Θ_part (e (cell θ)).1 :=
      fun θ => Classical.choose_spec (hθ_cell θ)
    have hrep_ex : ∀ i : Fin S.card, ∃ r : Θ, r ∈ Θ_part (e i).1 :=
      fun i => (Finset.mem_filter.mp (e i).2).2
    let rep : Fin S.card → Θ := fun i => Classical.choose (hrep_ex i)
    have hrep_mem : ∀ i : Fin S.card, rep i ∈ Θ_part (e i).1 :=
      fun i => Classical.choose_spec (hrep_ex i)
    let a : FiniteApproximation Θ := ⟨S.card, cell, rep⟩
    refine ⟨a, ?_⟩
    have hlt_lim : limsup (fun n => (μ n).outerMeasureStar
        {ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
          η / 2 < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop < ENNReal.ofReal ε :=
      hlim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    have hev := eventually_lt_of_limsup_lt hlt_lim
    filter_upwards [hev] with n hn
    have hsub : {ξ : Ω | η < ‖ν_n n ξ - a.project (ν_n n ξ)‖} ⊆
        {ω : Ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
          η / 2 < |ν_n n ω θ₁ - ν_n n ω θ₂|} := by
      intro ξ hξ
      change η < ‖ν_n n ξ - a.project (ν_n n ξ)‖ at hξ
      have hex_θ : ∃ θ : Θ, η / 2 < |ν_n n ξ θ - a.project (ν_n n ξ) θ| := by
        by_contra hall
        push Not at hall
        have hle : ‖ν_n n ξ - a.project (ν_n n ξ)‖ ≤ η / 2 := by
          apply lp.norm_le_of_forall_le (half_pos hη).le
          intro θ
          simpa [Real.norm_eq_abs] using hall θ
        linarith
      obtain ⟨θ, hθ_gt⟩ := hex_θ
      exact ⟨(e (cell θ)).1, θ, hcell_mem θ, rep (cell θ), hrep_mem (cell θ), hθ_gt⟩
    exact (outerMeasureStar_mono_local (μ n) hsub).trans_lt hn

/-- PSE Theorem 18.3 (compactness oscillation partition lemma).
For any compact set `K ⊆ LinfT Θ` and any `ε > 0`, there exists a finite pairwise-disjoint
partition `Θ = ⋃_{j < J} Θ_j` such that every path `z ∈ Metric.thickening (ε / 8) K` has
oscillation `|z θ₁ - z θ₂| ≤ 3 * ε / 4` on every cell `Θ_j`. -/
theorem exists_partition_oscillation_le_of_isCompact
    {Θ : Type*} {K : Set (LinfT Θ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : ℕ) (Θ_part : Fin J → Set Θ),
      (⋃ j : Fin J, Θ_part j) = Set.univ ∧
      Pairwise (Disjoint on Θ_part) ∧
      ∀ z ∈ Metric.thickening (ε / 8) K,
        ∀ (j : Fin J) (θ₁ : Θ), θ₁ ∈ Θ_part j → ∀ (θ₂ : Θ), θ₂ ∈ Θ_part j →
          |z θ₁ - z θ₂| ≤ 3 * ε / 4 := by
  classical
  obtain ⟨sK, -, hsK_fin, hsK_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (ε / 8) (by positivity)
  let _ : Fintype sK := hsK_fin.fintype
  let p : ℕ := Fintype.card sK
  let eK : Fin p ≃ sK := (Fintype.equivFin sK).symm
  let h : Fin p → LinfT Θ := fun r => (eK r).1
  let M : ℝ := ((Finset.univ : Finset (Fin p)).sup fun r => ‖h r‖₊ : ℝ≥0)
  let Φ : Θ → (Fin p → ℝ) := fun θ r => h r θ
  have hΦ_mem : ∀ θ : Θ, Φ θ ∈ Metric.closedBall (0 : Fin p → ℝ) M := by
    intro θ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    have h1 : |h r θ| ≤ ‖h r‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (h r) θ
    have h2 : (‖h r‖₊ : ℝ) ≤ M := by
      exact_mod_cast Finset.le_sup (f := fun r => ‖h r‖₊) (Finset.mem_univ r)
    simpa [Φ, Real.norm_eq_abs] using h1.trans h2
  have hB_tb : TotallyBounded (Metric.closedBall (0 : Fin p → ℝ) M) :=
    (isCompact_closedBall (0 : Fin p → ℝ) M).totallyBounded
  obtain ⟨sB, -, hsB_fin, hsB_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hB_tb (ε / 8) (by positivity)
  let _ : Fintype sB := hsB_fin.fintype
  let J : ℕ := Fintype.card sB
  let eB : Fin J ≃ sB := (Fintype.equivFin sB).symm
  let c : Fin J → (Fin p → ℝ) := fun j => (eB j).1
  have hΦ_cov : ∀ θ : Θ, ∃ j : Fin J, dist (Φ θ) (c j) < ε / 8 := by
    intro θ
    have hmem := hsB_cov (hΦ_mem θ)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨v, hv_sB, hdist⟩ := hmem
    exact ⟨eB.symm ⟨v, hv_sB⟩, by simpa [c] using hdist⟩
  let cell : Θ → Fin J := fun θ => Classical.choose (hΦ_cov θ)
  have hcell_dist : ∀ θ : Θ, dist (Φ θ) (c (cell θ)) < ε / 8 :=
    fun θ => Classical.choose_spec (hΦ_cov θ)
  let Θ_part : Fin J → Set Θ := fun j => {θ : Θ | cell θ = j}
  refine ⟨J, Θ_part, ?_, ?_, ?_⟩
  · ext θ; simp [Θ_part]
  · intro j₁ j₂ hj
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro θ h₁ h₂
    exact hj (h₁.symm.trans h₂)
  · intro z hz j θ₁ hθ₁ θ₂ hθ₂
    rw [Metric.mem_thickening_iff] at hz
    obtain ⟨w, hwK, hzw⟩ := hz
    have hw_cov := hsK_cov hwK
    simp only [Set.mem_iUnion, Metric.mem_ball] at hw_cov
    obtain ⟨u, hu_sK, hwu⟩ := hw_cov
    let r : Fin p := eK.symm ⟨u, hu_sK⟩
    have hhr_eq : h r = u := by simp [h, r]
    have hzh : ‖z - h r‖ < ε / 4 := by
      calc ‖z - h r‖ = dist z (h r) := (dist_eq_norm z (h r)).symm
        _ ≤ dist z w + dist w (h r) := dist_triangle z w (h r)
        _ < ε / 8 + ε / 8 := by rw [hhr_eq]; linarith
        _ = ε / 4 := by ring
    have hz1 : |z θ₁ - h r θ₁| ≤ ‖z - h r‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (z - h r) θ₁
    have hz2 : |z θ₂ - h r θ₂| ≤ ‖z - h r‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (z - h r) θ₂
    have hc1 : cell θ₁ = j := hθ₁
    have hc2 : cell θ₂ = j := hθ₂
    have hd1 : |h r θ₁ - c j r| < ε / 8 := by
      have hd := hcell_dist θ₁
      rw [hc1, dist_pi_lt_iff (by positivity)] at hd
      simpa [Φ, Real.dist_eq] using hd r
    have hd2 : |h r θ₂ - c j r| < ε / 8 := by
      have hd := hcell_dist θ₂
      rw [hc2, dist_pi_lt_iff (by positivity)] at hd
      simpa [Φ, Real.dist_eq] using hd r
    have htri : |z θ₁ - z θ₂| ≤
        |z θ₁ - h r θ₁| + |h r θ₁ - c j r| + |h r θ₂ - c j r| + |z θ₂ - h r θ₂| := by
      have heq : z θ₁ - z θ₂ =
          (z θ₁ - h r θ₁) + (h r θ₁ - c j r) - (h r θ₂ - c j r) - (z θ₂ - h r θ₂) := by ring
      rw [heq]
      have h_a := abs_sub ((z θ₁ - h r θ₁) + (h r θ₁ - c j r) - (h r θ₂ - c j r)) (z θ₂ - h r θ₂)
      have h_b := abs_sub ((z θ₁ - h r θ₁) + (h r θ₁ - c j r)) (h r θ₂ - c j r)
      have h_c := abs_add_le (z θ₁ - h r θ₁) (h r θ₁ - c j r)
      linarith
    linarith

/-- PSE Theorem 18.3 (necessity of partition asymptotic equicontinuity from asymptotic tightness).
Asymptotic tightness in `LinfT Θ` implies `PartitionAsymptoticallyEquicontinuous` (necessity
tightness half of van der Vaart 1998, Theorem 18.14). -/
theorem partitionAsymptoticallyEquicontinuous_of_isAsymptoticallyTight
    {Ω Θ : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} {ν_n : ℕ → Ω → LinfT Θ}
    (htight : IsAsymptoticallyTight μ ν_n) :
    PartitionAsymptoticallyEquicontinuous μ ν_n := by
  intro ε η hε hη
  obtain ⟨K, hK, hK_tail⟩ := htight η hη
  obtain ⟨J, Θ_part, hcov, hdisj, hosc⟩ :=
    exists_partition_oscillation_le_of_isCompact hK hε
  refine ⟨J, Θ_part, hcov, hdisj, ?_⟩
  have heq_ev : ∀ n,
      {ω : Ω | ENNReal.ofReal ε <
        ⨆ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
          ENNReal.ofReal |ν_n n ω θ₁ - ν_n n ω θ₂|} =
      {ω : Ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
        ε < |ν_n n ω θ₁ - ν_n n ω θ₂|} :=
    fun n => partitionOscillation_event_eq Θ_part (ν_n n) hε
  simp_rw [heq_ev]
  have hsub : ∀ n,
      {ω : Ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
        ε < |ν_n n ω θ₁ - ν_n n ω θ₂|} ⊆
      ν_n n ⁻¹' (Metric.thickening (ε / 8) K)ᶜ := by
    intro n ω ⟨j, θ₁, hθ₁, θ₂, hθ₂, hgt⟩ hmem
    have hle := hosc (ν_n n ω) hmem j θ₁ hθ₁ θ₂ hθ₂
    linarith
  calc limsup (fun n => (μ n).outerMeasureStar
        {ω : Ω | ∃ (j : Fin J) (θ₁ : Θ) (_ : θ₁ ∈ Θ_part j) (θ₂ : Θ) (_ : θ₂ ∈ Θ_part j),
          ε < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop
      ≤ limsup (fun n => (μ n).outerMeasureStar
          (ν_n n ⁻¹' (Metric.thickening (ε / 8) K)ᶜ)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n =>
          outerMeasureStar_mono_local (μ n) (hsub n))
    _ ≤ ENNReal.ofReal η := hK_tail (ε / 8) (by positivity)

/-- PSE Theorem 18.3.
Functional Central Limit Theorem Characterization in `ℓ^∞(Θ)` (van der Vaart 1998,
Theorem 18.14): for any sequence of (possibly non-measurable) maps `ν_n : Ω → ℓ^∞(Θ)` on
probability spaces `(Ω, μ_n)` and any tight Borel probability measure `ν` on `ℓ^∞(Θ)`,
`ν_n` converges weakly in outer expectation to `ν` (`WeakConvergesOuter μ ν_n ν`) if and only if
(1) every finite marginal `(ν_n(θ_1), ..., ν_n(θ_m))` converges weakly in outer expectation to the
   corresponding marginal `(ν(θ_1), ..., ν(θ_m))` (`FDDConvergesOuter μ ν_n ν`), and
(2) `ν_n` satisfies finite-partition asymptotic equicontinuity in outer probability
   (`PartitionAsymptoticallyEquicontinuous μ ν_n`). -/
theorem theorem_18_3
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν_n : ℕ → Ω → LinfT Θ)
    (ν : Measure (LinfT Θ)) [IsProbabilityMeasure ν]
    (hν_tight : IsTightMeasureSet ({ν} : Set (Measure (LinfT Θ)))) :
    WeakConvergesOuter μ ν_n ν ↔
      FDDConvergesOuter μ ν_n ν ∧ PartitionAsymptoticallyEquicontinuous μ ν_n := by
  classical
  constructor
  · intro hwc
    refine ⟨?_, ?_⟩
    · intro m θ
      simpa [Function.comp_def] using
        hwc.continuous_comp (finiteCoordinateProjection θ).continuous
    · exact partitionAsymptoticallyEquicontinuous_of_isAsymptoticallyTight
        (isAsymptoticallyTight_of_weakConvergesOuter hwc hν_tight)
  · rintro ⟨hfdd, hpart⟩
    refine weakConvergesOuter_of_lipschitz_readout (μ := μ) (Xn := ν_n) (νD := ν) ?_
    intro f ⟨K, hK_lip⟩
    simp_rw [show ∀ n, (μ n Set.univ).toReal = 1 from fun n => by simp, mul_one]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (6 * ((K : ℝ) + 1))
    let ρ : ℝ := ε / (24 * (‖f‖ + 1))
    have hδ : 0 < δ := by positivity
    have hρ : 0 < ρ := by positivity
    have hKδ : (K : ℝ) * δ < ε / 6 := by
      dsimp [δ]
      have hK0 : (0 : ℝ) ≤ K := NNReal.coe_nonneg K
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
      linarith
    have h2fρ : 2 * ‖f‖ * (2 * ρ) < ε / 6 := by
      dsimp [ρ]
      have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
      have heq : 2 * ‖f‖ * (2 * (ε / (24 * (‖f‖ + 1)))) =
          (4 * ‖f‖ * ε) / (24 * (‖f‖ + 1)) := by ring
      rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
      linarith
    -- Partition 1 from `PartitionAsymptoticallyEquicontinuous` at `(δ / 2, ρ)`:
    obtain ⟨J₁, P₁, hcov₁, _hdisj₁, hlim₁⟩ := hpart (δ / 2) ρ (half_pos hδ) hρ
    have heq_ev₁ : ∀ n,
        {ω : Ω | ENNReal.ofReal (δ / 2) <
          ⨆ (i : Fin J₁) (θ₁ : Θ) (_ : θ₁ ∈ P₁ i) (θ₂ : Θ) (_ : θ₂ ∈ P₁ i),
            ENNReal.ofReal |ν_n n ω θ₁ - ν_n n ω θ₂|} =
        {ω : Ω | ∃ (i : Fin J₁) (θ₁ : Θ) (_ : θ₁ ∈ P₁ i) (θ₂ : Θ) (_ : θ₂ ∈ P₁ i),
          δ / 2 < |ν_n n ω θ₁ - ν_n n ω θ₂|} :=
      fun n => partitionOscillation_event_eq P₁ (ν_n n) (half_pos hδ)
    simp_rw [heq_ev₁] at hlim₁
    have hlim₁_lt : limsup (fun n => (μ n).outerMeasureStar
        {ω : Ω | ∃ (i : Fin J₁) (θ₁ : Θ) (_ : θ₁ ∈ P₁ i) (θ₂ : Θ) (_ : θ₂ ∈ P₁ i),
          δ / 2 < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop < ENNReal.ofReal (2 * ρ) :=
      hlim₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have hev₁ := eventually_lt_of_limsup_lt hlim₁_lt
    -- Partition 2 from tightness of `ν`:
    obtain ⟨L, hL_comp, hL_mass_all⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν_tight)
        (ENNReal.ofReal ρ) (ENNReal.ofReal_pos.mpr hρ)
    have hL_mass : ν Lᶜ ≤ ENNReal.ofReal ρ := hL_mass_all ν rfl
    obtain ⟨J₂, P₂, hcov₂, _hdisj₂, hL_osc⟩ :=
      exists_partition_oscillation_le_of_isCompact hL_comp hδ
    -- Common refinement of `P₁` and `P₂`:
    have hc₁_ex : ∀ θ : Θ, ∃ i : Fin J₁, θ ∈ P₁ i := fun θ => by
      have hm : θ ∈ ⋃ i, P₁ i := by rw [hcov₁]; exact Set.mem_univ θ
      exact Set.mem_iUnion.mp hm
    have hc₂_ex : ∀ θ : Θ, ∃ j : Fin J₂, θ ∈ P₂ j := fun θ => by
      have hm : θ ∈ ⋃ j, P₂ j := by rw [hcov₂]; exact Set.mem_univ θ
      exact Set.mem_iUnion.mp hm
    let c₁ : Θ → Fin J₁ := fun θ => Classical.choose (hc₁_ex θ)
    let c₂ : Θ → Fin J₂ := fun θ => Classical.choose (hc₂_ex θ)
    have hc₁_mem : ∀ θ : Θ, θ ∈ P₁ (c₁ θ) := fun θ => Classical.choose_spec (hc₁_ex θ)
    have hc₂_mem : ∀ θ : Θ, θ ∈ P₂ (c₂ θ) := fun θ => Classical.choose_spec (hc₂_ex θ)
    let S : Finset (Fin J₁ × Fin J₂) :=
      Finset.univ.filter fun p => ∃ θ : Θ, c₁ θ = p.1 ∧ c₂ θ = p.2
    let eS : Fin S.card ≃ S := S.equivFin.symm
    have hrep_ex : ∀ r : Fin S.card, ∃ θ : Θ, c₁ θ = (eS r).1.1 ∧ c₂ θ = (eS r).1.2 :=
      fun r => (Finset.mem_filter.mp (eS r).2).2
    let rep : Fin S.card → Θ := fun r => Classical.choose (hrep_ex r)
    have hrep_spec : ∀ r : Fin S.card,
        c₁ (rep r) = (eS r).1.1 ∧ c₂ (rep r) = (eS r).1.2 :=
      fun r => Classical.choose_spec (hrep_ex r)
    have hpair_mem : ∀ θ : Θ, (c₁ θ, c₂ θ) ∈ S :=
      fun θ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨θ, rfl, rfl⟩⟩
    let cell : Θ → Fin S.card := fun θ => eS.symm ⟨(c₁ θ, c₂ θ), hpair_mem θ⟩
    let a : FiniteApproximation Θ := ⟨S.card, cell, rep⟩
    have ha_c₁ : ∀ θ : Θ, c₁ (a.rep (a.cell θ)) = c₁ θ := by
      intro θ
      have h := (hrep_spec (cell θ)).1
      simpa [a, cell] using h
    have ha_c₂ : ∀ θ : Θ, c₂ (a.rep (a.cell θ)) = c₂ θ := by
      intro θ
      have h := (hrep_spec (cell θ)).2
      simpa [a, cell] using h
    -- Term 2: finite-dimensional convergence of `a.project ∘ ν_n n` to `ν.map a.project`:
    have hproj_wc : WeakConvergesOuter μ (fun n ω => a.project (ν_n n ω))
        (ν.map a.project) := by
      have hstep := (hfdd a.rep).continuous_comp (finiteReconstruction a).continuous
      have hmap_eq : (ν.map (finiteCoordinateProjection a.rep)).map (finiteReconstruction a) =
          ν.map a.project := by
        rw [Measure.map_map (finiteReconstruction a).continuous.measurable
          (finiteCoordinateProjection a.rep).continuous.measurable]
        rfl
      rw [hmap_eq] at hstep
      simpa [FiniteApproximation.project, Function.comp_def] using hstep
    have hproj_f := hproj_wc f
    simp_rw [show ∀ n, (μ n Set.univ).toReal = 1 from fun n => by simp, mul_one] at hproj_f
    have hint_proj : ∫ y, f y ∂(ν.map a.project) = ∫ z, f (a.project z) ∂ν :=
      integral_map a.project.continuous.aemeasurable f.continuous.aestronglyMeasurable
    rw [hint_proj] at hproj_f
    have hev₂ : ∀ᶠ n in atTop,
        |((outerExpectation (μ n)
            (fun ω => ENNReal.ofReal (f (a.project (ν_n n ω)) + ‖f‖))).toReal - ‖f‖) -
          ∫ z, f (a.project z) ∂ν| < ε / 3 := by
      rw [Metric.tendsto_atTop] at hproj_f
      obtain ⟨N₂, hN₂⟩ := hproj_f (ε / 3) (by positivity)
      refine eventually_atTop.mpr ⟨N₂, fun n hn => ?_⟩
      have h := hN₂ n hn
      rw [Real.dist_eq] at h
      exact h
    -- Term 3: limit discretization error `|∫ f(a.project z) dν - ∫ f(z) dν| < ε / 3`:
    have hterm3 : |(∫ z, f (a.project z) ∂ν) - ∫ z, f z ∂ν| < ε / 3 := by
      have hL_meas : MeasurableSet L := hL_comp.isClosed.measurableSet
      let ind : LinfT Θ → ℝ := Lᶜ.indicator 1
      have hind_int : Integrable ind ν := (integrable_const (1 : ℝ)).indicator hL_meas.compl
      have hf_proj_int : Integrable (fun z => f (a.project z)) ν :=
        (f.compContinuous ⟨a.project, a.project.continuous⟩).integrable ν
      have hpt : ∀ z : LinfT Θ,
          |f (a.project z) - f z| ≤ (K : ℝ) * δ + 2 * ‖f‖ * ind z := by
        intro z
        by_cases hzL : z ∈ L
        · have hind0 : ind z = 0 := Set.indicator_of_notMem (by simpa using hzL) _
          rw [hind0, mul_zero, add_zero]
          have hz_th : z ∈ Metric.thickening (δ / 8) L :=
            Metric.self_subset_thickening (by positivity) L hzL
          have hnorm_le : dist (a.project z) z ≤ δ := by
            rw [dist_comm, dist_eq_norm]
            apply lp.norm_le_of_forall_le hδ.le
            intro θ
            have hθ₂ : a.rep (a.cell θ) ∈ P₂ (c₂ θ) := by
              rw [← ha_c₂ θ]
              exact hc₂_mem _
            have hosc_le := hL_osc z hz_th (c₂ θ) θ (hc₂_mem θ) (a.rep (a.cell θ)) hθ₂
            have h34 : 3 * δ / 4 ≤ δ := by linarith
            simpa [Real.norm_eq_abs, FiniteApproximation.project_apply] using hosc_le.trans h34
          exact hK_lip.dist_le_mul_of_le hnorm_le
        · have hind1 : ind z = 1 := Set.indicator_of_mem (by simpa using hzL) _
          rw [hind1, mul_one]
          have h1 := f.norm_coe_le_norm (a.project z)
          have h2 := f.norm_coe_le_norm z
          rw [Real.norm_eq_abs] at h1 h2
          have hKd_nn : 0 ≤ (K : ℝ) * δ := by positivity
          linarith [abs_sub (f (a.project z)) (f z)]
      have hint_le : |(∫ z, f (a.project z) ∂ν) - ∫ z, f z ∂ν| ≤
          (K : ℝ) * δ + 2 * ‖f‖ * (ν Lᶜ).toReal := by
        rw [← integral_sub hf_proj_int (f.integrable ν), ← Real.norm_eq_abs]
        calc ‖∫ z, f (a.project z) - f z ∂ν‖
            ≤ ∫ z, ‖f (a.project z) - f z‖ ∂ν := norm_integral_le_integral_norm _
          _ = ∫ z, |f (a.project z) - f z| ∂ν := by simp only [Real.norm_eq_abs]
          _ ≤ ∫ z, (K : ℝ) * δ + 2 * ‖f‖ * ind z ∂ν :=
            integral_mono (hf_proj_int.sub (f.integrable ν)).abs
              ((integrable_const _).add (hind_int.const_mul _)) hpt
          _ = (K : ℝ) * δ + 2 * ‖f‖ * (ν Lᶜ).toReal := by
            rw [integral_add (integrable_const _) (hind_int.const_mul _),
              integral_const, integral_const_mul]
            have hind_eq : ∫ z, ind z ∂ν = ν.real Lᶜ := by
              simpa [ind] using integral_indicator_one (μ := ν) hL_meas.compl
            rw [hind_eq]
            simp [Measure.real]
      have hνL_real : (ν Lᶜ).toReal ≤ ρ := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_mass
        simpa [ENNReal.toReal_ofReal hρ.le] using h
      have hmul_le : 2 * ‖f‖ * (ν Lᶜ).toReal ≤ 2 * ‖f‖ * (2 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    -- Combine Terms 1, 2, 3 eventually:
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev₁
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev₂
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn₁ := hN₁ n ((le_max_left _ _).trans hn)
    have hn₂ := hN₂ n ((le_max_right _ _).trans hn)
    have hsub_n : {ω : Ω | δ < dist (ν_n n ω) (a.project (ν_n n ω))} ⊆
        {ω : Ω | ∃ (i : Fin J₁) (θ₁ : Θ) (_ : θ₁ ∈ P₁ i) (θ₂ : Θ) (_ : θ₂ ∈ P₁ i),
          δ / 2 < |ν_n n ω θ₁ - ν_n n ω θ₂|} := by
      intro ω hω
      change δ < dist (ν_n n ω) (a.project (ν_n n ω)) at hω
      rw [dist_eq_norm] at hω
      have hex_θ : ∃ θ : Θ, δ / 2 < |ν_n n ω θ - a.project (ν_n n ω) θ| := by
        by_contra hall
        push Not at hall
        have hle : ‖ν_n n ω - a.project (ν_n n ω)‖ ≤ δ / 2 := by
          apply lp.norm_le_of_forall_le (half_pos hδ).le
          intro θ
          simpa [Real.norm_eq_abs] using hall θ
        linarith
      obtain ⟨θ, hθ_gt⟩ := hex_θ
      have hθ₂ : a.rep (a.cell θ) ∈ P₁ (c₁ θ) := by
        rw [← ha_c₁ θ]
        exact hc₁_mem _
      exact ⟨c₁ θ, θ, hc₁_mem θ, a.rep (a.cell θ), hθ₂, hθ_gt⟩
    have hstar_lt : ((μ n).outerMeasureStar
        {ω : Ω | δ < dist (ν_n n ω) (a.project (ν_n n ω))}).toReal ≤ 2 * ρ := by
      have hlt := (outerMeasureStar_mono_local (μ n) hsub_n).trans_lt hn₁
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ρ)] at hr
      exact hr
    have hterm1 : |((outerExpectation (μ n)
          (fun ω => ENNReal.ofReal (f (ν_n n ω) + ‖f‖))).toReal - ‖f‖) -
        ((outerExpectation (μ n)
          (fun ω => ENNReal.ofReal (f (a.project (ν_n n ω)) + ‖f‖))).toReal - ‖f‖)| < ε / 3 := by
      have hmod := abs_outerReadout_diff_le_of_modulus_local (μ n) f (ν_n n)
        (fun ω => a.project (ν_n n ω)) (δ := δ) (η := (K : ℝ) * δ) (by positivity)
        (fun ω hω => hK_lip.dist_le_mul_of_le hω)
      have heq_sub : ((outerExpectation (μ n)
            (fun ω => ENNReal.ofReal (f (ν_n n ω) + ‖f‖))).toReal - ‖f‖) -
          ((outerExpectation (μ n)
            (fun ω => ENNReal.ofReal (f (a.project (ν_n n ω)) + ‖f‖))).toReal - ‖f‖) =
          (outerExpectation (μ n)
            (fun ω => ENNReal.ofReal (f (ν_n n ω) + ‖f‖))).toReal -
          (outerExpectation (μ n)
            (fun ω => ENNReal.ofReal (f (a.project (ν_n n ω)) + ‖f‖))).toReal := by ring
      rw [heq_sub]
      have hmul_le : 2 * ‖f‖ * ((μ n).outerMeasureStar
          {ω | δ < dist (ν_n n ω) (a.project (ν_n n ω))}).toReal ≤
          2 * ‖f‖ * (2 * ρ) :=
        mul_le_mul_of_nonneg_left hstar_lt (by positivity)
      linarith
    rw [Real.dist_eq]
    have htri := abs_sub_le
      ((outerExpectation (μ n) (fun ω => ENNReal.ofReal (f (ν_n n ω) + ‖f‖))).toReal - ‖f‖)
      ((outerExpectation (μ n)
        (fun ω => ENNReal.ofReal (f (a.project (ν_n n ω)) + ‖f‖))).toReal - ‖f‖)
      (∫ z, f z ∂ν)
    have htri2 := abs_sub_le
      ((outerExpectation (μ n)
        (fun ω => ENNReal.ofReal (f (a.project (ν_n n ω)) + ‖f‖))).toReal - ‖f‖)
      (∫ z, f (a.project z) ∂ν)
      (∫ z, f z ∂ν)
    linarith

/-- PSE Theorem 18.3 (uniqueness of tight Borel probability measures on `ℓ^∞(Θ)` from finite marginals).
Two tight Borel probability measures `ν` and `κ` on `LinfT Θ` with identical finite-dimensional
coordinate pushforwards are equal. -/
theorem tightMeasure_eq_of_finiteMarginals_linfT
    {Θ : Type*} {ν κ : Measure (LinfT Θ)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (hν_tight : IsTightMeasureSet ({ν} : Set (Measure (LinfT Θ))))
    (hκ_tight : IsTightMeasureSet ({κ} : Set (Measure (LinfT Θ))))
    (hfdd : ∀ {m : ℕ} (θ : Fin m → Θ),
      ν.map (finiteCoordinateProjection θ) = κ.map (finiteCoordinateProjection θ)) :
    ν = κ := by
  let μ₀ : ℕ → Measure (LinfT Θ) := fun _ => ν
  let X₀ : ℕ → LinfT Θ → LinfT Θ := fun _ => id
  have hmeas : ∀ n : ℕ, Measurable (X₀ n) := fun _ => measurable_id
  have hweak_ν : WeakConverges (fun n => (μ₀ n).map (X₀ n)) ν := by
    intro f
    simp_rw [μ₀, X₀, Measure.map_id]
    exact tendsto_const_nhds
  have hwc_ν : WeakConvergesOuter μ₀ X₀ ν :=
    (weakConvergesOuter_of_measurable hmeas).mpr hweak_ν
  obtain ⟨hfdd_ν, hpart_ν⟩ := (theorem_18_3 μ₀ X₀ ν hν_tight).mp hwc_ν
  have hfdd_κ : FDDConvergesOuter μ₀ X₀ κ := by
    intro m θ
    rw [← hfdd θ]
    exact hfdd_ν θ
  have hwc_κ : WeakConvergesOuter μ₀ X₀ κ :=
    (theorem_18_3 μ₀ X₀ κ hκ_tight).mpr ⟨hfdd_κ, hpart_ν⟩
  have hweak_κ : WeakConverges (fun n => (μ₀ n).map (X₀ n)) κ :=
    (weakConvergesOuter_of_measurable hmeas).mp hwc_κ
  exact WeakConverges.unique hweak_ν hweak_κ

/-- PSE Theorem 18.3 (`PartitionAEC` variant).
Restatement of `theorem_18_3` directly against `StatLean`'s `PartitionAEC`. -/
theorem theorem_18_3_partitionAEC
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν_n : ℕ → Ω → LinfT Θ)
    (ν : Measure (LinfT Θ)) [IsProbabilityMeasure ν]
    (hν_tight : IsTightMeasureSet ({ν} : Set (Measure (LinfT Θ)))) :
    WeakConvergesOuter μ ν_n ν ↔
      FDDConvergesOuter μ ν_n ν ∧ PartitionAEC μ ν_n := by
  rw [theorem_18_3 μ ν_n ν hν_tight, partitionAEC_iff_partitionAsymptoticallyEquicontinuous]

/-- PSE Theorem 18.3 (centered Gaussian `FDDConverges` + `PartitionAEC` specialization).
When `ν` is a tight centered Gaussian law on `LinfT Θ` with covariance kernel `C` and each
coordinate `ω ↦ ν_n n ω θ` is `(μ n)`-a.e. measurable, outer weak convergence `ν_n ⇝ₒ ν` is
equivalent to `FDDConverges μ ν_n C ∧ PartitionAEC μ ν_n`. -/
theorem theorem_18_3_gaussian
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν_n : ℕ → Ω → LinfT Θ)
    (hcoord_aem : ∀ (n : ℕ) (θ : Θ), AEMeasurable (fun ω => ν_n n ω θ) (μ n))
    (C : Θ → Θ → ℝ)
    (ν : Measure (LinfT Θ))
    (hν : TightCenteredGaussianLaw C ν) :
    WeakConvergesOuter μ ν_n ν ↔ FDDConverges μ ν_n C ∧ PartitionAEC μ ν_n := by
  let _ : IsProbabilityMeasure ν := hν.prob
  rw [theorem_18_3_partitionAEC μ ν_n ν hν.tight]
  refine and_congr_left fun _ => ?_
  constructor
  · intro hfdd m θ
    let Y : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω => finiteCoordinateProjection θ (ν_n n ω)
    have hY_aem : ∀ n, AEMeasurable (Y n) (μ n) := by
      intro n
      have hpi : AEMeasurable (fun ω (i : Fin m) => ν_n n ω (θ i)) (μ n) :=
        aemeasurable_pi_iff.mpr fun i => hcoord_aem n (θ i)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.continuous.measurable.comp_aemeasurable hpi
    let Ym : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n => (hY_aem n).mk (Y n)
    have hYm_meas : ∀ n, Measurable (Ym n) := fun n => (hY_aem n).measurable_mk
    have hwc_Y : WeakConvergesOuter μ Y (multivariateGaussian 0 (finiteCovariance C θ)) := by
      rw [← hν.finiteLaw θ]
      exact hfdd θ
    have hwc_Ym : WeakConvergesOuter μ Ym (multivariateGaussian 0 (finiteCovariance C θ)) := by
      intro f
      have hcongr : ∀ n, outerExpectation (μ n) (fun ω => ENNReal.ofReal (f (Ym n ω) + ‖f‖)) =
          outerExpectation (μ n) (fun ω => ENNReal.ofReal (f (Y n ω) + ‖f‖)) := fun n =>
        outerExpectation_congr_ae ((hY_aem n).ae_eq_mk.symm.fun_comp
          fun y => ENNReal.ofReal (f y + ‖f‖))
      simpa only [hcongr] using hwc_Y f
    have hweak : WeakConverges (fun n => (μ n).map (Y n))
        (multivariateGaussian 0 (finiteCovariance C θ)) := by
      have hw := (weakConvergesOuter_of_measurable hYm_meas).mp hwc_Ym
      intro f
      have hmap : ∀ n, (μ n).map (Y n) = (μ n).map (Ym n) :=
        fun n => Measure.map_congr (hY_aem n).ae_eq_mk
      simpa only [hmap] using hw f
    refine
      { forall_aemeasurable := hY_aem
        aemeasurable_limit := measurable_id.aemeasurable
        tendsto := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_ }
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using hweak f
  · intro hfdd m θ
    rw [hν.finiteLaw θ]
    have htid := hfdd θ
    let Ym : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
      fun n => (htid.forall_aemeasurable n).mk (fun ξ => finiteCoordinateProjection θ (ν_n n ξ))
    have hYm_meas : ∀ n, Measurable (Ym n) := fun n => (htid.forall_aemeasurable n).measurable_mk
    have hweak_Ym : WeakConverges (fun n => (μ n).map (Ym n))
        (multivariateGaussian 0 (finiteCovariance C θ)) := by
      intro f
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htid.tendsto) f
      have hmap : ∀ n,
          (μ n).map (fun ξ => finiteCoordinateProjection θ (ν_n n ξ)) = (μ n).map (Ym n) :=
        fun n => Measure.map_congr (htid.forall_aemeasurable n).ae_eq_mk
      simp_rw [ProbabilityMeasure.coe_mk, Measure.map_id, hmap] at h
      exact h
    have hwc_Ym := (weakConvergesOuter_of_measurable hYm_meas).mpr hweak_Ym
    intro f
    have hcongr : ∀ n,
        outerExpectation (μ n)
          (fun ω => ENNReal.ofReal (f (finiteCoordinateProjection θ (ν_n n ω)) + ‖f‖)) =
        outerExpectation (μ n) (fun ω => ENNReal.ofReal (f (Ym n ω) + ‖f‖)) := fun n =>
      outerExpectation_congr_ae ((htid.forall_aemeasurable n).ae_eq_mk.fun_comp
        fun y => ENNReal.ofReal (f y + ‖f‖))
    simp_rw [hcongr]
    exact hwc_Ym f

/-- PSE Theorem 18.3.
Totally-bounded-semimetric form (2b) of condition 2 implies the partition form (2a): if
`(Θ, d)` is totally bounded and `ν_n` is asymptotically `d`-equicontinuous in outer
probability, then `PartitionAsymptoticallyEquicontinuous μ ν_n`. -/
theorem theorem_18_3_partitionAEC_of_totallyBounded
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (μ : ℕ → Measure Ω) (ν_n : ℕ → Ω → LinfT Θ)
    (hTB : TotallyBounded (Set.univ : Set Θ))
    (hAEC : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun n => (μ n).outerMeasureStar
        {ω | ∃ θ₁ θ₂ : Θ, dist θ₁ θ₂ < δ ∧ ε < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop
        ≤ ENNReal.ofReal η) :
    PartitionAsymptoticallyEquicontinuous μ ν_n := by
  classical
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := hAEC ε η hε hη
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hTB (δ / 2) (by positivity)
  let T : Finset Θ := ht_fin.toFinset
  let c : Fin T.card → Θ := fun j => (T.equivFin.symm j).1
  let B : Fin T.card → Set Θ := fun j => Metric.ball (c j) (δ / 2)
  refine ⟨T.card, disjointed B, ?_, disjoint_disjointed B, ?_⟩
  · rw [iUnion_disjointed]
    refine Set.eq_univ_of_forall fun θ => ?_
    obtain ⟨y, hy_t, hθy⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ θ))
    have hyT : y ∈ T := ht_fin.mem_toFinset.mpr hy_t
    refine Set.mem_iUnion.mpr ⟨T.equivFin ⟨y, hyT⟩, ?_⟩
    simp only [B, c, Equiv.symm_apply_apply]
    exact hθy
  · refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_)) hlim
    rw [partitionOscillation_event_eq (disjointed B) (ν_n n) hε]
    apply outerMeasureStar_mono_local (μ n)
    rintro ω ⟨j, θ₁, h₁, θ₂, h₂, hlt⟩
    have h₁' : θ₁ ∈ B j := disjointed_subset B j h₁
    have h₂' : θ₂ ∈ B j := disjointed_subset B j h₂
    have hd₁ : dist θ₁ (c j) < δ / 2 := h₁'
    have hd₂ : dist θ₂ (c j) < δ / 2 := h₂'
    refine ⟨θ₁, θ₂, ?_, hlt⟩
    calc dist θ₁ θ₂ ≤ dist θ₁ (c j) + dist θ₂ (c j) := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hd₁ hd₂
      _ = δ := add_halves δ

/-- PSE Theorem 18.3.
Sufficiency with the totally-bounded-semimetric form of condition 2: finite-dimensional
convergence plus asymptotic `d`-equicontinuity in outer probability on a totally bounded
`(Θ, d)` give `ν_n ⇝ ν` in `ℓ^∞(Θ)` for any tight Borel limit law `ν`. -/
theorem theorem_18_3_of_totallyBounded
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν_n : ℕ → Ω → LinfT Θ)
    (ν : Measure (LinfT Θ)) [IsProbabilityMeasure ν]
    (hν_tight : IsTightMeasureSet ({ν} : Set (Measure (LinfT Θ))))
    (hfdd : FDDConvergesOuter μ ν_n ν)
    (hTB : TotallyBounded (Set.univ : Set Θ))
    (hAEC : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun n => (μ n).outerMeasureStar
        {ω | ∃ θ₁ θ₂ : Θ, dist θ₁ θ₂ < δ ∧ ε < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop
        ≤ ENNReal.ofReal η) :
    WeakConvergesOuter μ ν_n ν :=
  (theorem_18_3 μ ν_n ν hν_tight).mpr
    ⟨hfdd, theorem_18_3_partitionAEC_of_totallyBounded μ ν_n hTB hAEC⟩

/-- PSE Theorem 18.3 (helper for the converse (2a) ⇒ (2b)).
Monotonicity of the outer probability `P^*` under set inclusion. -/
private theorem ch18_1_outerMeasureStar_mono {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB : A ⊆ B) :
    μ.outerMeasureStar A ≤ μ.outerMeasureStar B :=
  outerExpectation_mono (Set.indicator_le_indicator_of_subset hAB fun _ => zero_le)

/-- PSE Theorem 18.3.
Converse direction: partition asymptotic equicontinuity yields a
semimetric `d` on `Θ` (the partition semimetric `d(s,t) = sup_k 2^{-k} 1{s, t in different
cells of 𝒫_k}`, with `𝒫_k` the partition for `ε = η = 2^{-k}`) under which `Θ` is totally bounded
and `ν_n` is asymptotically `d`-equicontinuous in outer probability. -/
theorem theorem_18_3_totallyBounded_of_partitionAEC
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν_n : ℕ → Ω → LinfT Θ)
    (h : PartitionAsymptoticallyEquicontinuous μ ν_n) :
    ∃ d : Θ → Θ → ℝ,
      (∀ θ, d θ θ = 0) ∧ (∀ θ₁ θ₂, d θ₁ θ₂ = d θ₂ θ₁) ∧
      (∀ θ₁ θ₂ θ₃, d θ₁ θ₃ ≤ d θ₁ θ₂ + d θ₂ θ₃) ∧
      (∀ r : ℝ, 0 < r → ∃ t : Set Θ, t.Finite ∧ ∀ θ, ∃ y ∈ t, d θ y < r) ∧
      (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
        limsup (fun n => (μ n).outerMeasureStar
          {ω | ∃ θ₁ θ₂ : Θ, d θ₁ θ₂ < δ ∧ ε < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop
          ≤ ENNReal.ofReal η) := by
  classical
  choose J P hcov _hdisj hlim using fun k : ℕ =>
    h ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ k) (by positivity) (by positivity)
  have hmem : ∀ (k : ℕ) (θ : Θ), ∃ j, θ ∈ P k j := fun k θ => by
    have hθ : θ ∈ ⋃ j, P k j := by rw [hcov k]; exact Set.mem_univ θ
    exact Set.mem_iUnion.mp hθ
  choose c hc using hmem
  let a : ℕ → Θ → Θ → ℝ := fun k s t => if c k s = c k t then 0 else (1 / 2 : ℝ) ^ k
  have ha_nn : ∀ k s t, 0 ≤ a k s t := fun k s t => by
    simp only [a]; split_ifs <;> positivity
  have ha_le : ∀ k s t, a k s t ≤ (1 / 2 : ℝ) ^ k := fun k s t => by
    simp only [a]; split_ifs
    · positivity
    · exact le_rfl
  have hbdd : ∀ s t, BddAbove (Set.range fun k => a k s t) := fun s t =>
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      exact (ha_le k s t).trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  let d : Θ → Θ → ℝ := fun s t => ⨆ k, a k s t
  have hd_nn : ∀ s t, 0 ≤ d s t := fun s t => Real.iSup_nonneg fun k => ha_nn k s t
  have hd_ge : ∀ k s t, a k s t ≤ d s t := fun k s t => le_ciSup (hbdd s t) k
  have hd_sep : ∀ k s t, d s t < (1 / 2 : ℝ) ^ k → c k s = c k t := by
    intro k s t hlt
    by_contra hne
    have hak : a k s t = (1 / 2 : ℝ) ^ k := by simp [a, hne]
    linarith [hd_ge k s t]
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    simp [d, a]
  · intro s t
    simp only [d, a, eq_comm]
  · intro s t u
    refine ciSup_le fun k => ?_
    by_cases hsu : c k s = c k u
    · have h0 : a k s u = 0 := by simp [a, hsu]
      rw [h0]
      exact add_nonneg (hd_nn s t) (hd_nn t u)
    · by_cases hst : c k s = c k t
      · have htu : c k t ≠ c k u := fun h => hsu (hst.trans h)
        have h1 : a k s u = a k t u := by simp [a, hsu, htu]
        rw [h1]
        linarith [hd_ge k t u, hd_nn s t]
      · have h1 : a k s u = a k s t := by simp [a, hsu, hst]
        rw [h1]
        linarith [hd_ge k s t, hd_nn t u]
  · intro r hr
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    let F : Θ → ((k : Fin m) → Fin (J k)) := fun θ k => c k θ
    let rep : Set.range F → Θ := fun v => Classical.choose v.2
    have hrep : ∀ v, F (rep v) = v.1 := fun v => Classical.choose_spec v.2
    refine ⟨Set.range rep, Set.finite_range rep, fun θ =>
      ⟨rep ⟨F θ, θ, rfl⟩, ⟨_, rfl⟩, ?_⟩⟩
    have hF : F (rep ⟨F θ, θ, rfl⟩) = F θ := hrep _
    refine lt_of_le_of_lt (ciSup_le fun k => ?_) hm
    by_cases hk : k < m
    · have hck : c k (rep ⟨F θ, θ, rfl⟩) = c k θ := congrFun hF ⟨k, hk⟩
      have h0 : a k θ (rep ⟨F θ, θ, rfl⟩) = 0 := by simp [a, hck.symm]
      rw [h0]
      positivity
    · exact (ha_le k _ _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hk))
  · intro ε η hε hη
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hε hη) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(1 / 2 : ℝ) ^ k, by positivity,
      le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_))
        ((hlim k).trans (ENNReal.ofReal_le_ofReal (hk.le.trans (min_le_right _ _))))⟩
    rw [partitionOscillation_event_eq (P k) (ν_n n) (by positivity : (0 : ℝ) < (1 / 2) ^ k)]
    apply ch18_1_outerMeasureStar_mono (μ n)
    rintro ω ⟨θ₁, θ₂, hd, hlt⟩
    have hcell : c k θ₁ = c k θ₂ := hd_sep k θ₁ θ₂ hd
    have h₂ : θ₂ ∈ P k (c k θ₁) := by rw [hcell]; exact hc k θ₂
    exact ⟨c k θ₁, θ₁, hc k θ₁, θ₂, h₂, (hk.trans_le (min_le_left _ _)).trans hlt⟩

/-- PSE Theorem 18.3.
Equivalence of the two equicontinuity conditions: partition asymptotic equicontinuity holds iff
some semimetric `d` (a function with `d θ θ = 0`, symmetry and the triangle inequality) makes `Θ`
totally bounded and
`ν_n` asymptotically `d`-equicontinuous in outer probability. -/
theorem theorem_18_3_partitionAEC_iff_totallyBounded
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν_n : ℕ → Ω → LinfT Θ) :
    PartitionAsymptoticallyEquicontinuous μ ν_n ↔
    ∃ d : Θ → Θ → ℝ,
      (∀ θ, d θ θ = 0) ∧ (∀ θ₁ θ₂, d θ₁ θ₂ = d θ₂ θ₁) ∧
      (∀ θ₁ θ₂ θ₃, d θ₁ θ₃ ≤ d θ₁ θ₂ + d θ₂ θ₃) ∧
      (∀ r : ℝ, 0 < r → ∃ t : Set Θ, t.Finite ∧ ∀ θ, ∃ y ∈ t, d θ y < r) ∧
      (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
        limsup (fun n => (μ n).outerMeasureStar
          {ω | ∃ θ₁ θ₂ : Θ, d θ₁ θ₂ < δ ∧ ε < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop
          ≤ ENNReal.ofReal η) := by
  refine ⟨theorem_18_3_totallyBounded_of_partitionAEC μ ν_n, ?_⟩
  rintro ⟨d, hself, hcomm, htri, hTB, hAEC⟩
  let _ : PseudoMetricSpace Θ :=
    { dist := d, dist_self := hself, dist_comm := hcomm, dist_triangle := htri }
  refine theorem_18_3_partitionAEC_of_totallyBounded μ ν_n ?_ hAEC
  refine Metric.totallyBounded_iff.mpr fun r hr => ?_
  obtain ⟨t, ht, hcov⟩ := hTB r hr
  refine ⟨t, ht, fun θ _ => ?_⟩
  obtain ⟨y, hy, hdy⟩ := hcov θ
  exact Set.mem_iUnion₂.mpr ⟨y, hy, hdy⟩

/-- PSE Theorem 18.3.
Full characterization with the totally-bounded-semimetric form (2b) of condition 2: for any tight
Borel limit law `ν`, `ν_n ⇝ ν` in `ℓ^∞(Θ)` iff finite-dimensional convergence holds and some
semimetric `d` makes `Θ` totally bounded with `ν_n` asymptotically `d`-equicontinuous in outer
probability. -/
theorem theorem_18_3_iff_totallyBounded
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν_n : ℕ → Ω → LinfT Θ)
    (ν : Measure (LinfT Θ)) [IsProbabilityMeasure ν]
    (hν_tight : IsTightMeasureSet ({ν} : Set (Measure (LinfT Θ)))) :
    WeakConvergesOuter μ ν_n ν ↔
      FDDConvergesOuter μ ν_n ν ∧
      ∃ d : Θ → Θ → ℝ,
        (∀ θ, d θ θ = 0) ∧ (∀ θ₁ θ₂, d θ₁ θ₂ = d θ₂ θ₁) ∧
        (∀ θ₁ θ₂ θ₃, d θ₁ θ₃ ≤ d θ₁ θ₂ + d θ₂ θ₃) ∧
        (∀ r : ℝ, 0 < r → ∃ t : Set Θ, t.Finite ∧ ∀ θ, ∃ y ∈ t, d θ y < r) ∧
        (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
          limsup (fun n => (μ n).outerMeasureStar
            {ω | ∃ θ₁ θ₂ : Θ, d θ₁ θ₂ < δ ∧ ε < |ν_n n ω θ₁ - ν_n n ω θ₂|}) atTop
            ≤ ENNReal.ofReal η) := by
  rw [theorem_18_3 μ ν_n ν hν_tight, theorem_18_3_partitionAEC_iff_totallyBounded]

end Hansen_PSE.Ch18
