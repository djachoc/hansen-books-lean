import Hansen_METRICS.Ch10.BootstrapModes
import Hansen_METRICS.Ch10.JackknifeAndBootstrapCore
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Ch09.HermiteAndCornishFisher
import Hansen_PSE.Common.StochasticOrder
import StatLean.HypothesisTesting.Bootstrap.Consistency

/-!
Bootstrap interval coverage and refinements (ECON Theorems 10.13-10.15, Results 10.16-10.20).

(1) Exact finite-sample coverage of the percentile, BC and `BC_a` intervals under an exact pivot
  (Results 10.16-10.18), and transformation equivariance of the BC and `BC_a` intervals.
(2) Asymptotic coverage of the percentile (Theorem 10.13), BC (Result 10.17) and percentile-t
  (Theorem 10.14) intervals, with a general continuous limit law `ξ`, ideal bootstrap quantiles,
  and the bootstrap world given by Markov kernels (`Hansen_METRICS.Ch10.BootstrapModes`).
(3) The bootstrap t-ratio normal limit (Result 10.19) via a conditional Slutsky lemma.
(4) Edgeworth-based refinements (Theorem 10.15, Result 10.20) with the expansions taken as
  hypotheses.

Quantiles are generalized inverses `cdfQuantile ν p = inf {x | p ≤ F_ν(x)}`.
-/
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open AsymptoticStatistics.EmpiricalProcess (cdfQuantile cdfQuantile_spec)

namespace Hansen_METRICS.Ch10

/-! ### Quantile and distribution-function helpers -/

/-- ECON Result (10.16 finite-sample percentile coverage).
With no atom at `x`, the open and closed half-lines carry the same mass: `μ((-∞, x)) = F(x)`. -/
theorem measureReal_Iio_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ}
    (hx : μ {x} = 0) : μ.real (Iio x) = cdf μ x := by
  have hd : Disjoint (Iio x) ({x} : Set ℝ) := by simp
  rw [cdf_eq_real, ← Iio_union_right, measureReal_union hd (measurableSet_singleton x),
    measureReal_def μ {x}, hx, ENNReal.toReal_zero, add_zero]

/-- ECON Result (10.16 finite-sample percentile coverage).
At a level `p ∈ (0,1)` whose generalized-inverse quantile carries no atom, the distribution
function attains the level exactly: `F(F⁻¹(p)) = p`. -/
theorem cdf_cdfQuantile_of_measure_singleton (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hatom : μ {cdfQuantile μ p} = 0) :
    cdf μ (cdfQuantile μ p) = p := by
  obtain ⟨h1, h2⟩ := cdfQuantile_spec μ hp0 hp1
  refine le_antisymm ?_ h1
  rw [← measureReal_Iio_eq_cdf μ hatom]
  exact h2

/-- ECON Result (10.16 finite-sample percentile coverage).
Reflection identity for a law symmetric about zero: if `μ` is invariant under `u ↦ -u` and has no
atom at `x`, then `F(-x) = 1 - F(x)`. -/
theorem cdf_neg_eq_one_sub_of_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun u => -u) = μ) {x : ℝ} (hx : μ {x} = 0) :
    cdf μ (-x) = 1 - cdf μ x := by
  have hneg : μ.real (Iic (-x)) = μ.real (Ioi x) := by
    conv_lhs => rw [← hsymm]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    have hpre : (fun u : ℝ => -u) ⁻¹' Iic (-x) = Ici x := by
      ext u; simp
    have hIci : Ici x = {x} ∪ Ioi x := by
      ext u; simp [le_iff_eq_or_lt]
    rw [hpre, hIci, measureReal_union (by simp) measurableSet_Ioi, measureReal_def μ {x}, hx,
      ENNReal.toReal_zero, zero_add]
  have htot : μ.real (Iic x) + μ.real (Ioi x) = 1 := by
    rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
      probReal_univ]
  rw [cdf_eq_real, cdf_eq_real, hneg]
  linarith

/-- ECON Result (10.16 finite-sample percentile coverage).
Mass of a closed interval under a law with no atom at the left endpoint:
`μ([a, b]) = F(b) - F(a)` for `a ≤ b`. -/
theorem measureReal_Icc_eq_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (hab : a ≤ b) (ha : μ {a} = 0) :
    μ.real (Icc a b) = cdf μ b - cdf μ a := by
  have hIio : μ.real (Iio a) = cdf μ a := measureReal_Iio_eq_cdf μ ha
  have hdisj : Disjoint (Iio a) (Icc a b) :=
    Set.disjoint_left.mpr fun _ hx hx' => absurd hx'.1 (not_le.mpr hx)
  rw [cdf_eq_real μ b, ← Iio_union_Icc_eq_Iic hab, measureReal_union hdisj measurableSet_Icc, hIio]
  ring

/-- ECON Result (10.17 exact BC coverage).
If the distribution function is strictly smaller to the left of `y`, the generalized inverse
recovers `y` from its level: `F⁻¹(F(y)) = y`. -/
theorem cdfQuantile_cdf_of_lt (μ : Measure ℝ) {y : ℝ} (hy : ∀ y' < y, cdf μ y' < cdf μ y) :
    cdfQuantile μ (cdf μ y) = y := by
  have hleast : IsLeast {x : ℝ | cdf μ y ≤ cdf μ x} y := by
    refine ⟨le_refl (cdf μ y), fun x hx => ?_⟩
    by_contra h
    push Not at h
    exact absurd hx (not_le.mpr (hy x h))
  exact hleast.csInf_eq

/-- ECON Result (10.16 finite-sample percentile coverage).
Generalized-inverse quantiles are monotone in the level on `(0,1)`. -/
theorem cdfQuantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {u v : ℝ} (hu0 : 0 < u)
    (huv : u ≤ v) (hv1 : v < 1) : cdfQuantile μ u ≤ cdfQuantile μ v := by
  have hne : {x : ℝ | v ≤ cdf μ x}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hv1)).exists
    exact ⟨x, le_of_lt hx⟩
  have hbdd : BddBelow {x : ℝ | u ≤ cdf μ x} := by
    obtain ⟨b, hb⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu0))
    refine ⟨b, fun y hy => ?_⟩
    by_contra h
    push Not at h
    exact absurd hy (not_le.mpr ((monotone_cdf μ h.le).trans_lt (hb b le_rfl)))
  exact csInf_le_csInf hbdd hne fun x hx => le_trans huv hx

/-- ECON Result (10.16 finite-sample percentile coverage).
Quantile equivariance under a strictly increasing continuous map (a restatement of the first
part of `result_10_8_transformation_respecting_percentile_interval`). -/
theorem cdfQuantile_map_of_strictMono (ν : Measure ℝ) [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hg : StrictMono g) (hgc : Continuous g) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cdfQuantile (ν.map g) p = g (cdfQuantile ν p) :=
  (result_10_8_transformation_respecting_percentile_interval.1 ν hg hgc).1 hp0 hp1

/-- ECON Result (10.17 BC transformation equivariance).
A strictly increasing continuous map sends closed intervals onto closed intervals. -/
theorem image_Icc_of_strictMono {m : ℝ → ℝ} (hm : StrictMono m) (hmc : Continuous m) (a b : ℝ) :
    m '' Icc a b = Icc (m a) (m b) := by
  rcases le_or_gt a b with hab | hba
  · ext y
    constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      exact ⟨hm.monotone hax, hm.monotone hxb⟩
    · intro hy
      obtain ⟨x, hx_mem, hmx⟩ := intermediate_value_Icc hab hmc.continuousOn hy
      exact ⟨x, hx_mem, hmx⟩
  · rw [Icc_eq_empty (not_le.mpr hba), Icc_eq_empty (not_le.mpr (hm hba)), image_empty]

/-- ECON Result (10.17 BC transformation equivariance).
The bootstrap distribution function is invariant under a strictly increasing transformation:
`P*(m(θ̂*) ≤ m(t)) = P*(θ̂* ≤ t)`. -/
theorem cdf_map_apply_of_strictMono (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℝ → ℝ}
    (hm : StrictMono m) (hmc : Continuous m) (t : ℝ) : cdf (ν.map m) (m t) = cdf ν t := by
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hmc.measurable measurableSet_Iic]
  congr 1
  ext z
  simp [hm.le_iff_le]

/-! ### Standard normal helpers -/

/-- ECON Result (10.17 exact BC coverage).
The standard normal law has no atoms. -/
theorem stdGaussian_measure_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  exact measure_singleton x

/-- ECON Result (10.17 exact BC coverage).
The standard normal law is symmetric about zero. -/
theorem stdGaussian_map_neg : (gaussianReal 0 1).map (fun u : ℝ => -u) = gaussianReal 0 1 := by
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

/-- ECON Result (10.17 exact BC coverage).
The standard normal distribution function `Φ` is strictly increasing. -/
theorem strictMono_cdf_stdGaussian : StrictMono (cdf (gaussianReal 0 1)) := by
  have h := StatLean.HypothesisTesting.strictMono_normalCDF 0 (v := 1) one_ne_zero
  have heq : StatLean.HypothesisTesting.normalCDF 0 1 = cdf (gaussianReal 0 1) := by
    funext x
    simp [StatLean.HypothesisTesting.normalCDF, cdf_eq_real, measureReal_def]
  rwa [heq] at h

/-- ECON Result (10.17 exact BC coverage).
`0 < Φ(x)`. -/
theorem cdf_stdGaussian_pos (x : ℝ) : 0 < cdf (gaussianReal 0 1) x :=
  Hansen_PSE.Ch05.stdNormalCDF_pos x

/-- ECON Result (10.17 exact BC coverage).
`Φ(x) < 1`. -/
theorem cdf_stdGaussian_lt_one (x : ℝ) : cdf (gaussianReal 0 1) x < 1 :=
  Hansen_PSE.Ch05.stdNormalCDF_lt_one x


/-- ECON Result (10.17 exact BC coverage).
`Φ⁻¹(Φ(y)) = y` for the standard normal law. -/
theorem cdfQuantile_stdGaussian_cdf (y : ℝ) :
    cdfQuantile (gaussianReal 0 1) (cdf (gaussianReal 0 1) y) = y :=
  cdfQuantile_cdf_of_lt _ fun _ hy' => strictMono_cdf_stdGaussian hy'

/-- ECON Result (10.17 exact BC coverage).
`Φ(Φ⁻¹(p)) = p` for `p ∈ (0,1)`. -/
theorem cdf_stdGaussian_cdfQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) p) = p :=
  cdf_cdfQuantile_of_measure_singleton _ hp0 hp1 (stdGaussian_measure_singleton _)

/-! ### Interval constructions (ideal bootstrap, `B = ∞`) -/

/-- ECON Result (10.16 finite-sample percentile coverage).
Efron's percentile interval `C^pc = [q*_{α/2}, q*_{1-α/2}]` (Definition 10.8), built from the
bootstrap law `ν` of `θ̂*` with generalized-inverse quantiles `q*_p = cdfQuantile ν p`. -/
def percentileInterval (ν : Measure ℝ) (α : ℝ) : Set ℝ :=
  Icc (cdfQuantile ν (α / 2)) (cdfQuantile ν (1 - α / 2))

/-- ECON Result (10.17 exact BC coverage).
Ideal bootstrap median-bias probability `p* = P*(θ̂* ≤ θ̂)` ((10.22) with `B = ∞`). -/
def bootPStar (ν : Measure ℝ) (θhat : ℝ) : ℝ :=
  ν.real (Iic θhat)

/-- ECON Result (10.17 exact BC coverage).
Bias-corrected level (10.24) relative to a reference law `H` with distribution function `F`:
`x(β) = F(z_β + 2 z₀)` with `z_β = F⁻¹(β)`. The book takes `H = N(0,1)`. -/
def bcLevel (H : Measure ℝ) (z0 β : ℝ) : ℝ :=
  cdf H (cdfQuantile H β + 2 * z0)

/-- ECON Result (10.17 exact BC coverage).
The bias-corrected percentile interval (10.25) `[q*_{x(α/2)}, q*_{x(1-α/2)}]`, with the bias
correction estimated by (10.23), `ẑ₀ = F⁻¹(p*)`. -/
def bcInterval (H ν : Measure ℝ) (θhat α : ℝ) : Set ℝ :=
  Icc (cdfQuantile ν (bcLevel H (cdfQuantile H (bootPStar ν θhat)) (α / 2)))
    (cdfQuantile ν (bcLevel H (cdfQuantile H (bootPStar ν θhat)) (1 - α / 2)))

/-- ECON Result (10.18 exact accelerated interval coverage).
Accelerated bias-corrected level (Definition 10.18) relative to a reference law `H`:
`x(β) = F(z₀ + (z_β + z₀) / (1 - a (z_β + z₀)))` with `z_β = F⁻¹(β)`. -/
def bcaLevel (H : Measure ℝ) (a z0 β : ℝ) : ℝ :=
  cdf H (z0 + (cdfQuantile H β + z0) / (1 - a * (cdfQuantile H β + z0)))

/-- ECON Result (10.18 exact accelerated interval coverage).
The `BC_a` percentile interval `[q*_{x(α/2)}, q*_{x(1-α/2)}]` with acceleration `a` and the bias
correction estimated by (10.23), `ẑ₀ = F⁻¹(p*)`. -/
def bcaInterval (H ν : Measure ℝ) (θhat a α : ℝ) : Set ℝ :=
  Icc (cdfQuantile ν (bcaLevel H a (cdfQuantile H (bootPStar ν θhat)) (α / 2)))
    (cdfQuantile ν (bcaLevel H a (cdfQuantile H (bootPStar ν θhat)) (1 - α / 2)))

/-- ECON Result (10.18 exact accelerated interval coverage).
With zero acceleration the `BC_a` level is the BC level: `x_{a=0}(β) = F(z_β + 2 z₀)`. -/
theorem bcaLevel_zero (H : Measure ℝ) (z0 β : ℝ) : bcaLevel H 0 z0 β = bcLevel H z0 β := by
  unfold bcaLevel bcLevel
  congr 1
  ring

/-- ECON Result (10.18 exact accelerated interval coverage).
With zero acceleration the `BC_a` interval is the BC interval. -/
theorem bcaInterval_zero (H ν : Measure ℝ) (θhat α : ℝ) :
    bcaInterval H ν θhat 0 α = bcInterval H ν θhat α := by
  simp only [bcaInterval, bcInterval, bcaLevel_zero]

/-- ECON Result (10.18 exact accelerated interval coverage).
`y` is a strict interior point of the reference law `H`: `0 < F(y) < 1` and `F` is strictly
smaller to the left of `y`, so that `F⁻¹(F(y)) = y`. Every point is such a point for `N(0,1)`. -/
def IsStrictInteriorPoint (H : Measure ℝ) (y : ℝ) : Prop :=
  0 < cdf H y ∧ cdf H y < 1 ∧ ∀ y' < y, cdf H y' < cdf H y

/-- ECON Result (10.17 exact BC coverage).
Every real number is a strict interior point of `N(0,1)`. -/
theorem isStrictInteriorPoint_stdGaussian (y : ℝ) : IsStrictInteriorPoint (gaussianReal 0 1) y :=
  ⟨cdf_stdGaussian_pos y, cdf_stdGaussian_lt_one y, fun _ hy' => strictMono_cdf_stdGaussian hy'⟩

/-! ### Exact finite-sample coverage (parametric pivot, `B = ∞`) -/

/-- ECON Result (10.16 finite-sample percentile coverage).
Exact coverage of the percentile interval. `ψ` is a strictly increasing continuous transformation,
`ψ(θ̂) - ψ(θ)` is a pivot with law `H` (continuous and symmetric about zero), and the bootstrap
law `ν ω` of `θ̂*` reproduces the pivot, `ψ(θ̂*) - ψ(θ̂) ~ H` (exact for a parametric bootstrap,
`B = ∞`). Then `P(θ ∈ C^pc) = 1 - α`. -/
theorem result_10_16_finite_sample_percentile_coverage
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : Ω → ℝ} (hθhat : Measurable θhat) {θ : ℝ}
    {ψ : ℝ → ℝ} (hψ_mono : StrictMono ψ) (hψ_cont : Continuous ψ)
    {H : Measure ℝ} [IsProbabilityMeasure H] (hH_cont : ∀ x, H {x} = 0)
    (hH_symm : H.map (fun u => -u) = H)
    (hpivot : P.map (fun ω => ψ (θhat ω) - ψ θ) = H)
    {ν : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (ν ω)]
    (hboot : ∀ᵐ ω ∂P, (ν ω).map (fun t => ψ t - ψ (θhat ω)) = H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | θ ∈ percentileInterval (ν ω) α} = 1 - α := by
  have hlo0 : 0 < α / 2 := by linarith
  have hlo1 : α / 2 < 1 := by linarith
  have hhi0 : 0 < 1 - α / 2 := by linarith
  have hhi1 : 1 - α / 2 < 1 := by linarith
  set zlo := cdfQuantile H (α / 2) with hzlo
  set zhi := cdfQuantile H (1 - α / 2) with hzhi
  have hFlo : cdf H zlo = α / 2 := cdf_cdfQuantile_of_measure_singleton H hlo0 hlo1 (hH_cont _)
  have hFhi : cdf H zhi = 1 - α / 2 :=
    cdf_cdfQuantile_of_measure_singleton H hhi0 hhi1 (hH_cont _)
  have hzle : zlo ≤ zhi := cdfQuantile_mono H hlo0 (by linarith) hhi1
  set Z : Ω → ℝ := fun ω => ψ (θhat ω) - ψ θ with hZ
  have hZmeas : Measurable Z := (hψ_cont.measurable.comp hθhat).sub_const _
  have hae : {ω | θ ∈ percentileInterval (ν ω) α} =ᵐ[P] Z ⁻¹' Icc (-zhi) (-zlo) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hboot] with ω hω
    set g : ℝ → ℝ := fun t => ψ t - ψ (θhat ω) with hg
    have hg_mono : StrictMono g := fun s t hst => sub_lt_sub_right (hψ_mono hst) _
    have hg_cont : Continuous g := hψ_cont.sub continuous_const
    have hq : ∀ {p : ℝ}, 0 < p → p < 1 → g (cdfQuantile (ν ω) p) = cdfQuantile H p := by
      intro p hp0 hp1
      rw [← cdfQuantile_map_of_strictMono (ν ω) hg_mono hg_cont hp0 hp1, hω]
    have hqlo := hq hlo0 hlo1
    have hqhi := hq hhi0 hhi1
    simp only [percentileInterval, mem_Icc, mem_preimage, hZ]
    rw [← hg_mono.le_iff_le, ← hg_mono.le_iff_le (b := cdfQuantile (ν ω) (1 - α / 2)), hqlo, hqhi]
    simp only [hg]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  rw [measureReal_congr hae, ← map_measureReal_apply hZmeas measurableSet_Icc, hpivot,
    measureReal_Icc_eq_cdf_sub H (by linarith) (hH_cont _),
    cdf_neg_eq_one_sub_of_map_neg H hH_symm (hH_cont _),
    cdf_neg_eq_one_sub_of_map_neg H hH_symm (hH_cont _), hFlo, hFhi]
  ring

/-- ECON Result (10.16 finite-sample percentile coverage).
Exact coverage when the parameter space is the range of a strictly increasing continuous
parametrisation `e : ℝ → ℝ` (for example `Θ = (0, ∞)` with `e = exp`, covering the book's example
`θ̂ = exp(μ̂)`, `ψ(θ) = log(θ)/σ`, where `ψ` is not monotone on all of `ℝ`). Write `θ = e θ'`,
`θ̂ = e θ̂'` and let `ν' ω` be the bootstrap law of `θ̂*'`, so the bootstrap law of `θ̂*` is
`(ν' ω).map e`. Only `ψ ∘ e` has to be strictly increasing and continuous. Then
`P(θ ∈ C^pc) = 1 - α`. -/
theorem result_10_16_finite_sample_percentile_coverage_reparam
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℝ → ℝ} (he : StrictMono e) (hec : Continuous e)
    {θhat' : Ω → ℝ} (hθhat' : Measurable θhat') {θ' : ℝ}
    {ψ : ℝ → ℝ} (hψ_mono : StrictMono (ψ ∘ e)) (hψ_cont : Continuous (ψ ∘ e))
    {H : Measure ℝ} [IsProbabilityMeasure H] (hH_cont : ∀ x, H {x} = 0)
    (hH_symm : H.map (fun u => -u) = H)
    (hpivot : P.map (fun ω => ψ (e (θhat' ω)) - ψ (e θ')) = H)
    {ν' : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (ν' ω)]
    (hboot : ∀ᵐ ω ∂P, (ν' ω).map (fun t => ψ (e t) - ψ (e (θhat' ω))) = H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | e θ' ∈ percentileInterval ((ν' ω).map e) α} = 1 - α := by
  have h := result_10_16_finite_sample_percentile_coverage (P := P) hθhat' (θ := θ') hψ_mono
    hψ_cont hH_cont hH_symm hpivot (ν := ν') hboot hα0 hα1
  have hset : {ω | e θ' ∈ percentileInterval ((ν' ω).map e) α} =
      {ω | θ' ∈ percentileInterval (ν' ω) α} := by
    ext ω
    simp only [percentileInterval, mem_ofPred_eq, mem_Icc]
    rw [cdfQuantile_map_of_strictMono (ν' ω) he hec (by linarith) (by linarith),
      cdfQuantile_map_of_strictMono (ν' ω) he hec (by linarith) (by linarith),
      he.le_iff_le, he.le_iff_le]
  rw [hset]
  exact h

/-- ECON Result (10.18 exact accelerated interval coverage).
Exact coverage of the `BC_a` interval with known acceleration `a`, for a reference law `H` that is
continuous and symmetric about zero (Efron's model (10.28) with `N(0,1)` replaced by `H`, as the
book permits). Hypotheses: (1) `ψ` strictly increasing and continuous, (2) `1 + a ψ(θ) > 0`,
(3) `Z = (ψ(θ̂) - ψ(θ)) / (1 + a ψ(θ)) + z₀ ~ H`, (4) almost surely `1 + a ψ(θ̂) > 0` and the bootstrap
law reproduces the model, `(ψ(θ̂*) - ψ(θ̂)) / (1 + a ψ(θ̂)) + z₀ ~ H` (10.29), (5) `a (z_β + z₀) < 1`,
and (6) the points `z₀` and `z₀ + w_β`, `w_β = (z_β + z₀) / (1 - a (z_β + z₀))`, are strict interior
points of `H`. Conclusions: (10.27) recovers `z₀` almost surely, and `P(θ ∈ C^bca) = 1 - α`. -/
theorem result_10_18_exact_accelerated_interval_coverage
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : Ω → ℝ} (hθhat : Measurable θhat) {θ : ℝ}
    {ψ : ℝ → ℝ} (hψ_mono : StrictMono ψ) (hψ_cont : Continuous ψ)
    {H : Measure ℝ} [IsProbabilityMeasure H] (hH_cont : ∀ x, H {x} = 0)
    (hH_symm : H.map (fun u => -u) = H)
    {a z0 : ℝ} (hθpos : 0 < 1 + a * ψ θ)
    (hmodel : P.map (fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z0) = H)
    {ν : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (ν ω)]
    (hboot : ∀ᵐ ω ∂P, 0 < 1 + a * ψ (θhat ω) ∧
      (ν ω).map (fun t => (ψ t - ψ (θhat ω)) / (1 + a * ψ (θhat ω)) + z0) = H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hden_lo : a * (cdfQuantile H (α / 2) + z0) < 1)
    (hden_hi : a * (cdfQuantile H (1 - α / 2) + z0) < 1)
    (hz0 : ∀ y < z0, cdf H y < cdf H z0)
    (hint_lo : IsStrictInteriorPoint H
      (z0 + (cdfQuantile H (α / 2) + z0) / (1 - a * (cdfQuantile H (α / 2) + z0))))
    (hint_hi : IsStrictInteriorPoint H
      (z0 + (cdfQuantile H (1 - α / 2) + z0) / (1 - a * (cdfQuantile H (1 - α / 2) + z0)))) :
    (∀ᵐ ω ∂P, cdfQuantile H (bootPStar (ν ω) (θhat ω)) = z0) ∧
      P.real {ω | θ ∈ bcaInterval H (ν ω) (θhat ω) a α} = 1 - α := by
  have hlo0 : 0 < α / 2 := by linarith
  have hlo1 : α / 2 < 1 := by linarith
  have hhi0 : 0 < 1 - α / 2 := by linarith
  have hhi1 : 1 - α / 2 < 1 := by linarith
  set zlo := cdfQuantile H (α / 2) with hzlo
  set zhi := cdfQuantile H (1 - α / 2) with hzhi
  have hFlo : cdf H zlo = α / 2 := cdf_cdfQuantile_of_measure_singleton H hlo0 hlo1 (hH_cont _)
  have hFhi : cdf H zhi = 1 - α / 2 :=
    cdf_cdfQuantile_of_measure_singleton H hhi0 hhi1 (hH_cont _)
  have hzle : zlo ≤ zhi := cdfQuantile_mono H hlo0 (by linarith) hhi1
  set Z : Ω → ℝ := fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z0 with hZ
  have hZmeas : Measurable Z :=
    (((hψ_cont.measurable.comp hθhat).sub_const _).div_const _).add_const _
  -- per-sample identities on the event where the bootstrap reproduces the model
  have key : ∀ ω, 0 < 1 + a * ψ (θhat ω) →
      (ν ω).map (fun t => (ψ t - ψ (θhat ω)) / (1 + a * ψ (θhat ω)) + z0) = H →
      cdfQuantile H (bootPStar (ν ω) (θhat ω)) = z0 ∧
        (θ ∈ bcaInterval H (ν ω) (θhat ω) a α ↔ Z ω ∈ Icc (-zhi) (-zlo)) := by
    intro ω hc hmap
    set c := 1 + a * ψ (θhat ω) with hcdef
    set g : ℝ → ℝ := fun t => (ψ t - ψ (θhat ω)) / c + z0 with hg
    have hg_mono : StrictMono g := fun s t hst =>
      add_lt_add_left (div_lt_div_of_pos_right (sub_lt_sub_right (hψ_mono hst) _) hc) _
    have hg_cont : Continuous g := ((hψ_cont.sub continuous_const).div_const c).add continuous_const
    have hgθ : g (θhat ω) = z0 := by simp [hg]
    have hpstar : bootPStar (ν ω) (θhat ω) = cdf H z0 := by
      unfold bootPStar
      rw [← hmap, cdf_eq_real, map_measureReal_apply hg_cont.measurable measurableSet_Iic]
      congr 1
      ext t
      simp only [mem_Iic, mem_preimage]
      rw [← hgθ, hg_mono.le_iff_le]
    have hz0hat : cdfQuantile H (bootPStar (ν ω) (θhat ω)) = z0 := by
      rw [hpstar]; exact cdfQuantile_cdf_of_lt H hz0
    refine ⟨hz0hat, ?_⟩
    have hq : ∀ w : ℝ, IsStrictInteriorPoint H (z0 + w) →
        g (cdfQuantile (ν ω) (cdf H (z0 + w))) = z0 + w := by
      intro w hw
      rw [← cdfQuantile_map_of_strictMono (ν ω) hg_mono hg_cont hw.1 hw.2.1, hmap]
      exact cdfQuantile_cdf_of_lt H hw.2.2
    have hqlo := hq _ hint_lo
    have hqhi := hq _ hint_hi
    simp only [bcaInterval, bcaLevel, hz0hat, mem_Icc, hZ]
    rw [← hg_mono.le_iff_le, ← hg_mono.le_iff_le (a := θ), hqlo, hqhi]
    simp only [hg]
    set u := ψ θ
    set v := ψ (θhat ω)
    set d := 1 + a * u with hd
    set klo := zlo + z0
    set khi := zhi + z0
    have hDlo : 0 < 1 - a * klo := by linarith
    have hDhi : 0 < 1 - a * khi := by linarith
    have e1 : ∀ k : ℝ, 0 < 1 - a * k → (z0 + k / (1 - a * k) ≤ (u - v) / c + z0 ↔
        (v - u) / d + z0 ≤ -(k - z0)) := by
      intro k hD
      have hL : z0 + k / (1 - a * k) ≤ (u - v) / c + z0 ↔ k / (1 - a * k) ≤ (u - v) / c := by
        constructor <;> intro h <;> linarith
      have hR : (v - u) / d + z0 ≤ -(k - z0) ↔ (v - u) / d ≤ -k := by
        constructor <;> intro h <;> linarith
      rw [hL, hR, div_le_div_iff₀ hD hc, div_le_iff₀ hθpos, hcdef, hd]
      constructor <;> intro h <;> linarith
    have e2 : ∀ k : ℝ, 0 < 1 - a * k → ((u - v) / c + z0 ≤ z0 + k / (1 - a * k) ↔
        -(k - z0) ≤ (v - u) / d + z0) := by
      intro k hD
      have hL : (u - v) / c + z0 ≤ z0 + k / (1 - a * k) ↔ (u - v) / c ≤ k / (1 - a * k) := by
        constructor <;> intro h <;> linarith
      have hR : -(k - z0) ≤ (v - u) / d + z0 ↔ -k ≤ (v - u) / d := by
        constructor <;> intro h <;> linarith
      rw [hL, hR, div_le_div_iff₀ hc hD, le_div_iff₀ hθpos, hcdef, hd]
      constructor <;> intro h <;> linarith
    rw [e1 klo hDlo, e2 khi hDhi]
    have h1 : -(klo - z0) = -zlo := by ring
    have h2 : -(khi - z0) = -zhi := by ring
    rw [h1, h2]
    exact and_comm
  refine ⟨?_, ?_⟩
  · filter_upwards [hboot] with ω hω
    exact (key ω hω.1 hω.2).1
  · have hae : {ω | θ ∈ bcaInterval H (ν ω) (θhat ω) a α} =ᵐ[P] Z ⁻¹' Icc (-zhi) (-zlo) := by
      refine eventuallyEqSet_iff.mpr ?_
      filter_upwards [hboot] with ω hω
      exact (key ω hω.1 hω.2).2
    rw [measureReal_congr hae, ← map_measureReal_apply hZmeas measurableSet_Icc, hmodel,
      measureReal_Icc_eq_cdf_sub H (by linarith) (hH_cont _),
      cdf_neg_eq_one_sub_of_map_neg H hH_symm (hH_cont _),
      cdf_neg_eq_one_sub_of_map_neg H hH_symm (hH_cont _), hFlo, hFhi]
    ring

/-- ECON Result (10.17 exact BC coverage).
Exact coverage of the bias-corrected percentile interval under Efron's model (10.21),
`Z = ψ(θ̂) - ψ(θ) + z₀ ~ N(0,1)` with `ψ` strictly increasing and continuous, when the bootstrap
law reproduces the model, `ψ(θ̂*) - ψ(θ̂) + z₀ ~ N(0,1)` almost surely (10.26, exact for a
parametric bootstrap with `B = ∞`). Conclusions: (10.27) recovers `z₀`, i.e.
`Φ⁻¹(P*(θ̂* ≤ θ̂)) = z₀` almost surely, and `P(θ ∈ C^bc) = 1 - α`. -/
theorem result_10_17_exact_bc_coverage
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : Ω → ℝ} (hθhat : Measurable θhat) {θ : ℝ}
    {ψ : ℝ → ℝ} (hψ_mono : StrictMono ψ) (hψ_cont : Continuous ψ) {z0 : ℝ}
    (hmodel : P.map (fun ω => ψ (θhat ω) - ψ θ + z0) = gaussianReal 0 1)
    {ν : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (ν ω)]
    (hboot : ∀ᵐ ω ∂P, (ν ω).map (fun t => ψ t - ψ (θhat ω) + z0) = gaussianReal 0 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ᵐ ω ∂P, cdfQuantile (gaussianReal 0 1) (bootPStar (ν ω) (θhat ω)) = z0) ∧
      P.real {ω | θ ∈ bcInterval (gaussianReal 0 1) (ν ω) (θhat ω) α} = 1 - α := by
  have h := result_10_18_exact_accelerated_interval_coverage (a := 0) (z0 := z0) hθhat
    hψ_mono hψ_cont stdGaussian_measure_singleton stdGaussian_map_neg (by norm_num)
    (by simpa using hmodel) (ν := ν) (by simpa using hboot) hα0 hα1 (by norm_num) (by norm_num)
    (fun _ hy => strictMono_cdf_stdGaussian hy) (isStrictInteriorPoint_stdGaussian _)
    (isStrictInteriorPoint_stdGaussian _)
  simpa only [bcaInterval_zero] using h

/-- ECON Result (10.18 exact accelerated interval coverage).
With the book's reference law `H = N(0,1)`, the model (10.28) and almost-sure positivity of the
scale factor `1 + a ψ(θ̂)` (which holds surely when `ψ(Θ) = {u : 1 + a u > 0}`) force `a = 0`:
since `1 + a ψ(θ̂) = (1 + a ψ(θ)) (1 + a (Z - z₀))`, positivity confines `Z` to a half-line,
which has `N(0,1)` mass strictly less than one. So for `a ≠ 0` the exact `BC_a` coverage claim
needs a reference law supported in `{z : 1 + a (z - z₀) > 0}`, as in
`result_10_18_exact_accelerated_interval_coverage`. -/
theorem result_10_18_exact_accelerated_interval_coverage_gaussian_a_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : Ω → ℝ} (hθhat : Measurable θhat) {θ : ℝ}
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) {a z0 : ℝ} (hθpos : 0 < 1 + a * ψ θ)
    (hmodel : P.map (fun ω => (ψ (θhat ω) - ψ θ) / (1 + a * ψ θ) + z0) = gaussianReal 0 1)
    (hpos : ∀ᵐ ω ∂P, 0 < 1 + a * ψ (θhat ω)) : a = 0 := by
  by_contra ha
  set d := 1 + a * ψ θ with hd
  set Z : Ω → ℝ := fun ω => (ψ (θhat ω) - ψ θ) / d + z0 with hZ
  have hZmeas : Measurable Z :=
    (((hψ_cont.measurable.comp hθhat).sub_const _).div_const _).add_const _
  set S : Set ℝ := {z | 1 + a * (z - z0) ≤ 0} with hS
  have hSmeas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hbad := ae_iff.mp hpos
  have hnull : P (Z ⁻¹' S) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hbad
    simp only [mem_preimage, hS, mem_ofPred_eq] at hω
    show ¬ 0 < 1 + a * ψ (θhat ω)
    have hid : 1 + a * ψ (θhat ω) = d * (1 + a * (Z ω - z0)) := by
      simp only [hZ]
      field_simp
      ring
    rw [hid, not_lt]
    exact mul_nonpos_of_nonneg_of_nonpos hθpos.le hω
  have hG : gaussianReal 0 1 S = 0 := by
    rw [← hmodel, Measure.map_apply hZmeas hSmeas]
    exact hnull
  rcases lt_or_gt_of_ne ha with hneg | hposa
  · set c := z0 - 1 / a with hc
    have hsub : Ioi c ⊆ S := by
      intro z hz
      simp only [mem_Ioi, hc] at hz
      simp only [hS, mem_ofPred_eq]
      have h1 : a * (z - z0 + 1 / a) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      have h2 : a * (1 / a) = 1 := by field_simp
      nlinarith
    have h0 : gaussianReal 0 1 (Ioi c) = 0 := measure_mono_null hsub hG
    have h1 : (1 : ℝ≥0∞) ≤ gaussianReal 0 1 (Iic c) := by
      calc (1 : ℝ≥0∞) = gaussianReal 0 1 univ := measure_univ.symm
        _ = gaussianReal 0 1 (Iic c ∪ Ioi c) := by rw [Iic_union_Ioi]
        _ ≤ gaussianReal 0 1 (Iic c) + gaussianReal 0 1 (Ioi c) := measure_union_le _ _
        _ = gaussianReal 0 1 (Iic c) := by rw [h0, add_zero]
    have h3 : gaussianReal 0 1 (Iic c) = 1 := le_antisymm prob_le_one h1
    have h4 := cdf_stdGaussian_lt_one c
    rw [cdf_eq_real, measureReal_def, h3] at h4
    simp at h4
  · set c := z0 - 1 / a with hc
    have hsub : Iic c ⊆ S := by
      intro z hz
      simp only [mem_Iic, hc] at hz
      simp only [hS, mem_ofPred_eq]
      have h1 : a * (z - z0 + 1 / a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hposa.le (by linarith)
      have h2 : a * (1 / a) = 1 := by field_simp
      nlinarith
    have h0 : gaussianReal 0 1 (Iic c) = 0 := measure_mono_null hsub hG
    have h4 := cdf_stdGaussian_pos c
    rw [cdf_eq_real, measureReal_def, h0] at h4
    simp at h4

/-! ### Transformation equivariance of the BC and `BC_a` intervals -/

/-- ECON Result (10.17 BC transformation equivariance).
Finite-`B` median-bias proportion (10.22): `p* = B⁻¹ #{b : θ̂*_b ≤ θ̂}`. -/
def bootPStarFin {B : ℕ} (θs : Fin B → ℝ) (θhat : ℝ) : ℝ :=
  ((Finset.univ.filter fun b => θs b ≤ θhat).card : ℝ) / B

/-- ECON Result (10.17 BC transformation equivariance).
The ideal median-bias probability is invariant: `P*(m(θ̂*) ≤ m(θ̂)) = P*(θ̂* ≤ θ̂)`. -/
theorem bootPStar_map_of_strictMono (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℝ → ℝ}
    (hm : StrictMono m) (hmc : Continuous m) (θhat : ℝ) :
    bootPStar (ν.map m) (m θhat) = bootPStar ν θhat := by
  unfold bootPStar
  rw [← cdf_eq_real, ← cdf_eq_real]
  exact cdf_map_apply_of_strictMono ν hm hmc θhat

/-- ECON Result (10.17 BC transformation equivariance).
The finite-`B` proportion `p*` is invariant under a map strictly increasing on a set containing
`θ̂` and all draws (ties `θ̂*_b = θ̂` included). -/
theorem bootPStarFin_comp_of_strictMonoOn {B : ℕ} (θs : Fin B → ℝ) (θhat : ℝ) {m : ℝ → ℝ}
    {S : Set ℝ} (hm : StrictMonoOn m S) (hθ : θhat ∈ S) (hθs : ∀ b, θs b ∈ S) :
    bootPStarFin (m ∘ θs) (m θhat) = bootPStarFin θs θhat := by
  unfold bootPStarFin
  simp only [Function.comp_apply]
  rw [Finset.filter_congr fun b _ => hm.le_iff_le (hθs b) hθ]

/-- ECON Result (10.17 BC transformation equivariance).
Order statistics commute with a map monotone on a set containing the draws. -/
theorem sort_comp_of_monotoneOn {B : ℕ} (θs : Fin B → ℝ) {m : ℝ → ℝ} {S : Set ℝ}
    (hm : MonotoneOn m S) (hθs : ∀ b, θs b ∈ S) :
    (m ∘ θs) ∘ Tuple.sort (m ∘ θs) = m ∘ (θs ∘ Tuple.sort θs) := by
  have hmono : Monotone ((m ∘ θs) ∘ Tuple.sort θs) := fun i j hij =>
    hm (hθs _) (hθs _) (Tuple.monotone_sort θs hij)
  exact Tuple.unique_monotone (Tuple.monotone_sort (m ∘ θs)) hmono

/-- ECON Result (10.18 accelerated interval equivariance).
Normal-reference `BC_a` levels lie in `(0,1)`. -/
theorem bcaLevel_stdGaussian_mem (a z0 β : ℝ) :
    0 < bcaLevel (gaussianReal 0 1) a z0 β ∧ bcaLevel (gaussianReal 0 1) a z0 β < 1 :=
  ⟨cdf_stdGaussian_pos _, cdf_stdGaussian_lt_one _⟩

/-- ECON Result (10.18 accelerated interval equivariance).
For a known acceleration `a`, the normal-reference `BC_a` interval is transformation-respecting:
`C^bca` for `m(θ)` (bootstrap law `ν.map m`, estimate `m(θ̂)`) is `m '' C^bca`. -/
theorem bcaInterval_map_of_strictMono (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℝ → ℝ}
    (hm : StrictMono m) (hmc : Continuous m) (θhat a α : ℝ) :
    bcaInterval (gaussianReal 0 1) (ν.map m) (m θhat) a α =
      m '' bcaInterval (gaussianReal 0 1) ν θhat a α := by
  unfold bcaInterval
  rw [bootPStar_map_of_strictMono ν hm hmc,
    cdfQuantile_map_of_strictMono ν hm hmc (bcaLevel_stdGaussian_mem a _ (α / 2)).1
      (bcaLevel_stdGaussian_mem a _ (α / 2)).2,
    cdfQuantile_map_of_strictMono ν hm hmc (bcaLevel_stdGaussian_mem a _ (1 - α / 2)).1
      (bcaLevel_stdGaussian_mem a _ (1 - α / 2)).2,
    image_Icc_of_strictMono hm hmc]

/-- ECON Result (10.17 BC transformation equivariance).
Transformation-respecting property of the bias-corrected percentile interval.
1. Ideal bootstrap (`B = ∞`, bootstrap law `ν`, generalized-inverse quantiles): for `m` strictly
   increasing and continuous, `p*` is invariant and `C^bc` for `m(θ)` is `m '' C^bc`.
2. Finite `B` (order-statistic quantiles): for `m` strictly increasing on a set containing `θ̂`
   and the draws, `p*` (10.22) is invariant, hence so are `ẑ₀` and `x(β)`, and for any rule
   `idx` selecting the order statistic used at level `x(β)`, the endpoints map under `m`. -/
theorem result_10_17_bc_transformation_equivariance :
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℝ → ℝ} (_hm : StrictMono m)
      (_hmc : Continuous m) (θhat α : ℝ),
      bootPStar (ν.map m) (m θhat) = bootPStar ν θhat ∧
        bcInterval (gaussianReal 0 1) (ν.map m) (m θhat) α =
          m '' bcInterval (gaussianReal 0 1) ν θhat α) ∧
    (∀ {B : ℕ} (θs : Fin B → ℝ) (θhat : ℝ) {m : ℝ → ℝ} {S : Set ℝ} (_hm : StrictMonoOn m S)
      (_hθ : θhat ∈ S) (_hθs : ∀ b, θs b ∈ S),
      bootPStarFin (m ∘ θs) (m θhat) = bootPStarFin θs θhat ∧
        ∀ (idx : ℝ → Fin B) (β : ℝ),
          ((m ∘ θs) ∘ Tuple.sort (m ∘ θs)) (idx (bcLevel (gaussianReal 0 1)
              (cdfQuantile (gaussianReal 0 1) (bootPStarFin (m ∘ θs) (m θhat))) β)) =
            m ((θs ∘ Tuple.sort θs) (idx (bcLevel (gaussianReal 0 1)
              (cdfQuantile (gaussianReal 0 1) (bootPStarFin θs θhat)) β)))) := by
  refine ⟨fun ν _ m hm hmc θhat α => ⟨bootPStar_map_of_strictMono ν hm hmc θhat, ?_⟩,
    fun θs θhat m S hm hθ hθs => ?_⟩
  · rw [← bcaInterval_zero, ← bcaInterval_zero, bcaInterval_map_of_strictMono ν hm hmc]
  · have hp := bootPStarFin_comp_of_strictMonoOn θs θhat hm hθ hθs
    refine ⟨hp, fun idx β => ?_⟩
    rw [hp, sort_comp_of_monotoneOn θs hm.monotoneOn hθs]
    rfl

/-- ECON Result (10.18 accelerated interval equivariance).
Efron's jackknife acceleration estimate
`â = Σᵢ (θ̄ - θ̂₍₋ᵢ₎)³ / (6 (Σᵢ (θ̄ - θ̂₍₋ᵢ₎)²)^{3/2})`, `θ̄ = n⁻¹ Σᵢ θ̂₍₋ᵢ₎`. -/
def jackknifeAcceleration {n : ℕ} (θloo : Fin n → ℝ) : ℝ :=
  (∑ i, ((∑ j, θloo j) / n - θloo i) ^ 3) /
    (6 * (∑ i, ((∑ j, θloo j) / n - θloo i) ^ 2) ^ ((3 : ℝ) / 2))

/-- ECON Result (10.18 accelerated interval equivariance).
The jackknife acceleration is invariant under positive affine maps `θ ↦ c₀ + c₁ θ`, `c₁ > 0`. -/
theorem jackknifeAcceleration_affine {n : ℕ} (θloo : Fin n → ℝ) (c0 c1 : ℝ) (hc1 : 0 < c1) :
    jackknifeAcceleration (fun i => c0 + c1 * θloo i) = jackknifeAcceleration θloo := by
  unfold jackknifeAcceleration
  have hdev : ∀ i, (∑ j, (c0 + c1 * θloo j)) / n - (c0 + c1 * θloo i) =
      c1 * ((∑ j, θloo j) / n - θloo i) := by
    intro i
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact Fin.elim0 i
    · have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, nsmul_eq_mul]
      field_simp
      ring
  simp_rw [hdev, mul_pow, ← Finset.mul_sum]
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hpow : (c1 ^ 2) ^ ((3 : ℝ) / 2) = c1 ^ 3 := by
    rw [← Real.rpow_natCast c1 2, ← Real.rpow_mul hc1.le]
    norm_num
  have hc3 : c1 ^ 3 ≠ 0 := pow_ne_zero 3 hc1.ne'
  have hcancel : ∀ A S : ℝ, c1 ^ 3 * A / (6 * (c1 ^ 3 * S)) = A / (6 * S) := by
    intro A S
    rw [mul_left_comm, mul_div_mul_left _ _ hc3]
  rw [hpow]
  exact hcancel _ _

/-- ECON Result (10.18 accelerated interval equivariance).
Transformation-respecting property of the `BC_a` interval.
1. Known acceleration `a` (ideal bootstrap, `m` strictly increasing and continuous):
   `C^bca` for `m(θ)` is `m '' C^bca`.
2. The jackknife acceleration `â` is invariant under positive affine maps, so
3. with `â` estimated by the jackknife, `C^bca` is exactly equivariant under positive affine maps.
4. Finite `B` with known `a`: for `m` strictly increasing on a set containing `θ̂` and the draws,
   the order-statistic endpoints map under `m`.
For nonlinear `m` the jackknife `â` is not invariant in finite samples (only up to
`O_p(n^{-3/2})`), so part 3 is stated for affine maps only. -/
theorem result_10_18_accelerated_interval_equivariance :
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℝ → ℝ} (_hm : StrictMono m)
      (_hmc : Continuous m) (θhat a α : ℝ),
      bcaInterval (gaussianReal 0 1) (ν.map m) (m θhat) a α =
        m '' bcaInterval (gaussianReal 0 1) ν θhat a α) ∧
    (∀ {n : ℕ} (θloo : Fin n → ℝ) (c0 c1 : ℝ), 0 < c1 →
      jackknifeAcceleration (fun i => c0 + c1 * θloo i) = jackknifeAcceleration θloo) ∧
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (θhat α : ℝ) {n : ℕ} (θloo : Fin n → ℝ)
      (c0 c1 : ℝ), 0 < c1 →
      bcaInterval (gaussianReal 0 1) (ν.map fun t => c0 + c1 * t) (c0 + c1 * θhat)
          (jackknifeAcceleration fun i => c0 + c1 * θloo i) α =
        (fun t => c0 + c1 * t) '' bcaInterval (gaussianReal 0 1) ν θhat
          (jackknifeAcceleration θloo) α) ∧
    (∀ {B : ℕ} (θs : Fin B → ℝ) (θhat : ℝ) {m : ℝ → ℝ} {S : Set ℝ} (_hm : StrictMonoOn m S)
      (_hθ : θhat ∈ S) (_hθs : ∀ b, θs b ∈ S) (a : ℝ) (idx : ℝ → Fin B) (β : ℝ),
      ((m ∘ θs) ∘ Tuple.sort (m ∘ θs)) (idx (bcaLevel (gaussianReal 0 1) a
          (cdfQuantile (gaussianReal 0 1) (bootPStarFin (m ∘ θs) (m θhat))) β)) =
        m ((θs ∘ Tuple.sort θs) (idx (bcaLevel (gaussianReal 0 1) a
          (cdfQuantile (gaussianReal 0 1) (bootPStarFin θs θhat)) β)))) := by
  refine ⟨fun ν _ m hm hmc θhat a α => bcaInterval_map_of_strictMono ν hm hmc θhat a α,
    fun θloo c0 c1 hc1 => jackknifeAcceleration_affine θloo c0 c1 hc1,
    fun ν _ θhat α n θloo c0 c1 hc1 => ?_, fun θs θhat m S hm hθ hθs a idx β => ?_⟩
  · have hm : StrictMono fun t : ℝ => c0 + c1 * t := fun s t hst => by
      have := mul_lt_mul_of_pos_left hst hc1
      show c0 + c1 * s < c0 + c1 * t
      linarith
    have hmc : Continuous fun t : ℝ => c0 + c1 * t := by fun_prop
    rw [jackknifeAcceleration_affine θloo c0 c1 hc1]
    exact bcaInterval_map_of_strictMono ν hm hmc θhat _ α
  · rw [bootPStarFin_comp_of_strictMonoOn θs θhat hm hθ hθs,
      sort_comp_of_monotoneOn θs hm.monotoneOn hθs]
    rfl

/-! ### Asymptotic tools: portmanteau, quantile consistency, random-endpoint Slutsky -/

/-- ECON Theorem 10.13.
Real form of convergence in probability to a constant. -/
theorem tendstoInMeasure_const_iff_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {c : ℝ} :
    TendstoInMeasure P f atTop (fun _ => c) ↔
      ∀ ε, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |f n ω - c|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_norm]
  simp only [Real.norm_eq_abs]

/-- ECON Theorem 10.13.
A constant sequence converges in probability to its value. -/
theorem tendstoInMeasure_const_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) := by
  rw [tendstoInMeasure_const_iff_abs]
  intro ε hε
  have hempty : {ω : Ω | ε ≤ |c - c|} = ∅ := by
    ext ω
    simp only [sub_self, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hε
  simp only [hempty, measure_empty, tendsto_const_nhds]

/-- ECON Theorem 10.13.
Negation preserves convergence in probability to a constant. -/
theorem tendstoInMeasure_neg_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {c : ℝ} (h : TendstoInMeasure P f atTop (fun _ => c)) :
    TendstoInMeasure P (fun n ω => -f n ω) atTop (fun _ => -c) := by
  rw [tendstoInMeasure_const_iff_abs] at h ⊢
  intro ε hε
  have heq : ∀ n ω, |-f n ω - -c| = |f n ω - c| := fun n ω => by
    rw [neg_sub_neg, abs_sub_comm]
  simp_rw [heq]
  exact h ε hε

/-- ECON Theorem 10.13.
The distribution function of a law without atoms is continuous. -/
theorem continuous_cdf_of_measure_singleton (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) : Continuous (cdf μ) := by
  have : NullSingletonClass μ := ⟨h⟩
  have hc := StatLean.HypothesisTesting.continuous_toReal_measure_Iic μ
  have heq : (fun x => (μ (Iic x)).toReal) = fun x => cdf μ x := by
    funext x
    rw [cdf_eq_real, measureReal_def]
  rw [heq] at hc
  exact hc

/-- ECON Theorem 10.13.
Portmanteau: convergence in distribution to a law `μ` gives convergence of the distribution
functions at every continuity point of `μ`. -/
theorem tendsto_measureReal_le_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : TendstoInDistribution X atTop id (fun _ => P) μ) {x : ℝ}
    (hx : μ {x} = 0) :
    Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (cdf μ x)) := by
  have hfr : (μ.map id) (frontier (Iic x)) = 0 := by
    rw [Measure.map_id, frontier_Iic]
    exact hx
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hfr
  change Tendsto (fun n => (P.map (X n)) (Iic x)) atTop (𝓝 ((μ.map id) (Iic x))) at key
  rw [Measure.map_id] at key
  have key2 := (ENNReal.tendsto_toReal (measure_ne_top μ (Iic x))).comp key
  rw [cdf_eq_real, measureReal_def]
  refine key2.congr fun n => ?_
  show ((P.map (X n)) (Iic x)).toReal = P.real {ω | X n ω ≤ x}
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iic]
  rfl

/-- ECON Theorem 10.13.
Conditional quantile consistency at random levels (van der Vaart 1998, Lemma 21.2, in
probability): if the random monotone functions `G n ω` converge in probability to `F` at every
point, the levels `p_n` converge in probability to `p`, and `F` is strictly increasing at `ξ` with
`F(ξ) = p`, then the generalized inverses `G_n⁻¹(p_n)` converge in probability to `ξ`. -/
theorem tendstoInMeasure_cdfPseudoInverse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ → ℝ} (hmono : ∀ n ω, Monotone (G n ω)) {F : ℝ → ℝ} {ξ p : ℝ}
    (hstrict : StatLean.HypothesisTesting.StrictIncAt F ξ) (hξ : F ξ = p)
    (hG : ∀ x, TendstoInMeasure P (fun n ω => G n ω x) atTop (fun _ => F x))
    {pn : ℕ → Ω → ℝ} (hpn : TendstoInMeasure P pn atTop (fun _ => p)) :
    TendstoInMeasure P
      (fun n ω => StatLean.HypothesisTesting.cdfPseudoInverse (G n ω) (pn n ω)) atTop
      (fun _ => ξ) := by
  rw [tendstoInMeasure_const_iff_abs] at hpn ⊢
  intro ε hε
  have h1 : F (ξ - ε / 2) < p := hξ ▸ hstrict.1 _ (by linarith)
  have h2 : p < F (ξ + ε / 2) := hξ ▸ hstrict.2 _ (by linarith)
  set δ := min (p - F (ξ - ε / 2)) (F (ξ + ε / 2) - p) / 2 with hδdef
  have hmin : 0 < min (p - F (ξ - ε / 2)) (F (ξ + ε / 2) - p) := lt_min (by linarith) (by linarith)
  have hδ : 0 < δ := by positivity
  have hδ1 : 2 * δ ≤ p - F (ξ - ε / 2) := by
    have := min_le_left (p - F (ξ - ε / 2)) (F (ξ + ε / 2) - p); linarith
  have hδ2 : 2 * δ ≤ F (ξ + ε / 2) - p := by
    have := min_le_right (p - F (ξ - ε / 2)) (F (ξ + ε / 2) - p); linarith
  have hlo := (tendstoInMeasure_const_iff_abs.mp (hG (ξ - ε / 2))) δ hδ
  have hhi := (tendstoInMeasure_const_iff_abs.mp (hG (ξ + ε / 2))) δ hδ
  have hsum : Tendsto (fun n => P {ω | δ ≤ |pn n ω - p|} +
      P {ω | δ ≤ |G n ω (ξ - ε / 2) - F (ξ - ε / 2)|} +
      P {ω | δ ≤ |G n ω (ξ + ε / 2) - F (ξ + ε / 2)|}) atTop (𝓝 0) := by
    simpa using ((hpn δ hδ).add hlo).add hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    (fun n => ?_)
  refine (measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  obtain ⟨⟨hA, hB⟩, hC⟩ := hcon
  rw [abs_lt] at hA hB hC
  have hω' : ε ≤ |StatLean.HypothesisTesting.cdfPseudoInverse (G n ω) (pn n ω) - ξ| := hω
  have hmem : ξ + ε / 2 ∈ {x | pn n ω ≤ G n ω x} := by
    show pn n ω ≤ G n ω (ξ + ε / 2)
    linarith [hC.1, hA.2]
  have hlb : ξ - ε / 2 ∈ lowerBounds {x | pn n ω ≤ G n ω x} := by
    intro x hx
    have hx' : pn n ω ≤ G n ω x := hx
    by_contra h
    push Not at h
    have := hmono n ω h.le
    linarith [hB.2, hA.1]
  have hq1 : ξ - ε / 2 ≤ StatLean.HypothesisTesting.cdfPseudoInverse (G n ω) (pn n ω) :=
    le_csInf ⟨_, hmem⟩ hlb
  have hq2 : StatLean.HypothesisTesting.cdfPseudoInverse (G n ω) (pn n ω) ≤ ξ + ε / 2 :=
    csInf_le ⟨_, hlb⟩ hmem
  have : |StatLean.HypothesisTesting.cdfPseudoInverse (G n ω) (pn n ω) - ξ| ≤ ε / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- ECON Theorem 10.13.
Real-valued measure of a difference of nested sets when the removed set is null-measurable. -/
theorem measureReal_sdiff_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : t ⊆ s) (ht : NullMeasurableSet t P) :
    P.real (s \ t) = P.real s - P.real t := by
  rw [measureReal_def, measureReal_def, measureReal_def, measure_sdiff h ht (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono h) (measure_ne_top _ _)]

/-- ECON Theorem 10.13.
Two-sided Slutsky step at random endpoints: if `P(S_n ≤ x) → F(x)` for every `x`, `F` is
continuous at `l ≤ u`, and the random endpoints converge in probability, `L_n → l` and `U_n → u`,
then `P(L_n ≤ S_n ≤ U_n) → F(u) - F(l)`. -/
theorem tendsto_measureReal_random_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S L U : ℕ → Ω → ℝ} (hS : ∀ n, AEMeasurable (S n) P)
    {F : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u) (hFl : ContinuousAt F l) (hFu : ContinuousAt F u)
    (hcdf : ∀ x, Tendsto (fun n => P.real {ω | S n ω ≤ x}) atTop (𝓝 (F x)))
    (hL : TendstoInMeasure P L atTop (fun _ => l))
    (hU : TendstoInMeasure P U atTop (fun _ => u)) :
    Tendsto (fun n => P.real {ω | L n ω ≤ S n ω ∧ S n ω ≤ U n ω}) atTop (𝓝 (F u - F l)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨δ₁, hδ₁, hl⟩ := Metric.continuousAt_iff.mp hFl (ε / 8) hε8
  obtain ⟨δ₂, hδ₂, hu⟩ := Metric.continuousAt_iff.mp hFu (ε / 8) hε8
  set δ := min δ₁ δ₂ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ₁' : δ < δ₁ := by have := min_le_left δ₁ δ₂; linarith
  have hδ₂' : δ < δ₂ := by have := min_le_right δ₁ δ₂; linarith
  have hdm : dist (-δ) 0 < δ₁ ∧ dist δ 0 < δ₁ ∧ dist (-δ) 0 < δ₂ ∧ dist δ 0 < δ₂ := by
    simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
    exact ⟨hδ₁', hδ₁', hδ₂', hδ₂'⟩
  have c1 : |F (l - δ) - F l| < ε / 8 := by
    have := @hl (l - δ) (by rw [Real.dist_eq, show l - δ - l = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδ₁')
    rwa [Real.dist_eq] at this
  have c2 : |F (l + δ) - F l| < ε / 8 := by
    have := @hl (l + δ) (by rw [Real.dist_eq, show l + δ - l = δ by ring, abs_of_pos hδ]; exact hδ₁')
    rwa [Real.dist_eq] at this
  have c3 : |F (u - δ) - F u| < ε / 8 := by
    have := @hu (u - δ) (by rw [Real.dist_eq, show u - δ - u = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδ₂')
    rwa [Real.dist_eq] at this
  have c4 : |F (u + δ) - F u| < ε / 8 := by
    have := @hu (u + δ) (by rw [Real.dist_eq, show u + δ - u = δ by ring, abs_of_pos hδ]; exact hδ₂')
    rwa [Real.dist_eq] at this
  have hLr := StatLean.HypothesisTesting.tendsto_measure_abs_sub_of_tendstoInMeasure hL hδ
  have hUr := StatLean.HypothesisTesting.tendsto_measure_abs_sub_of_tendstoInMeasure hU hδ
  have ev := fun x => Metric.tendsto_nhds.mp (hcdf x) (ε / 8) hε8
  filter_upwards [ev (u + δ), ev (l - δ), ev (u - δ), ev (l + δ),
    Metric.tendsto_nhds.mp hLr (ε / 8) hε8, Metric.tendsto_nhds.mp hUr (ε / 8) hε8]
    with n e1 e2 e3 e4 e5 e6
  rw [Real.dist_eq, abs_lt] at e1 e2 e3 e4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at e5 e6
  rw [abs_lt] at c1 c2 c3 c4
  have hA : P.real {ω | δ ≤ |L n ω - l|} < ε / 8 := e5
  have hB : P.real {ω | δ ≤ |U n ω - u|} < ε / 8 := e6
  -- upper bound
  have hsub_up : {ω | L n ω ≤ S n ω ∧ S n ω ≤ U n ω} ⊆
      ({ω | S n ω ≤ u + δ} \ {ω | S n ω ≤ l - δ}) ∪ {ω | δ ≤ |L n ω - l|} ∪
        {ω | δ ≤ |U n ω - u|} := by
    intro ω hω
    obtain ⟨h1, h2⟩ := hω
    by_cases hA' : δ ≤ |L n ω - l|
    · exact Or.inl (Or.inr hA')
    by_cases hB' : δ ≤ |U n ω - u|
    · exact Or.inr hB'
    push Not at hA' hB'
    rw [abs_lt] at hA' hB'
    refine Or.inl (Or.inl ⟨?_, ?_⟩)
    · show S n ω ≤ u + δ
      linarith [hB'.2]
    · show ¬ S n ω ≤ l - δ
      push Not
      linarith [hA'.1]
  have hnull : NullMeasurableSet {ω | S n ω ≤ l - δ} P := (hS n).nullMeasurable measurableSet_Iic
  have hsubset : {ω | S n ω ≤ l - δ} ⊆ {ω | S n ω ≤ u + δ} := fun ω h => by
    have h' : S n ω ≤ l - δ := h
    show S n ω ≤ u + δ
    linarith
  have hdiff := measureReal_sdiff_of_nullMeasurableSet hsubset hnull
  have hup : P.real {ω | L n ω ≤ S n ω ∧ S n ω ≤ U n ω} ≤
      P.real {ω | S n ω ≤ u + δ} - P.real {ω | S n ω ≤ l - δ} +
        P.real {ω | δ ≤ |L n ω - l|} + P.real {ω | δ ≤ |U n ω - u|} := by
    rw [← hdiff]
    exact (measureReal_mono hsub_up).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  -- lower bound
  have hsub_lo : {ω | S n ω ≤ u - δ} ⊆ {ω | S n ω ≤ l + δ} ∪
      {ω | L n ω ≤ S n ω ∧ S n ω ≤ U n ω} ∪ {ω | δ ≤ |L n ω - l|} ∪ {ω | δ ≤ |U n ω - u|} := by
    intro ω hω
    have hω' : S n ω ≤ u - δ := hω
    by_cases hA' : δ ≤ |L n ω - l|
    · exact Or.inl (Or.inr hA')
    by_cases hB' : δ ≤ |U n ω - u|
    · exact Or.inr hB'
    by_cases hS' : S n ω ≤ l + δ
    · exact Or.inl (Or.inl (Or.inl hS'))
    push Not at hA' hB' hS'
    rw [abs_lt] at hA' hB'
    exact Or.inl (Or.inl (Or.inr ⟨by linarith [hA'.2], by linarith [hB'.1]⟩))
  have hlo : P.real {ω | S n ω ≤ u - δ} ≤ P.real {ω | S n ω ≤ l + δ} +
      P.real {ω | L n ω ≤ S n ω ∧ S n ω ≤ U n ω} + P.real {ω | δ ≤ |L n ω - l|} +
        P.real {ω | δ ≤ |U n ω - u|} :=
    (measureReal_mono hsub_lo).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Asymptotic coverage of the percentile, BC and percentile-t intervals -/

/-- ECON Theorem 10.13.
Core percentile-coverage step at random levels. Under (10.18) and (10.19) with `a_n > 0` and a
continuous limit law `μ` symmetric about zero and strictly increasing at its `α/2` and `1 - α/2`
quantiles, if random levels `ℓ_lo → α/2` and `ℓ_hi → 1 - α/2` in probability (with values in
`(0,1)`), then `P(q*_{ℓ_lo} ≤ θ ≤ q*_{ℓ_hi}) → 1 - α`, where `q*_p` is the `p`-quantile of the
bootstrap law of `θ̂*`. -/
theorem tendsto_percentileCoverage_of_levels
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {θhat : ℕ → Ω → ℝ} {θs : ∀ n, Ω → Ωs n → ℝ}
    (hθs : ∀ n ω, Measurable (θs n ω)) {θ : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_cont : ∀ x, μ {x} = 0)
    (hμ_symm : μ.map (fun u => -u) = μ)
    (h1018 : TendstoInDistribution (fun n ω => a n * (θhat n ω - θ)) atTop id (fun _ => P) μ)
    (h1019 : TendstoInDistStar P κ (fun n ω ωs => a n * (θs n ω ωs - θhat n ω)) μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hstrict_lo : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (α / 2)))
    (hstrict_hi : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (1 - α / 2)))
    {ℓlo ℓhi : ℕ → Ω → ℝ} (hℓlo_mem : ∀ n ω, 0 < ℓlo n ω ∧ ℓlo n ω < 1)
    (hℓhi_mem : ∀ n ω, 0 < ℓhi n ω ∧ ℓhi n ω < 1)
    (hℓlo : TendstoInMeasure P ℓlo atTop (fun _ => α / 2))
    (hℓhi : TendstoInMeasure P ℓhi atTop (fun _ => 1 - α / 2)) :
    Tendsto (fun n => P.real {ω | cdfQuantile ((κ n ω).map (θs n ω)) (ℓlo n ω) ≤ θ ∧
      θ ≤ cdfQuantile ((κ n ω).map (θs n ω)) (ℓhi n ω)}) atTop (𝓝 (1 - α)) := by
  have hlo0 : 0 < α / 2 := by linarith
  have hlo1 : α / 2 < 1 := by linarith
  have hhi0 : 0 < 1 - α / 2 := by linarith
  have hhi1 : 1 - α / 2 < 1 := by linarith
  set L : ℕ → Ω → Measure ℝ := fun n ω => (κ n ω).map (θs n ω) with hLdef
  set g : ℕ → Ω → ℝ → ℝ := fun n ω t => a n * (t - θhat n ω) with hgdef
  have hg_mono : ∀ n ω, StrictMono (g n ω) := fun n ω s t hst =>
    mul_lt_mul_of_pos_left (sub_lt_sub_right hst _) (ha n)
  have hg_cont : ∀ n ω, Continuous (g n ω) := fun n ω => by
    simp only [hgdef]; fun_prop
  have hcdfG : ∀ n ω x, cdf ((L n ω).map (g n ω)) x =
      (κ n ω).real {ωs | a n * (θs n ω ωs - θhat n ω) ≤ x} := by
    intro n ω x
    rw [cdf_eq_real, hLdef, Measure.map_map (hg_cont n ω).measurable (hθs n ω),
      map_measureReal_apply ((hg_cont n ω).measurable.comp (hθs n ω)) measurableSet_Iic]
    rfl
  have hG : ∀ x, TendstoInMeasure P (fun n ω => cdf ((L n ω).map (g n ω)) x) atTop
      (fun _ => cdf μ x) := by
    intro x
    simp_rw [hcdfG]
    rw [cdf_eq_real]
    exact h1019 x (hμ_cont x)
  have hquant : ∀ {β : ℝ} {ℓ : ℕ → Ω → ℝ}, 0 < β → β < 1 →
      StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ β) →
      (∀ n ω, 0 < ℓ n ω ∧ ℓ n ω < 1) → TendstoInMeasure P ℓ atTop (fun _ => β) →
      TendstoInMeasure P (fun n ω => a n * (cdfQuantile (L n ω) (ℓ n ω) - θhat n ω)) atTop
        (fun _ => cdfQuantile μ β) := by
    intro β ℓ hβ0 hβ1 hst hmem hℓ
    have h := tendstoInMeasure_cdfPseudoInverse (G := fun n ω => cdf ((L n ω).map (g n ω)))
      (fun n ω => monotone_cdf _) hst
      (cdf_cdfQuantile_of_measure_singleton μ hβ0 hβ1 (hμ_cont _)) hG hℓ
    have heq : (fun n ω => a n * (cdfQuantile (L n ω) (ℓ n ω) - θhat n ω)) =
        fun n ω => StatLean.HypothesisTesting.cdfPseudoInverse (cdf ((L n ω).map (g n ω)))
          (ℓ n ω) := by
      funext n ω
      have := cdfQuantile_map_of_strictMono (L n ω) (hg_mono n ω) (hg_cont n ω)
        (hmem n ω).1 (hmem n ω).2
      exact this.symm
    rw [heq]
    exact h
  have hqlo := tendstoInMeasure_neg_const (hquant hlo0 hlo1 hstrict_lo hℓlo_mem hℓlo)
  have hqhi := tendstoInMeasure_neg_const (hquant hhi0 hhi1 hstrict_hi hℓhi_mem hℓhi)
  have hξle : cdfQuantile μ (α / 2) ≤ cdfQuantile μ (1 - α / 2) :=
    cdfQuantile_mono μ hlo0 (by linarith) hhi1
  have hFcont := continuous_cdf_of_measure_singleton μ hμ_cont
  have hmain := tendsto_measureReal_random_Icc (S := fun n ω => a n * (θhat n ω - θ))
    h1018.forall_aemeasurable (neg_le_neg hξle) hFcont.continuousAt hFcont.continuousAt
    (fun x => tendsto_measureReal_le_of_tendstoInDistribution h1018 (hμ_cont x)) hqhi hqlo
  have hlim : cdf μ (-cdfQuantile μ (α / 2)) - cdf μ (-cdfQuantile μ (1 - α / 2)) = 1 - α := by
    rw [cdf_neg_eq_one_sub_of_map_neg μ hμ_symm (hμ_cont _),
      cdf_neg_eq_one_sub_of_map_neg μ hμ_symm (hμ_cont _),
      cdf_cdfQuantile_of_measure_singleton μ hlo0 hlo1 (hμ_cont _),
      cdf_cdfQuantile_of_measure_singleton μ hhi0 hhi1 (hμ_cont _)]
    ring
  rw [hlim] at hmain
  refine hmain.congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  have han := ha n
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- ECON Theorem 10.13.
Asymptotic validity of Efron's percentile interval. Assume (10.18)
`a_n (θ̂ - θ) →d ξ` and (10.19) `a_n (θ̂* - θ̂) →d* ξ` with `a_n > 0`, where the law `μ` of `ξ` is
continuous, symmetric about zero, and strictly increasing at its `α/2` and `1 - α/2` quantiles
(needed for quantile convergence). With ideal bootstrap quantiles (`B = ∞`),
`P(θ ∈ C^pc) → 1 - α`. -/
theorem theorem_10_13
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {θhat : ℕ → Ω → ℝ} {θs : ∀ n, Ω → Ωs n → ℝ}
    (hθs : ∀ n ω, Measurable (θs n ω)) {θ : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_cont : ∀ x, μ {x} = 0)
    (hμ_symm : μ.map (fun u => -u) = μ)
    (h1018 : TendstoInDistribution (fun n ω => a n * (θhat n ω - θ)) atTop id (fun _ => P) μ)
    (h1019 : TendstoInDistStar P κ (fun n ω ωs => a n * (θs n ω ωs - θhat n ω)) μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hstrict_lo : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (α / 2)))
    (hstrict_hi : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (1 - α / 2))) :
    Tendsto (fun n => P.real {ω | θ ∈ percentileInterval ((κ n ω).map (θs n ω)) α}) atTop
      (𝓝 (1 - α)) :=
  tendsto_percentileCoverage_of_levels hθs ha hμ_cont hμ_symm h1018 h1019 hα0 hα1 hstrict_lo
    hstrict_hi (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ _ => ⟨by linarith, by linarith⟩)
    (tendstoInMeasure_const_self P _) (tendstoInMeasure_const_self P _)

/-- ECON Result (10.17 asymptotic BC coverage).
Continuous mapping for convergence in probability to a constant. -/
theorem tendstoInMeasure_comp_of_continuousAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {c : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g c)
    (h : TendstoInMeasure P f atTop (fun _ => c)) :
    TendstoInMeasure P (fun n ω => g (f n ω)) atTop (fun _ => g c) := by
  rw [tendstoInMeasure_const_iff_abs] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hg'⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun _ => zero_le)
    (fun n => measure_mono ?_)
  intro ω hω
  have hω' : ε ≤ |g (f n ω) - g c| := hω
  show δ ≤ |f n ω - c|
  by_contra hlt
  push Not at hlt
  have h2 := hg' (x := f n ω) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at h2
  linarith

/-- ECON Result (10.17 asymptotic BC coverage).
The `N(0,1)` distribution function equals `1/2` at zero. -/
theorem cdf_stdGaussian_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h := cdf_neg_eq_one_sub_of_map_neg (gaussianReal 0 1) stdGaussian_map_neg
    (stdGaussian_measure_singleton 0)
  rw [neg_zero] at h
  linarith

/-- ECON Result (10.17 asymptotic BC coverage).
Asymptotic validity of the bias-corrected percentile interval (10.25). Under the hypotheses of
Theorem 10.13 (`ξ` continuous, symmetric about zero, strictly increasing at its `α/2` and
`1 - α/2` quantiles), `p* → 1/2`, so `ẑ₀ = Φ⁻¹(p*) → 0` and the BC levels
`Φ(z_β + 2 ẑ₀) → β` in probability. Hence `P(θ ∈ C^bc) → 1 - α` (ideal bootstrap quantiles). -/
theorem result_10_17_asymptotic_bc_coverage
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {θhat : ℕ → Ω → ℝ} {θs : ∀ n, Ω → Ωs n → ℝ}
    (hθs : ∀ n ω, Measurable (θs n ω)) {θ : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_cont : ∀ x, μ {x} = 0)
    (hμ_symm : μ.map (fun u => -u) = μ)
    (h1018 : TendstoInDistribution (fun n ω => a n * (θhat n ω - θ)) atTop id (fun _ => P) μ)
    (h1019 : TendstoInDistStar P κ (fun n ω ωs => a n * (θs n ω ωs - θhat n ω)) μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hstrict_lo : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (α / 2)))
    (hstrict_hi : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (1 - α / 2))) :
    Tendsto (fun n => P.real {ω | θ ∈ bcInterval (gaussianReal 0 1) ((κ n ω).map (θs n ω))
      (θhat n ω) α}) atTop (𝓝 (1 - α)) := by
  have hpstar : TendstoInMeasure P
      (fun n ω => bootPStar ((κ n ω).map (θs n ω)) (θhat n ω)) atTop (fun _ => 1 / 2) := by
    have h := h1019 0 (hμ_cont 0)
    have hhalf : μ.real (Iic 0) = 1 / 2 := by
      have h0 := cdf_neg_eq_one_sub_of_map_neg μ hμ_symm (hμ_cont 0)
      rw [neg_zero] at h0
      rw [← cdf_eq_real]
      linarith
    rw [hhalf] at h
    have heq : (fun n ω => bootPStar ((κ n ω).map (θs n ω)) (θhat n ω)) =
        fun n ω => (κ n ω).real {ωs | a n * (θs n ω ωs - θhat n ω) ≤ 0} := by
      funext n ω
      rw [bootPStar, map_measureReal_apply (hθs n ω) measurableSet_Iic]
      congr 1
      ext ωs
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      have han := ha n
      constructor
      · intro hle
        nlinarith
      · intro hle
        by_contra hc
        push Not at hc
        have := mul_pos han (sub_pos.mpr hc)
        linarith
    rw [heq]
    exact h
  have hz0 : TendstoInMeasure P (fun n ω => cdfQuantile (gaussianReal 0 1)
      (bootPStar ((κ n ω).map (θs n ω)) (θhat n ω))) atTop (fun _ => 0) :=
    tendstoInMeasure_cdfPseudoInverse (G := fun _ _ x => cdf (gaussianReal 0 1) x)
      (F := fun x => cdf (gaussianReal 0 1) x) (fun _ _ => monotone_cdf _)
      ⟨fun _ hy => strictMono_cdf_stdGaussian hy, fun _ hz => strictMono_cdf_stdGaussian hz⟩
      cdf_stdGaussian_zero (fun _ => tendstoInMeasure_const_self P _) hpstar
  have hlev : ∀ {β : ℝ}, 0 < β → β < 1 → TendstoInMeasure P
      (fun n ω => bcLevel (gaussianReal 0 1)
        (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θhat n ω))) β)
      atTop (fun _ => β) := by
    intro β hβ0 hβ1
    have hc := continuous_cdf_of_measure_singleton (gaussianReal 0 1) stdGaussian_measure_singleton
    have hgc : Continuous fun z : ℝ =>
        cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) β + 2 * z) :=
      hc.comp (continuous_const.add (continuous_const.mul continuous_id))
    have h := tendstoInMeasure_comp_of_continuousAt hgc.continuousAt hz0
    simp only [mul_zero, add_zero, cdf_stdGaussian_cdfQuantile hβ0 hβ1] at h
    exact h
  exact tendsto_percentileCoverage_of_levels hθs ha hμ_cont hμ_symm h1018 h1019 hα0 hα1
    hstrict_lo hstrict_hi
    (ℓlo := fun n ω => bcLevel (gaussianReal 0 1)
        (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θhat n ω))) (α / 2))
    (ℓhi := fun n ω => bcLevel (gaussianReal 0 1)
        (cdfQuantile (gaussianReal 0 1) (bootPStar ((κ n ω).map (θs n ω)) (θhat n ω)))
          (1 - α / 2))
    (fun _ _ => ⟨cdf_stdGaussian_pos _, cdf_stdGaussian_lt_one _⟩)
    (fun _ _ => ⟨cdf_stdGaussian_pos _, cdf_stdGaussian_lt_one _⟩)
    (hlev (by linarith) (by linarith)) (hlev (by linarith) (by linarith))

/-! ### Percentile-t interval -/

/-- ECON Theorem 10.14.
The percentile-t interval (10.32) `C^pt = [θ̂ - s q*_{1-α/2}, θ̂ - s q*_{α/2}]`, where `ν` is the
bootstrap law of `T*` and `q*_p = cdfQuantile ν p`. -/
def percentileTInterval (ν : Measure ℝ) (θhat s α : ℝ) : Set ℝ :=
  Icc (θhat - s * cdfQuantile ν (1 - α / 2)) (θhat - s * cdfQuantile ν (α / 2))

/-- ECON Theorem 10.14.
Bootstrap quantile consistency: if `Zs →d* ξ` with `ξ` continuous and `F_ξ` strictly increasing at
its `β` quantile, the ideal bootstrap `β` quantile converges in probability to that of `ξ`. -/
theorem tendstoInMeasure_bootQuantile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {Zs : ∀ n, Ω → Ωs n → ℝ} (hZs : ∀ n ω, Measurable (Zs n ω))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_cont : ∀ x, μ {x} = 0)
    (hZ : TendstoInDistStar P κ Zs μ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hstrict : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ β)) :
    TendstoInMeasure P (fun n ω => cdfQuantile ((κ n ω).map (Zs n ω)) β) atTop
      (fun _ => cdfQuantile μ β) := by
  have hG : ∀ x, TendstoInMeasure P (fun n ω => cdf ((κ n ω).map (Zs n ω)) x) atTop
      (fun _ => cdf μ x) := by
    intro x
    have heq : (fun n ω => cdf ((κ n ω).map (Zs n ω)) x) =
        fun n ω => (κ n ω).real {ωs | Zs n ω ωs ≤ x} := by
      funext n ω
      rw [cdf_eq_real, map_measureReal_apply (hZs n ω) measurableSet_Iic]
      rfl
    rw [heq, cdf_eq_real]
    exact hZ x (hμ_cont x)
  exact tendstoInMeasure_cdfPseudoInverse (G := fun n ω x => cdf ((κ n ω).map (Zs n ω)) x)
    (fun n ω => monotone_cdf _) hstrict
    (cdf_cdfQuantile_of_measure_singleton μ hβ0 hβ1 (hμ_cont _)) hG
    (tendstoInMeasure_const_self P β)

/-- ECON Theorem 10.14.
Asymptotic validity of the percentile-t interval. Assume (10.30) `T = (θ̂ - θ)/s →d ξ` and
(10.31) `T* →d* ξ`, with `ξ` continuous and `F_ξ` strictly increasing at its `α/2` and `1 - α/2`
quantiles (needed for quantile convergence, and no symmetry is required), and `P(s > 0) → 1`.
With ideal bootstrap quantiles, `P(θ ∈ C^pt) → 1 - α`. -/
theorem theorem_10_14
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {θhat s : ℕ → Ω → ℝ} {Ts : ∀ n, Ω → Ωs n → ℝ}
    (hTs : ∀ n ω, Measurable (Ts n ω)) {θ : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_cont : ∀ x, μ {x} = 0)
    (h1030 : TendstoInDistribution (fun n ω => (θhat n ω - θ) / s n ω) atTop id (fun _ => P) μ)
    (h1031 : TendstoInDistStar P κ Ts μ)
    (hs : Tendsto (fun n => P {ω | s n ω ≤ 0}) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hstrict_lo : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (α / 2)))
    (hstrict_hi : StatLean.HypothesisTesting.StrictIncAt (cdf μ) (cdfQuantile μ (1 - α / 2))) :
    Tendsto (fun n => P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω)
      (s n ω) α}) atTop (𝓝 (1 - α)) := by
  have hlo0 : 0 < α / 2 := by linarith
  have hlo1 : α / 2 < 1 := by linarith
  have hhi0 : 0 < 1 - α / 2 := by linarith
  have hhi1 : 1 - α / 2 < 1 := by linarith
  have hqlo := tendstoInMeasure_bootQuantile hTs hμ_cont h1031 hlo0 hlo1 hstrict_lo
  have hqhi := tendstoInMeasure_bootQuantile hTs hμ_cont h1031 hhi0 hhi1 hstrict_hi
  have hFcont := continuous_cdf_of_measure_singleton μ hμ_cont
  have hD := tendsto_measureReal_random_Icc (S := fun n ω => (θhat n ω - θ) / s n ω)
    h1030.forall_aemeasurable (cdfQuantile_mono μ hlo0 (by linarith) hhi1)
    hFcont.continuousAt hFcont.continuousAt
    (fun x => tendsto_measureReal_le_of_tendstoInDistribution h1030 (hμ_cont x)) hqlo hqhi
  rw [cdf_cdfQuantile_of_measure_singleton μ hhi0 hhi1 (hμ_cont _),
    cdf_cdfQuantile_of_measure_singleton μ hlo0 hlo1 (hμ_cont _),
    show 1 - α / 2 - α / 2 = 1 - α by ring] at hD
  have hs' : Tendsto (fun n => P.real {ω | s n ω ≤ 0}) atTop (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
    rw [ENNReal.toReal_zero] at h2
    exact h2
  have hbound : ∀ n, |P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω)
      (s n ω) α} - P.real {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
        (θhat n ω - θ) / s n ω ∧ (θhat n ω - θ) / s n ω ≤
          cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)}| ≤ P.real {ω | s n ω ≤ 0} := by
    intro n
    have hCD : {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω) (s n ω) α} ⊆
        {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤ (θhat n ω - θ) / s n ω ∧
          (θhat n ω - θ) / s n ω ≤ cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)} ∪
        {ω | s n ω ≤ 0} := by
      intro ω hω
      have hω' : θhat n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2) ≤ θ ∧
          θ ≤ θhat n ω - s n ω * cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) := hω
      by_cases hsω : s n ω ≤ 0
      · exact Or.inr hsω
      push Not at hsω
      refine Or.inl ⟨?_, ?_⟩
      · rw [le_div_iff₀ hsω]
        nlinarith [hω'.2]
      · rw [div_le_iff₀ hsω]
        nlinarith [hω'.1]
    have hDC : {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤ (θhat n ω - θ) / s n ω ∧
          (θhat n ω - θ) / s n ω ≤ cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)} ⊆
        {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω) (s n ω) α} ∪
        {ω | s n ω ≤ 0} := by
      intro ω hω
      have hω' : cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤ (θhat n ω - θ) / s n ω ∧
          (θhat n ω - θ) / s n ω ≤ cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2) := hω
      by_cases hsω : s n ω ≤ 0
      · exact Or.inr hsω
      push Not at hsω
      have h1 := hω'.1
      have h2 := hω'.2
      rw [le_div_iff₀ hsω] at h1
      rw [div_le_iff₀ hsω] at h2
      refine Or.inl ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    have e1 := (measureReal_mono (μ := P) hCD).trans (measureReal_union_le _ _)
    have e2 := (measureReal_mono (μ := P) hDC).trans (measureReal_union_le _ _)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hdiff : Tendsto (fun n => P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω))
      (θhat n ω) (s n ω) α} - P.real {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
        (θhat n ω - θ) / s n ω ∧ (θhat n ω - θ) / s n ω ≤
          cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)}) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hs'
  have h3 := hD.add hdiff
  rw [add_zero] at h3
  exact h3.congr fun n => by ring

/-! ### Bootstrap t-ratio: conditional Slutsky -/

/-- ECON Result (10.19 bootstrap t-ratio normal limit).
If the limit law is attained as two different image laws, convergence in distribution transfers
from one representation of the limit to the other. -/
theorem tendstoInDistribution_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z W : ℝ → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TendstoInDistribution X atTop Z (fun _ => P) μ) (hW : AEMeasurable W ν)
    (heq : μ.map Z = ν.map W) : TendstoInDistribution X atTop W (fun _ => P) ν where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hW
  tendsto := by
    have e : (⟨ν.map W, inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨μ.map Z, inferInstance⟩ :=
      Subtype.ext heq.symm
    rw [e]
    exact h.tendsto

/-- ECON Result (10.19 bootstrap t-ratio normal limit).
`|√a - √b| ≤ |a - b| / √b` for `a ≥ 0` and `b > 0`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |√a - √b| ≤ |a - b| / √b := by
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have hsa : 0 ≤ √a := Real.sqrt_nonneg a
  rw [le_div_iff₀ hsb]
  have h1 : a - b = (√a - √b) * (√a + √b) := by
    linear_combination (-1 : ℝ) * Real.sq_sqrt ha + Real.sq_sqrt hb.le
  have h2 : |a - b| = |√a - √b| * (√a + √b) := by
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ √a + √b)]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- ECON Result (10.19 bootstrap t-ratio normal limit).
If `|w - v| ≤ min (v/2) (δ √v / (|x| + 1))` with `v, δ > 0`, then `w > 0` and
`|x √w - x √v| ≤ δ`. -/
theorem abs_mul_sqrt_sub_le {x v w δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hw : |w - v| ≤ min (v / 2) (δ * √v / (|x| + 1))) :
    0 < w ∧ |x * √w - x * √v| ≤ δ := by
  have h1 := min_le_left (v / 2) (δ * √v / (|x| + 1))
  have h2 := min_le_right (v / 2) (δ * √v / (|x| + 1))
  have hw2 : v / 2 ≤ w := by
    have := (abs_le.mp (hw.trans h1)).1
    linarith
  have hwpos : 0 < w := by linarith
  have hsv : 0 < √v := Real.sqrt_pos.mpr hv
  have hx1 : 0 < |x| + 1 := by positivity
  have hs := abs_sqrt_sub_sqrt_le hwpos.le hv
  refine ⟨hwpos, ?_⟩
  rw [← mul_sub, abs_mul]
  have h3 : |w - v| ≤ δ * √v / (|x| + 1) := hw.trans h2
  have h4 : |√w - √v| ≤ δ / (|x| + 1) := by
    refine hs.trans ?_
    rw [div_le_div_iff₀ hsv hx1]
    rw [le_div_iff₀ hx1] at h3
    linarith
  calc |x| * |√w - √v| ≤ |x| * (δ / (|x| + 1)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg x)
    _ ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hx1]
      nlinarith [abs_nonneg x]

/-- ECON Result (10.19 bootstrap t-ratio normal limit).
Conditional sandwich lemma (the conditional Slutsky step): if the bootstrap distribution function
of `X*` converges in probability to `F` at every point, `F` is continuous at `c`, and the events
`E` are squeezed between `{X* ≤ c - δ}` and `{X* ≤ c + δ}` up to exceptional events whose
bootstrap probability tends to zero in probability, then `P*(E) → F(c)` in probability. No
measurability of the events is needed. -/
theorem tendstoInMeasure_kernel_sandwich
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {Xs : ∀ n, Ω → Ωs n → ℝ} {F : ℝ → ℝ} {c : ℝ}
    (hFc : ContinuousAt F c)
    (hX : ∀ x, TendstoInMeasure P (fun n ω => (κ n ω).real {ωs | Xs n ω ωs ≤ x}) atTop
      (fun _ => F x))
    {E : ∀ n, Ω → Set (Ωs n)} {Bad : ℝ → ∀ n, Ω → Set (Ωs n)}
    (hup : ∀ δ, 0 < δ → ∀ n ω, E n ω ⊆ {ωs | Xs n ω ωs ≤ c + δ} ∪ Bad δ n ω)
    (hlo : ∀ δ, 0 < δ → ∀ n ω, {ωs | Xs n ω ωs ≤ c - δ} ⊆ E n ω ∪ Bad δ n ω)
    (hBad : ∀ δ, 0 < δ →
      TendstoInMeasure P (fun n ω => (κ n ω).real (Bad δ n ω)) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => (κ n ω).real (E n ω)) atTop (fun _ => F c) := by
  rw [tendstoInMeasure_const_iff_abs]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.mp hFc (ε / 3) hε3
  have hδ2 : 0 < δ / 2 := by positivity
  have e1 : |F (c + δ / 2) - F c| < ε / 3 := by
    have := @hF (c + δ / 2) (by
      rw [Real.dist_eq, show c + δ / 2 - c = δ / 2 by ring, abs_of_pos hδ2]; linarith)
    rwa [Real.dist_eq] at this
  have e2 : |F (c - δ / 2) - F c| < ε / 3 := by
    have := @hF (c - δ / 2) (by
      rw [Real.dist_eq, show c - δ / 2 - c = -(δ / 2) by ring, abs_neg, abs_of_pos hδ2]
      linarith)
    rwa [Real.dist_eq] at this
  have A := tendstoInMeasure_const_iff_abs.mp (hX (c + δ / 2)) (ε / 3) hε3
  have B := tendstoInMeasure_const_iff_abs.mp (hX (c - δ / 2)) (ε / 3) hε3
  have C := tendstoInMeasure_const_iff_abs.mp (hBad (δ / 2) hδ2) (ε / 3) hε3
  have hsum := (A.add B).add C
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    (fun n => ?_)
  refine (measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  have hω' : ε ≤ |(κ n ω).real (E n ω) - F c| := hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  obtain ⟨⟨hA, hB⟩, hC⟩ := hcon
  rw [abs_lt] at hA hB hC e1 e2
  have u1 : (κ n ω).real (E n ω) ≤
      (κ n ω).real {ωs | Xs n ω ωs ≤ c + δ / 2} + (κ n ω).real (Bad (δ / 2) n ω) :=
    (measureReal_mono (hup _ hδ2 n ω)).trans (measureReal_union_le _ _)
  have u2 : (κ n ω).real {ωs | Xs n ω ωs ≤ c - δ / 2} ≤
      (κ n ω).real (E n ω) + (κ n ω).real (Bad (δ / 2) n ω) :=
    (measureReal_mono (hlo _ hδ2 n ω)).trans (measureReal_union_le _ _)
  have hlt : |(κ n ω).real (E n ω) - F c| < ε :=
    abs_lt.mpr ⟨by linarith [hB.1, hC.2, e2.1], by linarith [hA.2, hC.2, e1.2]⟩
  linarith

/-- ECON Result (10.19 bootstrap t-ratio normal limit).
`N(0, V)` is the image of `N(0,1)` under `x ↦ x √V`. -/
theorem gaussianReal_eq_map_mul_sqrt (V : ℝ≥0) :
    gaussianReal 0 V = (gaussianReal 0 1).map (fun x => x * √(V : ℝ)) := by
  rw [gaussianReal_map_mul_const]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mk, mul_one, Real.sq_sqrt V.coe_nonneg]

/-- ECON Result (10.19 bootstrap t-ratio normal limit).
Bootstrap t-ratio normal limit. Assume the scalar conclusions of Theorems 6.10, 10.7 and 10.8:
`X = √n (θ̂ - θ) →d N(0, V)` with `V > 0`, `V̂ →p V`, `X* = √n (θ̂* - θ̂) →d* N(0, V)` and
`V̂* →p* V`. Then `T = X / √V̂ = (θ̂ - θ)/s(θ̂) →d N(0,1)` and
`T* = X* / √V̂* = (θ̂* - θ̂)/s(θ̂*) →d* N(0,1)`. -/
theorem result_10_19_bootstrap_t_ratio_normal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {X Vhat : ℕ → Ω → ℝ} {Xs Vs : ∀ n, Ω → Ωs n → ℝ} {V : ℝ≥0}
    (hV0 : V ≠ 0)
    (hX : TendstoInDistribution X atTop id (fun _ => P) (gaussianReal 0 V))
    (hVhat : TendstoInMeasure P Vhat atTop (fun _ => (V : ℝ)))
    (hVhat_meas : ∀ n, AEMeasurable (Vhat n) P)
    (hXs : TendstoInDistStar P κ Xs (gaussianReal 0 V))
    (hVs : TendstoInProbStar P κ Vs (fun _ => (V : ℝ))) :
    TendstoInDistribution (fun n ω => X n ω / √(Vhat n ω)) atTop id (fun _ => P)
        (gaussianReal 0 1) ∧
      TendstoInDistStar P κ (fun n ω ωs => Xs n ω ωs / √(Vs n ω ωs)) (gaussianReal 0 1) := by
  have hVpos : (0 : ℝ) < V := lt_of_le_of_ne V.coe_nonneg (fun h => hV0 (NNReal.coe_eq_zero.mp h.symm))
  have hsV : 0 < √(V : ℝ) := Real.sqrt_pos.mpr hVpos
  have hlaw := gaussianReal_eq_map_mul_sqrt V
  have hm : StrictMono fun x : ℝ => x * √(V : ℝ) := fun s t hst => mul_lt_mul_of_pos_right hst hsV
  have hmc : Continuous fun x : ℝ => x * √(V : ℝ) := by fun_prop
  have hnull : ∀ y, gaussianReal 0 V {y} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hV0
    intro y
    exact measure_singleton y
  refine ⟨?_, ?_⟩
  · have joint := TendstoInDistribution.prodMk_of_tendstoInMeasure_const X Vhat id hX hVhat
      hVhat_meas
    have hcont : ∀ᵐ x ∂(gaussianReal 0 V), ContinuousAt (fun p : ℝ × ℝ => p.1 / √p.2)
        (id x, (V : ℝ)) := by
      refine Filter.Eventually.of_forall fun x => ?_
      exact continuousAt_fst.div (Real.continuous_sqrt.continuousAt.comp continuousAt_snd)
        hsV.ne'
    have cmt := Hansen_PSE.Common.tendstoInDistribution_comp_of_ae_continuousAt joint
      (measurable_fst.div measurable_snd.sqrt) hcont
    refine tendstoInDistribution_of_map_eq cmt aemeasurable_id ?_
    rw [Measure.map_id]
    simp only [Pi.div_apply, id_eq, div_eq_mul_inv]
    rw [gaussianReal_map_mul_const]
    congr 1
    · ring
    · ext
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt V.coe_nonneg]
      exact inv_mul_cancel₀ hVpos.ne'
  · intro x _
    have hXcdf : ∀ y, TendstoInMeasure P (fun n ω => (κ n ω).real {ωs | Xs n ω ωs ≤ y}) atTop
        (fun _ => cdf (gaussianReal 0 V) y) := fun y => by
      rw [cdf_eq_real]
      exact hXs y (hnull y)
    have hFc : ContinuousAt (fun y => cdf (gaussianReal 0 V) y) (x * √(V : ℝ)) :=
      (continuous_cdf_of_measure_singleton _ hnull).continuousAt
    have hval : cdf (gaussianReal 0 V) (x * √(V : ℝ)) = (gaussianReal 0 1).real (Iic x) := by
      rw [← cdf_eq_real, hlaw]
      exact cdf_map_apply_of_strictMono (gaussianReal 0 1) hm hmc x
    rw [← hval]
    refine tendstoInMeasure_kernel_sandwich (c := x * √(V : ℝ)) hFc hXcdf
      (Bad := fun δ n ω => {ωs | min ((V : ℝ) / 2) (δ * √(V : ℝ) / (|x| + 1)) <
        dist (Vs n ω ωs) (V : ℝ)}) ?_ ?_ ?_
    · intro δ hδ n ω ωs hωs
      have hωs' : Xs n ω ωs / √(Vs n ω ωs) ≤ x := hωs
      by_cases hb : min ((V : ℝ) / 2) (δ * √(V : ℝ) / (|x| + 1)) < dist (Vs n ω ωs) (V : ℝ)
      · exact Or.inr hb
      push Not at hb
      rw [Real.dist_eq] at hb
      obtain ⟨hwpos, hclose⟩ := abs_mul_sqrt_sub_le hVpos hδ hb
      have hsw : 0 < √(Vs n ω ωs) := Real.sqrt_pos.mpr hwpos
      rw [div_le_iff₀ hsw] at hωs'
      have := (abs_le.mp hclose).2
      refine Or.inl ?_
      show Xs n ω ωs ≤ x * √(V : ℝ) + δ
      linarith
    · intro δ hδ n ω ωs hωs
      have hωs' : Xs n ω ωs ≤ x * √(V : ℝ) - δ := hωs
      by_cases hb : min ((V : ℝ) / 2) (δ * √(V : ℝ) / (|x| + 1)) < dist (Vs n ω ωs) (V : ℝ)
      · exact Or.inr hb
      push Not at hb
      rw [Real.dist_eq] at hb
      obtain ⟨hwpos, hclose⟩ := abs_mul_sqrt_sub_le hVpos hδ hb
      have hsw : 0 < √(Vs n ω ωs) := Real.sqrt_pos.mpr hwpos
      have := (abs_le.mp hclose).1
      refine Or.inl ?_
      show Xs n ω ωs / √(Vs n ω ωs) ≤ x
      rw [div_le_iff₀ hsw]
      linarith
    · intro δ hδ
      have hη : 0 < min ((V : ℝ) / 2) (δ * √(V : ℝ) / (|x| + 1)) :=
        lt_min (by linarith) (by positivity)
      exact hVs _ hη

/-! ### Gaussian-weighted polynomial bounds (Edgeworth algebra) -/

/-- ECON Theorem 10.15.
`|x|^k φ(x) ≤ 2^k k!` for the standard normal density `φ`. -/
theorem abs_pow_mul_gaussianPDF_le (k : ℕ) (x : ℝ) :
    |x| ^ k * gaussianPDFReal 0 1 x ≤ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    linarith [Real.pi_gt_three]
  have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpow2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpdf_le : gaussianPDFReal 0 1 x ≤ Real.exp (-x ^ 2 / 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ 1 * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hinv_le1 (Real.exp_pos _).le
      _ = Real.exp (-x ^ 2 / 2) := one_mul _
  by_cases hx1 : |x| ≤ 1
  · have hpk : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
    have hexp_le1 : Real.exp (-x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hprod_le1 : |x| ^ k * gaussianPDFReal 0 1 x ≤ 1 := by
      calc |x| ^ k * gaussianPDFReal 0 1 x
          ≤ 1 * 1 :=
            mul_le_mul hpk (hpdf_le.trans hexp_le1) (gaussianPDFReal_nonneg 0 1 x) zero_le_one
        _ = 1 := one_mul 1
    exact hprod_le1.trans (by nlinarith)
  · have hx_gt1 : 1 < |x| := not_le.mp hx1
    have hpk_le_2k : |x| ^ k ≤ |x| ^ (2 * k) :=
      pow_le_pow_right₀ hx_gt1.le (by omega)
    have hrew_2k : |x| ^ (2 * k) = (2 : ℝ) ^ k * (x ^ 2 / 2) ^ k := by
      rw [pow_mul, sq_abs, ← mul_pow]
      congr 1; ring
    have hexp_bound : (x ^ 2 / 2) ^ k ≤ Real.exp (x ^ 2 / 2) * (Nat.factorial k : ℝ) :=
      (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) k)
    calc |x| ^ k * gaussianPDFReal 0 1 x
        ≤ |x| ^ (2 * k) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul hpk_le_2k hpdf_le (gaussianPDFReal_nonneg 0 1 x)
            (pow_nonneg (abs_nonneg x) _)
      _ = (2 : ℝ) ^ k * ((x ^ 2 / 2) ^ k * Real.exp (-x ^ 2 / 2)) := by
          rw [hrew_2k]; ring
      _ ≤ (2 : ℝ) ^ k * ((Real.exp (x ^ 2 / 2) * (Nat.factorial k : ℝ)) *
            Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le) (by positivity)
      _ = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
          have hexp0 : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
            rw [← Real.exp_add, show x ^ 2 / 2 + (-x ^ 2 / 2) = 0 from by ring, Real.exp_zero]
          calc (2 : ℝ) ^ k * ((Real.exp (x ^ 2 / 2) * (Nat.factorial k : ℝ)) *
                Real.exp (-x ^ 2 / 2))
              = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) *
                  (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
            _ = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by rw [hexp0, mul_one]

/-- ECON Theorem 10.15.
A polynomial times the standard normal density is bounded. -/
theorem exists_bound_poly_mul_gaussianPDF (p : Polynomial ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |p.eval x * gaussianPDFReal 0 1 x| ≤ B := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| *
      ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)),
    Finset.sum_nonneg fun k _ => by positivity, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_assoc, abs_mul, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_gaussianPDF_le k x) (abs_nonneg _)

/-- ECON Theorem 10.15.
Derivative of a polynomial times the standard normal density: `(p φ)' = (p' - X p) φ`. -/
theorem hasDerivAt_poly_mul_gaussianPDF (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => p.eval y * gaussianPDFReal 0 1 y)
      ((Polynomial.derivative p - Polynomial.X * p).eval x * gaussianPDFReal 0 1 x) x := by
  have hmul := (p.hasDerivAt x).fun_mul (Hansen_PSE.Ch05.hasDerivAt_stdNormalPDF' x)
  exact hmul.congr_deriv (by
    simp only [Hansen_PSE.Ch05.stdNormalPDF, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
    ring)

/-- ECON Theorem 10.15.
A polynomial times the standard normal density is Lipschitz. -/
theorem exists_lipschitz_poly_mul_gaussianPDF (p : Polynomial ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |p.eval x * gaussianPDFReal 0 1 x - p.eval y * gaussianPDFReal 0 1 y| ≤ L * |x - y| := by
  obtain ⟨L, hL_nn, hL_bdd⟩ :=
    exists_bound_poly_mul_gaussianPDF (Polynomial.derivative p - Polynomial.X * p)
  refine ⟨L, hL_nn, fun x y => ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => p.eval z * gaussianPDFReal 0 1 z)
    (f' := fun z : ℝ =>
      (Polynomial.derivative p - Polynomial.X * p).eval z * gaussianPDFReal 0 1 z)
    (x := y) (y := x)
    (fun z _ => (hasDerivAt_poly_mul_gaussianPDF p z).hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hL_bdd z)
    trivial trivial
  simpa only [Real.norm_eq_abs] using hmvt

/-- ECON Theorem 10.15.
The standard normal density is at most `1/√(2π)`. -/
theorem gaussianPDF_le_inv_sqrt_two_pi (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

/-- ECON Theorem 10.15.
The standard normal distribution function is Lipschitz with constant `1/√(2π)`. -/
theorem abs_cdf_stdGaussian_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |x - y| := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Hansen_PSE.Ch05.stdNormalCDF)
    (f' := Hansen_PSE.Ch05.stdNormalPDF)
    (x := y) (y := x)
    (fun z _ => (Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF z).hasDerivWithinAt)
    (fun z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
      exact gaussianPDF_le_inv_sqrt_two_pi z)
    trivial trivial
  simpa only [Real.norm_eq_abs, Hansen_PSE.Ch05.stdNormalCDF] using hmvt

/-- ECON Theorem 10.15.
The two-term Edgeworth approximant `Φ(x) + n^{-1/2} p₁(x) φ(x) + n⁻¹ p₂(x) φ(x)` appearing in
`Hansen_PSE.Ch09.HasEdgeworth`. -/
def edgeworthApprox (p₁ p₂ : Polynomial ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x + (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
    (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x

/-- ECON Theorem 10.15.
The Edgeworth approximants are Lipschitz uniformly in `n ≥ 1`. -/
theorem exists_lipschitz_edgeworthApprox (p₁ p₂ : Polynomial ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : ℝ,
      |edgeworthApprox p₁ p₂ n x - edgeworthApprox p₁ p₂ n y| ≤ L * |x - y| := by
  obtain ⟨L₁, hL₁, hLip₁⟩ := exists_lipschitz_poly_mul_gaussianPDF p₁
  obtain ⟨L₂, hL₂, hLip₂⟩ := exists_lipschitz_poly_mul_gaussianPDF p₂
  refine ⟨1 + L₁ + L₂, by positivity, fun n hn x y => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn'
  have hsq : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
  have hsq0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hni : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn'
  have hni0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    have : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    exact inv_le_one_of_one_le₀ this
  have hxy := abs_nonneg (x - y)
  have e : edgeworthApprox p₁ p₂ n x - edgeworthApprox p₁ p₂ n y =
      (cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y) +
      (Real.sqrt (n : ℝ))⁻¹ *
        (p₁.eval x * gaussianPDFReal 0 1 x - p₁.eval y * gaussianPDFReal 0 1 y) +
      (n : ℝ)⁻¹ * (p₂.eval x * gaussianPDFReal 0 1 x - p₂.eval y * gaussianPDFReal 0 1 y) := by
    unfold edgeworthApprox
    ring
  rw [e]
  have b1 : |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ 1 * |x - y| :=
    (abs_cdf_stdGaussian_sub_le x y).trans (mul_le_mul_of_nonneg_right hpi hxy)
  have b2 : |(Real.sqrt (n : ℝ))⁻¹ *
      (p₁.eval x * gaussianPDFReal 0 1 x - p₁.eval y * gaussianPDFReal 0 1 y)| ≤
        L₁ * |x - y| := by
    rw [abs_mul, abs_of_nonneg hsq0]
    calc (Real.sqrt (n : ℝ))⁻¹ *
          |p₁.eval x * gaussianPDFReal 0 1 x - p₁.eval y * gaussianPDFReal 0 1 y|
        ≤ 1 * |p₁.eval x * gaussianPDFReal 0 1 x - p₁.eval y * gaussianPDFReal 0 1 y| :=
          mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
      _ ≤ L₁ * |x - y| := by rw [one_mul]; exact hLip₁ x y
  have b3 : |(n : ℝ)⁻¹ *
      (p₂.eval x * gaussianPDFReal 0 1 x - p₂.eval y * gaussianPDFReal 0 1 y)| ≤
        L₂ * |x - y| := by
    rw [abs_mul, abs_of_nonneg hni0]
    calc (n : ℝ)⁻¹ *
          |p₂.eval x * gaussianPDFReal 0 1 x - p₂.eval y * gaussianPDFReal 0 1 y|
        ≤ 1 * |p₂.eval x * gaussianPDFReal 0 1 x - p₂.eval y * gaussianPDFReal 0 1 y| :=
          mul_le_mul_of_nonneg_right hni (abs_nonneg _)
      _ ≤ L₂ * |x - y| := by rw [one_mul]; exact hLip₂ x y
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- ECON Theorem 10.15.
Generalized-inverse bounds for the quantile of the law of a measurable statistic:
`β ≤ P(T ≤ q_β)` and `P(T ≤ y) ≤ β` for every `y < q_β`. -/
theorem cdfQuantile_map_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    β ≤ P.real {ω | T ω ≤ cdfQuantile (P.map T) β} ∧
      ∀ y < cdfQuantile (P.map T) β, P.real {ω | T ω ≤ y} ≤ β := by
  have hcdf : ∀ x, cdf (P.map T) x = P.real {ω | T ω ≤ x} := by
    intro x
    rw [cdf_eq_real, map_measureReal_apply hT measurableSet_Iic]
    rfl
  obtain ⟨h1, h2⟩ := cdfQuantile_spec (P.map T) hβ0 hβ1
  refine ⟨by rw [← hcdf]; exact h1, fun y hy => ?_⟩
  have h3 : (P.map T).real (Iic y) ≤ (P.map T).real (Iio (cdfQuantile (P.map T) β)) :=
    measureReal_mono (Iic_subset_Iio.mpr hy)
  rw [← cdf_eq_real, hcdf] at h3
  linarith

/-- ECON Theorem 10.15.
Local behaviour of the distribution function at its exact quantile under a two-term Edgeworth
expansion: there is `K ≥ 0` such that, eventually, for every `t ≥ 0`,
`β - K t - K/n ≤ G_n(q_β - t)` and `G_n(q_β + t) ≤ β + K t + K/n`. -/
theorem exists_edgeworth_quantile_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    {p₁ p₂ : Polynomial ℝ}
    (hEdge : Hansen_PSE.Ch09.HasEdgeworth (fun n x => P.real {ω | T n ω ≤ x}) p₁ p₂)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      β - K * t - K * (n : ℝ)⁻¹ ≤ P.real {ω | T n ω ≤ cdfQuantile (P.map (T n)) β - t} ∧
      P.real {ω | T n ω ≤ cdfQuantile (P.map (T n)) β + t} ≤ β + K * t + K * (n : ℝ)⁻¹ := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_edgeworthApprox p₁ p₂
  refine ⟨L + 2, by positivity, ?_⟩
  filter_upwards [hEdge 1 one_pos, eventually_ge_atTop 1] with n hn hn1 t ht
  have hE : ∀ x, |P.real {ω | T n ω ≤ x} - edgeworthApprox p₁ p₂ n x| ≤ (n : ℝ)⁻¹ := by
    intro x
    have h := hn x
    rw [one_mul] at h
    exact h
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
  obtain ⟨hq1, hq2⟩ := cdfQuantile_map_spec (P := P) (hT n) hβ0 hβ1
  have hLn := mul_nonneg hL hninv.le
  have hLt := mul_nonneg hL ht
  constructor
  · have a1 := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β - t))).1
    have a2 := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β))).2
    have l := hLip n hn1 (cdfQuantile (P.map (T n)) β - t) (cdfQuantile (P.map (T n)) β)
    rw [show cdfQuantile (P.map (T n)) β - t - cdfQuantile (P.map (T n)) β = -t by ring,
      abs_neg, abs_of_nonneg ht] at l
    have l' := (abs_le.mp l).1
    linarith
  · have hy : cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹ < cdfQuantile (P.map (T n)) β := by
      linarith
    have g1 := hq2 _ hy
    have a1 := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β + t))).2
    have a2 := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹))).1
    have l := hLip n hn1 (cdfQuantile (P.map (T n)) β + t)
      (cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹)
    rw [show cdfQuantile (P.map (T n)) β + t - (cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹) =
      t + (n : ℝ)⁻¹ by ring, abs_of_nonneg (show (0 : ℝ) ≤ t + (n : ℝ)⁻¹ by linarith)] at l
    have l' := (abs_le.mp l).2
    linarith

/-- ECON Theorem 10.15.
The coverage event of the percentile-t interval differs from `{q*_{α/2} ≤ T ≤ q*_{1-α/2}}` only
where `s ≤ 0`. -/
theorem abs_measureReal_percentileT_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (ν : Ω → Measure ℝ) (θhat s : Ω → ℝ) (θ α : ℝ) :
    |P.real {ω | θ ∈ percentileTInterval (ν ω) (θhat ω) (s ω) α} -
      P.real {ω | cdfQuantile (ν ω) (α / 2) ≤ (θhat ω - θ) / s ω ∧
        (θhat ω - θ) / s ω ≤ cdfQuantile (ν ω) (1 - α / 2)}| ≤ P.real {ω | s ω ≤ 0} := by
  have hCD : {ω | θ ∈ percentileTInterval (ν ω) (θhat ω) (s ω) α} ⊆
      {ω | cdfQuantile (ν ω) (α / 2) ≤ (θhat ω - θ) / s ω ∧
        (θhat ω - θ) / s ω ≤ cdfQuantile (ν ω) (1 - α / 2)} ∪ {ω | s ω ≤ 0} := by
    intro ω hω
    have hω' : θhat ω - s ω * cdfQuantile (ν ω) (1 - α / 2) ≤ θ ∧
        θ ≤ θhat ω - s ω * cdfQuantile (ν ω) (α / 2) := hω
    by_cases hsω : s ω ≤ 0
    · exact Or.inr hsω
    push Not at hsω
    refine Or.inl ⟨?_, ?_⟩
    · rw [le_div_iff₀ hsω]
      nlinarith [hω'.2]
    · rw [div_le_iff₀ hsω]
      nlinarith [hω'.1]
  have hDC : {ω | cdfQuantile (ν ω) (α / 2) ≤ (θhat ω - θ) / s ω ∧
        (θhat ω - θ) / s ω ≤ cdfQuantile (ν ω) (1 - α / 2)} ⊆
      {ω | θ ∈ percentileTInterval (ν ω) (θhat ω) (s ω) α} ∪ {ω | s ω ≤ 0} := by
    intro ω hω
    have hω' : cdfQuantile (ν ω) (α / 2) ≤ (θhat ω - θ) / s ω ∧
        (θhat ω - θ) / s ω ≤ cdfQuantile (ν ω) (1 - α / 2) := hω
    by_cases hsω : s ω ≤ 0
    · exact Or.inr hsω
    push Not at hsω
    have h1 := hω'.1
    have h2 := hω'.2
    rw [le_div_iff₀ hsω] at h1
    rw [div_le_iff₀ hsω] at h2
    refine Or.inl ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have e1 := (measureReal_mono (μ := P) hCD).trans (measureReal_union_le _ _)
  have e2 := (measureReal_mono (μ := P) hDC).trans (measureReal_union_le _ _)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- ECON Theorem 10.15.
Deterministic band estimate: if the distribution function of `T` satisfies the quantile window
bounds at `q_lo ≤ q_hi` (levels `β_lo`, `β_hi`, slack `K/m`) and the random endpoints satisfy
`P(m |Q - q| > 1) ≤ b`, then `|P(Q_lo ≤ T ≤ Q_hi) - (β_hi - β_lo)| ≤ (3 K_lo + 2 K_hi)/m + 2b`. -/
theorem abs_measureReal_band_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) {qlo qhi : ℝ} (hq : qlo ≤ qhi)
    {Qlo Qhi : Ω → ℝ} {m : ℝ} (hm : 0 < m) {βlo βhi Klo Khi b : ℝ} (hKlo : 0 ≤ Klo)
    (hwlo : ∀ t, 0 ≤ t → βlo - Klo * t - Klo * m⁻¹ ≤ P.real {ω | T ω ≤ qlo - t} ∧
      P.real {ω | T ω ≤ qlo + t} ≤ βlo + Klo * t + Klo * m⁻¹)
    (hwhi : ∀ t, 0 ≤ t → βhi - Khi * t - Khi * m⁻¹ ≤ P.real {ω | T ω ≤ qhi - t} ∧
      P.real {ω | T ω ≤ qhi + t} ≤ βhi + Khi * t + Khi * m⁻¹)
    (hblo : P.real {ω | 1 < m * |Qlo ω - qlo|} ≤ b)
    (hbhi : P.real {ω | 1 < m * |Qhi ω - qhi|} ≤ b) :
    |P.real {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} - (βhi - βlo)| ≤
      (3 * Klo + 2 * Khi) * m⁻¹ + 2 * b := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  have hgood : ∀ (Q : Ω → ℝ) (q : ℝ) (ω : Ω), ¬ (1 < m * |Q ω - q|) → |Q ω - q| ≤ m⁻¹ := by
    intro Q q ω h
    push Not at h
    rw [← one_div, le_div_iff₀ hm]
    linarith
  have hsub1 : {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} ⊆
      ({ω | T ω ≤ qhi + m⁻¹} \ {ω | T ω ≤ qlo - 2 * m⁻¹}) ∪ {ω | 1 < m * |Qlo ω - qlo|} ∪
        {ω | 1 < m * |Qhi ω - qhi|} := by
    intro ω hω
    have hω' : Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω := hω
    by_cases hl : 1 < m * |Qlo ω - qlo|
    · exact Or.inl (Or.inr hl)
    by_cases hh : 1 < m * |Qhi ω - qhi|
    · exact Or.inr hh
    have gl := abs_le.mp (hgood Qlo qlo ω hl)
    have gh := abs_le.mp (hgood Qhi qhi ω hh)
    refine Or.inl (Or.inl ⟨?_, ?_⟩)
    · show T ω ≤ qhi + m⁻¹
      linarith [hω'.2, gh.2]
    · show ¬ T ω ≤ qlo - 2 * m⁻¹
      push Not
      linarith [hω'.1, gl.1]
  have hmeas : MeasurableSet {ω | T ω ≤ qlo - 2 * m⁻¹} := measurableSet_le hT measurable_const
  have hsubset : {ω | T ω ≤ qlo - 2 * m⁻¹} ⊆ {ω | T ω ≤ qhi + m⁻¹} := fun ω h => by
    have h' : T ω ≤ qlo - 2 * m⁻¹ := h
    show T ω ≤ qhi + m⁻¹
    linarith
  have hdiff := measureReal_sdiff (μ := P) hsubset hmeas
  have up : P.real {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} ≤
      P.real {ω | T ω ≤ qhi + m⁻¹} - P.real {ω | T ω ≤ qlo - 2 * m⁻¹} +
        P.real {ω | 1 < m * |Qlo ω - qlo|} + P.real {ω | 1 < m * |Qhi ω - qhi|} := by
    rw [← hdiff]
    exact (measureReal_mono hsub1).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  have hsub2 : {ω | T ω ≤ qhi - m⁻¹} ⊆ {ω | T ω ≤ qlo + m⁻¹} ∪
      {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} ∪ {ω | 1 < m * |Qlo ω - qlo|} ∪
        {ω | 1 < m * |Qhi ω - qhi|} := by
    intro ω hω
    have hω' : T ω ≤ qhi - m⁻¹ := hω
    by_cases hl : 1 < m * |Qlo ω - qlo|
    · exact Or.inl (Or.inr hl)
    by_cases hh : 1 < m * |Qhi ω - qhi|
    · exact Or.inr hh
    by_cases hT1 : T ω ≤ qlo + m⁻¹
    · exact Or.inl (Or.inl (Or.inl hT1))
    push Not at hT1
    have gl := abs_le.mp (hgood Qlo qlo ω hl)
    have gh := abs_le.mp (hgood Qhi qhi ω hh)
    exact Or.inl (Or.inl (Or.inr ⟨by linarith [gl.2], by linarith [gh.1]⟩))
  have lo : P.real {ω | T ω ≤ qhi - m⁻¹} ≤ P.real {ω | T ω ≤ qlo + m⁻¹} +
      P.real {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} + P.real {ω | 1 < m * |Qlo ω - qlo|} +
        P.real {ω | 1 < m * |Qhi ω - qhi|} :=
    (measureReal_mono hsub2).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  have w1 := (hwlo (2 * m⁻¹) (by linarith)).1
  have w2 := (hwhi m⁻¹ hr.le).2
  have w3 := (hwhi m⁻¹ hr.le).1
  have w4 := (hwlo m⁻¹ hr.le).2
  have hKr := mul_nonneg hKlo hr.le
  rw [abs_le]
  constructor <;> linarith

/-- ECON Theorem 10.15.
Percentile-t coverage error `O(n⁻¹)`, with the quantile condition (iii) as a hypothesis.
Hypotheses: (i) a two-term Edgeworth expansion `HasEdgeworth` of the law of `T = (θ̂ - θ)/s` to
`o(n⁻¹)` (PSE 9.12), (iii) the ideal bootstrap quantiles of `T*` are within `ε/n` of the exact
quantiles of `T` except on events of probability `o(n⁻¹)`, and `P(s ≤ 0) = O(n⁻¹)`. Then
`P(θ ∈ C^pt) = 1 - α + O(n⁻¹)`. The bootstrap expansion (ii) in the statement of the theorem is
not needed once (iii) is assumed. -/
theorem theorem_10_15
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    {θhat s : ℕ → Ω → ℝ} {Ts : ∀ n, Ω → Ωs n → ℝ} {θ : ℝ}
    (hθhat : ∀ n, Measurable (θhat n)) (hsm : ∀ n, Measurable (s n))
    {p₁ p₂ : Polynomial ℝ}
    (hEdge : Hansen_PSE.Ch09.HasEdgeworth
      (fun n x => P.real {ω | (θhat n ω - θ) / s n ω ≤ x}) p₁ p₂)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq_lo : ∀ ε, 0 < ε → Tendsto (fun n : ℕ => (n : ℝ) * P.real {ω | ε < (n : ℝ) *
      |cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) -
        cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2)|}) atTop (𝓝 0))
    (hq_hi : ∀ ε, 0 < ε → Tendsto (fun n : ℕ => (n : ℝ) * P.real {ω | ε < (n : ℝ) *
      |cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2) -
        cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (1 - α / 2)|}) atTop (𝓝 0))
    (hs : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) :
    (fun n : ℕ => P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω)
      (s n ω) α} - (1 - α)) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  have hlo0 : 0 < α / 2 := by linarith
  have hlo1 : α / 2 < 1 := by linarith
  have hhi0 : 0 < 1 - α / 2 := by linarith
  have hhi1 : 1 - α / 2 < 1 := by linarith
  have hT : ∀ n, Measurable fun ω => (θhat n ω - θ) / s n ω :=
    fun n => ((hθhat n).sub_const θ).div (hsm n)
  obtain ⟨Klo, hKlo, hwlo⟩ := exists_edgeworth_quantile_window
    (T := fun n ω => (θhat n ω - θ) / s n ω) hT hEdge hlo0 hlo1
  obtain ⟨Khi, hKhi, hwhi⟩ := exists_edgeworth_quantile_window
    (T := fun n ω => (θhat n ω - θ) / s n ω) hT hEdge hhi0 hhi1
  have evlo := (hq_lo 1 one_pos).eventually (gt_mem_nhds one_pos)
  have evhi := (hq_hi 1 one_pos).eventually (gt_mem_nhds one_pos)
  have hmain : (fun n : ℕ => P.real {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
      (θhat n ω - θ) / s n ω ∧ (θhat n ω - θ) / s n ω ≤
        cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)} - (1 - α)) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound (3 * Klo + 2 * Khi + 2) ?_
    filter_upwards [hwlo, hwhi, evlo, evhi, eventually_ge_atTop 1] with n wlo whi elo ehi hn1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
    have hb : ∀ {x : ℝ}, (n : ℝ) * x < 1 → x ≤ (n : ℝ)⁻¹ := by
      intro x h
      rw [← one_div, le_div_iff₀ hnpos]
      linarith
    have hq : cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2) ≤
        cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (1 - α / 2) :=
      cdfQuantile_mono _ hlo0 (by linarith) hhi1
    have key := abs_measureReal_band_sub_le (P := P) (hT n) hq hnpos hKlo wlo whi (hb elo) (hb ehi)
    rw [show 1 - α / 2 - α / 2 = 1 - α by ring] at key
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hninv]
    linarith
  have hle : ∀ n : ℕ, ‖P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω)
      (s n ω) α} - P.real {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
        (θhat n ω - θ) / s n ω ∧ (θhat n ω - θ) / s n ω ≤
          cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)}‖ ≤
        ‖P.real {ω | s n ω ≤ 0}‖ := by
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact abs_measureReal_percentileT_sub_le P (fun ω => (κ n ω).map (Ts n ω)) (θhat n) (s n) θ α
  have hdiff := (Asymptotics.isBigO_of_le (l := atTop) hle).trans hs
  exact (hdiff.add hmain).congr (fun n => by ring) (fun _ => rfl)

/-! ### Bootstrap quantile accuracy -/

/-- ECON Result (10.20 bootstrap quantile accuracy).
Derivative of the Edgeworth approximant:
`E_n' = φ + n^{-1/2} (p₁' - X p₁) φ + n⁻¹ (p₂' - X p₂) φ`. -/
def edgeworthApproxDeriv (p₁ p₂ : Polynomial ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x +
    (Real.sqrt (n : ℝ))⁻¹ * ((Polynomial.derivative p₁ - Polynomial.X * p₁).eval x *
      gaussianPDFReal 0 1 x) +
    (n : ℝ)⁻¹ * ((Polynomial.derivative p₂ - Polynomial.X * p₂).eval x * gaussianPDFReal 0 1 x)

/-- ECON Result (10.20 bootstrap quantile accuracy).
The Edgeworth approximant has derivative `edgeworthApproxDeriv`. -/
theorem hasDerivAt_edgeworthApprox (p₁ p₂ : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (edgeworthApprox p₁ p₂ n) (edgeworthApproxDeriv p₁ p₂ n x) x := by
  have h1 := Hansen_PSE.Ch05.hasDerivAt_stdNormalCDF x
  have h2 := (hasDerivAt_poly_mul_gaussianPDF p₁ x).const_mul (Real.sqrt (n : ℝ))⁻¹
  have h3 := (hasDerivAt_poly_mul_gaussianPDF p₂ x).const_mul (n : ℝ)⁻¹
  have h := (h1.add h2).add h3
  have hf : edgeworthApprox p₁ p₂ n = fun y => Hansen_PSE.Ch05.stdNormalCDF y +
      (Real.sqrt (n : ℝ))⁻¹ * (p₁.eval y * gaussianPDFReal 0 1 y) +
      (n : ℝ)⁻¹ * (p₂.eval y * gaussianPDFReal 0 1 y) := by
    funext y
    simp only [edgeworthApprox, Hansen_PSE.Ch05.stdNormalCDF]
    ring
  rw [hf]
  exact h

/-- ECON Result (10.20 bootstrap quantile accuracy).
The standard normal density decreases in `|x|`: `φ(R) ≤ φ(x)` whenever `|x| ≤ R`. -/
theorem gaussianPDF_ge_of_abs_le {x R : ℝ} (hx : |x| ≤ R) :
    gaussianPDFReal 0 1 R ≤ gaussianPDFReal 0 1 x := by
  have h0 : 0 ≤ R := (abs_nonneg x).trans hx
  have hsq : x ^ 2 ≤ R ^ 2 := by
    have := mul_le_mul hx hx (abs_nonneg x) h0
    nlinarith [sq_abs x]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith

/-- ECON Result (10.20 bootstrap quantile accuracy).
On a bounded interval the Edgeworth approximants are eventually uniformly increasing: for every
`R` there is `c > 0` with, eventually, `E_n(y) - E_n(x) ≥ c (y - x)` for `-R ≤ x ≤ y ≤ R`. -/
theorem exists_slope_edgeworthApprox (p₁ p₂ : Polynomial ℝ) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, -R ≤ x → x ≤ y → y ≤ R →
      c * (y - x) ≤ edgeworthApprox p₁ p₂ n y - edgeworthApprox p₁ p₂ n x := by
  obtain ⟨B₁, hB₁, hb₁⟩ :=
    exists_bound_poly_mul_gaussianPDF (Polynomial.derivative p₁ - Polynomial.X * p₁)
  obtain ⟨B₂, hB₂, hb₂⟩ :=
    exists_bound_poly_mul_gaussianPDF (Polynomial.derivative p₂ - Polynomial.X * p₂)
  have hφ : 0 < gaussianPDFReal 0 1 |R| := gaussianPDFReal_pos 0 1 |R| one_ne_zero
  refine ⟨gaussianPDFReal 0 1 |R| / 2, by positivity, ?_⟩
  have h0 : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := h0.const_mul (B₁ + B₂)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < gaussianPDFReal 0 1 |R| / 2 by
    positivity)), eventually_ge_atTop 1] with n hn hn1 x y hx hxy hy
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hni0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hni : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    have h := Real.sqrt_le_sqrt (show (n : ℝ) ≤ n * n by nlinarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)])
    rw [Real.sqrt_mul_self hnpos.le] at h
    exact inv_anti₀ (Real.sqrt_pos.mpr hnpos) h
  have hd : ∀ ξ, -R ≤ ξ → ξ ≤ R →
      gaussianPDFReal 0 1 |R| / 2 ≤ edgeworthApproxDeriv p₁ p₂ n ξ := by
    intro ξ h1 h2
    have a1 := (abs_le.mp (hb₁ ξ)).1
    have a2 := (abs_le.mp (hb₂ ξ)).1
    have m1 := mul_le_mul_of_nonneg_left a1 hsq0
    have m2 := mul_le_mul_of_nonneg_left a2 hni0
    have m3 := mul_le_mul_of_nonneg_left hni hB₂
    have hφξ := gaussianPDF_ge_of_abs_le (show |ξ| ≤ |R| from
      abs_le.mpr ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩)
    unfold edgeworthApproxDeriv
    linarith
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h, sub_self, sub_self, mul_zero]
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (edgeworthApprox p₁ p₂ n)
      (edgeworthApproxDeriv p₁ p₂ n) h
      (fun z _ => (hasDerivAt_edgeworthApprox p₁ p₂ n z).continuousAt.continuousWithinAt)
      (fun z _ => hasDerivAt_edgeworthApprox p₁ p₂ n z)
    have hξd := hd ξ (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [hξeq, le_div_iff₀ (sub_pos.mpr h)] at hξd
    exact hξd

/-- ECON Result (10.20 bootstrap quantile accuracy).
Under a two-term Edgeworth expansion the exact quantiles `q_n(β)` stay bounded and the
distribution function grows linearly around them: there are `c > 0` and `K ≥ 0` with, eventually,
`G_n(q + t) ≥ β + c t - K/n` and `G_n(q - t) ≤ β - c t + K/n` for `0 ≤ t ≤ 1`. -/
theorem exists_edgeworth_quantile_slope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    {p₁ p₂ : Polynomial ℝ}
    (hEdge : Hansen_PSE.Ch09.HasEdgeworth (fun n x => P.real {ω | T n ω ≤ x}) p₁ p₂)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      β + c * t - K * (n : ℝ)⁻¹ ≤ P.real {ω | T n ω ≤ cdfQuantile (P.map (T n)) β + t} ∧
      P.real {ω | T n ω ≤ cdfQuantile (P.map (T n)) β - t} ≤ β - c * t + K * (n : ℝ)⁻¹ := by
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_bound_poly_mul_gaussianPDF p₁
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound_poly_mul_gaussianPDF p₂
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_edgeworthApprox p₁ p₂
  have hzlo : cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) (β / 2)) = β / 2 :=
    cdf_stdGaussian_cdfQuantile (by linarith) (by linarith)
  have hzhi : cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) ((1 + β) / 2)) =
      (1 + β) / 2 := cdf_stdGaussian_cdfQuantile (by linarith) (by linarith)
  obtain ⟨c, hc, hslope⟩ := exists_slope_edgeworthApprox p₁ p₂
    (max |cdfQuantile (gaussianReal 0 1) (β / 2)|
      (|cdfQuantile (gaussianReal 0 1) ((1 + β) / 2)| + 1) + 1)
  have hη : 0 < min (β / 2) ((1 - β) / 2) := lt_min (by linarith) (by linarith)
  have hηlo := min_le_left (β / 2) ((1 - β) / 2)
  have hηhi := min_le_right (β / 2) ((1 - β) / 2)
  have h0 : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := h0.const_mul (B₁ + B₂ + 1)
  rw [mul_zero] at hlim
  refine ⟨c, L + 2, hc, by positivity, ?_⟩
  filter_upwards [hEdge 1 one_pos, eventually_ge_atTop 1, hslope,
    hlim.eventually (gt_mem_nhds hη)] with n hn hn1 hsl hsm t ht0 ht1
  have hE : ∀ x, |P.real {ω | T n ω ≤ x} - edgeworthApprox p₁ p₂ n x| ≤ (n : ℝ)⁻¹ := by
    intro x
    have h := hn x
    rw [one_mul] at h
    exact h
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
  have hsq0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hni : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    have h := Real.sqrt_le_sqrt (show (n : ℝ) ≤ n * n by nlinarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)])
    rw [Real.sqrt_mul_self hnpos.le] at h
    exact inv_anti₀ (Real.sqrt_pos.mpr hnpos) h
  have hEΦ : ∀ x, |edgeworthApprox p₁ p₂ n x - cdf (gaussianReal 0 1) x| ≤
      (B₁ + B₂) * (Real.sqrt (n : ℝ))⁻¹ := by
    intro x
    have e : edgeworthApprox p₁ p₂ n x - cdf (gaussianReal 0 1) x =
        (Real.sqrt (n : ℝ))⁻¹ * (p₁.eval x * gaussianPDFReal 0 1 x) +
          (n : ℝ)⁻¹ * (p₂.eval x * gaussianPDFReal 0 1 x) := by
      unfold edgeworthApprox
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (Real.sqrt (n : ℝ))⁻¹, abs_mul (n : ℝ)⁻¹, abs_of_nonneg hsq0,
      abs_of_nonneg hninv.le]
    have m1 := mul_le_mul_of_nonneg_left (hb₁ x) hsq0
    have m2 := mul_le_mul_of_nonneg_left (hb₂ x) hninv.le
    have m3 := mul_le_mul_of_nonneg_left hni hB₂
    linarith
  obtain ⟨hq1, hq2⟩ := cdfQuantile_map_spec (P := P) (hT n) hβ0 hβ1
  have hqlo : cdfQuantile (gaussianReal 0 1) (β / 2) ≤ cdfQuantile (P.map (T n)) β := by
    by_contra h
    push Not at h
    have hΦ := strictMono_cdf_stdGaussian h
    have a := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β))).2
    have b := (abs_le.mp (hEΦ (cdfQuantile (P.map (T n)) β))).2
    linarith
  have hqhi : cdfQuantile (P.map (T n)) β ≤ cdfQuantile (gaussianReal 0 1) ((1 + β) / 2) + 1 := by
    by_contra h
    push Not at h
    have hy : cdfQuantile (P.map (T n)) β - 1 < cdfQuantile (P.map (T n)) β := by linarith
    have g := hq2 _ hy
    have hΦ := strictMono_cdf_stdGaussian (show cdfQuantile (gaussianReal 0 1) ((1 + β) / 2) <
      cdfQuantile (P.map (T n)) β - 1 by linarith)
    have a := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β - 1))).1
    have b := (abs_le.mp (hEΦ (cdfQuantile (P.map (T n)) β - 1))).1
    linarith
  have hR1 := le_max_left |cdfQuantile (gaussianReal 0 1) (β / 2)|
    (|cdfQuantile (gaussianReal 0 1) ((1 + β) / 2)| + 1)
  have hR2 := le_max_right |cdfQuantile (gaussianReal 0 1) (β / 2)|
    (|cdfQuantile (gaussianReal 0 1) ((1 + β) / 2)| + 1)
  have hz1 := neg_abs_le (cdfQuantile (gaussianReal 0 1) (β / 2))
  have hz2 := le_abs_self (cdfQuantile (gaussianReal 0 1) ((1 + β) / 2))
  have hLn := mul_nonneg hL hninv.le
  constructor
  · have s := hsl (cdfQuantile (P.map (T n)) β) (cdfQuantile (P.map (T n)) β + t)
      (by linarith) (by linarith) (by linarith)
    rw [show cdfQuantile (P.map (T n)) β + t - cdfQuantile (P.map (T n)) β = t by ring] at s
    have a := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β + t))).1
    have b := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β))).2
    linarith
  · have s := hsl (cdfQuantile (P.map (T n)) β - t) (cdfQuantile (P.map (T n)) β)
      (by linarith) (by linarith) (by linarith)
    rw [show cdfQuantile (P.map (T n)) β - (cdfQuantile (P.map (T n)) β - t) = t by ring] at s
    have hy : cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹ < cdfQuantile (P.map (T n)) β := by
      linarith
    have g := hq2 _ hy
    have l := hLip n hn1 (cdfQuantile (P.map (T n)) β)
      (cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹)
    rw [show cdfQuantile (P.map (T n)) β - (cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹) =
      (n : ℝ)⁻¹ by ring, abs_of_pos hninv] at l
    have l' := (abs_le.mp l).2
    have a := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β - t))).2
    have b := (abs_le.mp (hE (cdfQuantile (P.map (T n)) β - (n : ℝ)⁻¹))).1
    linarith

/-- ECON Result (10.20 bootstrap quantile accuracy).
For a polynomial of degree at most `d`, `|p(x) φ(x)| ≤ Σ_{k ≤ d} |p_k| 2^k k!`. -/
theorem abs_poly_mul_gaussianPDF_le_of_natDegree_le (p : Polynomial ℝ) {d : ℕ}
    (hp : p.natDegree ≤ d) (x : ℝ) :
    |p.eval x * gaussianPDFReal 0 1 x| ≤
      ∑ k ∈ Finset.range (d + 1), |p.coeff k| * ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < d + 1 by omega), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_assoc, abs_mul, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_gaussianPDF_le k x) (abs_nonneg _)

/-- ECON Result (10.20 bootstrap quantile accuracy).
Deterministic quantile comparison: if `G` grows at rate `c` around `q` (up to `K r`) and the
distribution function of `ν` is uniformly within `D r` of `G`, then the `β` quantile of `ν` is
within `t = (K + D + 1) r / c` of `q`. -/
theorem abs_cdfQuantile_sub_le_of_slope {ν : Measure ℝ} [IsProbabilityMeasure ν] {G : ℝ → ℝ}
    {q β c K D r t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hr : 0 < r)
    (ht : t = (K + D + 1) / c * r)
    (hup : β + c * t - K * r ≤ G (q + t)) (hlo : G (q - t) ≤ β - c * t + K * r)
    (hclose : ∀ x, |cdf ν x - G x| ≤ D * r) :
    |cdfQuantile ν β - q| ≤ t := by
  have hc' := hc.ne'
  have hct : c * t = (K + D + 1) * r := by
    rw [ht]
    field_simp
  obtain ⟨h1, h2⟩ := cdfQuantile_spec ν hβ0 hβ1
  have c1 := (abs_le.mp (hclose (q + t))).1
  have c2 := (abs_le.mp (hclose (q - t))).2
  rw [abs_le]
  constructor
  · by_contra hcon
    push Not at hcon
    have hle : cdf ν (cdfQuantile ν β) ≤ cdf ν (q - t) := monotone_cdf ν (by linarith)
    linarith
  · by_contra hcon
    push Not at hcon
    have hsub : Iic (q + t) ⊆ Iio (cdfQuantile ν β) := Iic_subset_Iio.mpr (by linarith)
    have hle : cdf ν (q + t) ≤ ν.real (Iio (cdfQuantile ν β)) := by
      rw [cdf_eq_real]
      exact measureReal_mono hsub
    linarith

/-- ECON Result (10.20 bootstrap quantile accuracy).
Bootstrap quantile accuracy `q*_β - q_β = O_p(n⁻¹)`. Hypotheses: (i) a two-term Edgeworth
expansion of the law of `T` to `o(n⁻¹)` (PSE 9.12), and (ii) a one-term bootstrap Edgeworth
expansion of the bootstrap law of `T*` with estimated polynomial `p̂₁` and remainder `O_p(n⁻¹)`,
where `p̂₁` has degree at most `d` and `√n`-consistent coefficients,
`√n (p̂₁ - p₁) = O_p(1)`. Here `q_β` is the exact `β` quantile of `T` and `q*_β` the ideal
bootstrap `β` quantile. -/
theorem result_10_20_bootstrap_quantile_accuracy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {T : ℕ → Ω → ℝ} {Ts : ∀ n, Ω → Ωs n → ℝ}
    (hT : ∀ n, Measurable (T n)) (hTs : ∀ n ω, Measurable (Ts n ω))
    {p₁ p₂ : Polynomial ℝ}
    (hEdge : Hansen_PSE.Ch09.HasEdgeworth (fun n x => P.real {ω | T n ω ≤ x}) p₁ p₂)
    {p₁hat : ℕ → Ω → Polynomial ℝ} {d : ℕ} (hdeg : ∀ n ω, (p₁hat n ω).natDegree ≤ d)
    (hdeg₁ : p₁.natDegree ≤ d)
    (hcoef : Hansen_PSE.Common.BoundedInProbability (fun _ => P)
      (fun n ω => fun k : Fin (d + 1) => (p₁hat n ω).coeff k - p₁.coeff k) atTop
      (fun n => (Real.sqrt (n : ℝ))⁻¹))
    (hboot : ∀ ε, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, P {ω | ¬ ∀ x : ℝ,
      |(κ n ω).real {ωs | Ts n ω ωs ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * (p₁hat n ω).eval x * gaussianPDFReal 0 1 x)| ≤
          M * (n : ℝ)⁻¹} ≤ ENNReal.ofReal ε)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Hansen_PSE.Common.BoundedInProbability (fun _ => P)
      (fun n ω => cdfQuantile ((κ n ω).map (Ts n ω)) β - cdfQuantile (P.map (T n)) β) atTop
      (fun n => (n : ℝ)⁻¹) := by
  obtain ⟨c, K, hc, hK, hslope⟩ := exists_edgeworth_quantile_slope (P := P) hT hEdge hβ0 hβ1
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound_poly_mul_gaussianPDF p₂
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = ∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := ⟨_, rfl⟩
  have hS : 0 ≤ S := by
    rw [hSdef]
    exact Finset.sum_nonneg fun k _ => by positivity
  intro ε hε
  obtain ⟨M, hM⟩ := hboot (ε / 2) (by positivity)
  obtain ⟨M', hM'0, hM'⟩ := hcoef (ε / 4) (by positivity)
  have hM'ev := Filter.eventually_lt_of_limsup_lt (hM'.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith : ε / 4 < ε / 2)))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = |M| + M' * S + B₂ + 1 := ⟨_, rfl⟩
  have hD : 0 ≤ D := by
    rw [hDdef]
    positivity
  have hinv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htlim := hinv0.const_mul ((K + D + 1) / c)
  rw [mul_zero] at htlim
  refine ⟨(K + D + 1) / c, by positivity, ?_⟩
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hslope, hM, hM'ev, hEdge 1 one_pos, eventually_ge_atTop 1,
    htlim.eventually (gt_mem_nhds one_pos)] with n hsl hMn hM'n hEn hn1 htn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
  have hsq0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hsqsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hnpos.le]
  have ht0 : 0 ≤ (K + D + 1) / c * (n : ℝ)⁻¹ := by positivity
  have hsub : {ω | (K + D + 1) / c * |(n : ℝ)⁻¹| <
      ‖cdfQuantile ((κ n ω).map (Ts n ω)) β - cdfQuantile (P.map (T n)) β‖} ⊆
      {ω | ¬ ∀ x : ℝ, |(κ n ω).real {ωs | Ts n ω ωs ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * (p₁hat n ω).eval x * gaussianPDFReal 0 1 x)| ≤
          M * (n : ℝ)⁻¹} ∪
      {ω | M' * |(Real.sqrt (n : ℝ))⁻¹| <
        ‖fun k : Fin (d + 1) => (p₁hat n ω).coeff k - p₁.coeff k‖} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hcon
    obtain ⟨hgood1, hgood2⟩ := hcon
    have hω' : (K + D + 1) / c * |(n : ℝ)⁻¹| <
        ‖cdfQuantile ((κ n ω).map (Ts n ω)) β - cdfQuantile (P.map (T n)) β‖ := hω
    rw [abs_of_pos hninv, Real.norm_eq_abs] at hω'
    rw [abs_of_nonneg hsq0] at hgood2
    have hcoefk : ∀ k ∈ Finset.range (d + 1),
        |(p₁hat n ω).coeff k - p₁.coeff k| ≤ M' * (Real.sqrt (n : ℝ))⁻¹ := by
      intro k hk
      have hk' : k < d + 1 := Finset.mem_range.mp hk
      have h := (norm_le_pi_norm
        (f := fun k : Fin (d + 1) => (p₁hat n ω).coeff k - p₁.coeff k) ⟨k, hk'⟩).trans hgood2
      simpa only [Real.norm_eq_abs] using h
    have hclose : ∀ x, |cdf ((κ n ω).map (Ts n ω)) x - P.real {ω' | T n ω' ≤ x}| ≤
        D * (n : ℝ)⁻¹ := by
      intro x
      rw [cdf_eq_real, map_measureReal_apply (hTs n ω) measurableSet_Iic]
      change |(κ n ω).real {ωs | Ts n ω ωs ≤ x} - P.real {ω' | T n ω' ≤ x}| ≤ D * (n : ℝ)⁻¹
      have hdeg' : (p₁hat n ω - p₁).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg n ω) hdeg₁)
      have hb := abs_poly_mul_gaussianPDF_le_of_natDegree_le _ hdeg' x
      have hsum : ∑ k ∈ Finset.range (d + 1), |(p₁hat n ω - p₁).coeff k| *
          ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) ≤ M' * (Real.sqrt (n : ℝ))⁻¹ * S := by
        rw [hSdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Polynomial.coeff_sub]
        exact mul_le_mul_of_nonneg_right (hcoefk k hk) (by positivity)
      have g2 : |(Real.sqrt (n : ℝ))⁻¹ * ((p₁hat n ω - p₁).eval x * gaussianPDFReal 0 1 x)| ≤
          M' * S * (n : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_nonneg hsq0]
        calc (Real.sqrt (n : ℝ))⁻¹ * |(p₁hat n ω - p₁).eval x * gaussianPDFReal 0 1 x|
            ≤ (Real.sqrt (n : ℝ))⁻¹ * (M' * (Real.sqrt (n : ℝ))⁻¹ * S) :=
              mul_le_mul_of_nonneg_left (hb.trans hsum) hsq0
          _ = M' * S * (n : ℝ)⁻¹ := by rw [← hsqsq]; ring
      have g3 : |(n : ℝ)⁻¹ * (p₂.eval x * gaussianPDFReal 0 1 x)| ≤ B₂ * (n : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_pos hninv, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb₂ x) hninv.le
      have g1 := hgood1 x
      have g4 := hEn x
      have hMabs := mul_le_mul_of_nonneg_right (le_abs_self M) hninv.le
      have e : (κ n ω).real {ωs | Ts n ω ωs ≤ x} - P.real {ω' | T n ω' ≤ x} =
          ((κ n ω).real {ωs | Ts n ω ωs ≤ x} - (cdf (gaussianReal 0 1) x +
            (Real.sqrt (n : ℝ))⁻¹ * (p₁hat n ω).eval x * gaussianPDFReal 0 1 x)) +
          (Real.sqrt (n : ℝ))⁻¹ * ((p₁hat n ω - p₁).eval x * gaussianPDFReal 0 1 x) -
          (n : ℝ)⁻¹ * (p₂.eval x * gaussianPDFReal 0 1 x) -
          (P.real {ω' | T n ω' ≤ x} - (cdf (gaussianReal 0 1) x +
            (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
            (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)) := by
        rw [Polynomial.eval_sub]
        ring
      rw [e, hDdef]
      have a1 := abs_le.mp g1
      have a2 := abs_le.mp g2
      have a3 := abs_le.mp g3
      have a4 := abs_le.mp g4
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    have key := abs_cdfQuantile_sub_le_of_slope (ν := (κ n ω).map (Ts n ω))
      (G := fun x => P.real {ω' | T n ω' ≤ x}) (q := cdfQuantile (P.map (T n)) β)
      (t := (K + D + 1) / c * (n : ℝ)⁻¹) hβ0 hβ1 hc hninv rfl
      (hsl _ ht0 htn.le).1 (hsl _ ht0 htn.le).2 hclose
    linarith
  calc P {ω | (K + D + 1) / c * |(n : ℝ)⁻¹| <
        ‖cdfQuantile ((κ n ω).map (Ts n ω)) β - cdfQuantile (P.map (T n)) β‖}
      ≤ P ({ω | ¬ ∀ x : ℝ, |(κ n ω).real {ωs | Ts n ω ωs ≤ x} - (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * (p₁hat n ω).eval x * gaussianPDFReal 0 1 x)| ≤
            M * (n : ℝ)⁻¹} ∪
        {ω | M' * |(Real.sqrt (n : ℝ))⁻¹| <
          ‖fun k : Fin (d + 1) => (p₁hat n ω).coeff k - p₁.coeff k‖}) := measure_mono hsub
    _ ≤ P {ω | ¬ ∀ x : ℝ, |(κ n ω).real {ωs | Ts n ω ωs ≤ x} - (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * (p₁hat n ω).eval x * gaussianPDFReal 0 1 x)| ≤
            M * (n : ℝ)⁻¹} +
        P {ω | M' * |(Real.sqrt (n : ℝ))⁻¹| <
          ‖fun k : Fin (d + 1) => (p₁hat n ω).coeff k - p₁.coeff k‖} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hMn hM'n.le
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-! ### Theorem 10.15 in Hall's form -/

/-- ECON Theorem 10.15.
Deterministic band estimate through shifted statistics: with `U_lo = T - (Q_lo - q_lo)` and
`U_hi = T - (Q_hi - q_hi)`, if `P(U_hi ≤ q_hi)` is within `a` of `β_hi` and
`P(U_lo ≤ q_lo - r)`, `P(U_lo ≤ q_lo)` are within `b` of `β_lo`, then
`|P(Q_lo ≤ T ≤ Q_hi) - (β_hi - β_lo)| ≤ a + b`. -/
theorem abs_measureReal_band_sub_le_of_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T Qlo Qhi : Ω → ℝ} (hT : Measurable T) (hQlo : Measurable Qlo)
    (hQ : ∀ ω, Qlo ω ≤ Qhi ω) {qlo qhi βlo βhi a b r : ℝ} (hr : 0 < r)
    (hAlo : βhi - a ≤ P.real {ω | T ω - (Qhi ω - qhi) ≤ qhi})
    (hAup : P.real {ω | T ω - (Qhi ω - qhi) ≤ qhi} ≤ βhi + a)
    (hBlo : βlo - b ≤ P.real {ω | T ω - (Qlo ω - qlo) ≤ qlo - r})
    (hBup : P.real {ω | T ω - (Qlo ω - qlo) ≤ qlo} ≤ βlo + b) :
    |P.real {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} - (βhi - βlo)| ≤ a + b := by
  have hAeq : {ω | T ω - (Qhi ω - qhi) ≤ qhi} = {ω | T ω ≤ Qhi ω} := by
    ext ω
    constructor
    · intro h
      have h' : T ω - (Qhi ω - qhi) ≤ qhi := h
      show T ω ≤ Qhi ω
      linarith
    · intro h
      have h' : T ω ≤ Qhi ω := h
      show T ω - (Qhi ω - qhi) ≤ qhi
      linarith
  have hDeq : {ω | Qlo ω ≤ T ω ∧ T ω ≤ Qhi ω} = {ω | T ω ≤ Qhi ω} \ {ω | T ω < Qlo ω} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, not_lt.mpr h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨not_lt.mp h1, h2⟩
  have hsub : {ω | T ω < Qlo ω} ⊆ {ω | T ω ≤ Qhi ω} := fun ω h => by
    have h' : T ω < Qlo ω := h
    show T ω ≤ Qhi ω
    linarith [hQ ω]
  have hBmeas : MeasurableSet {ω | T ω < Qlo ω} := measurableSet_lt hT hQlo
  have hB1 : P.real {ω | T ω - (Qlo ω - qlo) ≤ qlo - r} ≤ P.real {ω | T ω < Qlo ω} :=
    measureReal_mono fun ω h => by
      have h' : T ω - (Qlo ω - qlo) ≤ qlo - r := h
      show T ω < Qlo ω
      linarith
  have hB2 : P.real {ω | T ω < Qlo ω} ≤ P.real {ω | T ω - (Qlo ω - qlo) ≤ qlo} :=
    measureReal_mono fun ω h => by
      have h' : T ω < Qlo ω := h
      show T ω - (Qlo ω - qlo) ≤ qlo
      linarith
  rw [hDeq, measureReal_sdiff hsub hBmeas]
  rw [hAeq] at hAlo hAup
  rw [abs_le]
  constructor <;> linarith

/-- ECON Theorem 10.15.
Corrected form (Hall 1992, §3.5): percentile-t coverage error `O(n⁻¹)`. Replaces hypothesis
(iii) of the theorem, `P(n|q* - q| > ε) = o(n⁻¹)`, which fails in the smooth-function model, by
Hall's delta-method condition: the shifted statistics `U = T - (q*_β - q_β)`, `β = α/2, 1 - α/2`,
have one-term Edgeworth expansions with the same `p₁` as `T` and remainder `O(n⁻¹)`.
Hypotheses: (i) `HasEdgeworth` for `T = (θ̂ - θ)/s` (PSE 9.12), measurability of `θ̂`, `s` and the
lower bootstrap quantile, and `P(s ≤ 0) = O(n⁻¹)`. -/
theorem theorem_10_15_hall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsMarkovKernel (κ n)] {θhat s : ℕ → Ω → ℝ} {Ts : ∀ n, Ω → Ωs n → ℝ} {θ : ℝ}
    (hθhat : ∀ n, Measurable (θhat n)) (hsm : ∀ n, Measurable (s n))
    {p₁ p₂ : Polynomial ℝ}
    (hEdge : Hansen_PSE.Ch09.HasEdgeworth
      (fun n x => P.real {ω | (θhat n ω - θ) / s n ω ≤ x}) p₁ p₂)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hQlo : ∀ n, Measurable fun ω => cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2))
    (hU_lo : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |P.real {ω | (θhat n ω - θ) / s n ω - (cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) -
          cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2)) ≤ x} -
        (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x)| ≤ C * (n : ℝ)⁻¹)
    (hU_hi : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |P.real {ω | (θhat n ω - θ) / s n ω - (cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2) -
          cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (1 - α / 2)) ≤ x} -
        (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x)| ≤ C * (n : ℝ)⁻¹)
    (hs : (fun n : ℕ => P.real {ω | s n ω ≤ 0}) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) :
    (fun n : ℕ => P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω)
      (s n ω) α} - (1 - α)) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  have hlo0 : 0 < α / 2 := by linarith
  have hlo1 : α / 2 < 1 := by linarith
  have hhi0 : 0 < 1 - α / 2 := by linarith
  have hhi1 : 1 - α / 2 < 1 := by linarith
  have hT : ∀ n, Measurable fun ω => (θhat n ω - θ) / s n ω :=
    fun n => ((hθhat n).sub_const θ).div (hsm n)
  obtain ⟨Klo, hKlo, hwlo⟩ := exists_edgeworth_quantile_window
    (T := fun n ω => (θhat n ω - θ) / s n ω) hT hEdge hlo0 hlo1
  obtain ⟨Khi, hKhi, hwhi⟩ := exists_edgeworth_quantile_window
    (T := fun n ω => (θhat n ω - θ) / s n ω) hT hEdge hhi0 hhi1
  obtain ⟨Clo, hClo⟩ := hU_lo
  obtain ⟨Chi, hChi⟩ := hU_hi
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound_poly_mul_gaussianPDF p₂
  have hmain : (fun n : ℕ => P.real {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
      (θhat n ω - θ) / s n ω ∧ (θhat n ω - θ) / s n ω ≤
        cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)} - (1 - α)) =O[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound
      ((Chi + 1 + B₂ + Khi) + (Clo + 2 * Klo + 1 + B₂)) ?_
    filter_upwards [hwlo, hwhi, hClo, hChi, hEdge 1 one_pos, eventually_ge_atTop 1]
      with n wlo whi ulo uhi hEn hn1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
    have hGE1 : ∀ x, |P.real {ω | (θhat n ω - θ) / s n ω ≤ x} - (cdf (gaussianReal 0 1) x +
        (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x)| ≤ (1 + B₂) * (n : ℝ)⁻¹ := by
      intro x
      have g := hEn x
      rw [one_mul] at g
      have g3 : |(n : ℝ)⁻¹ * (p₂.eval x * gaussianPDFReal 0 1 x)| ≤ B₂ * (n : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_pos hninv, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb₂ x) hninv.le
      have e : P.real {ω | (θhat n ω - θ) / s n ω ≤ x} - (cdf (gaussianReal 0 1) x +
          (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x) =
          (P.real {ω | (θhat n ω - θ) / s n ω ≤ x} - (cdf (gaussianReal 0 1) x +
            (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
            (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)) +
          (n : ℝ)⁻¹ * (p₂.eval x * gaussianPDFReal 0 1 x) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hq_hi := (cdfQuantile_map_spec (P := P) (hT n) hhi0 hhi1).1
    have whi0 := (whi 0 le_rfl).2
    simp only [add_zero, mul_zero] at whi0
    have wlo0 := (wlo 0 le_rfl).2
    simp only [add_zero, mul_zero] at wlo0
    have wlor := (wlo (n : ℝ)⁻¹ hninv.le).1
    have eA := abs_le.mp (hGE1 (cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (1 - α / 2)))
    have eB := abs_le.mp (hGE1 (cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2)))
    have eBr := abs_le.mp (hGE1
      (cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2) - (n : ℝ)⁻¹))
    have uA := abs_le.mp
      (uhi (cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (1 - α / 2)))
    have uB := abs_le.mp
      (ulo (cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2)))
    have uBr := abs_le.mp
      (ulo (cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2) - (n : ℝ)⁻¹))
    have hKn := mul_nonneg hKlo hninv.le
    have hQ : ∀ ω, cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
        cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2) :=
      fun ω => cdfQuantile_mono _ hlo0 (by linarith) hhi1
    have key := abs_measureReal_band_sub_le_of_shift (P := P) (hT n) (hQlo n) hQ
      (qlo := cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (α / 2))
      (qhi := cdfQuantile (P.map fun ω => (θhat n ω - θ) / s n ω) (1 - α / 2))
      (βlo := α / 2) (βhi := 1 - α / 2)
      (a := (Chi + 1 + B₂ + Khi) * (n : ℝ)⁻¹) (b := (Clo + 2 * Klo + 1 + B₂) * (n : ℝ)⁻¹)
      hninv (by linarith [uA.1, eA.1]) (by linarith [uA.2, eA.2])
      (by linarith [uBr.1, eBr.1]) (by linarith [uB.2, eB.2])
    rw [show 1 - α / 2 - α / 2 = 1 - α by ring] at key
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hninv]
    linarith
  have hle : ∀ n : ℕ, ‖P.real {ω | θ ∈ percentileTInterval ((κ n ω).map (Ts n ω)) (θhat n ω)
      (s n ω) α} - P.real {ω | cdfQuantile ((κ n ω).map (Ts n ω)) (α / 2) ≤
        (θhat n ω - θ) / s n ω ∧ (θhat n ω - θ) / s n ω ≤
          cdfQuantile ((κ n ω).map (Ts n ω)) (1 - α / 2)}‖ ≤
        ‖P.real {ω | s n ω ≤ 0}‖ := by
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact abs_measureReal_percentileT_sub_le P (fun ω => (κ n ω).map (Ts n ω)) (θhat n) (s n) θ α
  have hdiff := (Asymptotics.isBigO_of_le (l := atTop) hle).trans hs
  exact (hdiff.add hmain).congr (fun n => by ring) (fun _ => rfl)

end Hansen_METRICS.Ch10
