import Hansen_METRICS.Ch14.MixingInequalities
import Hansen_METRICS.Ch14.StationarySums
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch14

set_option maxHeartbeats 1000000 in
/-- ECON Result (14.13 convergence of normalized sample mean variance).
The cross-covariance of transformed observations depends on their lag for a
strictly stationary process. -/
theorem strictlyStationary_covariance_lag {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hS : StrictlyStationary P Y) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (t s : ℤ) :
    cov[fun ω => f (Y t ω), fun ω => g (Y s ω); P] =
      cov[fun ω => f (Y 0 ω), fun ω => g (Y (s - t) ω); P] := by
  let Q := processLaw P Y
  let path := fun ω u => Y u ω
  have hPath : Measurable path := measurable_pi_iff.mpr hY
  let G := fun j (y : ℤ → E) => g (y j)
  let F := fun j (y : ℤ → E) => f (y j)
  have hF (j : ℤ) : Measurable (F j) := hf.comp (measurable_pi_apply j)
  have hG (j : ℤ) : Measurable (G j) := hg.comp (measurable_pi_apply j)
  have hMap (a b : ℤ) : cov[F a, G b; Q] =
      cov[fun ω => f (Y a ω), fun ω => g (Y b ω); P] :=
    covariance_map_fun (hF a).aestronglyMeasurable (hG b).aestronglyMeasurable hPath.aemeasurable
  have hShift : MeasurePreserving (timeShiftBy t) Q Q := strictlyStationary_shiftBy hS t
  have hF' : F 0 ∘ timeShiftBy t = F t := by funext y; simp [F, timeShiftBy]
  have hG' : G (s - t) ∘ timeShiftBy t = G s := by funext y; simp [G, timeShiftBy]
  have hMeasF : AEStronglyMeasurable (F 0) (Q.map (timeShiftBy t)) := (hF 0).aestronglyMeasurable
  have hMeasG : AEStronglyMeasurable (G (s - t)) (Q.map (timeShiftBy t)) := (hG _).aestronglyMeasurable
  have h := covariance_map hMeasF hMeasG hShift.measurable.aemeasurable
  rw [hShift.map_eq, hF', hG', hMap, hMap] at h
  exact h.symm

set_option maxHeartbeats 1600000 in
/-- ECON Result (14.13 convergence of normalized sample mean variance).
The stated mixing and moment conditions imply absolute summability of each
entry of the bilateral matrix covariance series. -/
theorem mixing_lag_covariances_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {U : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ∀ t, Measurable (U t)) (hS : StrictlyStationary P U) {r : ℝ} (hr : 2 < r)
    (hMom : MemLp (U 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l => alphaMix P U l ^ (1 - 2 / r))) (i j : Fin d) :
    Summable (fun l : ℤ => |cov[fun ω => U 0 ω i, fun ω => U l ω j; P]|) := by
  let Γ := fun (l : ℤ) (i j : Fin d) => cov[fun ω => U 0 ω i, fun ω => U l ω j; P]
  have hMarg (l : ℤ) (k : Fin d) :
      IdentDistrib (fun ω => U l ω k) (fun ω => U 0 ω k) P P :=
    (strictlyStationary_identDistrib hU hS l).comp (EuclideanSpace.proj k).continuous.measurable
  have hMomC (l : ℤ) (k : Fin d) : MemLp (fun ω => U l ω k) (ENNReal.ofReal r) P := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
    exact (hMarg l k).memLp_iff.mpr (L.comp_memLp' hMom)
  have hN (l : ℤ) (k : Fin d) :
      lpNorm (fun ω => U l ω k) (ENNReal.ofReal r) P =
        lpNorm (fun ω => U 0 ω k) (ENNReal.ofReal r) P := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, (hMarg l k).eLpNorm_eq]
  have hr₀ : 0 < r := by linarith
  have hr' : r⁻¹ + r⁻¹ < 1 := by
    have h : 2 / r < 1 := (div_lt_one hr₀).mpr hr
    linarith only [h, show r⁻¹ + r⁻¹ = 2 / r by ring]
  have hPos (i j : Fin d) : Summable (fun l : ℕ => |Γ (l : ℤ) i j|) := by
    let C := 8 * lpNorm (fun ω => U 0 ω i) (ENNReal.ofReal r) P *
      lpNorm (fun ω => U 0 ω j) (ENNReal.ofReal r) P
    apply (hMix.mul_left C).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro l
    have hLeft : Measurable[pastSigma U ((l : ℤ) - (l : ℤ))] (fun ω => U 0 ω i) := by
      rw [sub_self]
      exact (EuclideanSpace.proj i).continuous.measurable.comp
        (pastSigma_measurable (Y := U) (s := 0) (t := 0) le_rfl)
    have hRight : Measurable[futureSigma U (l : ℤ)] (fun ω => U l ω j) :=
      (EuclideanSpace.proj j).continuous.measurable.comp (futureSigma_measurable (Y := U) le_rfl)
    have h := abs_covariance_le_alphaMix hU hLeft hRight (by linarith) (by linarith) hr'
      (hMomC 0 i) (hMomC l j)
    rw [hN (l : ℤ) j, show 1 - r⁻¹ - r⁻¹ = 1 - 2 / r by ring] at h
    exact h
  have hSym (l : ℤ) : Γ (-l) i j = Γ l j i := by
    have h := strictlyStationary_covariance_lag hU hS
      (EuclideanSpace.proj i).continuous.measurable (EuclideanSpace.proj j).continuous.measurable l 0
    rw [zero_sub, covariance_comm (fun ω => (EuclideanSpace.proj i) (U l ω))] at h
    exact h.symm
  change Summable (fun l : ℤ => |Γ l i j|)
  exact Summable.of_nat_of_neg (hPos i j) (by simpa only [hSym] using hPos j i)

set_option maxHeartbeats 1700000 in
/-- ECON Result (14.13 convergence of normalized sample mean variance).
Under the stated moment and strong mixing assumptions, the sample
covariance converges to the absolutely convergent two-sided covariance sum. -/
theorem result_14_13_of_mixing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {U : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ∀ t, Measurable (U t)) (hS : StrictlyStationary P U) {r : ℝ} (hr : 2 < r)
    (hMom : MemLp (U 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l => alphaMix P U l ^ (1 - 2 / r))) :
    let Γ := fun (l : ℤ) => Matrix.of fun i j : Fin d =>
      cov[fun ω => U 0 ω i, fun ω => U l ω j; P]
    (∀ i j, Summable (fun l => |Γ l i j|)) ∧
    Tendsto (fun n => Matrix.of fun i j : Fin d =>
      cov[fun ω => normalizedSampleSum14 U n ω i, fun ω => normalizedSampleSum14 U n ω j; P])
      atTop (𝓝 (Matrix.of fun i j => ∑' l : ℤ, Γ l i j)) := by
  intro Γ
  have hCov : ∀ i j, Summable (fun l => |Γ l i j|) :=
    mixing_lag_covariances_summable hU hS hr hMom hMix
  have h₂ : ∀ t, MemLp (U t) 2 P := fun t => ((strictlyStationary_identDistrib hU hS t).memLp_iff.mpr hMom)
    |>.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hr.le)
  have hΓ (t s : ℤ) (i j : Fin d) :
      cov[fun ω => U t ω i, fun ω => U s ω j; P] = Γ (s - t) i j :=
    strictlyStationary_covariance_lag hU hS
      (EuclideanSpace.proj i).continuous.measurable (EuclideanSpace.proj j).continuous.measurable t s
  have h₂c (t : ℤ) (i : Fin d) : MemLp (fun ω => U t ω i) 2 P := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact L.comp_memLp' (h₂ t)
  have h := (result_14_13_convergence_normalized_sample_mean
    (U := fun t ω i => U t ω i) h₂c Γ hΓ hCov).2
  refine ⟨hCov, ?_⟩
  refine h.congr fun n => ?_
  ext i j
  simp only [Matrix.of_apply]
  have hCoord (k : Fin d) : (fun ω => normalizedSampleSum14 U n ω k) =
      fun ω => normalizedSampleSum14 (fun t ω i => U t ω i) n ω k := by
    funext ω
    change (EuclideanSpace.proj k) ((Real.sqrt n)⁻¹ • ∑ t ∈ Finset.range n, U t ω) = _
    rw [map_smul, map_sum]
    simp only [normalizedSampleSum14, Pi.smul_apply, Finset.sum_apply, EuclideanSpace.coe_proj]
  rw [← hCoord i, ← hCoord j]

end Hansen_METRICS.Ch14
