import Hansen_METRICS.Ch16.UnitRootLinearTrend
import Hansen_METRICS.Ch16.DickeyFullerLimitSupport
import Hansen_METRICS.Ch16.BrownianEndpoint

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.15. Endpoint evaluation of a scalar partial-sum path. -/
def kpssEndpoint : UnitPath 1 →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (⟨1, by norm_num [UnitTime]⟩,0)

/-- ECON Theorem 16.15. Cumulative time regressor on the finite grid. -/
def kpssQuadraticClock (n : ℕ) : UnitPath 1 :=
  (1/2 : ℝ) • (gridClock 1 n * gridClock 1 n + (n : ℝ)⁻¹ • gridClock 1 n)

/-- ECON Theorem 16.15. The limiting cumulative time regressor. -/
def kpssLimitQuadraticClock : UnitPath 1 :=
  (1/2 : ℝ) • (clockPath 1 id * clockPath 1 id)

private theorem kpssQuadraticClock_tendsto :
    Tendsto kpssQuadraticClock atTop (𝓝 kpssLimitQuadraticClock) := by
  have h := tendsto_gridClock 1
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold kpssQuadraticClock kpssLimitQuadraticClock
  simpa only [zero_smul, add_zero]
    using tendsto_const_nhds.smul ((h.mul h).add (hi.smul h)) (c := (1/2 : ℝ))

/-- ECON Theorem 16.15. Two cumulative regressors act on the partial-sum path.
The extension of the path mean is supplied independently of the finite-sample fit. -/
def kpssPathResidual (d : Bool) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g h : UnitPath 1) (mean : UnitPath 1 → ℝ) (p : UnitPath 1) : UnitPath 1 :=
  if d then
    p - (A 0 0 * kpssEndpoint p + A 0 1 * (kpssEndpoint p - mean p)) • g
      - (A 1 0 * kpssEndpoint p + A 1 1 * (kpssEndpoint p - mean p)) • h
  else p - kpssEndpoint p • g

private theorem kpss_smoothedPath_lipschitz {L : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitPath 1 → ℝ)
    (hf : LipschitzWith L f) (g : E) :
    LipschitzWith (L * ‖g‖₊) (fun p => f p • g) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h : ‖f p - f q‖ ≤ (L : ℝ) * dist p q := by
    simpa only [dist_eq_norm] using hf.dist_le_mul p q
  rw [dist_eq_norm, ← sub_smul, norm_smul]
  calc
    _ ≤ (L : ℝ) * dist p q * ‖g‖ := mul_le_mul_of_nonneg_right h (norm_nonneg g)
    _ = _ := by rw [dist_eq_norm, NNReal.coe_mul, coe_nnnorm]; ring

private theorem kpss_uniform_lipschitz {Lm : ℝ≥0} (mean : UnitPath 1 → ℝ)
    (hm : LipschitzWith Lm mean) (d : Bool)
    {K : ℝ≥0} (hK : 1 ≤ K)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (g h : UnitPath 1)
    (hA : ∀ i j, ‖A i j‖ ≤ K) (hg : ‖g‖ ≤ K) (hh : ‖h‖ ≤ K) :
    LipschitzWith (1 + (K * ‖kpssEndpoint‖₊ + K * (‖kpssEndpoint‖₊ + Lm)) * K
      + (K * ‖kpssEndpoint‖₊ + K * (‖kpssEndpoint‖₊ + Lm)) * K)
      (kpssPathResidual d A g h mean) := by
  let L := K * ‖kpssEndpoint‖₊ + K * (‖kpssEndpoint‖₊ + Lm)
  have he := kpssEndpoint.lipschitzWith
  have hBound (i j : Fin 2) : ‖A i j‖₊ ≤ K := by exact_mod_cast hA i j
  have hGb : ‖g‖₊ ≤ K := by exact_mod_cast hg
  have hHb : ‖h‖₊ ≤ K := by exact_mod_cast hh
  have hf (i : Fin 2) : LipschitzWith L
      (fun p => A i 0 * kpssEndpoint p + A i 1 * (kpssEndpoint p - mean p)) := by
    have h1 := kpss_smoothedPath_lipschitz kpssEndpoint he (A i 0)
    have h2 := kpss_smoothedPath_lipschitz (fun p => kpssEndpoint p - mean p) (he.sub hm) (A i 1)
    have h := h1.add h2
    simp only [smul_eq_mul, mul_comm (kpssEndpoint _), mul_comm (kpssEndpoint _ - mean _)] at h
    apply h.weaken
    dsimp [L]
    rw [mul_comm K ‖kpssEndpoint‖₊, mul_comm K (‖kpssEndpoint‖₊ + Lm)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hBound i 0) (zero_le : 0 ≤ ‖kpssEndpoint‖₊))
      (mul_le_mul_of_nonneg_left (hBound i 1) (zero_le : 0 ≤ ‖kpssEndpoint‖₊ + Lm))
  cases d
  · have h0 := LipschitzWith.id.sub (kpss_smoothedPath_lipschitz kpssEndpoint he g)
    apply h0.weaken
    have h1 : ‖kpssEndpoint‖₊ ≤ L :=
      (le_mul_of_one_le_left zero_le hK).trans (le_add_of_nonneg_right zero_le)
    have hb : ‖kpssEndpoint‖₊ * ‖g‖₊ ≤ L * K := by gcongr
    exact (add_le_add_right hb 1).trans (le_add_of_nonneg_right zero_le)
  · have hg' : L * ‖g‖₊ ≤ L * K := by gcongr
    have hh' : L * ‖h‖₊ ≤ L * K := by gcongr
    exact ((LipschitzWith.id.sub ((kpss_smoothedPath_lipschitz _ (hf 0) g).weaken hg')).sub
      ((kpss_smoothedPath_lipschitz _ (hf 1) h).weaken hh'))

private theorem kpssPathResidual_tendsto (d : Bool) (mean : UnitPath 1 → ℝ) (p : UnitPath 1) :
    Tendsto (fun n => kpssPathResidual d (trendGram n)⁻¹ (gridClock 1 n)
      (kpssQuadraticClock n) mean p) atTop
      (𝓝 (kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id) kpssLimitQuadraticClock mean p)) := by
  have h (i j : Fin 2) := (tendsto_pi_nhds.mp
    ((tendsto_pi_nhds.mp tendsto_inverse_trendGram) i) j)
  cases d
  · exact tendsto_const_nhds.sub (tendsto_const_nhds.smul (tendsto_gridClock 1))
  · exact (tendsto_const_nhds.sub
      (((h 0 0).mul tendsto_const_nhds |>.add ((h 0 1).mul tendsto_const_nhds)).smul
        (tendsto_gridClock 1))).sub
      (((h 1 0).mul tendsto_const_nhds |>.add ((h 1 1).mul tendsto_const_nhds)).smul
        kpssQuadraticClock_tendsto)

private theorem kpss_norms_bounded {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {x : E} (hF : Tendsto F atTop (𝓝 x)) :
    ∃ K : ℝ≥0, (∀ n, ‖F n‖ ≤ K) ∧ ‖x‖ ≤ K := by
  have ht := continuous_norm.continuousAt.tendsto.comp hF
  obtain ⟨R,hR⟩ := ht.bddAbove_range
  let K := Real.toNNReal (max R ‖x‖)
  have hm : 0 ≤ max R ‖x‖ := (norm_nonneg x).trans (le_max_right _ _)
  exact ⟨K,fun n => by rw [Real.coe_toNNReal _ hm]; exact (hR (mem_range_self _)).trans (le_max_left _ _),
    by rw [Real.coe_toNNReal _ hm]; exact le_max_right _ _⟩

set_option maxHeartbeats 400000 in
/-- ECON Theorem 16.15. Fitted-residual readouts preserve the invariance
principle for scalar short-run innovations. -/
theorem kpss_fittedPaths_converge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (UnitPath 1)} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → UnitPath 1} (hx : WeakConvergesOuter (fun _ => P) X ν)
    (ht : IsTightMeasureSet ({ν} : Set (Measure (UnitPath 1))))
    {mean : UnitPath 1 → ℝ} {L : ℝ≥0} (hm : LipschitzWith L mean) (d : Bool) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      kpssPathResidual d (trendGram n)⁻¹ (gridClock 1 n) (kpssQuadraticClock n) mean (X n ω))
      (ν.map (kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id) kpssLimitQuadraticClock mean)) ∧
    Continuous (kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id) kpssLimitQuadraticClock mean) := by
  obtain ⟨K,hK₁,hK₂⟩ := kpss_norms_bounded tendsto_inverse_trendGram
  obtain ⟨T,hT₁,hT₂⟩ := kpss_norms_bounded (tendsto_gridClock 1)
  obtain ⟨Q,hQ₁,hQ₂⟩ := kpss_norms_bounded kpssQuadraticClock_tendsto
  let M := max 1 (max K (max T Q))
  have hM : 1 ≤ M := le_max_left _ _
  have hK : K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hT : T ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hQ : Q ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hF (n : ℕ) := kpss_uniform_lipschitz mean hm d hM
    (trendGram n)⁻¹ (gridClock 1 n) (kpssQuadraticClock n)
    (fun i j => ((Matrix.norm_entry_le_entrywise_sup_norm (trendGram n)⁻¹ (i := i) (j := j)).trans
      (hK₁ n)).trans (NNReal.coe_le_coe.mpr hK))
    ((hT₁ n).trans (NNReal.coe_le_coe.mpr hT))
    ((hQ₁ n).trans (NNReal.coe_le_coe.mpr hQ))
  have h0 := kpss_uniform_lipschitz mean hm d hM
    limitTrendGram⁻¹ (clockPath 1 id) kpssLimitQuadraticClock
    (fun i j => ((Matrix.norm_entry_le_entrywise_sup_norm limitTrendGram⁻¹ (i := i) (j := j)).trans
      hK₂).trans (NNReal.coe_le_coe.mpr hK))
    (hT₂.trans (NNReal.coe_le_coe.mpr hT))
    (hQ₂.trans (NNReal.coe_le_coe.mpr hQ))
  refine ⟨?_,h0.continuous⟩
  let F (n : ℕ) := kpssPathResidual d (trendGram n)⁻¹ (gridClock 1 n) (kpssQuadraticClock n) mean
  let G := kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id) kpssLimitQuadraticClock mean
  change WeakConvergesOuter (fun _ => P) (fun n => F n ∘ X n) (ν.map G)
  have hC : ν (Set.univ : Set (UnitPath 1))ᶜ = 0 := by simp
  have hPoint (p : UnitPath 1) (_ : p ∈ (Set.univ : Set (UnitPath 1))) :
      Tendsto (fun n => F n p) atTop (𝓝 (G p)) :=
    kpssPathResidual_tendsto d mean p
  exact outer_weakConverges_lipschitz_readouts (X := X) (ν := ν) (C := Set.univ)
    hx ht isClosed_univ hC G F h0 hF hPoint

end Hansen_METRICS.Ch16
