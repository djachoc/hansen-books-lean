import Hansen_METRICS.Ch16.ADFCausalSolution
import Hansen_METRICS.Ch16.ADFDesignSplit
import Hansen_METRICS.Ch16.ADFStatistics

/-! # ECON Theorem 16.14: second-moment bounds and lag sample moments

Innovation orthogonality, moment criteria for boundedness in probability, and the lag Gram
and lag-score sample moments of the stationary causal solution. Only second moments of the
innovations are used. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set StatLean.TimeSeries Hansen_METRICS.Ch14
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

variable {Ω : Type*}

/-- ECON Theorem 16.14. A predictable square-integrable variable is orthogonal to the innovation. -/
theorem adf_integral_mul_innovation_eq_zero [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) {x : Ω → ℝ} {t : ℤ}
    (hx : AEStronglyMeasurable[F (t-1)] x P) (hx₂ : MemLp x 2 P) :
    ∫ ω, x ω * e t ω ∂P = 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he₂ : MemLp (e t) 2 P := L.comp_memLp' (hM.square_integrable t)
  have hce : P[e t | F (t-1)] =ᵐ[P] 0 := by
    have h := (L.comp_condExp_comm (m := F (t-1))
      ((hM.square_integrable t).integrable (by norm_num))).symm
    refine h.trans ?_
    filter_upwards [hM.zero_conditional_mean t] with ω hω
    change L ((P[scalarAsVector e t | F (t-1)]) ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  obtain ⟨x', hx'm, hxx'⟩ := hx
  have hx'₂ : MemLp x' 2 P := hx₂.ae_eq hxx'
  rw [integral_congr_ae (hxx'.mono fun ω h => by rw [h])]
  have hp := condExp_mul_of_stronglyMeasurable_left hx'm (hx'₂.integrable_mul he₂)
    (he₂.integrable (by norm_num))
  have hZero : P[x' * e t | F (t-1)] =ᵐ[P] (0 : Ω → ℝ) := hp.trans (by
    filter_upwards [hce] with ω hω
    change x' ω * (P[e t | F (t-1)]) ω = 0
    rw [hω, Pi.zero_apply, mul_zero])
  change (∫ ω, (x' * e t) ω ∂P) = 0
  rw [← integral_condExp (μ := P) (f := x' * e t) (F.le (t-1)), integral_congr_ae hZero]
  exact integral_zero _ _

/-- ECON Theorem 16.14. Innovations at distinct dates are orthogonal. -/
theorem adf_innovation_orthogonal [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) {s t : ℤ} (hst : s ≠ t) :
    ∫ ω, e s ω * e t ω ∂P = 0 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hA (u : ℤ) : StronglyMeasurable[F u] (e u) :=
    L.continuous.comp_stronglyMeasurable (hM.adapted u).stronglyMeasurable
  have h₂ (u : ℤ) : MemLp (e u) 2 P := L.comp_memLp' (hM.square_integrable u)
  rcases lt_or_gt_of_ne hst with h | h
  · exact adf_integral_mul_innovation_eq_zero hM
      ((hA s).mono (F.mono (show s ≤ t-1 by omega))).aestronglyMeasurable (h₂ s)
  · rw [show (fun ω => e s ω * e t ω) = (fun ω => e t ω * e s ω) from funext fun ω => mul_comm _ _]
    exact adf_integral_mul_innovation_eq_zero hM
      ((hA t).mono (F.mono (show t ≤ s-1 by omega))).aestronglyMeasurable (h₂ t)

/-- ECON Theorem 16.14. The innovation second moment does not depend on the date. -/
theorem adf_innovation_sq_integral [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (t : ℤ) :
    ∫ ω, (e t ω)^2 ∂P = ∫ ω, (e 0 ω)^2 ∂P := by
  obtain ⟨hEm, hErg, _⟩ := adf_scalar_innovations hM
  have h := ((strictlyStationary_identDistrib hEm hErg.toMeasurePreserving t).comp
    (measurable_id.pow_const (2 : ℕ))).integral_eq
  exact h

/-- ECON Theorem 16.14. Second moment of a weighted innovation sum. -/
theorem adf_weighted_innovation_sq_integral [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (s : ℤ) (N : ℕ) (c : ℕ → ℝ) :
    ∫ ω, (∑ i ∈ Finset.range N, c i * e (s + i) ω)^2 ∂P =
      (∑ i ∈ Finset.range N, (c i)^2) * ∫ ω, (e 0 ω)^2 ∂P := by
  obtain ⟨_, _, h₂⟩ := adf_scalar_innovations hM
  have hI (i j : ℕ) : Integrable (fun ω => c i * e (s + i) ω * (c j * e (s + j) ω)) P := by
    have := ((h₂ (s+i)).integrable_mul (h₂ (s+j))).const_mul (c i * c j)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ fun j _ => hI _ j]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcalc (j : ℕ) : ∫ ω, c i * e (s + i) ω * (c j * e (s + j) ω) ∂P =
      if i = j then c i * c i * ∫ ω, (e 0 ω)^2 ∂P else 0 := by
    have heq : (fun ω => c i * e (s + i) ω * (c j * e (s + j) ω)) =
        fun ω => (c i * c j) * (e (s + i) ω * e (s + j) ω) := funext fun ω => by ring
    rw [heq, integral_const_mul]
    split_ifs with hij
    · subst hij
      rw [← adf_innovation_sq_integral hM (s + i)]
      simp only [sq]
    · rw [adf_innovation_orthogonal hM (by omega), mul_zero]
  simp_rw [hcalc]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range.1 ‹i ∈ Finset.range N›, sq]

/-- ECON Theorem 16.14. Bounded second moments give boundedness in probability. -/
theorem adf_boundedInProb_of_sq_integral_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} {K : ℝ}
    (hI : ∀ᶠ n in atTop, Integrable (fun ω => (Z n ω)^2) P)
    (hK : ∀ᶠ n in atTop, ∫ ω, (Z n ω)^2 ∂P ≤ K) : ADFBoundedInProb P Z := by
  have hb := adf_boundedInProb_of_integral_le (Z := fun n ω => (Z n ω)^2) hI
    (hK.mono fun n hn => by simpa only [abs_sq] using hn)
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := hb.exists_ge ε hε 0
  refine ⟨Real.sqrt M, ?_⟩
  filter_upwards [hM] with n hn
  refine (measure_mono fun ω (hω : Real.sqrt M < |Z n ω|) => ?_).trans hn
  show M < |(Z n ω)^2|
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact Real.lt_sq_of_sqrt_lt hω

private theorem adf_abs_mul_le (a b : ℝ) : |a * b| ≤ (a^2 + b^2)/2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- ECON Theorem 16.14. Averages of products of uniformly square-integrable variables are
bounded in probability. -/
theorem adf_boundedInProb_avg_mul [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : ℕ → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 P) (hg : ∀ i, MemLp (g i) 2 P) {A B : ℝ}
    (hA : ∀ i, ∫ ω, (f i ω)^2 ∂P ≤ A) (hB : ∀ i, ∫ ω, (g i ω)^2 ∂P ≤ B) :
    ADFBoundedInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i ω * g i ω) := by
  have hI (i : ℕ) : Integrable (fun ω => f i ω * g i ω) P := (hf i).integrable_mul (hg i)
  have hIa (i : ℕ) : Integrable (fun ω => |f i ω * g i ω|) P := (hI i).abs
  refine adf_boundedInProb_of_integral_le (K := (A + B)/2)
    (Eventually.of_forall fun n => (integrable_finsetSum _ fun i _ => hI i).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc ∫ ω, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i ω * g i ω| ∂P ≤
        ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |f i ω * g i ω| ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
          ((integrable_finsetSum _ fun i _ => hIa i).const_mul _)
          (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (inv_pos.2 hnR)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hnR).le
    _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, |f i ω * g i ω| ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hIa i]
    _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (A + B)/2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_pos.2 hnR).le
        calc ∫ ω, |f i ω * g i ω| ∂P ≤ ∫ ω, ((f i ω)^2 + (g i ω)^2)/2 ∂P :=
              integral_mono (hIa i)
                ((((hf i).integrable_sq).add (hg i).integrable_sq).div_const 2)
                (fun ω => adf_abs_mul_le _ _)
          _ = ((∫ ω, (f i ω)^2 ∂P) + ∫ ω, (g i ω)^2 ∂P)/2 := by
              rw [integral_div, integral_add (hf i).integrable_sq (hg i).integrable_sq]
          _ ≤ (A + B)/2 := by linarith [hA i, hB i]
    _ = (A + B)/2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hnR.ne', one_mul]

/-- ECON Theorem 16.14. Geometrically weighted averages of variables with linearly growing
absolute moments converge to zero in probability. -/
theorem adf_geometric_average_tendsto_zero [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Integrable (Z i) P) {L r : ℝ}
    (hL0 : 0 ≤ L) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hL : ∀ i, ∫ ω, |Z i ω| ∂P ≤ L * ((i : ℝ) + 1)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r^i * |Z i ω|)
      atTop (fun _ => 0) := by
  have hsum1 : Summable (fun i : ℕ => (i : ℝ) * r^i) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
    simpa only [pow_one] using this
  have hsum : Summable (fun i : ℕ => r^i * ((i : ℝ) + 1)) := by
    refine (hsum1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun i => ?_
    ring
  set S := ∑' i : ℕ, r^i * ((i : ℝ) + 1)
  have hIa (i : ℕ) : Integrable (fun ω => r^i * |Z i ω|) P := (hZ i).abs.const_mul _
  refine adf_tendstoInMeasure_zero_of_integral
    (Eventually.of_forall fun n => (integrable_finsetSum _ fun i _ => hIa i).const_mul _) ?_
  have hbound (n : ℕ) : ∫ ω, abs ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r^i * |Z i ω|) ∂P ≤
      (n : ℝ)⁻¹ * (L * S) := by
    have hnn : ∀ ω, 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r^i * |Z i ω| := fun ω =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _))
    simp_rw [abs_of_nonneg (hnn _)]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hIa i]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    calc ∑ i ∈ Finset.range n, ∫ ω, r^i * |Z i ω| ∂P ≤
          ∑ i ∈ Finset.range n, L * (r^i * ((i : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_const_mul]
          calc r^i * ∫ ω, |Z i ω| ∂P ≤ r^i * (L * ((i : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (hL i) (pow_nonneg hr0 _)
            _ = L * (r^i * ((i : ℝ) + 1)) := by ring
      _ = L * ∑ i ∈ Finset.range n, r^i * ((i : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ L * S := mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun i _ => mul_nonneg (pow_nonneg hr0 _) (by positivity)) hL0
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (L * S)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (L * S)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => integral_nonneg fun ω => abs_nonneg _) hbound

/-- ECON Theorem 16.14. Adding a statistic that converges to zero keeps a limit in probability. -/
theorem adf_tendstoInMeasure_add_zero_right [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℝ} {c : ℝ} (hZ : TendstoInMeasure P Z atTop (fun _ => c))
    (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Z n ω + W n ω) atTop (fun _ => c) := by
  have hZ' : TendstoInMeasure P (fun n ω => Z n ω - c) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hZ ⊢
    simpa only [sub_zero] using hZ
  have h := adf_tendstoInMeasure_zero_add hZ' hW
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, sub_zero]
  ring_nf

/-- ECON Theorem 16.14. The normalized lag Gram entries. -/
def adfLagGram (q n : ℕ) (Y : ℤ → ℝ) (j k : Fin q) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, adfLagMatrix q n Y i j * adfLagMatrix q n Y i k

/-- ECON Theorem 16.14. The normalized lag score against a sequence. -/
def adfLagScore (q n : ℕ) (Y u : ℤ → ℝ) (j : Fin q) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, adfLagMatrix q n Y i j * u ((i.val : ℤ) + q + 1)

/-- ECON Theorem 16.14. The normalized lag and level cross moment. -/
def adfLagLevel (q n : ℕ) (Y J : ℤ → ℝ) (j : Fin q) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, adfLagMatrix q n Y i j * J ((i.val : ℤ) + q)

/-- ECON Theorem 16.14. The root-n normalized lag sum. -/
def adfLagSum (q n : ℕ) (Y : ℤ → ℝ) (j : Fin q) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i : Fin n, adfLagMatrix q n Y i j

/-- ECON Theorem 16.14. The normalized lag and time trend cross moment. -/
def adfLagTrend (q n : ℕ) (Y : ℤ → ℝ) (j : Fin q) : ℝ :=
  (Real.sqrt n)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((i.val : ℝ) + 1) * adfLagMatrix q n Y i j)

/-- ECON Theorem 16.14. Lag matrix entries are lagged differences. -/
theorem adfLagMatrix_eq_differenceLags {q n : ℕ} (Y : ℤ → Ω → ℝ) (ω : Ω) (i : Fin n)
    (j : Fin q) :
    adfLagMatrix q n (fun t => Y t ω) i j = differenceLags q Y ((i.val : ℤ) + ((q : ℤ) + 1)) ω j := by
  have h1 : (i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ) =
      (i.val : ℤ) + ((q : ℤ) + 1) - (j.val : ℤ) - 1 := by push_cast; ring
  have h2 : (i.val : ℤ) + ((q : ℤ) + 1) - (j.val : ℤ) - 1 - 1 =
      (i.val : ℤ) + ((q : ℤ) + 1) - (j.val : ℤ) - 2 := by ring
  simp only [adfLagMatrix, differenceLags, h1, h2]

/-- ECON Theorem 16.14. For the causal solution the lag Gram converges to the nonsingular
population Gram and the lag score converges to zero, using second moments only. -/
theorem adf_causal_lag_gram_score [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e)
    (hCausal : StationaryCausalDifferenceAR P β Y e) :
    let Q : Matrix (Fin q) (Fin q) ℝ := fun j k =>
      ∫ ω, differenceLags q Y 0 ω j * differenceLags q Y 0 ω k ∂P
    Q.det ≠ 0 ∧
      (∀ j k, TendstoInMeasure P (fun n ω => adfLagGram q n (fun t => Y t ω) j k)
        atTop (fun _ => Q j k)) ∧
      ∀ j, TendstoInMeasure P (fun n ω => adfLagScore q n (fun t => Y t ω) (fun t => e t ω) j)
        atTop (fun _ => 0) := by
  intro Q
  obtain ⟨hEm, _, he₂⟩ := adf_scalar_innovations hM
  refine ⟨?_, fun j k => ?_, fun j => ?_⟩
  · have hPD := (adf_causal_difference_properties hM hY hD hCausal hVar).2.2.2.2 0
    exact hPD.det_pos.ne'
  · have h := (adf_short_run_sample_moments hM hY hD hCausal ((q : ℤ) + 1)).2 j k
    refine h.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [adfLagGram, adfLagMatrix_eq_differenceLags]
  · let X (t : ℤ) (ω : Ω) := WithLp.toLp 2 (differenceLags q Y t ω)
    let Z (t : ℤ) (ω : Ω) := (e t ω, X t ω)
    have hXm (t : ℤ) : Measurable (X t) :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun _ => (hY _).sub (hY _))
    have hZm (t : ℤ) : Measurable (Z t) := (hEm t).prodMk (hXm t)
    obtain ⟨hZe, hX₂⟩ := adf_causal_lag_properties hM hD hCausal (by norm_num) (he₂ 0)
    let s : ℤ := (q : ℤ) + 1
    let Lj : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := EuclideanSpace.proj j
    let g (z : ℝ × EuclideanSpace ℝ (Fin q)) := Lj z.2 * z.1
    have hg : Measurable g := (Lj.continuous.measurable.comp measurable_snd).mul measurable_fst
    have hXj₂ : MemLp (fun ω => differenceLags q Y s ω j) 2 P := Lj.comp_memLp' (hX₂ s).1
    have hgI : Integrable (g ∘ Z (0 + s)) P := by
      simp only [zero_add]
      exact hXj₂.integrable_mul (he₂ s)
    have hh := ergodic_observation_average (W := fun t => Z (t+s))
      (fun t => hZm _) (ergodicProcess_shift hZm hZe s) g hg hgI
    have hzero : (∫ ω, g (Z (0 + s) ω) ∂P) = 0 := by
      simp only [zero_add]
      exact adf_integral_mul_innovation_eq_zero hM
        (Lj.continuous.comp_aestronglyMeasurable (hX₂ s).2) hXj₂
    rw [hzero] at hh
    refine hh.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (Z ((i : ℤ)+s) ω)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, adfLagMatrix q n (fun t => Y t ω) i j * e ((i.val : ℤ) + q + 1) ω
    rw [Finset.sum_range (fun i : ℕ => g (Z ((i : ℤ)+s) ω))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    show Lj (X ((i.val : ℤ)+s) ω) * e ((i.val : ℤ)+s) ω = _
    rw [adfLagMatrix_eq_differenceLags,
      show (i.val : ℤ) + (q : ℤ) + 1 = (i.val : ℤ) + s by simp only [s]; ring]
    rfl
end Hansen_METRICS.Ch16
