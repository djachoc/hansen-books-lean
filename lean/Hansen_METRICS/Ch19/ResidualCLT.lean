import Hansen_METRICS.Ch19.ConditionalVariance
import Hansen_METRICS.Ch19.KernelWeakLaw
import StatLean.AsymptoticStatistics.EmpiricalProcess.TriangularLindeberg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch19

/-- ECON Theorem 19.9. A conditional residual moment of order greater than two
is uniformly bounded on the evaluation neighborhood. The residual power is
restricted to that neighborhood before taking conditional expectation. -/
def LocalResidualMoment19 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ × ℝ) (m : ℝ → ℝ) (N : Set ℝ) : Prop :=
  ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, 0 ≤ C ∧
    let R := fun ω => N.indicator (fun _ => |(Z ω).2 - m (Z ω).1| ^ p) (Z ω).1
    Integrable R P ∧
    ∀ᵐ ω ∂P, (P[R | MeasurableSpace.comap (Prod.fst ∘ Z) inferInstance]) ω ≤ C

private theorem compact_bandwidth_neighborhood {N : Set ℝ} {x r : ℝ} {h : ℕ → ℝ}
    (hN : N ∈ 𝓝 x) (hr : 0 ≤ r) (h0 : Tendsto h atTop (𝓝 0)) (hh : ∀ n, 0 < h n) :
    ∀ᶠ n in atTop, ∀ v, |kernelOffset x (h n) v| ≤ r → v ∈ N := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hsmall : ∀ᶠ n : ℕ in atTop, h n < δ / (r + 1) :=
    h0.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn
  intro v hv
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  have hv' : |v - x| ≤ r * h n := by
    dsimp [kernelOffset] at hv
    rw [abs_div, abs_of_pos (hh n), div_le_iff₀ (hh n)] at hv
    exact hv
  have hlt := (lt_div_iff₀ (show 0 < r + 1 by positivity)).mp hn
  nlinarith [hh n]

private theorem integral_weight_le_of_conditional_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W : Ω → ℝ} {A : ℝ → ℝ} (hX : Measurable X)
    (hA : Measurable A) (hA₀ : ∀ x, 0 ≤ A x) (hW : Integrable W P)
    (hprod : Integrable (fun ω => A (X ω) * W ω) P)
    (hai : Integrable (A ∘ X) P) {C : ℝ}
    (hB : ∀ᵐ ω ∂P, (P[W | MeasurableSpace.comap X inferInstance]) ω ≤ C) :
    (∫ ω, A (X ω) * W ω ∂P) ≤ C * ∫ ω, A (X ω) ∂P := by
  have hXm : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (hA.comp hXm).stronglyMeasurable hprod hW
  have hi := integrable_condExp.congr hpull
  change (∫ ω, ((A ∘ X) * W) ω ∂P) ≤ _
  rw [← integral_condExp hX.comap_le (f := (A ∘ X) * W), integral_congr_ae hpull,
    ← integral_const_mul]
  apply integral_mono_ae hi (hai.const_mul C)
  filter_upwards [hB] with ω hω
  change A (X ω) * (P[W | MeasurableSpace.comap X inferInstance]) ω ≤ C * A (X ω)
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left hω (hA₀ _)

private theorem tail_power_bound {e T p : ℝ} (hT : 0 < T) (hTe : T ≤ |e|) (hp : 2 < p) :
    e ^ 2 ≤ T ^ (2 - p) * |e| ^ p := by
  have hpos : 0 < |e| := hT.trans_le hTe
  have hPow : T ^ (p - 2) ≤ |e| ^ (p - 2) := Real.rpow_le_rpow hT.le hTe (by linarith)
  rw [show (2 : ℝ) - p = -(p - 2) by ring, Real.rpow_neg hT.le,
    inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
  have hE : e ^ 2 = |e| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
  rw [hE]
  calc
    _ ≤ |e| ^ (2 : ℝ) * |e| ^ (p - 2) := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos, show (2 : ℝ) + (p - 2) = p by ring]

set_option maxHeartbeats 3000000 in
/-- ECON Theorem 19.9. The normalized kernel-weighted residual sum obeys the
row-iid central limit theorem, including a degenerate variance limit. -/
theorem weighted_residual_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ G : ℝ → ℝ} {r B x : ℝ} {h : ℕ → ℝ} {N : Set ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hG : Measurable G) (hr : 0 ≤ r) (hGs : ∀ u, r < |u| → G u = 0)
    (hGb : ∀ u, ‖G u‖ ≤ B) (hB : 0 < B) (hM : LocalResidualMoment19 P (Z 0) m N) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
      normalizedKernelSum Z h (fun n z => G (kernelOffset x (h n) z.1) * (z.2 - m z.1)) n ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 ((∫ u, G u ^ 2) * (f x * σ₂ x)).toNNReal) := by
  let D := P.map (Z 0)
  have hD : IsProbabilityMeasure D := inferInstanceAs (IsProbabilityMeasure (P.map (Z 0)))
  let e := fun z : ℝ × ℝ => z.2 - m z.1
  let X := Prod.fst ∘ Z 0
  let K := fun n v => G (kernelOffset x (h n) v)
  let U := fun n (z : ℝ × ℝ) => K n z.1 * e z / Real.sqrt (h n)
  let A := fun n v => (K n v) ^ 2
  have hX : Measurable X := measurable_fst.comp (hS.measurable_pair 0)
  have he : Measurable e := measurable_snd.sub (hS.regression_measurable.comp measurable_fst)
  have hK (n : ℕ) : Measurable (K n) := by unfold K kernelOffset; fun_prop
  have hAm (n : ℕ) : Measurable (A n) := (hK n).pow_const 2
  have hUm (n : ℕ) : Measurable (U n) := ((hK n).comp measurable_fst).mul he |>.div_const _
  have hh := hA.bandwidth_positive
  have hA₀ (n : ℕ) (v : ℝ) : 0 ≤ A n v := sq_nonneg _
  have hAb (n : ℕ) (v : ℝ) : ‖A n v‖ ≤ B ^ 2 := by
    dsimp [A, K]
    simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg (G (kernelOffset x (h n) v))) (hGb _) 2
  obtain ⟨heL, he0⟩ := regression_residual_moments hS
  have hUp (n : ℕ) : MemLp (U n ∘ Z 0) 2 P := by
    have hb₂ : MemLp (fun ω => B * e (Z 0 ω) / Real.sqrt (h n)) 2 P := by
      simpa only [div_eq_mul_inv, Function.comp_apply, e] using
        (heL.const_mul B).mul_const (Real.sqrt (h n))⁻¹
    refine hb₂.mono ((hUm n).comp (hS.measurable_pair 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    change ‖K n (X ω) * e (Z 0 ω) / Real.sqrt (h n)‖ ≤ ‖B * e (Z 0 ω) / Real.sqrt (h n)‖
    simp only [norm_div, norm_mul, Real.norm_eq_abs B, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)) (norm_nonneg _)
  have hUD (n : ℕ) : MemLp (U n) 2 D :=
    (memLp_map_measure_iff (hUm n).aestronglyMeasurable (hS.measurable_pair 0).aemeasurable).2 (hUp n)
  have hU0 (n : ℕ) : (∫ z, U n z ∂D) = 0 := by
    rw [integral_map (hS.measurable_pair 0).aemeasurable (hUm n).aestronglyMeasurable]
    let L := fun v => K n v / Real.sqrt (h n)
    have hEq : (fun ω => U n (Z 0 ω)) = fun ω => L (X ω) * (e ∘ Z 0) ω := by
      funext ω
      dsimp [U, L, X]
      ring
    rw [hEq, local_weighted_integral hX ((hK n).div_const _) (heL.integrable one_le_two)
      (hEq ▸ (hUp n).integrable one_le_two) (g := fun _ => 0) he0]
    simp
  have hU₂eq (n : ℕ) : (∫ z, U n z ^ 2 ∂D) =
      ∫ u, G u ^ 2 * (f * σ₂) (x + u * h n) := by
    rw [integral_map (hS.measurable_pair 0).aemeasurable ((hUm n).pow_const 2).aestronglyMeasurable]
    let L := fun v => (h n)⁻¹ * A n v
    let R := fun ω => e (Z 0 ω) ^ 2
    have heq : (fun ω => U n (Z 0 ω) ^ 2) = fun ω => L (X ω) * R ω := by
      funext ω
      change (K n (X ω) * e (Z 0 ω) / Real.sqrt (h n)) ^ 2 =
        (h n)⁻¹ * K n (X ω) ^ 2 * e (Z 0 ω) ^ 2
      rw [div_pow, mul_pow, Real.sq_sqrt (hh n).le]
      ring
    have hL : Measurable L := measurable_const.mul (hAm n)
    have hRi : Integrable R P := heL.integrable_sq
    have hRc : P[R | MeasurableSpace.comap X inferInstance] =ᵐ[P] σ₂ ∘ X := hS.residual_variance
    rw [heq, local_weighted_integral hX hL hRi (heq ▸ (hUp n).integrable_sq) hRc]
    simp only [L, mul_assoc]
    change (∫ ω, (h n)⁻¹ * (A n (X ω) * σ₂ (X ω)) ∂P) = _
    rw [integral_const_mul]
    change (h n)⁻¹ * (∫ ω, G ((X ω - x) / h n) ^ 2 * σ₂ (X ω) ∂P) = _
    rw [mean_with_density hX hS.density_measurable hS.density_nonnegative
      hS.density hS.variance_measurable (hG.pow_const 2) (hh n), ← mul_assoc,
      inv_mul_cancel₀ (hh n).ne', one_mul]
  have hG₂i : Integrable (fun u => G u ^ 2) := integrable_compact_weight (r := r) (hG.pow_const 2)
    (fun u hu => by simp [hGs u hu]) (fun u => by
      simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg (G u)) (hGb u) 2)
  have hG₂s (u : ℝ) (hu : r < |u|) : G u ^ 2 = 0 := by simp [hGs u hu]
  have hN := hA.neighborhood_open.mem_nhds hA.evaluation_mem
  have hfc := hA.density_continuous.continuousAt hN
  have hσc := hA.variance_continuous.continuousAt hN
  have hvar : Tendsto (fun n => ∫ z, (centeredScalarRow D U n z) ^ 2 ∂D) atTop
      (𝓝 ((∫ u, G u ^ 2) * (f x * σ₂ x))) := by
    simp_rw [centeredScalarRow, hU0, sub_zero, hU₂eq]
    simpa only [Pi.mul_apply] using shift_integral_limit (hG.pow_const 2) hG₂i hr hG₂s
      (hS.density_measurable.mul hS.variance_measurable) (hfc.mul hσc) hA.bandwidth_zero
  have hAint (n : ℕ) : Integrable (A n ∘ X) P :=
    ((memLp_top_of_bound ((hAm n).comp hX).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ω => hAb n (X ω))).mono_exponent (show (1 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable le_rfl
  have hAmean : Tendsto (fun n => (h n)⁻¹ * ∫ ω, A n (X ω) ∂P) atTop
      (𝓝 ((∫ u, G u ^ 2) * f x)) := by
    have hMean (n : ℕ) : (h n)⁻¹ * (∫ ω, A n (X ω) ∂P) = ∫ u, G u ^ 2 * f (x + u * h n) := by
      have hE := mean_with_density (x := x) hX hS.density_measurable hS.density_nonnegative hS.density
        (measurable_const (a := (1 : ℝ))) (hG.pow_const 2) (hh n)
      simp only [mul_one, Pi.mul_apply] at hE
      change (h n)⁻¹ * (∫ ω, G ((X ω - x) / h n) ^ 2 ∂P) = _
      rw [hE, ← mul_assoc, inv_mul_cancel₀ (hh n).ne', one_mul]
    simpa only [hMean] using shift_integral_limit (hG.pow_const 2) hG₂i hr hG₂s
      hS.density_measurable hfc hA.bandwidth_zero
  obtain ⟨p, hp, C, hC, hRi, hRB⟩ := hM
  let R := fun ω => N.indicator (fun _ => |e (Z 0 ω)| ^ p) (X ω)
  have hR (ω : Ω) : 0 ≤ R ω := by
    by_cases hw : X ω ∈ N <;> simp [R, hw, Real.rpow_nonneg]
  have hRi' : Integrable R P := hRi
  have hprod (n : ℕ) : Integrable (fun ω => A n (X ω) * R ω) P := by
    refine (hRi'.const_mul (B ^ 2)).mono'
      ((((hAm n).comp hX).aestronglyMeasurable).mul hRi'.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs (R ω), abs_of_nonneg (hR ω)]
    exact mul_le_mul_of_nonneg_right (hAb n _) (hR ω)
  have hRbound (n : ℕ) : (∫ ω, A n (X ω) * R ω ∂P) ≤ C * ∫ ω, A n (X ω) ∂P :=
    integral_weight_le_of_conditional_bound hX (hAm n) (hA₀ n) hRi' (hprod n) (hAint n) hRB
  have hLin (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ => ∫⁻ z in
        {z | ε * Real.sqrt n < |centeredScalarRow D U n z|},
        ENNReal.ofReal ((centeredScalarRow D U n z) ^ 2) ∂D) atTop (𝓝 0) := by
    simp_rw [centeredScalarRow, hU0, sub_zero]
    let s := fun n : ℕ => ε * Real.sqrt ((n : ℝ) * h n) / B
    have hs : Tendsto s atTop atTop := by
      have hroot : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * h n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hA.effective_size_infinite
      refine (hroot.const_mul_atTop (div_pos hε hB)).congr' (Eventually.of_forall fun n => ?_)
      dsimp only [s]
      ring
    have hpow : Tendsto (fun n => s n ^ (2 - p)) atTop (𝓝 0) := by
      change Tendsto ((fun v : ℝ => v ^ (2 - p)) ∘ s) atTop (𝓝 0)
      rw [show (2 : ℝ) - p = -(p - 2) by ring]
      exact (tendsto_rpow_neg_atTop (show 0 < p - 2 by linarith)).comp hs
    let W := fun n => ENNReal.ofReal (s n ^ (2 - p) * (C * ((h n)⁻¹ * ∫ ω, A n (X ω) ∂P)))
    have hW : Tendsto W atTop (𝓝 0) := by
      have hLim := hpow.mul (tendsto_const_nhds.mul hAmean :
        Tendsto (fun n => C * ((h n)⁻¹ * ∫ ω, A n (X ω) ∂P)) atTop
          (𝓝 (C * ((∫ u, G u ^ 2) * f x))))
      change Tendsto (ENNReal.ofReal ∘ _) atTop (𝓝 0)
      simpa only [zero_mul, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hLim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), compact_bandwidth_neighborhood hN hr hA.bandwidth_zero hh]
      with n hn hnear
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs₀ : 0 < s n := div_pos (mul_pos hε (Real.sqrt_pos.2 (mul_pos hn' (hh n)))) hB
    let J := {z : ℝ × ℝ | ε * Real.sqrt n < |U n z|}
    have hJ : MeasurableSet J := measurableSet_lt measurable_const (hUm n).abs
    let V := fun ω => (h n)⁻¹ * s n ^ (2 - p) * (A n (X ω) * R ω)
    have hV : Integrable V P := (hprod n).const_mul _
    have hv₀ (ω : Ω) : 0 ≤ V ω :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hh n).le) (Real.rpow_nonneg hs₀.le _))
        (mul_nonneg (hA₀ n _) (hR ω))
    change (∫⁻ z in J, ENNReal.ofReal (U n z ^ 2) ∂D) ≤ W n
    rw [← lintegral_indicator hJ,
      lintegral_map (((hUm n).pow_const 2).ennreal_ofReal.indicator hJ) (hS.measurable_pair 0)]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂P := by
        apply lintegral_mono
        intro ω
        change J.indicator (fun z => ENNReal.ofReal (U n z ^ 2)) (Z 0 ω) ≤ ENNReal.ofReal (V ω)
        by_cases hω : Z 0 ω ∈ J
        · rw [indicator_of_mem hω]
          apply ENNReal.ofReal_le_ofReal
          have hTa : ε * Real.sqrt n < |U n (Z 0 ω)| := hω
          have hroot : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
          have hGne : K n (X ω) ≠ 0 := by
            intro hzero
            have : U n (Z 0 ω) = 0 := by change K n (X ω) * e (Z 0 ω) / _ = 0; simp [hzero]
            rw [this, abs_zero] at hTa
            exact (not_lt_of_ge (mul_nonneg hε.le (Real.sqrt_nonneg _))) hTa
          have hωN : X ω ∈ N := hnear _ (le_of_not_gt fun hr' => hGne (hGs _ hr'))
          have hTh : s n ≤ |e (Z 0 ω)| := by
            change ε * Real.sqrt n < |K n (X ω) * e (Z 0 ω) / Real.sqrt (h n)| at hTa
            rw [abs_div, abs_mul, abs_of_pos hroot, lt_div_iff₀ hroot] at hTa
            have hKbound : |K n (X ω)| ≤ B := by simpa only [Real.norm_eq_abs] using hGb _
            have hh' := hTa.le.trans (mul_le_mul_of_nonneg_right hKbound (abs_nonneg _))
            dsimp [s]
            rw [Real.sqrt_mul hn'.le, div_le_iff₀ hB]
            simpa only [mul_assoc, mul_comm B] using hh'
          have hPow := tail_power_bound hs₀ hTh hp
          change (K n (X ω) * e (Z 0 ω) / Real.sqrt (h n)) ^ 2 ≤ V ω
          rw [div_pow, mul_pow, Real.sq_sqrt (hh n).le]
          dsimp only [V, A, R]
          rw [indicator_of_mem hωN]
          have hb := mul_le_mul_of_nonneg_left hPow
            (mul_nonneg ((hh n).le |> inv_nonneg.mpr) (sq_nonneg (K n (X ω))))
          exact le_of_eq_of_le (by ring) (hb.trans_eq (by ring))
        · rw [indicator_of_notMem hω]
          exact zero_le
      _ = ENNReal.ofReal ((h n)⁻¹ * s n ^ (2 - p) * ∫ ω, A n (X ω) * R ω ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hV (Eventually.of_forall hv₀)]
        exact congrArg ENNReal.ofReal (integral_const_mul _ _)
      _ ≤ W n := by
        apply ENNReal.ofReal_le_ofReal
        have hsf : 0 ≤ (h n)⁻¹ * s n ^ (2 - p) :=
          mul_nonneg (inv_nonneg.mpr (hh n).le) (Real.rpow_nonneg hs₀.le _)
        have hmul := mul_le_mul_of_nonneg_left (hRbound n) hsf
        exact hmul.trans_eq (by ring)
  have hCLT := tendstoInDistribution_triangular_iid_lindeberg_real D P Z hS.measurable_pair
    hS.independent hS.ident_distrib rfl U hUm hUD hvar hLin
  have hEq : (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i : Fin n, (U n (Z i ω) - ∫ z, U n z ∂D)) =
      fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        normalizedKernelSum Z h (fun n z => G (kernelOffset x (h n) z.1) * (z.2 - m z.1)) n ω := by
    funext n ω
    simp only [hU0, sub_zero, U, K, e, normalizedKernelSum, smul_eq_mul, ← Finset.sum_div]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
    have hhr : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
    rw [Real.sqrt_mul hn'.le (h n)]
    field_simp [hn'.ne', (hh n).ne', hnr.ne', hhr.ne']
    rw [Real.sq_sqrt hn'.le, Real.sq_sqrt (hh n).le]
    ring
  rwa [hEq] at hCLT

end Hansen_METRICS.Ch19
