import Hansen_METRICS.Ch19.MultivariateKernelTools
import Hansen_METRICS.Ch19.ResidualCLT

/-! Weak laws, negligibility bounds and the weighted residual central limit theorem for
anisotropic product-kernel sums on Euclidean regressors. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch19

/-- ECON Proposition 19.1. An iid sample of Euclidean design-response pairs whose design
law has a density on an open neighborhood, with measurable versions of the conditional
regression mean and residual variance. -/
structure MvSample19 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ) (f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  measurable_pair : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  ident_distrib : ∀ i, IdentDistrib (Z i) (Z 0) P P
  density_measurable : Measurable f
  density_nonnegative : ∀ v, 0 ≤ f v
  open_set : IsOpen N
  density : (P.map (Prod.fst ∘ Z 0)).restrict N =
    (volume.withDensity (fun v => ENNReal.ofReal (f v))).restrict N
  regression_measurable : Measurable m
  variance_measurable : Measurable σ₂
  response_L2 : MemLp (Prod.snd ∘ Z 0) 2 P
  regression_mean : P[Prod.snd ∘ Z 0 | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]
    =ᵐ[P] m ∘ Prod.fst ∘ Z 0
  residual_variance : P[(fun ω => ((Z 0 ω).2 - m (Z 0 ω).1) ^ 2) |
    MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] =ᵐ[P] σ₂ ∘ Prod.fst ∘ Z 0

variable {d : ℕ}

/-- ECON Proposition 19.1. Regression residuals have zero conditional mean and a finite
second moment. -/
theorem MvSample19.residual_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MvSample19 P Z f m σ₂ N) :
    MemLp (fun ω => (Z 0 ω).2 - m (Z 0 ω).1) 2 P ∧
      P[(fun ω => (Z 0 ω).2 - m (Z 0 ω).1) |
        MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] =ᵐ[P] 0 := by
  have hX : Measurable (Prod.fst ∘ Z 0) := measurable_fst.comp (hS.measurable_pair 0)
  let Mx := fun ω => m (Z 0 ω).1
  let Y := fun ω => (Z 0 ω).2
  have hL : MemLp Mx 2 P := (hS.response_L2.condExp one_le_two).ae_eq hS.regression_mean
  have hM : StronglyMeasurable[MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] Mx :=
    (hS.regression_measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hMCE : P[Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] = Mx :=
    condExp_of_stronglyMeasurable hX.comap_le hM (hL.integrable one_le_two)
  refine ⟨hS.response_L2.sub hL, ?_⟩
  have hsub := condExp_sub (m := MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance)
    (hS.response_L2.integrable one_le_two) (hL.integrable one_le_two)
  filter_upwards [hsub, hS.regression_mean] with ω hs hm
  change (P[Y - Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω = 0
  change (P[Y - Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω =
    (P[Y | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω -
      (P[Mx | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω at hs
  change (P[Y | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω = Mx ω at hm
  rw [hs, hMCE, hm, sub_self]

/-- ECON Proposition 19.1. The regression mean of the design is square integrable. -/
theorem MvSample19.mean_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MvSample19 P Z f m σ₂ N) : MemLp (fun ω => m (Z 0 ω).1) 2 P :=
  (hS.response_L2.condExp one_le_two).ae_eq hS.regression_mean

/-- ECON Proposition 19.1. Conditioning a design-weighted variable on the design. -/
theorem mv_local_weighted_integral {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → ℝ} (hX : Measurable X)
    {g A : α → ℝ} (hA : Measurable A) (hW : Integrable W P)
    (hprod : Integrable (fun ω => A (X ω) * W ω) P)
    (hCEF : P[W | MeasurableSpace.comap X inferInstance] =ᵐ[P] g ∘ X) :
    (∫ ω, A (X ω) * W ω ∂P) = ∫ ω, A (X ω) * g (X ω) ∂P := by
  have hXm : @Measurable Ω α (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (hA.comp hXm).stronglyMeasurable hprod hW
  rw [← integral_condExp hX.comap_le (f := fun ω => A (X ω) * W ω)]
  exact integral_congr_ae (hpull.trans (hCEF.mono fun ω hω => by
    simpa only [Pi.mul_apply, Function.comp_apply] using congrArg (A (X ω) * ·) hω))

/-- ECON Proposition 19.1. Design expectation of a box-supported weight times a function
of the design, in scaled coordinates. -/
theorem mv_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin d))} (hX : Measurable X) (hf : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hD : (P.map X).restrict N = (volume.withDensity (fun v => ENNReal.ofReal (f v))).restrict N)
    {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) {h : Fin d → ℝ} (hh : ∀ j, 0 < h j)
    {x : EuclideanSpace ℝ (Fin d)} (hsupp : ∀ u, Φ u ≠ 0 → mvPoint h x u ∈ N) :
    (∫ ω, Φ (mvOffset h x (X ω)) * g (X ω) ∂P) =
      (∏ j, h j) * ∫ u, Φ u * g (mvPoint h x u) * f (mvPoint h x u) := by
  have hh' : ∀ j, h j ≠ 0 := fun j => (hh j).ne'
  let Ψ := fun u => Φ u * g (mvPoint h x u)
  have hΨ : Measurable Ψ := hΦ.mul (hg.comp (measurable_mvPoint h x))
  have hs : ∀ u, Ψ u ≠ 0 → mvPoint h x u ∈ N := fun u hu =>
    hsupp u (left_ne_zero_of_mul hu)
  have hmw := mv_mean_with_density hX hf hf0 hD hΨ hh hs
  have heq : (fun ω => Ψ (mvOffset h x (X ω))) = fun ω => Φ (mvOffset h x (X ω)) * g (X ω) := by
    funext ω
    simp only [Ψ, mvPoint_mvOffset hh']
  rw [heq] at hmw
  rw [hmw]

/-- ECON Proposition 19.1. Eventually the scaled box lies in the density neighborhood. -/
theorem MvSample19.eventually_supp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MvSample19 P Z f m σ₂ N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ N)
    {h : ℕ → Fin d → ℝ} (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0))
    {r : ℝ} {Φ : (Fin d → ℝ) → ℝ} (hs : BoxSupported r Φ) :
    ∀ᶠ n in atTop, ∀ u, Φ u ≠ 0 → mvPoint (h n) x u ∈ N := by
  filter_upwards [eventually_box_mem h0 (hS.open_set.mem_nhds hx) r] with n hn u hu
  exact hn u (not_box_of_ne hs hu)

/-- ECON Proposition 19.1. The normalized design expectation of a box-supported weight times a function
continuous at the evaluation point. -/
theorem MvSample19.mean_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MvSample19 P Z f m σ₂ N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ N)
    (hfc : ContinuousAt f x)
    {h : ℕ → Fin d → ℝ} (hh : ∀ n j, 0 < h n j) (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0))
    {r B : ℝ} {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ) (hs : BoxSupported r Φ)
    (hb : ∀ u, ‖Φ u‖ ≤ B) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hgc : ContinuousAt g x) :
    Tendsto (fun n => (∏ j, h n j)⁻¹ *
      ∫ ω, Φ (mvOffset (h n) x (Z 0 ω).1) * g (Z 0 ω).1 ∂P) atTop
      (𝓝 ((∫ u, Φ u) * (g x * f x))) := by
  have hX : Measurable (Prod.fst ∘ Z 0) := measurable_fst.comp (hS.measurable_pair 0)
  have hlim := mv_shift_integral_limit (integrable_box hΦ hs hb) hs
    (hg.mul hS.density_measurable) (hgc.mul hfc) h0
  refine hlim.congr' ?_
  filter_upwards [hS.eventually_supp hx h0 hs] with n hn
  have hE := mv_expectation hX hS.density_measurable hS.density_nonnegative hS.density hΦ hg
    (hh n) hn
  have hpos : 0 < ∏ j, h n j := Finset.prod_pos fun j _ => hh n j
  change _ = (∏ j, h n j)⁻¹ * ∫ ω, Φ (mvOffset (h n) x ((Prod.fst ∘ Z 0) ω)) *
    g ((Prod.fst ∘ Z 0) ω) ∂P
  rw [hE, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  simp only [Pi.mul_apply, mul_assoc]

/-- ECON Proposition 19.1. The product-kernel weak law for a bounded box-supported weight. -/
theorem MvSample19.weak_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MvSample19 P Z f m σ₂ N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ N)
    (hfc : ContinuousAt f x)
    {h : ℕ → Fin d → ℝ} (hh : ∀ n j, 0 < h n j) (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0))
    (hMass : Tendsto (fun n : ℕ => (n : ℝ) * ∏ j, h n j) atTop atTop)
    {r B : ℝ} {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ) (hs : BoxSupported r Φ)
    (hb : ∀ u, ‖Φ u‖ ≤ B) :
    TendstoInMeasure P (normalizedKernelSum Z (fun n => ∏ j, h n j)
      (fun n z => Φ (mvOffset (h n) x z.1))) atTop (fun _ => (∫ u, Φ u) * f x) := by
  have hH : ∀ n, 0 < ∏ j, h n j := fun n => Finset.prod_pos fun j _ => hh n j
  have hVm : ∀ n, Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ => Φ (mvOffset (h n) x z.1)) :=
    fun n => hΦ.comp ((measurable_mvOffset (h n) x).comp measurable_fst)
  have hV2 : ∀ n, MemLp ((fun z : EuclideanSpace ℝ (Fin d) × ℝ => Φ (mvOffset (h n) x z.1)) ∘ Z 0)
      2 P := fun n =>
    memLp_of_bounded (a := -B) (b := B) (Eventually.of_forall fun ω => by
      have := hb (mvOffset (h n) x (Z 0 ω).1)
      rw [Real.norm_eq_abs] at this
      exact abs_le.mp this) (((hVm n).comp (hS.measurable_pair 0)).aestronglyMeasurable) 2
  have hmean := hS.mean_tendsto hx hfc hh h0 hΦ hs hb (measurable_const (a := (1 : ℝ)))
    continuousAt_const
  simp only [mul_one, one_mul] at hmean
  have hΦ2 : Measurable (fun u => Φ u ^ 2) := hΦ.pow_const 2
  have hs2 : BoxSupported r (fun u => Φ u ^ 2) := fun u hu => by simp [hs u hu]
  have hb2 : ∀ u, ‖Φ u ^ 2‖ ≤ B ^ 2 := fun u => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb u) 2
  have hsec := hS.mean_tendsto hx hfc hh h0 hΦ2 hs2 hb2 (measurable_const (a := (1 : ℝ)))
    continuousAt_const
  simp only [mul_one, one_mul] at hsec
  refine normalizedKernelSum_tendsto hS.independent hS.ident_distrib hH hMass hVm hV2 hmean ?_
  refine ⟨(∫ u, Φ u ^ 2) * f x + 1, ?_⟩
  filter_upwards [hsec.eventually (gt_mem_nhds (lt_add_one ((∫ u, Φ u ^ 2) * f x)))] with n hn
  have hpos := hH n
  rw [inv_mul_lt_iff₀ hpos] at hn
  linarith

/-- ECON Proposition 19.1. A centered, root-effective-size scaled kernel sum is negligible
when its normalized second moment vanishes. -/
theorem scaled_centered_negligible {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → Z}
    (hZ : iIndepFun Zs P) (hZid : ∀ i, IdentDistrib (Zs i) (Zs 0) P P) {H : ℕ → ℝ}
    (hH : ∀ n, 0 < H n) {V : ℕ → Z → ℝ} (hV : ∀ n, Measurable (V n))
    (hV2 : ∀ n, MemLp (V n ∘ Zs 0) 2 P)
    (hsmall : Tendsto (fun n => (H n)⁻¹ * ∫ ω, V n (Zs 0 ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * H n) *
      (normalizedKernelSum Zs H V n ω - (H n)⁻¹ * ∫ ω, V n (Zs 0 ω) ∂P)) atTop (fun _ => 0) := by
  let μ := fun n => (H n)⁻¹ * ∫ ω, V n (Zs 0 ω) ∂P
  have hmemS : ∀ n, MemLp (normalizedKernelSum Zs H V n) 2 P := by
    intro n
    have hm : ∀ i : Fin n, MemLp (V n ∘ Zs i) 2 P :=
      fun i => ((hZid i).comp (hV n)).symm.memLp_snd (hV2 n)
    have := (memLp_finsetSum Finset.univ (fun i _ => hm i)).const_mul (((n : ℝ) * H n)⁻¹)
    convert this using 1
    funext ω
    simp [normalizedKernelSum]
  apply AsymptoticStatistics.tendstoInMeasure_of_tendsto_mean_of_tendsto_variance
  · intro n
    exact ((hmemS n).sub (memLp_const (μ n))).const_mul _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [integral_const_mul, integral_sub ((hmemS n).integrable one_le_two) (integrable_const _),
      normalizedKernelSum_expectation hZid hn (hH n).ne' (hV n) ((hV2 n).integrable one_le_two)]
    simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
      (Eventually.of_forall fun n => variance_nonneg _ _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [variance_const_mul, variance_sub_const (hmemS n).aestronglyMeasurable,
      normalizedKernelSum_variance hZ hZid hn (hH n).ne' (hV n) (hV2 n),
      Real.sq_sqrt (mul_nonneg hn'.le (hH n).le)]
    have hle := variance_le_expectation_sq (μ := P) (hV2 n).aestronglyMeasurable
    have heq : (n : ℝ) * H n * (variance (V n ∘ Zs 0) P / ((n : ℝ) * H n ^ 2)) =
        (H n)⁻¹ * variance (V n ∘ Zs 0) P := by
      field_simp [hn'.ne', (hH n).ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_left (hle.trans_eq ?_) (inv_nonneg.mpr (hH n).le)
    rfl

private theorem integral_weight_le_of_conditional_bound' {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → ℝ} {A : α → ℝ}
    (hX : Measurable X)
    (hA : Measurable A) (hA₀ : ∀ x, 0 ≤ A x) (hW : Integrable W P)
    (hprod : Integrable (fun ω => A (X ω) * W ω) P)
    (hai : Integrable (A ∘ X) P) {C : ℝ}
    (hB : ∀ᵐ ω ∂P, (P[W | MeasurableSpace.comap X inferInstance]) ω ≤ C) :
    (∫ ω, A (X ω) * W ω ∂P) ≤ C * ∫ ω, A (X ω) ∂P := by
  have hXm : @Measurable Ω α (MeasurableSpace.comap X inferInstance) inferInstance X :=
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

private theorem tail_power_bound' {e T p : ℝ} (hT : 0 < T) (hTe : T ≤ |e|) (hp : 2 < p) :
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
/-- ECON Proposition 19.1. The normalized product-kernel weighted residual sum obeys the
row-iid central limit theorem, including a degenerate variance limit. -/
theorem MvSample19.weighted_residual_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {f m σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {N : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MvSample19 P Z f m σ₂ N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ N)
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ₂ x)
    {h : ℕ → Fin d → ℝ} (hh : ∀ n j, 0 < h n j) (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0))
    (hMass : Tendsto (fun n : ℕ => (n : ℝ) * ∏ j, h n j) atTop atTop)
    {r B : ℝ} {G : (Fin d → ℝ) → ℝ} (hG : Measurable G) (hGs : BoxSupported r G)
    (hGb : ∀ u, ‖G u‖ ≤ B) (hB : 0 < B)
    (hM : ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, 0 ≤ C ∧
      let R := fun ω => N.indicator (fun _ => |(Z 0 ω).2 - m (Z 0 ω).1| ^ p) (Z 0 ω).1
      Integrable R P ∧ ∀ᵐ ω ∂P, (P[R | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance]) ω ≤ C) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * ∏ j, h n j) *
      normalizedKernelSum Z (fun n => ∏ j, h n j)
        (fun n z => G (mvOffset (h n) x z.1) * (z.2 - m z.1)) n ω)
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 ((∫ u, G u ^ 2) * (f x * σ₂ x)).toNNReal) := by
  let H := fun n => ∏ j, h n j
  have hH : ∀ n, 0 < H n := fun n => Finset.prod_pos fun j _ => hh n j
  let D := P.map (Z 0)
  have hD : IsProbabilityMeasure D := inferInstanceAs (IsProbabilityMeasure (P.map (Z 0)))
  let e := fun z : EuclideanSpace ℝ (Fin d) × ℝ => z.2 - m z.1
  let X := Prod.fst ∘ Z 0
  let K := fun n v => G (mvOffset (h n) x v)
  let U := fun n (z : EuclideanSpace ℝ (Fin d) × ℝ) => K n z.1 * e z / Real.sqrt (H n)
  let A := fun n v => (K n v) ^ 2
  have hX : Measurable X := measurable_fst.comp (hS.measurable_pair 0)
  have he : Measurable e := measurable_snd.sub (hS.regression_measurable.comp measurable_fst)
  have hK (n : ℕ) : Measurable (K n) := hG.comp (measurable_mvOffset (h n) x)
  have hAm (n : ℕ) : Measurable (A n) := (hK n).pow_const 2
  have hUm (n : ℕ) : Measurable (U n) := ((hK n).comp measurable_fst).mul he |>.div_const _
  have hA₀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ A n v := sq_nonneg _
  have hAb (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ‖A n v‖ ≤ B ^ 2 := by
    dsimp [A, K]
    simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg (G (mvOffset (h n) x v))) (hGb _) 2
  obtain ⟨heL, he0⟩ := hS.residual_moments
  have hUp (n : ℕ) : MemLp (U n ∘ Z 0) 2 P := by
    have hb₂ : MemLp (fun ω => B * e (Z 0 ω) / Real.sqrt (H n)) 2 P := by
      simpa only [div_eq_mul_inv, Function.comp_apply, e] using
        (heL.const_mul B).mul_const (Real.sqrt (H n))⁻¹
    refine hb₂.mono ((hUm n).comp (hS.measurable_pair 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    change ‖K n (X ω) * e (Z 0 ω) / Real.sqrt (H n)‖ ≤ ‖B * e (Z 0 ω) / Real.sqrt (H n)‖
    simp only [norm_div, norm_mul, Real.norm_eq_abs B, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)) (norm_nonneg _)
  have hUD (n : ℕ) : MemLp (U n) 2 D :=
    (memLp_map_measure_iff (hUm n).aestronglyMeasurable (hS.measurable_pair 0).aemeasurable).2 (hUp n)
  have hU0 (n : ℕ) : (∫ z, U n z ∂D) = 0 := by
    rw [integral_map (hS.measurable_pair 0).aemeasurable (hUm n).aestronglyMeasurable]
    let L := fun v => K n v / Real.sqrt (H n)
    have hEq : (fun ω => U n (Z 0 ω)) = fun ω => L (X ω) * (e ∘ Z 0) ω := by
      funext ω
      dsimp [U, L, X]
      ring
    have hI : Integrable (fun ω => L (X ω) * (e ∘ Z 0) ω) P := by
      have := (hUp n).integrable one_le_two
      change Integrable (fun ω => U n (Z 0 ω)) P at this
      rwa [hEq] at this
    rw [hEq, mv_local_weighted_integral (W := e ∘ Z 0) hX ((hK n).div_const _)
      (heL.integrable one_le_two) hI (g := fun _ => 0) he0]
    simp
  have hsupp := hS.eventually_supp hx h0 hGs
  have hU₂eq : ∀ᶠ n in atTop, (∫ z, U n z ^ 2 ∂D) =
      ∫ u, G u ^ 2 * σ₂ (mvPoint (h n) x u) * f (mvPoint (h n) x u) := by
    filter_upwards [hsupp] with n hn
    rw [integral_map (hS.measurable_pair 0).aemeasurable ((hUm n).pow_const 2).aestronglyMeasurable]
    let L := fun v => (H n)⁻¹ * A n v
    let R := fun ω => e (Z 0 ω) ^ 2
    have heq : (fun ω => U n (Z 0 ω) ^ 2) = fun ω => L (X ω) * R ω := by
      funext ω
      change (K n (X ω) * e (Z 0 ω) / Real.sqrt (H n)) ^ 2 =
        (H n)⁻¹ * K n (X ω) ^ 2 * e (Z 0 ω) ^ 2
      rw [div_pow, mul_pow, Real.sq_sqrt (hH n).le]
      ring
    have hL : Measurable L := measurable_const.mul (hAm n)
    have hRi : Integrable R P := heL.integrable_sq
    have hRc : P[R | MeasurableSpace.comap X inferInstance] =ᵐ[P] σ₂ ∘ X := hS.residual_variance
    rw [heq, mv_local_weighted_integral hX hL hRi (heq ▸ (hUp n).integrable_sq) hRc]
    simp only [L, mul_assoc]
    rw [integral_const_mul]
    have hn2 : ∀ u, G u ^ 2 ≠ 0 → mvPoint (h n) x u ∈ N := fun u hu =>
      hn u (fun h0 => hu (by rw [h0]; ring))
    have hE := mv_expectation hX hS.density_measurable hS.density_nonnegative hS.density
      (hG.pow_const 2) hS.variance_measurable (hh n) hn2
    change (H n)⁻¹ * (∫ ω, G (mvOffset (h n) x (X ω)) ^ 2 * σ₂ (X ω) ∂P) = _
    rw [hE, ← mul_assoc, inv_mul_cancel₀ (hH n).ne', one_mul]
    simp only [mul_assoc]
  have hG₂i : Integrable (fun u => G u ^ 2) := integrable_box (r := r) (hG.pow_const 2)
    (fun u hu => by simp [hGs u hu]) (fun u => by
      simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg (G u)) (hGb u) 2)
  have hG₂s : BoxSupported r (fun u => G u ^ 2) := fun u hu => by simp [hGs u hu]
  have hvar : Tendsto (fun n => ∫ z, (centeredScalarRow D U n z) ^ 2 ∂D) atTop
      (𝓝 ((∫ u, G u ^ 2) * (f x * σ₂ x))) := by
    simp_rw [centeredScalarRow, hU0, sub_zero]
    have hl := mv_shift_integral_limit hG₂i hG₂s
      (hS.variance_measurable.mul hS.density_measurable) (hσc.mul hfc) h0
    rw [show f x * σ₂ x = (σ₂ * f) x by simp [mul_comm]]
    refine hl.congr' ?_
    filter_upwards [hU₂eq] with n hn
    rw [hn]
    simp only [Pi.mul_apply, mul_assoc]
  have hAint (n : ℕ) : Integrable (A n ∘ X) P :=
    ((memLp_top_of_bound ((hAm n).comp hX).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ω => hAb n (X ω))).mono_exponent (show (1 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable le_rfl
  have hAmean : Tendsto (fun n => (H n)⁻¹ * ∫ ω, A n (X ω) ∂P) atTop
      (𝓝 ((∫ u, G u ^ 2) * f x)) := by
    have := hS.mean_tendsto hx hfc hh h0 (hG.pow_const 2) hG₂s (fun u => by
      simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg (G u)) (hGb u) 2)
      (measurable_const (a := (1 : ℝ))) continuousAt_const
    simp only [mul_one, one_mul] at this
    exact this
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
    integral_weight_le_of_conditional_bound' hX (hAm n) (hA₀ n) hRi' (hprod n) (hAint n) hRB
  have hLin (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ => ∫⁻ z in
        {z | ε * Real.sqrt n < |centeredScalarRow D U n z|},
        ENNReal.ofReal ((centeredScalarRow D U n z) ^ 2) ∂D) atTop (𝓝 0) := by
    simp_rw [centeredScalarRow, hU0, sub_zero]
    let s := fun n : ℕ => ε * Real.sqrt ((n : ℝ) * H n) / B
    have hs : Tendsto s atTop atTop := by
      have hroot : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * H n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hMass
      refine (hroot.const_mul_atTop (div_pos hε hB)).congr' (Eventually.of_forall fun n => ?_)
      dsimp only [s]
      ring
    have hpow : Tendsto (fun n => s n ^ (2 - p)) atTop (𝓝 0) := by
      change Tendsto ((fun v : ℝ => v ^ (2 - p)) ∘ s) atTop (𝓝 0)
      rw [show (2 : ℝ) - p = -(p - 2) by ring]
      exact (tendsto_rpow_neg_atTop (show 0 < p - 2 by linarith)).comp hs
    let W := fun n => ENNReal.ofReal (s n ^ (2 - p) * (C * ((H n)⁻¹ * ∫ ω, A n (X ω) ∂P)))
    have hW : Tendsto W atTop (𝓝 0) := by
      have hLim := hpow.mul (tendsto_const_nhds.mul hAmean :
        Tendsto (fun n => C * ((H n)⁻¹ * ∫ ω, A n (X ω) ∂P)) atTop
          (𝓝 (C * ((∫ u, G u ^ 2) * f x))))
      change Tendsto (ENNReal.ofReal ∘ _) atTop (𝓝 0)
      simpa only [zero_mul, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hLim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hsupp] with n hn hnear
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs₀ : 0 < s n := div_pos (mul_pos hε (Real.sqrt_pos.2 (mul_pos hn' (hH n)))) hB
    let J := {z : EuclideanSpace ℝ (Fin d) × ℝ | ε * Real.sqrt n < |U n z|}
    have hJ : MeasurableSet J := measurableSet_lt measurable_const (hUm n).abs
    let V := fun ω => (H n)⁻¹ * s n ^ (2 - p) * (A n (X ω) * R ω)
    have hV : Integrable V P := (hprod n).const_mul _
    have hv₀ (ω : Ω) : 0 ≤ V ω :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hH n).le) (Real.rpow_nonneg hs₀.le _))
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
          have hroot : 0 < Real.sqrt (H n) := Real.sqrt_pos.2 (hH n)
          have hGne : K n (X ω) ≠ 0 := by
            intro hzero
            have : U n (Z 0 ω) = 0 := by change K n (X ω) * e (Z 0 ω) / _ = 0; simp [hzero]
            rw [this, abs_zero] at hTa
            exact (not_lt_of_ge (mul_nonneg hε.le (Real.sqrt_nonneg _))) hTa
          have hωN : X ω ∈ N := by
            have := hnear _ hGne
            rwa [mvPoint_mvOffset (fun j => (hh n j).ne')] at this
          have hTh : s n ≤ |e (Z 0 ω)| := by
            change ε * Real.sqrt n < |K n (X ω) * e (Z 0 ω) / Real.sqrt (H n)| at hTa
            rw [abs_div, abs_mul, abs_of_pos hroot, lt_div_iff₀ hroot] at hTa
            have hKbound : |K n (X ω)| ≤ B := by simpa only [Real.norm_eq_abs] using hGb _
            have hh' := hTa.le.trans (mul_le_mul_of_nonneg_right hKbound (abs_nonneg _))
            dsimp [s]
            rw [Real.sqrt_mul hn'.le, div_le_iff₀ hB]
            simpa only [mul_assoc, mul_comm B] using hh'
          have hPow := tail_power_bound' hs₀ hTh hp
          change (K n (X ω) * e (Z 0 ω) / Real.sqrt (H n)) ^ 2 ≤ V ω
          rw [div_pow, mul_pow, Real.sq_sqrt (hH n).le]
          dsimp only [V, A, R]
          rw [indicator_of_mem hωN]
          have hb := mul_le_mul_of_nonneg_left hPow
            (mul_nonneg ((hH n).le |> inv_nonneg.mpr) (sq_nonneg (K n (X ω))))
          exact le_of_eq_of_le (by ring) (hb.trans_eq (by ring))
        · rw [indicator_of_notMem hω]
          exact zero_le
      _ = ENNReal.ofReal ((H n)⁻¹ * s n ^ (2 - p) * ∫ ω, A n (X ω) * R ω ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hV (Eventually.of_forall hv₀)]
        exact congrArg ENNReal.ofReal (integral_const_mul _ _)
      _ ≤ W n := by
        apply ENNReal.ofReal_le_ofReal
        have hsf : 0 ≤ (H n)⁻¹ * s n ^ (2 - p) :=
          mul_nonneg (inv_nonneg.mpr (hH n).le) (Real.rpow_nonneg hs₀.le _)
        have hmul := mul_le_mul_of_nonneg_left (hRbound n) hsf
        exact hmul.trans_eq (by ring)
  have hCLT := tendstoInDistribution_triangular_iid_lindeberg_real D P Z hS.measurable_pair
    hS.independent hS.ident_distrib rfl U hUm hUD hvar hLin
  have hEq : (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i : Fin n, (U n (Z i ω) - ∫ z, U n z ∂D)) =
      fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * H n) *
        normalizedKernelSum Z H (fun n z => G (mvOffset (h n) x z.1) * (z.2 - m z.1)) n ω := by
    funext n ω
    simp only [hU0, sub_zero, U, K, e, normalizedKernelSum, smul_eq_mul, ← Finset.sum_div]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
    have hhr : 0 < Real.sqrt (H n) := Real.sqrt_pos.2 (hH n)
    rw [Real.sqrt_mul hn'.le (H n)]
    field_simp [hn'.ne', (hH n).ne', hnr.ne', hhr.ne']
    rw [Real.sq_sqrt hn'.le, Real.sq_sqrt (hH n).le]
    ring
  rw [hEq] at hCLT
  exact hCLT

end Hansen_METRICS.Ch19
