import Hansen_PSE.Ch10.BasicAndScore
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.LiminfLimsup

/-!
Chapter 10, Sections 10.7-10.11 & 10.18: Expected Hessian, Information Matrix Equality, Discrepancy, and Cramér-Rao Bounds.

Formalizes `Result (10.7 expected single-observation Hessian)`, `Theorem 10.15`, `Theorem 10.5`,
`Theorem 10.6`, and `Theorem 10.7` of Hansen (2022), *Probability and Statistics for Economists*,
together with Borel-measurable difference-quotient modifications (`scoreMod`, `logHessianMod`)
reused in asymptotic normality and variance estimation.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace Hansen_PSE.Ch10

open Hansen_PSE.Common AsymptoticStatistics

/-! ### Borel-Measurable Score and Hessian Modifications via Real `limsup` -/

/-- PSE Result (10.7 expected single-observation Hessian).
Difference-quotient `limsup` modification of `obsScore f θ x`, strictly Borel-measurable in `x`
whenever `∀ θ, Measurable (f θ)` (and jointly measurable in `(θ, x)` whenever
`Measurable (uncurry f)`), agreeing with `obsScore f θ x` wherever `u ↦ log(f u x)` is
differentiable at `θ`. -/
def scoreMod {𝒳 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : 𝒳) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m =>
    limsup (fun k : ℕ =>
      ((k : ℝ) + 1) *
        (Real.log (f (θ + ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) x) -
          Real.log (f θ x))) atTop

/-- PSE Result (10.7 expected single-observation Hessian).
Pointwise measurability of `scoreMod f θ` from `∀ θ, Measurable (f θ)`. -/
lemma measurable_scoreMod {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ} (hf : ∀ θ, Measurable (f θ))
    (θ : EuclideanSpace ℝ (Fin m)) :
    Measurable (scoreMod f θ) := by
  refine (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  refine Measurable.limsup fun k => measurable_const.mul ?_
  exact (Real.measurable_log.comp (hf _)).sub (Real.measurable_log.comp (hf _))

/-- PSE Result (10.7 expected single-observation Hessian).
Joint product measurability of `Function.uncurry (scoreMod f)` from `Measurable (uncurry f)`. -/
lemma measurable_uncurry_scoreMod {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (scoreMod f)) := by
  refine (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  refine Measurable.limsup fun k => measurable_const.mul ?_
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin m) × 𝒳 =>
      Real.log (f (p.1 + ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) p.2)) :=
    Real.measurable_log.comp (hf.comp ((measurable_fst.add_const _).prodMk measurable_snd))
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin m) × 𝒳 => Real.log (f p.1 p.2)) :=
    Real.measurable_log.comp hf
  exact h1.sub h2

/-- PSE Result (10.7 expected single-observation Hessian).
Agreement `scoreMod f θ x = obsScore f θ x` wherever `u ↦ log(f u x)` is differentiable at `θ`. -/
lemma scoreMod_eq_obsScore {𝒳 : Type*} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {x : 𝒳}
    (hdiff : DifferentiableAt ℝ (fun u => Real.log (f u x)) θ) :
    scoreMod f θ x = obsScore f θ x := by
  ext j
  dsimp [scoreMod, obsScore]
  let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hseq : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => inv_ne_zero (by positivity)⟩
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hline : HasDerivAt (fun t : ℝ => θ + t • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add θ
  have hdf' : HasFDerivAt (fun u => Real.log (f u x))
      (fderiv ℝ (fun u => Real.log (f u x)) θ) (θ + (0 : ℝ) • ej) := by
    simpa using hdiff.hasFDerivAt
  have h1d : HasDerivAt (fun t : ℝ => Real.log (f (θ + t • ej) x))
      (fderiv ℝ (fun u => Real.log (f u x)) θ ej) 0 := by
    simpa [Function.comp_def] using hdf'.comp_hasDerivAt 0 hline
  have hlim_real : Tendsto (fun k : ℕ =>
      ((k : ℝ) + 1) * (Real.log (f (θ + ((k : ℝ) + 1)⁻¹ • ej) x) - Real.log (f θ x)))
      atTop (𝓝 (fderiv ℝ (fun u => Real.log (f u x)) θ ej)) := by
    refine (h1d.tendsto_slope_zero.comp hseq).congr fun k => ?_
    simp
  rw [hlim_real.limsup_eq]
  have hinner : ⟪gradient (fun u => Real.log (f u x)) θ, ej⟫ =
      fderiv ℝ (fun u => Real.log (f u x)) θ ej := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hej : ⟪gradient (fun u => Real.log (f u x)) θ, ej⟫ =
      (gradient (fun u => Real.log (f u x)) θ).ofLp j := by
    rw [PiLp.inner_apply]; simp [ej]
  linarith

/-- PSE Result (10.7 expected single-observation Hessian).
Difference-quotient `limsup` modification of `hessianMatrix (fun u => Real.log (f u x)) θ`,
strictly Borel-measurable in `x` entrywise whenever `∀ θ, Measurable (f θ)`. -/
def logHessianMod {𝒳 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : 𝒳) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    limsup (fun k : ℕ =>
      ((k : ℝ) + 1) *
        ((scoreMod f (θ + ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1) x).ofLp j -
          (scoreMod f θ x).ofLp j)) atTop

/-- PSE Result (10.7 expected single-observation Hessian).
Entrywise measurability of `logHessianMod f θ` from `∀ θ, Measurable (f θ)`. -/
lemma measurable_logHessianMod_entry {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ} (hf : ∀ θ, Measurable (f θ))
    (θ : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    Measurable (fun x => logHessianMod f θ x i j) := by
  dsimp [logHessianMod]
  refine Measurable.limsup fun k => measurable_const.mul ?_
  have hm1 := (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).measurable.comp
    (measurable_scoreMod hf (θ + ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1))
  have hm0 := (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).measurable.comp
    (measurable_scoreMod hf θ)
  exact hm1.sub hm0

/-- PSE Result (10.7 expected single-observation Hessian).
Agreement `logHessianMod f θ x = hessianMatrix (fun u => Real.log (f u x)) θ` for `θ ∈ U` on an
open set `U` where `u ↦ log(f u x)` is `C²`. -/
lemma logHessianMod_eq_hessianMatrix {𝒳 : Type*} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ U) {x : 𝒳}
    (hC2 : ContDiffOn ℝ 2 (fun u => Real.log (f u x)) U) :
    logHessianMod f θ x = hessianMatrix (fun u => Real.log (f u x)) θ := by
  ext i j
  dsimp [logHessianMod, hessianMatrix]
  let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU θ hθ
  have hseq : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => inv_ne_zero (by positivity)⟩
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcd_θ : ContDiffAt ℝ 2 (fun u => Real.log (f u x)) θ :=
    hC2.contDiffAt (hU.mem_nhds hθ)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (fun u => Real.log (f u x))) θ :=
    (hcd_θ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev_ej : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ej
  have hline : HasDerivAt (fun t : ℝ => θ + t • ei) ei 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add θ
  have hf2' : HasFDerivAt (fderiv ℝ (fun u => Real.log (f u x)))
      (fderiv ℝ (fderiv ℝ (fun u => Real.log (f u x))) θ) (θ + (0 : ℝ) • ei) := by
    simpa using hf2.hasFDerivAt
  have h1d : HasDerivAt (fun t : ℝ => fderiv ℝ (fun u => Real.log (f u x)) (θ + t • ei) ej)
      (fderiv ℝ (fderiv ℝ (fun u => Real.log (f u x))) θ ei ej) 0 :=
    ev_ej.hasFDerivAt.comp_hasDerivAt 0 (hf2'.comp_hasDerivAt 0 hline)
  have hlim_fderiv : Tendsto (fun k : ℕ =>
      ((k : ℝ) + 1) *
        (fderiv ℝ (fun u => Real.log (f u x)) (θ + ((k : ℝ) + 1)⁻¹ • ei) ej -
          fderiv ℝ (fun u => Real.log (f u x)) θ ej))
      atTop (𝓝 (fderiv ℝ (fderiv ℝ (fun u => Real.log (f u x))) θ ei ej)) := by
    refine (h1d.tendsto_slope_zero.comp hseq).congr fun k => ?_
    simp
  have hev_eq : (fun k : ℕ =>
        ((k : ℝ) + 1) *
          (fderiv ℝ (fun u => Real.log (f u x)) (θ + ((k : ℝ) + 1)⁻¹ • ei) ej -
            fderiv ℝ (fun u => Real.log (f u x)) θ ej)) =ᶠ[atTop]
      fun k : ℕ =>
        ((k : ℝ) + 1) * ((scoreMod f (θ + ((k : ℝ) + 1)⁻¹ • ei) x).ofLp j -
          (scoreMod f θ x).ofLp j) := by
    obtain ⟨K, hK⟩ := exists_nat_gt r⁻¹
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk_lt : ((k : ℝ) + 1)⁻¹ < r := by
      rw [inv_lt_comm₀ (by positivity) hr_pos]
      exact hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
    have hmem_k : θ + ((k : ℝ) + 1)⁻¹ • ei ∈ U := by
      refine hr_sub ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hei : ‖ei‖ ≤ 1 := by simp [ei]
      calc ((k : ℝ) + 1)⁻¹ * ‖ei‖ ≤ ((k : ℝ) + 1)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hei (by positivity)
        _ < r := by simpa using hk_lt
    have hd_k : DifferentiableAt ℝ (fun u => Real.log (f u x)) (θ + ((k : ℝ) + 1)⁻¹ • ei) :=
      (hC2.contDiffAt (hU.mem_nhds hmem_k)).differentiableAt (by norm_num)
    have hd_0 : DifferentiableAt ℝ (fun u => Real.log (f u x)) θ :=
      hcd_θ.differentiableAt (by norm_num)
    rw [scoreMod_eq_obsScore hd_k, scoreMod_eq_obsScore hd_0]
    have hgrad_ej : ∀ w : EuclideanSpace ℝ (Fin m),
        (obsScore f w x).ofLp j = fderiv ℝ (fun u => Real.log (f u x)) w ej := by
      intro w
      dsimp [obsScore]
      have h1 : ⟪gradient (fun u => Real.log (f u x)) w, ej⟫ =
          fderiv ℝ (fun u => Real.log (f u x)) w ej := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      have h2 : ⟪gradient (fun u => Real.log (f u x)) w, ej⟫ =
          (gradient (fun u => Real.log (f u x)) w).ofLp j := by
        rw [PiLp.inner_apply]; simp [ej]
      linarith
    rw [hgrad_ej, hgrad_ej]
  exact (hlim_fderiv.congr' hev_eq).limsup_eq

/-! ### Hessian Norm Bounds and Dominated Hessian-Integral Interchange -/

/-- PSE Result (10.7 expected single-observation Hessian).
Each matrix entry is bounded in absolute value by the `L²` operator (spectral) norm `‖A‖`. -/
lemma entry_abs_le_opNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |A i j| ≤ ‖A‖ := by
  let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hij : A i j = ⟪ei, Matrix.toEuclideanCLM (𝕜 := ℝ) A ej⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [ei, ej, dotProduct, mulVec]
  have hei : ‖ei‖ ≤ 1 := by simp [ei]
  have hej : ‖ej‖ ≤ 1 := by simp [ej]
  rw [hij]
  calc |⟪ei, Matrix.toEuclideanCLM (𝕜 := ℝ) A ej⟫|
      ≤ ‖ei‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ej‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖ej‖) :=
      mul_le_mul hei ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm ej) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * 1) := by
      gcongr
    _ = ‖A‖ := by rw [one_mul, mul_one, Matrix.cstar_norm_def]

/-- PSE Result (10.7 expected single-observation Hessian).
Operator norm of the second Fréchet derivative `fderiv ℝ (fderiv ℝ g) θ` is at most the `L²`
operator norm of `hessianMatrix g θ`. -/
lemma norm_fderiv_two_le_norm_hessianMatrix {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ g) θ‖ ≤ ‖hessianMatrix g θ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  have hbilin : fderiv ℝ (fderiv ℝ g) θ u v =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g θ) v⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
    let L := fderiv ℝ (fderiv ℝ g) θ
    have hu : u = ∑ i : Fin m, u.ofLp i • EuclideanSpace.single i 1 := by
      ext j; simp [Pi.single_apply]
    have hv : v = ∑ j : Fin m, v.ofLp j • EuclideanSpace.single j 1 := by
      ext i; simp [Pi.single_apply]
    change L u v = _
    conv_lhs => rw [hu]
    rw [map_sum, _root_.sum_apply]
    simp only [dotProduct, mulVec, hessianMatrix, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    congr 1
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm (v.ofLp j)]
  rw [Real.norm_eq_abs, hbilin]
  calc |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g θ) v⟫|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g θ) v‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g θ)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g θ)).le_opNorm v) (norm_nonneg _)
    _ = ‖hessianMatrix g θ‖ * ‖u‖ * ‖v‖ := by
        rw [Matrix.cstar_norm_def]; ring

/-- PSE Result (10.7 expected single-observation Hessian).
Dominated twice-differentiation under the integral sign on `ball θ₀ r`: if `g` is `μ`-a.e. `C²`
on `ball θ₀ r` with `μ`-integrable first and second derivative envelopes `B₁, G`, then
`hessianMatrix (fun w => ∫ x, g w x ∂μ) θ₀ = Matrix.of (fun i j => ∫ x, hessianMatrix (fun u => g u x) θ₀ i j ∂μ)`. -/
lemma hessianMatrix_integral_eq
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hg_meas : ∀ w, Measurable (g w))
    (hg_int : ∀ w ∈ Metric.ball θ₀ r, Integrable (g w) μ)
    (hC2 : ∀ᵐ x ∂μ, ContDiffOn ℝ 2 (fun u => g u x) (Metric.ball θ₀ r))
    {B₁ G : 𝒳 → ℝ} (hB₁_int : Integrable B₁ μ) (hG_int : Integrable G μ)
    (hB₁_bd : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball θ₀ r, ‖fderiv ℝ (fun u => g u x) w‖ ≤ B₁ x)
    (hG_bd : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball θ₀ r, ‖hessianMatrix (fun u => g u x) w‖ ≤ G x) :
    hessianMatrix (fun w => ∫ x, g w x ∂μ) θ₀ =
      Matrix.of (fun i j => ∫ x, hessianMatrix (fun u => g u x) θ₀ i j ∂μ) := by
  set U := Metric.ball θ₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hθ₀_U : θ₀ ∈ U := Metric.mem_ball_self hr
  have hfd1_aesm : ∀ w ∈ U, AEStronglyMeasurable (fun x => fderiv ℝ (fun u => g u x) w) μ := by
    intro w hw
    obtain ⟨rw_pos, hrw, _⟩ := Metric.isOpen_iff.mp hU_open w hw
    refine aestronglyMeasurable_fderiv_of_hasFDerivAt (θ₀ := w) hrw
      (fun z _ => (hg_meas z).aemeasurable) ?_
    filter_upwards [hC2] with x hx
    exact ((hx.contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
  have hfd1_on_U : ∀ w ∈ U,
      fderiv ℝ (fun z => ∫ x, g z x ∂μ) w = ∫ x, fderiv ℝ (fun u => g u x) w ∂μ := by
    intro w hw
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (hU_open.mem_nhds hw)
      (Eventually.of_forall fun z => (hg_meas z).aestronglyMeasurable)
      (hg_int w hw) (hfd1_aesm w hw) hB₁_bd hB₁_int
      (hC2.mono fun x hx z hz =>
        ((hx.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  let ek : Fin m → EuclideanSpace ℝ (Fin m) := fun k => EuclideanSpace.single k 1
  let ev_k : ∀ k : Fin m, (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun k => ContinuousLinearMap.apply ℝ ℝ (ek k)
  let g_k : Fin m → EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ :=
    fun k w x => fderiv ℝ (fun u => g u x) w (ek k)
  let D_k : Fin m → EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun k w x => (ev_k k).comp (fderiv ℝ (fderiv ℝ (fun u => g u x)) w)
  have hcoord_deriv : ∀ k : Fin m,
      Integrable (D_k k θ₀) μ ∧
      HasFDerivAt (fun w => fderiv ℝ (fun z => ∫ x, g z x ∂μ) w (ek k))
        (∫ x, D_k k θ₀ x ∂μ) θ₀ := by
    intro k
    have hgk_aesm : ∀ w ∈ U, AEStronglyMeasurable (g_k k w) μ :=
      fun w hw => (ev_k k).continuous.comp_aestronglyMeasurable (hfd1_aesm w hw)
    have hgk_int : Integrable (g_k k θ₀) μ := by
      refine hB₁_int.mono' (hgk_aesm θ₀ hθ₀_U) ?_
      filter_upwards [hB₁_bd] with x hx
      dsimp [g_k]
      have hek_norm : ‖ek k‖ ≤ 1 := by simp [ek]
      calc ‖fderiv ℝ (fun u => g u x) θ₀ (ek k)‖
          ≤ ‖fderiv ℝ (fun u => g u x) θ₀‖ * ‖ek k‖ :=
            (fderiv ℝ (fun u => g u x) θ₀).le_opNorm (ek k)
        _ ≤ ‖fderiv ℝ (fun u => g u x) θ₀‖ * 1 :=
            mul_le_mul_of_nonneg_left hek_norm (norm_nonneg _)
        _ ≤ B₁ x := by rw [mul_one]; exact hx θ₀ hθ₀_U
    have hae_Dk_diff : ∀ᵐ x ∂μ, ∀ w ∈ U, HasFDerivAt (fun z => g_k k z x) (D_k k w x) w := by
      filter_upwards [hC2] with x hx w hw
      have hf2 := (((hx.contDiffAt (hU_open.mem_nhds hw)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (ev_k k).hasFDerivAt.comp w hf2
    have hae_Dk_bd : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖D_k k w x‖ ≤ G x := by
      filter_upwards [hG_bd] with x hx w hw
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hx w hw)) fun v => ?_
      dsimp [D_k, ev_k]
      have hek_norm : ‖ek k‖ ≤ 1 := by simp [ek]
      calc ‖fderiv ℝ (fderiv ℝ (fun u => g u x)) w v (ek k)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fun u => g u x)) w v‖ * ‖ek k‖ :=
            (fderiv ℝ (fderiv ℝ (fun u => g u x)) w v).le_opNorm (ek k)
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fun u => g u x)) w‖ * ‖v‖) * 1 :=
            mul_le_mul ((fderiv ℝ (fderiv ℝ (fun u => g u x)) w).le_opNorm v)
              hek_norm (norm_nonneg _) (by positivity)
        _ ≤ G x * ‖v‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right
              ((norm_fderiv_two_le_norm_hessianMatrix _ w).trans (hx w hw)) (norm_nonneg _)
    have hDk_aesm : AEStronglyMeasurable (D_k k θ₀) μ :=
      aestronglyMeasurable_fderiv_of_hasFDerivAt (θ₀ := θ₀) hr
        (fun w hw => (hgk_aesm w hw).aemeasurable)
        (hae_Dk_diff.mono fun x hx => hx θ₀ hθ₀_U)
    have hDk_int : Integrable (D_k k θ₀) μ :=
      hG_int.mono' hDk_aesm (hae_Dk_bd.mono fun x hx => hx θ₀ hθ₀_U)
    have hd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (hU_open.mem_nhds hθ₀_U)
      (Filter.eventually_of_mem (hU_open.mem_nhds hθ₀_U) fun w hw => hgk_aesm w hw)
      hgk_int hDk_aesm hae_Dk_bd hG_int hae_Dk_diff
    have hev_eq : (fun w => fderiv ℝ (fun z => ∫ x, g z x ∂μ) w (ek k)) =ᶠ[𝓝 θ₀]
        fun w => ∫ x, g_k k w x ∂μ := by
      filter_upwards [hU_open.mem_nhds hθ₀_U] with w hw
      have hfd_int_w : Integrable (fun x => fderiv ℝ (fun u => g u x) w) μ :=
        hB₁_int.mono' (hfd1_aesm w hw) (hB₁_bd.mono fun x hx => hx w hw)
      rw [hfd1_on_U w hw]
      exact ((ev_k k).integral_comp_comm hfd_int_w).symm
    exact ⟨hDk_int, hd_int.congr_of_eventuallyEq hev_eq⟩
  have hsum_deriv : HasFDerivAt
      (fun w => ∑ k : Fin m,
        (fderiv ℝ (fun z => ∫ x, g z x ∂μ) w (ek k)) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
      (∑ k : Fin m, (∫ x, D_k k θ₀ x ∂μ).smulRight
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) θ₀ :=
    HasFDerivAt.fun_sum fun k _ =>
      (hcoord_deriv k).2.smul_const (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  have hbasis_eq : (fun w => ∑ k : Fin m,
      (fderiv ℝ (fun z => ∫ x, g z x ∂μ) w (ek k)) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) =
      fderiv ℝ (fun z => ∫ x, g z x ∂μ) := by
    ext w v
    rw [_root_.sum_apply]
    have hv : v = ∑ k : Fin m, v.ofLp k • ek k := by
      ext j; simp [ek, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [hbasis_eq] at hsum_deriv
  ext i j
  dsimp [hessianMatrix]
  rw [hsum_deriv.fderiv, _root_.sum_apply, _root_.sum_apply,
    Finset.sum_eq_single j]
  · simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
    have hproj1 : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (EuclideanSpace.single j 1) = 1 := by simp
    rw [hproj1, smul_eq_mul, mul_one]
    have hcomm := (ev_k i).integral_comp_comm (hcoord_deriv j).1
    simpa [ev_k, ek, D_k] using hcomm.symm
  · intro k _ hkj
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
    have hproj0 : (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (EuclideanSpace.single j 1) = 0 := by simp [hkj.symm]
    rw [hproj0, smul_eq_mul, mul_zero]
  · intro hj_abs
    exact False.elim (hj_abs (Finset.mem_univ j))

/-! ### Expected Single-Observation Hessian (`Result 10.7`), `Theorem 10.15`, and `Theorem 10.5` -/

/-- PSE Result (10.7 expected single-observation Hessian).
Under local `C²` regularity of `θ ↦ log f(θ, x)` on `ball θ₀ r` (`r > 0`),
`Integrable (log ∘ f θ₀) Q`, `Integrable ‖obsScore f θ₀ ·‖ Q`, and an integrable Hessian envelope
`G`, the population expected Hessian equals `-E_Q[∇²_θ log f(θ₀, X)]`. -/
theorem result_10_7_expected_single_observation
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [IsProbabilityMeasure Q]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q)
    (hs_int : Integrable (fun x => ‖obsScore M.density θ₀ x‖) Q)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x) :
    expectedHessian M.density Q θ₀ =
      -Matrix.of (fun i j =>
        ∫ x, hessianMatrix (fun u => Real.log (M.density u x)) θ₀ i j ∂Q) := by
  set U := Metric.ball θ₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hθ₀_U : θ₀ ∈ U := Metric.mem_ball_self hr
  let B₁ : 𝒳 → ℝ := fun x => ‖obsScore M.density θ₀ x‖ + r * max (G x) 0
  have hB₁_int : Integrable B₁ Q :=
    hs_int.add ((hG_int.sup (integrable_const 0)).const_mul r)
  have hae_B₁ : ∀ᵐ x ∂Q, ∀ θ ∈ U,
      ‖fderiv ℝ (fun u => Real.log (M.density u x)) θ‖ ≤ B₁ x ∧
      |Real.log (M.density θ x) - Real.log (M.density θ₀ x)| ≤ r * B₁ x := by
    filter_upwards [hC2, hG_bd] with x hxC2 hxG θ hθ
    have hdiff2_on : ∀ w ∈ U, DifferentiableAt ℝ (fderiv ℝ (fun u => Real.log (M.density u x))) w :=
      fun w hw => ((hxC2.contDiffAt (hU_open.mem_nhds hw)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hf2_le : ∀ w ∈ U, ‖fderiv ℝ (fderiv ℝ (fun u => Real.log (M.density u x))) w‖ ≤ max (G x) 0 :=
      fun w hw => (norm_fderiv_two_le_norm_hessianMatrix _ w).trans ((hxG w hw).trans (le_max_left _ _))
    have hnorm0 : ‖fderiv ℝ (fun u => Real.log (M.density u x)) θ₀‖ = ‖obsScore M.density θ₀ x‖ := by
      dsimp [obsScore, gradient]
      exact (LinearIsometryEquiv.norm_map _ _).symm
    have hfd_all : ∀ w ∈ U, ‖fderiv ℝ (fun u => Real.log (M.density u x)) w‖ ≤ B₁ x := by
      intro w hw
      have hsub_w := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := U) (fun z hz => hdiff2_on z hz) hf2_le (convex_ball θ₀ r) hθ₀_U hw
      have hdw : ‖w - θ₀‖ ≤ r := (Metric.mem_ball.mp hw).le
      have hmw : max (G x) 0 * ‖w - θ₀‖ ≤ r * max (G x) 0 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdw (le_max_right _ _)
      have htri_w : ‖fderiv ℝ (fun u => Real.log (M.density u x)) w‖ ≤
          ‖fderiv ℝ (fun u => Real.log (M.density u x)) θ₀‖ +
          ‖fderiv ℝ (fun u => Real.log (M.density u x)) w -
            fderiv ℝ (fun u => Real.log (M.density u x)) θ₀‖ := by
        simpa [add_comm] using norm_le_insert'
          (fderiv ℝ (fun u => Real.log (M.density u x)) w)
          (fderiv ℝ (fun u => Real.log (M.density u x)) θ₀)
      dsimp [B₁]
      linarith
    refine ⟨hfd_all θ hθ, ?_⟩
    have hdiff1_on : ∀ w ∈ U, DifferentiableAt ℝ (fun u => Real.log (M.density u x)) w :=
      fun w hw => (hxC2.contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
    have hB₁_nn : 0 ≤ B₁ x := by
      dsimp [B₁]
      exact add_nonneg (norm_nonneg _) (mul_nonneg hr.le (le_max_right _ _))
    have hval := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := U) hdiff1_on hfd_all (convex_ball θ₀ r) hθ₀_U hθ
    rw [Real.norm_eq_abs] at hval
    have hdist_le : ‖θ - θ₀‖ ≤ r := (Metric.mem_ball.mp hθ).le
    calc |Real.log (M.density θ x) - Real.log (M.density θ₀ x)|
        ≤ B₁ x * ‖θ - θ₀‖ := hval
      _ ≤ B₁ x * r := mul_le_mul_of_nonneg_left hdist_le hB₁_nn
      _ = r * B₁ x := mul_comm _ _
  have hlog_int_U : ∀ w ∈ U, Integrable (fun x => Real.log (M.density w x)) Q := by
    intro w hw
    have hdiff_int : Integrable (fun x =>
        Real.log (M.density w x) - Real.log (M.density θ₀ x)) Q := by
      refine (hB₁_int.const_mul r).mono'
        (((Real.measurable_log.comp (M.density_meas w)).sub
          (Real.measurable_log.comp (M.density_meas θ₀))).aestronglyMeasurable) ?_
      filter_upwards [hae_B₁] with x hx
      rw [Real.norm_eq_abs]
      exact (hx w hw).2
    exact (hdiff_int.add hlog_int).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  unfold expectedHessian expectedHessianFunc expectedLogLik
  exact congrArg Neg.neg (hessianMatrix_integral_eq hr
    (fun w => Real.measurable_log.comp (M.density_meas w))
    hlog_int_U hC2 hB₁_int hG_int (hae_B₁.mono fun x hx w hw => (hx w hw).1) hG_bd)

/-- PSE Theorem 10.15.
Pointwise quotient-rule identity for the Hessian of `log g` when `g` is `C²` at `θ` and `g θ > 0`:
`∇² log g(θ)_{ij} = ∇² g(θ)_{ij} / g(θ) - (∇ log g(θ))_i * (∇ log g(θ))_j`. -/
lemma hessianMatrix_log_eq {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} (hg : ContDiffAt ℝ 2 g θ) (hpos : 0 < g θ)
    (i j : Fin m) :
    hessianMatrix (fun u => Real.log (g u)) θ i j =
      hessianMatrix g θ i j / g θ -
        (gradient (fun u => Real.log (g u)) θ).ofLp i *
          (gradient (fun u => Real.log (g u)) θ).ofLp j := by
  let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hg_log : ContDiffAt ℝ 2 (fun u => Real.log (g u)) θ := hg.log hpos.ne'
  have hline : HasDerivAt (fun t : ℝ => θ + t • ei) ei 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add θ
  let ev_ej : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
  have hf2_log : HasFDerivAt (fderiv ℝ (fun u => Real.log (g u)))
      (fderiv ℝ (fderiv ℝ (fun u => Real.log (g u))) θ) (θ + (0 : ℝ) • ei) := by
    simpa using ((hg_log.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hlhs_1d : HasDerivAt (fun t : ℝ => fderiv ℝ (fun u => Real.log (g u)) (θ + t • ei) ej)
      (hessianMatrix (fun u => Real.log (g u)) θ i j) 0 :=
    ev_ej.hasFDerivAt.comp_hasDerivAt 0 (hf2_log.comp_hasDerivAt 0 hline)
  have hev_u : ∀ᶠ u in 𝓝 θ, g u ≠ 0 ∧ DifferentiableAt ℝ g u := by
    have h1 : ∀ᶠ u in 𝓝 θ, g u ≠ 0 := hg.continuousAt.eventually_ne hpos.ne'
    have h2 : ∀ᶠ u in 𝓝 θ, DifferentiableAt ℝ g u :=
      (hg.eventually (by simp)).mono fun u hu => hu.differentiableAt (by norm_num)
    exact h1.and h2
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0,
      fderiv ℝ (fun u => Real.log (g u)) (θ + t • ei) ej =
        (g (θ + t • ei))⁻¹ * (fderiv ℝ g (θ + t • ei) ej) := by
    have ht_nhds : Tendsto (fun t : ℝ => θ + t • ei) (𝓝 0) (𝓝 θ) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [ht_nhds.eventually hev_u] with t ⟨hne_t, hdiff_t⟩
    rw [(hdiff_t.hasFDerivAt.log hne_t).fderiv]
    simp
  have hg_1d : HasDerivAt (fun t : ℝ => g (θ + t • ei)) (fderiv ℝ g θ ei) 0 := by
    have h1 : HasFDerivAt g (fderiv ℝ g θ) (θ + (0 : ℝ) • ei) := by
      simpa using (hg.differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  have hne0 : g (θ + (0 : ℝ) • ei) ≠ 0 := by simpa using hpos.ne'
  have hinv_1d : HasDerivAt (fun t : ℝ => (g (θ + t • ei))⁻¹)
      (-(fderiv ℝ g θ ei) / (g (θ + (0 : ℝ) • ei)) ^ 2) 0 :=
    hg_1d.inv hne0
  have hf2_g : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) θ) (θ + (0 : ℝ) • ei) := by
    simpa using ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hfdg_1d : HasDerivAt (fun t : ℝ => fderiv ℝ g (θ + t • ei) ej) (hessianMatrix g θ i j) 0 :=
    ev_ej.hasFDerivAt.comp_hasDerivAt 0 (hf2_g.comp_hasDerivAt 0 hline)
  have hprod_1d := (hinv_1d.mul hfdg_1d).congr_of_eventuallyEq hev_t
  have heq := hlhs_1d.unique hprod_1d
  simp only [zero_smul, add_zero] at heq
  have hgrad_k : ∀ k : Fin m,
      (gradient (fun u => Real.log (g u)) θ).ofLp k =
        (g θ)⁻¹ * fderiv ℝ g θ (EuclideanSpace.single k 1) := by
    intro k
    have hlog0 := ((hg.differentiableAt (by norm_num)).hasFDerivAt.log hpos.ne').fderiv
    have h1 : ⟪gradient (fun u => Real.log (g u)) θ, EuclideanSpace.single k 1⟫ =
        fderiv ℝ (fun u => Real.log (g u)) θ (EuclideanSpace.single k 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have h2 : ⟪gradient (fun u => Real.log (g u)) θ, EuclideanSpace.single k 1⟫ =
        (gradient (fun u => Real.log (g u)) θ).ofLp k := by
      rw [PiLp.inner_apply]; simp
    rw [← h2, h1, hlog0]
    simp
  rw [heq, hgrad_k i, hgrad_k j]
  dsimp [ei, ej] at *
  have hne : g θ ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- PSE Theorem 10.15.
Mis-specification discrepancy identity (replacing the false book claim `I ≠ H`):
under local `C²` regularity of `f` and dominated `log f` Hessian on `ball θ_star r` (`r > 0`)
with `MemLp (obsScore f θ_star) 2 Q`,
`H - I = -E_Q[∇² f(θ_star, X) / f(θ_star, X)]`, and hence `I = H` holds if and only if
`E_Q[∇² f(θ_star, X) / f(θ_star, X)] = 0`. -/
theorem theorem_10_15
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [IsProbabilityMeasure Q]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ_star : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hlog_int : Integrable (fun x => Real.log (M.density θ_star x)) Q)
    (hs_L2 : MemLp (obsScore M.density θ_star) 2 Q)
    (hf_C2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => M.density u x) (Metric.ball θ_star r))
    {G : 𝒳 → ℝ} (hG_int : Integrable G Q)
    (hG_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ_star r,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x) :
    expectedHessian M.density Q θ_star - fisherInfo M.density θ_star Q =
      -Matrix.of (fun i j =>
        ∫ x, hessianMatrix (fun u => M.density u x) θ_star i j / M.density θ_star x ∂Q) ∧
    (fisherInfo M.density θ_star Q = expectedHessian M.density Q θ_star ↔
      Matrix.of (fun i j =>
        ∫ x, hessianMatrix (fun u => M.density u x) θ_star i j / M.density θ_star x ∂Q) = 0) := by
  have hs_norm_int : Integrable (fun x => ‖obsScore M.density θ_star x‖) Q :=
    (hs_L2.integrable one_le_two).norm
  have hlog_C2 : ∀ᵐ x ∂Q,
      ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ_star r) := by
    filter_upwards [hf_C2] with x hx
    exact hx.log fun u _ => (hf_pos u x).ne'
  have hH := result_10_7_expected_single_observation M hr hlog_int hs_norm_int hlog_C2 hG_int hG_bd
  have hdiff : expectedHessian M.density Q θ_star - fisherInfo M.density θ_star Q =
      -Matrix.of (fun i j =>
        ∫ x, hessianMatrix (fun u => M.density u x) θ_star i j / M.density θ_star x ∂Q) := by
    rw [hH]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, of_apply, fisherInfo]
    have hlogH_int : Integrable
        (fun x => hessianMatrix (fun u => Real.log (M.density u x)) θ_star i j) Q := by
      have haesm : AEStronglyMeasurable
          (fun x => hessianMatrix (fun u => Real.log (M.density u x)) θ_star i j) Q := by
        refine (measurable_logHessianMod_entry M.density_meas θ_star i j).aestronglyMeasurable.congr ?_
        filter_upwards [hlog_C2] with x hx
        exact congrArg (fun A => A i j)
          (logHessianMod_eq_hessianMatrix Metric.isOpen_ball (Metric.mem_ball_self hr) hx)
      refine hG_int.mono' haesm ?_
      filter_upwards [hG_bd] with x hx
      rw [Real.norm_eq_abs]
      exact (entry_abs_le_opNorm _ i j).trans (hx θ_star (Metric.mem_ball_self hr))
    have hss_int : Integrable
        (fun x => (obsScore M.density θ_star x).ofLp i * (obsScore M.density θ_star x).ofLp j) Q :=
      (hs_L2.eval_piLp i).integrable_mul (hs_L2.eval_piLp j)
    have hpt_ae : (fun x => hessianMatrix (fun u => M.density u x) θ_star i j / M.density θ_star x)
        =ᵐ[Q] fun x => hessianMatrix (fun u => Real.log (M.density u x)) θ_star i j +
          (obsScore M.density θ_star x).ofLp i * (obsScore M.density θ_star x).ofLp j := by
      filter_upwards [hf_C2] with x hx
      have hcd : ContDiffAt ℝ 2 (fun u => M.density u x) θ_star :=
        hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      have hid := hessianMatrix_log_eq hcd (hf_pos θ_star x) i j
      dsimp [obsScore]
      linarith
    rw [integral_congr_ae hpt_ae, integral_add hlogH_int hss_int]
    change -(∫ x, hessianMatrix (fun u => Real.log (M.density u x)) θ_star i j ∂Q) -
        (∫ x, (obsScore M.density θ_star x).ofLp i * (obsScore M.density θ_star x).ofLp j ∂Q) = _
    ring
  refine ⟨hdiff, ?_⟩
  constructor
  · intro heq
    have h0 : expectedHessian M.density Q θ_star - fisherInfo M.density θ_star Q = 0 := by
      rw [heq, sub_self]
    rw [hdiff, neg_eq_zero] at h0
    exact h0
  · intro h0
    have h1 := hdiff
    rw [h0, neg_zero, sub_eq_zero] at h1
    exact h1.symm

/-- PSE Theorem 10.5.
Information Matrix Equality: under correct specification `Q = P_{θ₀}`, parameter-independent
positive support `0 < f θ x`, local `C²` regularity of `θ ↦ f(θ, x)` on `ball θ₀ r` (`r > 0`)
with `μ`-integrable first and second derivative envelopes `F₁, F₂`, `Integrable (log ∘ f θ₀) Q`,
an integrable log-Hessian envelope `G` under `Q`, and `MemLp (obsScore f θ₀) 2 Q`,
`fisherInfo f θ₀ Q = expectedHessian f Q θ₀` (`I = H`). -/
theorem theorem_10_5
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (_hθ₀_int : θ₀ ∈ interior Θ) {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hf_C2 : ∀ᵐ x ∂μ, ContDiffOn ℝ 2 (fun u => M.density u x) (Metric.ball θ₀ r))
    {F₁ F₂ : 𝒳 → ℝ} (hF₁_int : Integrable F₁ μ) (hF₂_int : Integrable F₂ μ)
    (hF₁_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fun u => M.density u x) θ‖ ≤ F₁ x)
    (hF₂_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => M.density u x) θ‖ ≤ F₂ x)
    (hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) (parametricMeasure M μ θ₀))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 (parametricMeasure M μ θ₀))
    {G : 𝒳 → ℝ} (hG_int : Integrable G (parametricMeasure M μ θ₀))
    (hG_bd : ∀ᵐ x ∂(parametricMeasure M μ θ₀), ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x) :
    fisherInfo M.density θ₀ (parametricMeasure M μ θ₀) =
      expectedHessian M.density (parametricMeasure M μ θ₀) θ₀ := by
  set Q := parametricMeasure M μ θ₀
  have : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  have hQ_ac : Q ≪ μ := withDensity_absolutelyContinuous μ _
  have hf_C2_Q : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => M.density u x) (Metric.ball θ₀ r) :=
    hQ_ac.ae_le hf_C2
  refine (theorem_10_15 M hr hf_pos hlog_int hs_L2 hf_C2_Q hG_int hG_bd).2.mpr ?_
  have hhess_one : hessianMatrix (fun w => ∫ x, M.density w x ∂μ) θ₀ =
      Matrix.of (fun i j => ∫ x, hessianMatrix (fun u => M.density u x) θ₀ i j ∂μ) :=
    hessianMatrix_integral_eq hr M.density_meas (fun w _ => hPDF.density_integrable w)
      hf_C2 hF₁_int hF₂_int hF₁_bd hF₂_bd
  have hconst_one : (fun w => ∫ x, M.density w x ∂μ) = fun _ => (1 : ℝ) :=
    funext fun w => hPDF.density_integral_eq_one w
  rw [hconst_one] at hhess_one
  ext i j
  simp only [of_apply, Matrix.zero_apply]
  have hdens_meas : Measurable (fun x => ENNReal.ofReal (M.density θ₀ x)) :=
    (M.density_meas θ₀).ennreal_ofReal
  have hdens_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (M.density θ₀ x) < ∞ :=
    ae_of_all μ fun _ => ENNReal.ofReal_lt_top
  dsimp [Q, parametricMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
  have hcancel : (fun x => (ENNReal.ofReal (M.density θ₀ x)).toReal •
      (hessianMatrix (fun u => M.density u x) θ₀ i j / M.density θ₀ x)) =ᵐ[μ]
      fun x => hessianMatrix (fun u => M.density u x) θ₀ i j := by
    refine ae_of_all μ fun x => ?_
    dsimp only
    have hp := hf_pos θ₀ x
    rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul, mul_div_cancel₀ _ hp.ne']
  rw [integral_congr_ae hcancel]
  have hij := congrArg (fun A => A i j) hhess_one.symm
  simpa [hessianMatrix] using hij

/-! ### Cramér-Rao Lower Bounds (`Theorem 10.6` & `Theorem 10.7`) -/

/-- PSE Theorem 10.6.
Definition 10.8: Cramér-Rao lower bound `((n : ℝ) • I)⁻¹`. -/
def cramerRaoBound {m : ℕ} (n : ℕ) (I : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((n : ℝ) • I)⁻¹

/-- PSE Theorem 10.6.
Definition 10.9: An estimator `θ_tilde` is Cramér-Rao efficient at `θ₀` on `(Θ, r)` if `1 ≤ n`,
`I > 0`, `θ_tilde ∈ L²(P_{θ₀}^⊗n)`, `θ_tilde` is locally unbiased on `ball θ₀ r`, and
`covMatrix θ_tilde (P_{θ₀}^⊗n) = ((n : ℝ) • I)⁻¹`. -/
def IsCramerRaoEfficient
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {m n : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (θ_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m)) : Prop :=
  let P₀ := parametricMeasure M μ θ₀
  let P₀n := Measure.pi (fun _ : Fin n => P₀)
  let I := fisherInfo M.density θ₀ P₀
  1 ≤ n ∧ 0 < r ∧ I.PosDef ∧ MemLp θ_tilde 2 P₀n ∧
    (∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, θ_tilde x ∂Measure.pi (fun _ : Fin n => parametricMeasure M μ θ)) = θ) ∧
    covMatrix θ_tilde P₀n = cramerRaoBound n I

/-- PSE Theorem 10.6.
Cramér-Rao Lower Bound: under local dominated differentiability of `f` on `ball θ₀ r` (`r > 0`),
parameter-independent positive support `0 < f θ x`, positive definite Fisher information `I > 0`,
local unbiasedness `E_θ[θ_tilde] = θ` on `ball θ₀ r`, `θ_tilde ∈ L²(P_{θ₀}^⊗n)`, and joint
product-density derivative domination by `G ∈ L¹(μ^⊗n)`,
`(covMatrix θ_tilde (P_{θ₀}^⊗n) - ((n : ℝ) • I)⁻¹).PosSemidef`. -/
theorem theorem_10_6
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m n : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (_hθ₀_int : θ₀ ∈ interior Θ) {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x)
    (hI : (fisherInfo M.density θ₀ (parametricMeasure M μ θ₀)).PosDef)
    {θ_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m)}
    (hθ_meas : Measurable θ_tilde)
    (hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, θ_tilde x ∂Measure.pi (fun _ : Fin n => parametricMeasure M μ θ)) = θ)
    (hθ_L2 : MemLp θ_tilde 2 (Measure.pi (fun _ : Fin n => parametricMeasure M μ θ₀)))
    {G : (Fin n → 𝒳) → ℝ}
    (hG_int : Integrable G (Measure.pi (fun _ : Fin n => μ)))
    (hdom : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ θ ∈ Metric.ball θ₀ r,
      ‖θ_tilde x‖ * ‖gradient (fun u => ∏ i : Fin n, M.density u (x i)) θ‖ ≤ G x) :
    let P₀ := parametricMeasure M μ θ₀
    let I := fisherInfo M.density θ₀ P₀
    (covMatrix θ_tilde (Measure.pi (fun _ : Fin n => P₀)) - ((n : ℝ) • I)⁻¹).PosSemidef :=
  cramer_rao M hPDF hr hf_pos hf_diff hF_int hf_bound hI hθ_meas hunbiased hθ_L2 hG_int hdom

/-- PSE Theorem 10.7.
Definition (10.11 transformation Jacobian): Hansen's `m × k` column-gradient matrix
`H = (∂/∂θ) h(θ₀)ᵀ = (clmToMatrix Hd)ᵀ` for `HasFDerivAt h Hd θ₀`. -/
def transformationJacobian {m k : ℕ}
    (Hd : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin m) (Fin k) ℝ :=
  (clmToMatrix Hd)ᵀ

/-- PSE Theorem 10.7.
Cramér-Rao Lower Bound for Transformations: under the regularity conditions of `Theorem 10.6`,
`I > 0`, `HasFDerivAt h Hd θ₀` (with `H = transformationJacobian Hd = (clmToMatrix Hd)ᵀ`),
and local unbiasedness `E_θ[β_tilde] = h(θ)` on `ball θ₀ r`,
`(covMatrix β_tilde (P_{θ₀}^⊗n) - n⁻¹ • (Hᵀ * I⁻¹ * H)).PosSemidef`. -/
theorem theorem_10_7
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m k n : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (_hθ₀_int : θ₀ ∈ interior Θ) {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x)
    (hI : (fisherInfo M.density θ₀ (parametricMeasure M μ θ₀)).PosDef)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {Hd : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h Hd θ₀)
    {β_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k)}
    (hβ_meas : Measurable β_tilde)
    (hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, β_tilde x ∂Measure.pi (fun _ : Fin n => parametricMeasure M μ θ)) = h θ)
    (hβ_L2 : MemLp β_tilde 2 (Measure.pi (fun _ : Fin n => parametricMeasure M μ θ₀)))
    {G : (Fin n → 𝒳) → ℝ}
    (hG_int : Integrable G (Measure.pi (fun _ : Fin n => μ)))
    (hdom : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ θ ∈ Metric.ball θ₀ r,
      ‖β_tilde x‖ * ‖gradient (fun u => ∏ i : Fin n, M.density u (x i)) θ‖ ≤ G x) :
    let P₀ := parametricMeasure M μ θ₀
    let I := fisherInfo M.density θ₀ P₀
    let H := transformationJacobian Hd
    (covMatrix β_tilde (Measure.pi (fun _ : Fin n => P₀)) -
      (n : ℝ)⁻¹ • (Hᵀ * I⁻¹ * H)).PosSemidef :=
  cramer_rao_transformed M hPDF hr hf_pos hf_diff hF_int hf_bound hI hh_deriv hβ_meas hunbiased
    hβ_L2 hG_int hdom

/-- PSE Theorem 10.5.
Information matrix equality without the hypothesis `MemLp (obsScore f θ₀) 2 P_{θ₀}`, which follows
from the envelopes: `s sᵀ = ∇²f / f - ∇² log f`, with `∫ |∇²f| / f dP_{θ₀} ≤ ∫ F₂ dμ` and
`‖∇² log f‖ ≤ G ∈ L¹(P_{θ₀})`. Returns the derived `MemLp` together with `I = H`. -/
theorem theorem_10_5_of_envelopes
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hf_C2 : ∀ᵐ x ∂μ, ContDiffOn ℝ 2 (fun u => M.density u x) (Metric.ball θ₀ r))
    {F₁ F₂ : 𝒳 → ℝ} (hF₁_int : Integrable F₁ μ) (hF₂_int : Integrable F₂ μ)
    (hF₁_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fun u => M.density u x) θ‖ ≤ F₁ x)
    (hF₂_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => M.density u x) θ‖ ≤ F₂ x)
    (hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) (parametricMeasure M μ θ₀))
    {G : 𝒳 → ℝ} (hG_int : Integrable G (parametricMeasure M μ θ₀))
    (hG_bd : ∀ᵐ x ∂(parametricMeasure M μ θ₀), ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G x) :
    MemLp (obsScore M.density θ₀) 2 (parametricMeasure M μ θ₀) ∧
      fisherInfo M.density θ₀ (parametricMeasure M μ θ₀) =
        expectedHessian M.density (parametricMeasure M μ θ₀) θ₀ := by
  have hQ_ac : parametricMeasure M μ θ₀ ≪ μ := withDensity_absolutelyContinuous μ _
  have hf_C2_Q : ∀ᵐ x ∂(parametricMeasure M μ θ₀),
      ContDiffOn ℝ 2 (fun u => M.density u x) (Metric.ball θ₀ r) := hQ_ac.ae_le hf_C2
  have hF₂_Q : ∀ᵐ x ∂(parametricMeasure M μ θ₀), ∀ θ ∈ Metric.ball θ₀ r,
      ‖hessianMatrix (fun u => M.density u x) θ‖ ≤ F₂ x := hQ_ac.ae_le hF₂_bd
  have hs_aesm : AEStronglyMeasurable (obsScore M.density θ₀) (parametricMeasure M μ θ₀) := by
    refine (measurable_scoreMod M.density_meas θ₀).aestronglyMeasurable.congr ?_
    filter_upwards [hf_C2_Q] with x hx
    exact scoreMod_eq_obsScore
      (((hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).log
        (hf_pos θ₀ x).ne').differentiableAt (by norm_num))
  have hF2f_int : Integrable (fun x => F₂ x / M.density θ₀ x) (parametricMeasure M μ θ₀) := by
    unfold parametricMeasure
    have hdens_meas : Measurable (fun x => ENNReal.ofReal (M.density θ₀ x)) :=
      (M.density_meas θ₀).ennreal_ofReal
    have hdens_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (M.density θ₀ x) < ∞ :=
      ae_of_all μ fun _ => ENNReal.ofReal_lt_top
    refine (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt_top).mpr ?_
    refine hF₂_int.congr (ae_of_all μ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hf_pos θ₀ x).le, mul_div_cancel₀ _ (hf_pos θ₀ x).ne']
  have hs_L2 : MemLp (obsScore M.density θ₀) 2 (parametricMeasure M μ θ₀) := by
    refine (memLp_two_iff_integrable_sq_norm hs_aesm).mpr ?_
    refine ((hF2f_int.add hG_int).const_mul (m : ℝ)).mono' (hs_aesm.norm.pow 2) ?_
    filter_upwards [hf_C2_Q, hF₂_Q, hG_bd] with x hx hF hGx
    have hcd : ContDiffAt ℝ 2 (fun u => M.density u x) θ₀ :=
      hx.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hp := hf_pos θ₀ x
    have key : ∀ a : Fin m,
        ‖(obsScore M.density θ₀ x).ofLp a‖ ^ 2 ≤ F₂ x / M.density θ₀ x + G x := by
      intro a
      have hid := hessianMatrix_log_eq hcd hp a a
      have h1 : |hessianMatrix (fun u => M.density u x) θ₀ a a| ≤ F₂ x :=
        (entry_abs_le_opNorm _ a a).trans (hF θ₀ (Metric.mem_ball_self hr))
      have h2 : |hessianMatrix (fun u => Real.log (M.density u x)) θ₀ a a| ≤ G x :=
        (entry_abs_le_opNorm _ a a).trans (hGx θ₀ (Metric.mem_ball_self hr))
      have h3 : hessianMatrix (fun u => M.density u x) θ₀ a a / M.density θ₀ x ≤
          F₂ x / M.density θ₀ x :=
        div_le_div_of_nonneg_right ((le_abs_self _).trans h1) hp.le
      have hsq : (obsScore M.density θ₀ x).ofLp a ^ 2 =
          hessianMatrix (fun u => M.density u x) θ₀ a a / M.density θ₀ x -
            hessianMatrix (fun u => Real.log (M.density u x)) θ₀ a a := by
        simp only [obsScore]
        rw [hid]
        ring
      rw [Real.norm_eq_abs, sq_abs, hsq]
      linarith [neg_abs_le (hessianMatrix (fun u => Real.log (M.density u x)) θ₀ a a)]
    calc ‖‖obsScore M.density θ₀ x‖ ^ 2‖ = ‖obsScore M.density θ₀ x‖ ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ = ∑ a : Fin m, ‖(obsScore M.density θ₀ x).ofLp a‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _a : Fin m, (F₂ x / M.density θ₀ x + G x) := Finset.sum_le_sum fun a _ => key a
      _ = (m : ℝ) * (F₂ x / M.density θ₀ x + G x) := by simp [mul_add]
  exact ⟨hs_L2, theorem_10_5 M hPDF (Θ := Set.univ) (by simp) hr hf_pos hf_C2 hF₁_int hF₂_int
    hF₁_bd hF₂_bd hlog_int hs_L2 hG_int hG_bd⟩

/-- PSE Theorem 10.7.
Cramér-Rao lower bound for transformations without the positivity hypothesis `∀ θ x, 0 < f θ x`:
at `μ^⊗n`-a.e. `x` with `∏ f(θ₀, xᵢ) = 0`, `θ₀` minimizes `θ ↦ ∏ f(θ, xᵢ) ≥ 0`, so its gradient
vanishes there, and `Theorem 10.4` holds for nonnegative densities (`theorem_10_4_of_nonneg`). -/
theorem theorem_10_7_of_nonneg
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m k n : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x)
    (hI : (fisherInfo M.density θ₀ (parametricMeasure M μ θ₀)).PosDef)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {Hd : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h Hd θ₀)
    {β_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k)}
    (hβ_meas : Measurable β_tilde)
    (hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, β_tilde x ∂Measure.pi (fun _ : Fin n => parametricMeasure M μ θ)) = h θ)
    (hβ_L2 : MemLp β_tilde 2 (Measure.pi (fun _ : Fin n => parametricMeasure M μ θ₀)))
    {G : (Fin n → 𝒳) → ℝ}
    (hG_int : Integrable G (Measure.pi (fun _ : Fin n => μ)))
    (hdom : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ θ ∈ Metric.ball θ₀ r,
      ‖β_tilde x‖ * ‖gradient (fun u => ∏ i : Fin n, M.density u (x i)) θ‖ ≤ G x) :
    let P₀ := parametricMeasure M μ θ₀
    let I := fisherInfo M.density θ₀ P₀
    let H := transformationJacobian Hd
    (covMatrix β_tilde (Measure.pi (fun _ : Fin n => P₀)) -
      (n : ℝ)⁻¹ • (Hᵀ * I⁻¹ * H)).PosSemidef := by
  have h104 := theorem_10_4_of_nonneg M μ hPDF hr hf_diff hF_int hf_bound
  have hI : (fisherInfo M.density θ₀
      (μ.withDensity fun y => ENNReal.ofReal (M.density θ₀ y))).PosDef := hI
  have hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, β_tilde x ∂Measure.pi
        (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ y))) = h θ :=
    hunbiased
  have hβ_L2 : MemLp β_tilde 2
      (Measure.pi (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ₀ y))) :=
    hβ_L2
  have key : let P₀ := μ.withDensity (fun y => ENNReal.ofReal (M.density θ₀ y))
      let I := fisherInfo M.density θ₀ P₀
      let H := (clmToMatrix Hd)ᵀ
      (covMatrix β_tilde (Measure.pi (fun _ : Fin n => P₀)) -
        (n : ℝ)⁻¹ • (Hᵀ * I⁻¹ * H)).PosSemidef := by
    intro P₀ I H
    have : ∀ θ, IsProbabilityMeasure (μ.withDensity fun y => ENNReal.ofReal (M.density θ y)) :=
      isProbabilityMeasure_withDensity_parametric M μ hPDF
    have : IsProbabilityMeasure P₀ := this θ₀
    set P₀n : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => P₀)
    set μn : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => μ)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using covMatrix_posSemidef hβ_L2
    have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hs_int : Integrable (obsScore M.density θ₀) P₀ := h104.1
    have hs_zero : (∫ x, obsScore M.density θ₀ x ∂P₀) = 0 := h104.2
    have hs_L2 : MemLp (obsScore M.density θ₀) 2 P₀ := memLp_obsScore_two_of_posDef hs_int hI
    obtain ⟨hSn_L2, hSn_zero, hSn_cov⟩ := sampleScoreTuple_moments hs_L2 hs_zero (n := n)
    let F_prod : EuclideanSpace ℝ (Fin m) → (Fin n → 𝒳) → ℝ :=
      fun θ x => ∏ i : Fin n, M.density θ (x i)
    have hF_prod_nn : ∀ θ x, 0 ≤ F_prod θ x := fun θ x =>
      Finset.prod_nonneg fun i _ => M.density_nonneg θ (x i)
    have hF_prod_meas : ∀ θ, Measurable (F_prod θ) := fun θ =>
      Finset.measurable_prod Finset.univ fun i _ => (M.density_meas θ).comp (measurable_pi_apply i)
    have hpi_eq : ∀ θ,
        Measure.pi (fun _ : Fin n => μ.withDensity fun y => ENNReal.ofReal (M.density θ y)) =
          μn.withDensity (fun x => ENNReal.ofReal (F_prod θ x)) := by
      intro θ
      have h1 := MeasureTheory.pi_withDensity_prod
        (μ := fun _ : Fin n => μ)
        (f := fun _ y => ENNReal.ofReal (M.density θ y))
        (fun _ => (M.density_meas θ).ennreal_ofReal)
      rw [← h1]
      refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
      dsimp [F_prod]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => M.density_nonneg θ (x i)).symm
    let D_prod : EuclideanSpace ℝ (Fin m) → (Fin n → 𝒳) →
        (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
      fun θ x => ∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, M.density θ (x j)) • f' θ (x i)
    have hae_diff_pi : ∀ᵐ x ∂μn, ∀ θ ∈ Metric.ball θ₀ r,
        HasFDerivAt (fun u => F_prod u x) (D_prod θ x) θ := by
      filter_upwards [ae_pi_forall_of_ae (n := n) hf_diff] with x hx θ hθ
      exact HasFDerivAt.finsetProd fun i _ => hx i θ hθ
    let K_deriv : EuclideanSpace ℝ (Fin m) → (Fin n → 𝒳) →
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      fun θ x => (D_prod θ x).smulRight (β_tilde x)
    have hae_K_diff : ∀ᵐ x ∂μn, ∀ θ ∈ Metric.ball θ₀ r,
        HasFDerivAt (fun u => F_prod u x • β_tilde x) (K_deriv θ x) θ := by
      filter_upwards [hae_diff_pi] with x hx θ hθ
      exact (hx θ hθ).smul_const (β_tilde x)
    have hae_K_bound : ∀ᵐ x ∂μn, ∀ θ ∈ Metric.ball θ₀ r, ‖K_deriv θ x‖ ≤ G x := by
      filter_upwards [hae_diff_pi, hdom] with x hx hdom_x θ hθ
      dsimp [K_deriv]
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hgrad_norm : ‖D_prod θ x‖ = ‖gradient (fun u => F_prod u x) θ‖ := by
        rw [gradient, (hx θ hθ).fderiv, LinearIsometryEquiv.norm_map]
      rw [mul_comm, hgrad_norm]
      exact hdom_x θ hθ
    have hK0_aesm : AEStronglyMeasurable (K_deriv θ₀) μn :=
      aestronglyMeasurable_fderiv_of_hasFDerivAt hr
        (fun θ _ => ((hF_prod_meas θ).smul hβ_meas).aemeasurable)
        (hae_K_diff.mono fun x hx => hx θ₀ (Metric.mem_ball_self hr))
    have hF0_int : Integrable (fun x => F_prod θ₀ x • β_tilde x) μn := by
      have h1 : Integrable β_tilde (μn.withDensity fun x => ENNReal.ofReal (F_prod θ₀ x)) := by
        rw [← hpi_eq θ₀]; exact hβ_L2.integrable one_le_two
      have hm : Measurable (fun x => ENNReal.ofReal (F_prod θ₀ x)) :=
        (hF_prod_meas θ₀).ennreal_ofReal
      have hlt : ∀ᵐ x ∂μn, ENNReal.ofReal (F_prod θ₀ x) < ∞ :=
        ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      have h2 := (integrable_withDensity_iff_integrable_smul' hm hlt).mp h1
      refine h2.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hF_prod_nn θ₀ x)]
    have hderiv_rhs : HasFDerivAt (fun θ => ∫ x, F_prod θ x • β_tilde x ∂μn)
        (∫ x, K_deriv θ₀ x ∂μn) θ₀ :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds θ₀ hr)
        (Eventually.of_forall fun θ => ((hF_prod_meas θ).smul hβ_meas).aestronglyMeasurable)
        hF0_int hK0_aesm hae_K_bound hG_int hae_K_diff
    have hK0_int : Integrable (K_deriv θ₀) μn :=
      hG_int.mono' hK0_aesm (hae_K_bound.mono fun x hx => hx θ₀ (Metric.mem_ball_self hr))
    have hlhs_eq : (fun θ => ∫ x, F_prod θ x • β_tilde x ∂μn) =ᶠ[𝓝 θ₀] h := by
      filter_upwards [Metric.ball_mem_nhds θ₀ hr] with θ hθ
      have hm : Measurable (fun x => ENNReal.ofReal (F_prod θ x)) :=
        (hF_prod_meas θ).ennreal_ofReal
      have hlt : ∀ᵐ x ∂μn, ENNReal.ofReal (F_prod θ x) < ∞ :=
        ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      rw [← hunbiased θ hθ, hpi_eq θ, integral_withDensity_eq_integral_toReal_smul hm hlt]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hF_prod_nn θ x)]
    have hHd_eq : Hd = ∫ x, K_deriv θ₀ x ∂μn :=
      (hh_deriv.congr_of_eventuallyEq hlhs_eq).unique hderiv_rhs
    have hcov_cross : ∀ (a : Fin k) (b : Fin m),
        cov[fun x => (β_tilde x).ofLp a, fun x => (sampleScoreTuple M.density θ₀ x).ofLp b; P₀n] =
          clmToMatrix Hd a b := by
      intro a b
      let eb : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single b 1
      let eval_ab : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) eb)
      have hab_lhs : clmToMatrix Hd a b = ∫ x, eval_ab (K_deriv θ₀ x) ∂μn := by
        rw [clmToMatrix_apply, hHd_eq]
        exact (eval_ab.integral_comp_comm hK0_int).symm
      have hae_pt : (fun x => eval_ab (K_deriv θ₀ x)) =ᵐ[μn]
          fun x => (ENNReal.ofReal (F_prod θ₀ x)).toReal •
            ((β_tilde x).ofLp a * (sampleScoreTuple M.density θ₀ x).ofLp b) := by
        filter_upwards [ae_pi_forall_of_ae (n := n) hf_diff, hae_diff_pi] with x hx hxF
        rw [ENNReal.toReal_ofReal (hF_prod_nn θ₀ x), smul_eq_mul]
        have hLHS : eval_ab (K_deriv θ₀ x) =
            (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M.density θ₀ (x j)) * (f' θ₀ (x i) eb)) *
              (β_tilde x).ofLp a := by
          simp [eval_ab, K_deriv, D_prod]
        rcases (hF_prod_nn θ₀ x).lt_or_eq with hFpos | hFzero
        · have hpos_all : ∀ i : Fin n, 0 < M.density θ₀ (x i) := by
            intro i
            refine lt_of_le_of_ne (M.density_nonneg θ₀ (x i)) fun h0 => ?_
            have hz : F_prod θ₀ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
            linarith
          have hsum_eb : (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M.density θ₀ (x j)) *
              (f' θ₀ (x i) eb)) =
              F_prod θ₀ x * ∑ i : Fin n,
                (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hpos_i : 0 < M.density θ₀ (x i) := hpos_all i
            have herase : (∏ j ∈ Finset.univ.erase i, M.density θ₀ (x j)) =
                F_prod θ₀ x * (M.density θ₀ (x i))⁻¹ := by
              dsimp [F_prod]
              rw [← Finset.mul_prod_erase Finset.univ (fun j => M.density θ₀ (x j))
                (Finset.mem_univ i)]
              field_simp [hpos_i.ne']
            have hlog_i : HasFDerivAt (fun u => Real.log (M.density u (x i)))
                ((M.density θ₀ (x i))⁻¹ • f' θ₀ (x i)) θ₀ :=
              (hx i θ₀ (Metric.mem_ball_self hr)).log hpos_i.ne'
            have hgb : (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b =
                (M.density θ₀ (x i))⁻¹ * f' θ₀ (x i) eb := by
              have hinner : ⟪gradient (fun u => Real.log (M.density u (x i))) θ₀, eb⟫ =
                  ((M.density θ₀ (x i))⁻¹ • f' θ₀ (x i)) eb := by
                rw [gradient, hlog_i.fderiv, InnerProductSpace.toDual_symm_apply]
              have heb : ⟪gradient (fun u => Real.log (M.density u (x i))) θ₀, eb⟫ =
                  (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b := by
                rw [PiLp.inner_apply]; simp [eb]
              simpa [heb] using hinner
            rw [herase, hgb]
            ring
          have hSn_b : (sampleScoreTuple M.density θ₀ x).ofLp b =
              ∑ i : Fin n, (gradient (fun u => Real.log (M.density u (x i))) θ₀).ofLp b := by
            simp [sampleScoreTuple, obsScore]
          rw [hLHS, hsum_eb, hSn_b]
          ring
        · have hmin : IsLocalMin (fun u => F_prod u x) θ₀ :=
            Filter.Eventually.of_forall fun u => by
              show F_prod θ₀ x ≤ F_prod u x
              rw [← hFzero]
              exact hF_prod_nn u x
          have hD0 : D_prod θ₀ x = 0 :=
            hmin.hasFDerivAt_eq_zero (hxF θ₀ (Metric.mem_ball_self hr))
          have hK0 : K_deriv θ₀ x = 0 := by
            show (D_prod θ₀ x).smulRight (β_tilde x) = 0
            rw [hD0]
            ext v
            simp
          rw [hK0, map_zero, ← hFzero, zero_mul]
      have hint_P0n : clmToMatrix Hd a b =
          ∫ x, (β_tilde x).ofLp a * (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n := by
        rw [hab_lhs, integral_congr_ae hae_pt]
        have hm : Measurable (fun x => ENNReal.ofReal (F_prod θ₀ x)) :=
          (hF_prod_meas θ₀).ennreal_ofReal
        have hlt : ∀ᵐ x ∂μn, ENNReal.ofReal (F_prod θ₀ x) < ∞ :=
          ae_of_all _ fun _ => ENNReal.ofReal_lt_top
        rw [← integral_withDensity_eq_integral_toReal_smul hm hlt, ← hpi_eq θ₀]
      have hc := covariance_eq_sub (hβ_L2.eval_piLp a) (hSn_L2.eval_piLp b)
      have hzero_b : (∫ x, (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n) = 0 := hSn_zero b
      change cov[fun x => (β_tilde x).ofLp a,
          fun x => (sampleScoreTuple M.density θ₀ x).ofLp b; P₀n] =
        (∫ x, (β_tilde x).ofLp a * (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n) -
          (∫ x, (β_tilde x).ofLp a ∂P₀n) *
            (∫ x, (sampleScoreTuple M.density θ₀ x).ofLp b ∂P₀n) at hc
      rw [hc, hzero_b, mul_zero, sub_zero, hint_P0n]
    set J_mat : Matrix (Fin k) (Fin m) ℝ := clmToMatrix Hd
    have hHT_eq : Hᵀ = J_mat := by dsimp [H]; rw [transpose_transpose]
    have hH_eq : H = J_matᵀ := rfl
    have hIinv_sym : (I⁻¹)ᵀ = I⁻¹ := by
      have hh := hI.inv.isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
    have hIdet_unit : IsUnit I.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
    have hI_inv_mul : I⁻¹ * I = 1 := Matrix.nonsing_inv_mul I hIdet_unit
    let A : Matrix (Fin k) (Fin m) ℝ := (n : ℝ)⁻¹ • (J_mat * I⁻¹)
    let R : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k) :=
      fun x => β_tilde x -
        ProbabilityTheory.matrixToEuclideanCLMRect A (sampleScoreTuple M.density θ₀ x)
    have hASn_L2 : MemLp (fun x => ProbabilityTheory.matrixToEuclideanCLMRect A
        (sampleScoreTuple M.density θ₀ x)) 2 P₀n :=
      ContinuousLinearMap.comp_memLp' (ProbabilityTheory.matrixToEuclideanCLMRect A) hSn_L2
    have hR_L2 : MemLp R 2 P₀n := hβ_L2.sub hASn_L2
    have hR_psd : (covMatrix R P₀n).PosSemidef := covMatrix_posSemidef hR_L2
    suffices hcov_eq : covMatrix R P₀n =
        covMatrix β_tilde P₀n - (n : ℝ)⁻¹ • (Hᵀ * I⁻¹ * H) by
      rwa [← hcov_eq]
    ext a₁ a₂
    rw [hHT_eq, hH_eq]
    simp only [covMatrix, of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hRa : ∀ (a : Fin k), (fun x => (R x).ofLp a) =
        (fun x => (β_tilde x).ofLp a) -
          ∑ b : Fin m, fun x => A a b * (sampleScoreTuple M.density θ₀ x).ofLp b := by
      intro a
      ext x
      simp [R, mulVec, dotProduct]
    have hsum_L2 : ∀ a : Fin k,
        MemLp (∑ b : Fin m, fun x => A a b * (sampleScoreTuple M.density θ₀ x).ofLp b) 2 P₀n := by
      intro a
      have hfn : (∑ b : Fin m, fun x : Fin n → 𝒳 =>
          A a b * (sampleScoreTuple M.density θ₀ x).ofLp b) =
          fun x : Fin n → 𝒳 => ∑ b : Fin m, A a b * (sampleScoreTuple M.density θ₀ x).ofLp b := by
        ext x; simp
      rw [hfn]
      exact memLp_finsetSum Finset.univ fun b _ => (hSn_L2.eval_piLp b).const_mul (A a b)
    change cov[fun x => (R x).ofLp a₁, fun x => (R x).ofLp a₂; P₀n] = _
    rw [hRa a₁, hRa a₂,
      covariance_sub_left (hβ_L2.eval_piLp a₁) (hsum_L2 a₁)
        ((hβ_L2.eval_piLp a₂).sub (hsum_L2 a₂)),
      covariance_sub_right (hβ_L2.eval_piLp a₁) (hβ_L2.eval_piLp a₂) (hsum_L2 a₂),
      covariance_sub_right (hsum_L2 a₁) (hβ_L2.eval_piLp a₂) (hsum_L2 a₂)]
    have hterm1 : cov[fun x => (β_tilde x).ofLp a₁,
        ∑ b : Fin m, fun x => A a₂ b * (sampleScoreTuple M.density θ₀ x).ofLp b; P₀n] =
        (J_mat * Aᵀ) a₁ a₂ := by
      rw [covariance_sum_right (fun b => (hSn_L2.eval_piLp b).const_mul (A a₂ b))
        (hβ_L2.eval_piLp a₁)]
      simp only [Matrix.mul_apply, transpose_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_right, hcov_cross a₁ b, mul_comm]
    have hterm2 : cov[∑ b : Fin m, fun x => A a₁ b * (sampleScoreTuple M.density θ₀ x).ofLp b,
        fun x => (β_tilde x).ofLp a₂; P₀n] = (A * J_matᵀ) a₁ a₂ := by
      rw [covariance_comm,
        covariance_sum_right (fun b => (hSn_L2.eval_piLp b).const_mul (A a₁ b))
          (hβ_L2.eval_piLp a₂)]
      simp only [Matrix.mul_apply, transpose_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [covariance_const_mul_right, hcov_cross a₂ b]
    have hterm3 : cov[∑ b₁ : Fin m, fun x => A a₁ b₁ * (sampleScoreTuple M.density θ₀ x).ofLp b₁,
        ∑ b₂ : Fin m, fun x => A a₂ b₂ * (sampleScoreTuple M.density θ₀ x).ofLp b₂; P₀n] =
        (n : ℝ) * (A * I * Aᵀ) a₁ a₂ := by
      rw [covariance_sum_sum (fun b₁ => (hSn_L2.eval_piLp b₁).const_mul (A a₁ b₁))
        (fun b₂ => (hSn_L2.eval_piLp b₂).const_mul (A a₂ b₂))]
      have hmat_expand : (A * I * Aᵀ) a₁ a₂ =
          ∑ b₁ : Fin m, ∑ b₂ : Fin m, A a₁ b₁ * A a₂ b₂ * I b₁ b₂ := by
        simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        ring
      rw [hmat_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, hSn_cov b₁ b₂]
      ring
    have hAT : Aᵀ = (n : ℝ)⁻¹ • (I⁻¹ * J_matᵀ) := by
      change ((n : ℝ)⁻¹ • (J_mat * I⁻¹))ᵀ = _
      rw [transpose_smul, transpose_mul, hIinv_sym]
    have hJA : J_mat * Aᵀ = (n : ℝ)⁻¹ • (J_mat * I⁻¹ * J_matᵀ) := by
      rw [hAT, Matrix.mul_smul, Matrix.mul_assoc]
    have hAJ : A * J_matᵀ = (n : ℝ)⁻¹ • (J_mat * I⁻¹ * J_matᵀ) := by
      dsimp [A]
      rw [Matrix.smul_mul]
    have hAIA : (n : ℝ) • (A * I * Aᵀ) = (n : ℝ)⁻¹ • (J_mat * I⁻¹ * J_matᵀ) := by
      rw [hAT]
      dsimp [A]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
      have hscalar : (n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
        field_simp [hn_real_pos.ne']
      have hmat : J_mat * I⁻¹ * I * (I⁻¹ * J_matᵀ) = J_mat * I⁻¹ * J_matᵀ := by
        rw [Matrix.mul_assoc J_mat I⁻¹ I, hI_inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [hscalar, hmat]
    have h1 : (J_mat * Aᵀ) a₁ a₂ = (n : ℝ)⁻¹ * (J_mat * I⁻¹ * J_matᵀ) a₁ a₂ := by
      rw [hJA]; rfl
    have h2 : (A * J_matᵀ) a₁ a₂ = (n : ℝ)⁻¹ * (J_mat * I⁻¹ * J_matᵀ) a₁ a₂ := by
      rw [hAJ]; rfl
    have h3 : (n : ℝ) * (A * I * Aᵀ) a₁ a₂ = (n : ℝ)⁻¹ * (J_mat * I⁻¹ * J_matᵀ) a₁ a₂ := by
      change ((n : ℝ) • (A * I * Aᵀ)) a₁ a₂ = _
      rw [hAIA]; rfl
    rw [hterm1, hterm2, hterm3, h1, h2, h3]
    ring
  exact key

/-- PSE Theorem 10.6.
Cramér-Rao lower bound without the positivity hypothesis `∀ θ x, 0 < f θ x`: the `h = id` case of
`theorem_10_7_of_nonneg`. -/
theorem theorem_10_6_of_nonneg
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m n : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x)
    (hI : (fisherInfo M.density θ₀ (parametricMeasure M μ θ₀)).PosDef)
    {θ_tilde : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m)}
    (hθ_meas : Measurable θ_tilde)
    (hunbiased : ∀ θ ∈ Metric.ball θ₀ r,
      (∫ x, θ_tilde x ∂Measure.pi (fun _ : Fin n => parametricMeasure M μ θ)) = θ)
    (hθ_L2 : MemLp θ_tilde 2 (Measure.pi (fun _ : Fin n => parametricMeasure M μ θ₀)))
    {G : (Fin n → 𝒳) → ℝ}
    (hG_int : Integrable G (Measure.pi (fun _ : Fin n => μ)))
    (hdom : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ θ ∈ Metric.ball θ₀ r,
      ‖θ_tilde x‖ * ‖gradient (fun u => ∏ i : Fin n, M.density u (x i)) θ‖ ≤ G x) :
    let P₀ := parametricMeasure M μ θ₀
    let I := fisherInfo M.density θ₀ P₀
    (covMatrix θ_tilde (Measure.pi (fun _ : Fin n => P₀)) - ((n : ℝ) • I)⁻¹).PosSemidef := by
  intro P₀ I
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
    simpa using covMatrix_posSemidef hθ_L2
  have hcr := theorem_10_7_of_nonneg M hPDF hr hf_diff hF_int hf_bound hI
    (hasFDerivAt_id θ₀) hθ_meas hunbiased hθ_L2 hG_int hdom
  have hid_mat : clmToMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) = 1 := by
    rw [← clmToMatrix_matrixToEuclideanCLMRect 1]
    congr 1
    ext x i
    have hmat := ProbabilityTheory.ofLp_matrixToEuclideanCLMRect (1 : Matrix (Fin m) (Fin m) ℝ) x
    exact (congrFun (hmat.trans (Matrix.one_mulVec x.ofLp)) i).symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hIdet : IsUnit I.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hinv_nsmul : ((n : ℝ) • I)⁻¹ = (n : ℝ)⁻¹ • I⁻¹ := by
    let _ : Invertible (n : ℝ) := invertibleOfNonzero hn_ne
    simpa [invOf_eq_inv] using Matrix.inv_smul I (n : ℝ) hIdet
  dsimp only [transformationJacobian] at hcr
  rwa [hid_mat, transpose_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
    ← hinv_nsmul] at hcr

end Hansen_PSE.Ch10
