import Hansen_METRICS.Ch10.PairsBootstrapHC0

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch10

private theorem scalar_star_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ∀ n, Ω → (Fin n → Fin n) → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : TendstoInDistStarBC P (ch10c_efronKernel Ω) R ν) :
    TendstoInDistStar P (ch10c_efronKernel Ω) R ν := by
  intro x hx
  let f : ℝ → ℝ := (Iic x).indicator fun _ => 1
  have hB (y : ℝ) : |f y| ≤ 1 := by
    by_cases hy : y ≤ x <;> simp [f, hy]
  have hAE : ∀ᵐ y ∂ν, y ≠ x := by simpa [ae_iff] using hx
  have hC : ∀ᵐ y ∂ν, ContinuousAt f y := by
    filter_upwards [hAE] with y hy
    rcases lt_or_gt_of_ne hy with hy' | hy'
    · apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hy'] with z hz
      exact indicator_of_mem (mem_Iic.mpr hz.le) _
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy'] with z hz
      exact indicator_of_notMem (fun h => (mem_Ioi.mp hz).not_ge (mem_Iic.mp h)) _
  have hμf : Integrable f ν := (integrable_const _).indicator measurableSet_Iic
  have hEq : (fun n ω => (ch10c_efronKernel Ω n ω).real {ι | R n ω ι ≤ x}) =
      fun n ω => ∫ ι, f (R n ω ι) ∂(ch10c_efronKernel Ω n ω) := by
    funext n ω
    let S := {ι | R n ω ι ≤ x}
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    have hp : (fun ι => f (R n ω ι)) = S.indicator (fun _ => (1 : ℝ)) := rfl
    rw [hp, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [hEq, show ν.real (Iic x) = ∫ y, f y ∂ν by
    dsimp only [f]
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]]
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨l, u, hl, hu, hGap⟩ := ch10_exists_bcf_sandwich ν hB hC (η := ε / 3) (by positivity)
  have hL := tendstoInMeasure_iff_dist.mp (h l) (ε / 3) (by positivity)
  have hU := tendstoInMeasure_iff_dist.mp (h u) (ε / 3) (by positivity)
  have hSum := hL.add hU
  rw [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => bot_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  have hlμ := integral_mono (l.integrable ν) hμf hl
  have huμ := integral_mono hμf (u.integrable ν) hu
  have hlκ : ∫ ι, l (R n ω ι) ∂(ch10c_efronKernel Ω n ω) ≤
      ∫ ι, f (R n ω ι) ∂(ch10c_efronKernel Ω n ω) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun _ => hl _
  have huκ : ∫ ι, f (R n ω ι) ∂(ch10c_efronKernel Ω n ω) ≤
      ∫ ι, u (R n ω ι) ∂(ch10c_efronKernel Ω n ω) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun _ => hu _
  by_contra hcon
  push Not at hcon
  rw [abs_lt, abs_lt] at hcon
  rcases le_abs'.mp hω with hω' | hω' <;> linarith [hcon.1.1, hcon.1.2, hcon.2.1, hcon.2.2]

private theorem studentized_star_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {U : ∀ n, Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin k)}
    {T : ∀ n, Ω → (Fin n → Fin n) → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    (hU : TendstoInDistStarBC P (ch10c_efronKernel Ω) U (multivariateGaussian 0 V))
    (j : Fin k) (hv : 0 < V j j)
    (hT : TendstoInProbStar P (ch10c_efronKernel Ω) T (fun _ => V j j)) :
    TendstoInDistStar P (ch10c_efronKernel Ω) (fun n ω ι => U n ω ι j / Real.sqrt (T n ω ι))
      (gaussianReal 0 1) := by
  let v := V j j
  let κ := ch10c_efronKernel Ω
  let W := fun n ω ι => U n ω ι j / Real.sqrt v
  let Z := fun n ω ι => U n ω ι j / Real.sqrt (T n ω ι)
  have hA : Continuous (fun z : EuclideanSpace ℝ (Fin k) => z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hCoord := ch10c_tendstoInDistStarBC_comp hU hA
  have hLaw := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k)))
    hV (i := j)).map_eq
  rw [hLaw] at hCoord
  have hW := ch10c_tendstoInDistStarBC_comp hCoord (continuous_id.div_const (Real.sqrt v))
  have hDen : NNReal.mk ((Real.sqrt v) ^ 2) (sq_nonneg _) = v.toNNReal :=
    NNReal.eq ((Real.sq_sqrt hv.le).trans (Real.coe_toNNReal _ hv.le).symm)
  have hvNN : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  simp only [id_eq, PiLp.zero_apply] at hW
  rw [gaussianReal_map_div_const, hDen, div_self hvNN] at hW
  simp only [zero_div] at hW
  apply scalar_star_cdf
  apply ch10c_tendstoInDistStarBC_of_sub (V := W) (W := Z)
    (fun _ _ => measurable_of_finite _) (fun _ _ => measurable_of_finite _) hW
  let E := fun n ω ι => (Real.sqrt (T n ω ι))⁻¹ - (Real.sqrt v)⁻¹
  have hCont : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹ - (Real.sqrt v)⁻¹) v :=
    ((continuousAt_inv₀ (Real.sqrt_pos.mpr hv).ne').comp Real.continuous_sqrt.continuousAt).sub continuousAt_const
  have hE : TendstoInProbStar P κ E (fun _ => 0) := by
    simpa only [E, sub_self] using theorem_10_3 (κ := κ) (c := v) hT hCont
  intro ε hε
  rw [tendstoInMeasure_iff_norm]
  intro ζ hζ
  have hz3 : 0 < ζ / 3 := by positivity
  obtain ⟨B, hB⟩ := ch10c_tight_of_tendstoInDistStarBC (fun n ω => measurable_of_finite _) hU hz3
  let M := max B 1
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  let s := ε / M
  have hs : 0 < s := div_pos hε hM
  let F := fun n ω => {ι | M ≤ ‖U n ω ι‖}
  let G := fun n ω => {ι | s < dist (E n ω ι) 0}
  have hF := hB M (le_max_left _ _)
  have hG := tendstoInMeasure_iff_norm.mp (hE s hs) (ζ / 3) hz3
  have hSum := hF.add hG
  rw [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg] at hω ⊢
  have hsub : {ι | ε < dist (Z n ω ι - W n ω ι) 0} ⊆ F n ω ∪ G n ω := by
    intro ι hι
    by_contra hNot
    simp only [F, G, Set.mem_ofPred_eq, Set.mem_union, not_or, not_le, not_lt,
      dist_zero_right, Real.norm_eq_abs] at hNot
    have hι' : ε < |Z n ω ι - W n ω ι| := by
      simpa only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] using hι
    have he : Z n ω ι - W n ω ι = U n ω ι j * E n ω ι := by
      simp only [Z, W, E, div_eq_mul_inv, mul_sub]
    rw [he, abs_mul] at hι'
    have hUj := (ch10c_abs_coord_le (U n ω ι) j).trans hNot.1.le
    have hBound := mul_le_mul hUj hNot.2 (abs_nonneg _) hM.le
    have hsM : M * s = ε := by dsimp [s]; field_simp [hM.ne']
    rw [hsM] at hBound
    exact (not_lt_of_ge hBound) hι'
  have hLe := (measureReal_mono (μ := κ n ω) hsub).trans (measureReal_union_le _ _)
  by_contra hcon
  push Not at hcon
  linarith [hcon.1, hcon.2]

private theorem transformed_star_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k q : ℕ} {J : ∀ n, Ω → (Fin n → Fin n) → Matrix (Fin k) (Fin q) ℝ}
    {A : ∀ n, Ω → (Fin n → Fin n) → Matrix (Fin k) (Fin k) ℝ}
    {J₀ : Matrix (Fin k) (Fin q) ℝ} {A₀ : Matrix (Fin k) (Fin k) ℝ}
    (hJ : ∀ a b, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => J n ω ι a b) (fun _ => J₀ a b))
    (hA : ∀ a b, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => A n ω ι a b) (fun _ => A₀ a b))
    (j : Fin q) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => ((J n ω ι).transpose * A n ω ι * J n ω ι) j j)
      (fun _ => (J₀.transpose * A₀ * J₀) j j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ch10c_tendstoInProbStar_sum Finset.univ fun b _ =>
    ch10c_tendstoInProbStar_mul
      (ch10c_tendstoInProbStar_sum Finset.univ fun a _ => ch10c_tendstoInProbStar_mul (hJ a j) (hA a b))
      (hJ b j)

set_option maxHeartbeats 800000 in
/-- ECON Theorem 10.18. The Efron pairs bootstrap is asymptotically Gaussian
for least squares and its smooth transformations. With positive asymptotic
variance, coordinatewise HC0 studentization has the standard Gaussian limit. -/
theorem theorem_10_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → Fin k → ℝ} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable fun ω => (X i ω, Y i ω))
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X 0 ω a * X 0 ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X 0 ω a * Y 0 ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩ : ∀ a b, Ωm a b = ∫ ω, X 0 ω a * X 0 ω b * (Y 0 ω - X 0 ω ⬝ᵥ β) ^ 2 ∂P) :
    TendstoInDistStarBC P (ch10c_efronKernel Ω)
      (fun n ω ι => Real.sqrt n • WithLp.toLp 2
        (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω) -
          Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))
      (multivariateGaussian 0 (Q⁻¹ * Ωm * Q⁻¹)) ∧
    ∀ {q : ℕ} {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)},
      Measurable r → ContDiffAt ℝ 1 r (WithLp.toLp 2 β) →
      TendstoInDistStarBC P (ch10c_efronKernel Ω)
        (fun n ω ι => Real.sqrt n •
          (r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω))) -
            r (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))))
        (multivariateGaussian 0 ((ch10c_jacobian r (WithLp.toLp 2 β)).transpose *
          (Q⁻¹ * Ωm * Q⁻¹) * ch10c_jacobian r (WithLp.toLp 2 β))) ∧
      ∀ j : Fin q, 0 < ((ch10c_jacobian r (WithLp.toLp 2 β)).transpose *
          (Q⁻¹ * Ωm * Q⁻¹) * ch10c_jacobian r (WithLp.toLp 2 β)) j j →
        TendstoInDistStar P (ch10c_efronKernel Ω)
          (fun n ω ι =>
            ((r (WithLp.toLp 2
                (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω)))) j -
              (r (WithLp.toLp 2
                (Ch03.olsCoef (ch10b2_Xmat X n ω) (fun i => Y i ω)))) j) /
            Real.sqrt (((ch10c_jacobian r (WithLp.toLp 2
                (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω)))).transpose *
              Ch04.ch04b_hc0 (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω) *
              ch10c_jacobian r (WithLp.toLp 2
                (Ch03.olsCoef (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω)))) j j))
          (gaussianReal 0 1) := by
  let β₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 β
  let βb := fun n ω ι => (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_bootXmat X n ω ι)
    (fun i => Y (ι i) ω)) : EuclideanSpace ℝ (Fin k))
  let βs := fun n ω => (WithLp.toLp 2 (Ch03.olsCoef (ch10b2_Xmat X n ω)
    (fun i => Y i ω)) : EuclideanSpace ℝ (Fin k))
  let Vβ := Q⁻¹ * Ωm * Q⁻¹
  have hb := pairs_boot_ols_delta hmeas hindep hident hY4 hX4 hQ hQpd hβ hΩ measurable_id contDiffAt_id
  have hIdJ : ch10c_jacobian (id : EuclideanSpace ℝ (Fin k) → _) (WithLp.toLp 2 β) =
      (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext a b
    simp [ch10c_jacobian, fderiv_id, Matrix.one_apply, PiLp.single_apply, eq_comm]
  refine ⟨?_, ?_⟩
  · change TendstoInDistStarBC P (ch10c_efronKernel Ω)
      (fun (n : ℕ) ω ι => Real.sqrt n • (βb n ω ι - βs n ω)) (multivariateGaussian 0 Vβ)
    have h := hb.1
    rw [hIdJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h
  · intro q r hr hrC
    obtain ⟨hRoot, _, hV⟩ := pairs_boot_ols_delta hmeas hindep hident hY4 hX4 hQ hQpd hβ hΩ hr hrC
    refine ⟨hRoot, fun j hj => ?_⟩
    let J := ch10c_jacobian r
    let U := fun (n : ℕ) ω ι => Real.sqrt n • (r (βb n ω ι) - r (βs n ω))
    let H := fun n ω ι => Ch04.ch04b_hc0 (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω)
    let T := fun (n : ℕ) ω ι =>
      ((J (βb n ω ι)).transpose * ((n : ℝ) • H n ω ι) * J (βb n ω ι)) j j
    have hβb : TendstoInProbStar P (ch10c_efronKernel Ω) βb (fun _ => β₀) := hb.2.1
    have hJ (a : Fin k) (b : Fin q) :
        TendstoInProbStar P (ch10c_efronKernel Ω)
          (fun n ω ι => J (βb n ω ι) a b) (fun _ => J β₀ a b) := by
      have hEq : (fun z => J z a b) =
          (fun L => Hansen_PSE.Common.clmToMatrix L b a) ∘ fderiv ℝ r := by
        funext z
        exact (Hansen_PSE.Common.clmToMatrix_apply _ b a).symm
      have hD : ContinuousAt (fun z => J z a b) β₀ := by
        rw [hEq]
        exact (Hansen_PSE.Common.continuous_clmToMatrix_apply b a).continuousAt.comp
          (hrC.continuousAt_fderiv (by simp))
      exact theorem_10_3 (Zs := βb) (c := β₀) (g := fun z => J z a b) hβb hD
    have hH (a b : Fin k) :
        TendstoInProbStar P (ch10c_efronKernel Ω) (fun (n : ℕ) ω ι => (n : ℝ) * H n ω ι a b)
          (fun _ => Vβ a b) := pairs_boot_hc0 hmeas hindep hident hY4 hX4 hQ hQpd hβ hΩ a b
    have hT : TendstoInProbStar P (ch10c_efronKernel Ω) T
        (fun _ => ((J β₀).transpose * Vβ * J β₀) j j) :=
      transformed_star_sandwich (J := fun n ω ι => J (βb n ω ι))
        (A := fun (n : ℕ) ω ι => (n : ℝ) • H n ω ι)
        hJ (fun a b => hH a b) j
    have hStudent := studentized_star_gaussian (U := U) hV hRoot j hj hT
    intro x hx
    refine (hStudent x hx).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Eventually.of_forall fun ω => ?_
    apply congrArg ((ch10c_efronKernel Ω n ω).real)
    ext ι
    have hScale : T n ω ι = (n : ℝ) * ((J (βb n ω ι)).transpose * H n ω ι * J (βb n ω ι)) j j := by
      simp only [T, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hU : U n ω ι j = Real.sqrt n * ((r (βb n ω ι)) j - (r (βs n ω)) j) := rfl
    simp only [Set.mem_ofPred_eq, hU, hScale, Real.sqrt_mul (Nat.cast_nonneg n)]
    rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
end Hansen_METRICS.Ch10

