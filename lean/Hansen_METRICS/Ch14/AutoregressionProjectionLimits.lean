import Hansen_METRICS.Ch14.AutoregressionLimit
import Hansen_METRICS.Ch14.HomoskedasticAR
import Hansen_METRICS.Ch14.RobustAutoregression
import Hansen_METRICS.Ch14.Wold

/-! ECON Chapter 14: Theorems 14.27, 14.28, 14.30, 14.31 and 14.33 stated from
the book's primitive conditions. A process that is not purely deterministic
has positive linear innovations, and under the martingale-difference
conditions of Theorem 14.30 the least-squares autoregression has the
homoskedastic and the robust Gaussian limits. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open Hansen_PSE.Common
open scoped Matrix Matrix.Norms.Frobenius ENNReal Topology RealInnerProductSpace

noncomputable section
namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.27. A covariance-stationary process that is not purely
deterministic (positive Wold innovation variance) has positive linear
innovations, so the hypothesis of `theorem_14_27` holds. -/
theorem theorem_14_27_wold_innovations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hσ : 0 < ‖linearInnovation (fun t => (hY.memLp t).toLp (Y t)) 0‖ ^ 2) :
    PositiveLinearInnovations P Y := by
  let Y₂ := fun t => (hY.memLp t).toLp (Y t)
  have hSq (t : ℤ) : (∫ ω, (linearInnovation Y₂ t ω) ^ 2 ∂P) = ‖linearInnovation Y₂ t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  have hObs (s t : ℤ) :
      (∫ ω, Y s ω * linearInnovation Y₂ t ω ∂P) = ⟪Y₂ s, linearInnovation Y₂ t⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hY.memLp s).coeFn_toLp] with ω hω
    rw [Real.inner_apply]
    rw [show Y₂ s ω = Y s ω from hω]
  refine ⟨fun t => ⟨fun ω => linearInnovation Y₂ t ω, Lp.memLp _,
    linearInnovation_mean_zero Y₂ t, fun s hs => ?_, ?_, ?_⟩⟩
  · rw [hObs, real_inner_comm]
    exact linearInnovation_orthogonal Y₂ (mem_closedLinearPast_obs Y₂ (show s ≤ t - 1 by omega))
  · rw [hObs, hSq, inner_observation_linearInnovation]
  · rw [hSq, linearInnovation_norm_date hY t]
    exact hσ

/-- ECON Theorem 14.28. Every finite-lag approximating autoregression of a
covariance-stationary process that is not purely deterministic (positive Wold
innovation variance) has a positive definite Gram matrix and a unique
projection coefficient. -/
theorem theorem_14_28_wold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hStrict : StrictlyStationary P Y)
    (hσ : 0 < ‖linearInnovation (fun t => (hY.memLp t).toLp (Y t)) 0‖ ^ 2) :
    ∀ p t, (Ch02.gramMatrix P (lagRegressor Y p t)).PosDef ∧
      ∃! β : Fin (p + 1) → ℝ,
        Ch02.gramMatrix P (lagRegressor Y p t) *ᵥ β = Ch02.crossMoment P (lagRegressor Y p t) (Y t) :=
  theorem_14_28 hY hStrict (theorem_14_27_wold_innovations hY hσ)

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 14.30. Under the hypotheses of `theorem_14_30` the outcome
has fourth moments, the linear innovations are positive, the AR Gram matrix
is positive definite, and the MDS coefficient is the population projection
coefficient. -/
theorem theorem_14_30_projection {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) (hErg : ErgodicProcess P Y)
    {F : ℤ → MeasurableSpace Ω} (hAdapt : ∀ t, StronglyMeasurable[F t] (Y t))
    (p : ℕ) (β : EuclideanSpace ℝ (Fin (p + 1)))
    (c : ℝ) (a : ℕ → ℝ) (ha : Summable (fun j => |a j|)) :
    let X := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let e := fun t ω => Y t ω - ⟪X t ω, β⟫
    MartingaleDifferenceSequence P F e →
    MemLp (e 0) 4 P →
    0 < (∫ ω, (e 0 ω) ^ 2 ∂P) →
    (∀ t : ℤ, Y t =ᵐ[P] fun ω => c + linearFilter a e t ω) →
    (∀ t, MemLp (Y t) 4 P) ∧ PositiveLinearInnovations P Y ∧
      (Ch07.popGram P (X 0)).PosDef ∧ Ch07.projCoef P (Y 0) (X 0) = β := by
  intro X e hM hE₀ hσ hRep
  have hY₄ := (theorem_14_30 hY hErg (F := F) hAdapt p β c a ha hM hE₀ hσ hRep).1
  let φ : (ℕ → ℝ) → EuclideanSpace ℝ (Fin (p + 1)) := fun y =>
    WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => y ((j : ℕ) + 1))
  have hφc : Continuous φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    Fin.cases continuous_const (fun _ => continuous_apply _) j)
  let ψ := fun y : ℕ → ℝ => y 0 - ⟪φ y, β⟫
  have hψ : Measurable ψ := (measurable_pi_apply 0).sub (hφc.inner continuous_const).measurable
  have hE (t : ℤ) : Measurable (e t) := ((hM.adapted t).mono (hM.le t)).measurable
  have hEpath : (fun t ω => ψ (fun j : ℕ => Y (t - j) ω)) = e := by
    funext t ω
    simp only [ψ, Nat.cast_zero, sub_zero]
    rfl
  have hES : StrictlyStationary P e := by
    rw [← hEpath]
    exact theorem_14_2 hY.measurable hErg.toMeasurePreserving hψ
  have hX₄ (t : ℤ) : MemLp (X t) 4 P := by
    apply memLp_piLp_iff.mpr
    intro j
    exact Fin.cases (memLp_const 1) (fun k => hY₄ _) j
  have hX₂ (t : ℤ) : MemLp (X t) 2 P := (hX₄ t).mono_exponent (by norm_num)
  have hE₂ (t : ℤ) : MemLp (e t) 2 P := (hY.memLp t).sub ((hX₂ t).inner_const β)
  have hXj (t : ℤ) (j : Fin (p + 1)) : StronglyMeasurable[F (t - 1)] (fun ω => X t ω j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact stronglyMeasurable_const
    · exact (hAdapt (t - ((k : ℤ) + 1))).mono (hM.monotone (by omega))
  have hXP (t : ℤ) : StronglyMeasurable[F (t - 1)] (X t) := by
    let _ : MeasurableSpace Ω := F (t - 1)
    have hp : Measurable (X t) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => (hXj t j).measurable)
    exact hp.stronglyMeasurable
  have hCross (t : ℤ) {x : Ω → ℝ} (hx : StronglyMeasurable[F (t - 1)] x) (hxL : MemLp x 2 P) :
      (∫ ω, x ω * e t ω ∂P) = 0 := by
    have hI : Integrable (x * e t) P := hxL.integrable_mul (hE₂ t)
    have hPull := condExp_mul_of_stronglyMeasurable_left (m := F (t - 1)) hx hI (hM.integrable t)
    have hZ : P[x * e t | F (t - 1)] =ᵐ[P] (0 : Ω → ℝ) := by
      filter_upwards [hPull, hM.conditional_mean t] with ω hp h0
      change P[x * e t | F (t - 1)] ω = x ω * P[e t | F (t - 1)] ω at hp
      rw [hp, h0]
      exact mul_zero _
    change (∫ ω, (x * e t) ω ∂P) = 0
    rw [← integral_condExp (hM.le (t - 1)), integral_congr_ae hZ]
    exact integral_zero _ _
  have hInnov : PositiveLinearInnovations P Y := by
    refine ⟨fun t => ⟨e t, hE₂ t, hM.mean_zero t, fun s hs => ?_, ?_, ?_⟩⟩
    · exact hCross t ((hAdapt s).mono (hM.monotone (by omega))) (hY.memLp s)
    · have hEq (ω : Ω) : Y t ω * e t ω = ⟪X t ω, β⟫ * e t ω + (e t ω) ^ 2 := by
        simp only [e]
        ring
      have hPred : (∫ ω, ⟪X t ω, β⟫ * e t ω ∂P) = 0 :=
        hCross t ((hXP t).inner stronglyMeasurable_const) ((hX₂ t).inner_const β)
      have h1 : (∫ ω, ⟪X t ω, β⟫ * e t ω + (e t ω) ^ 2 ∂P) =
          (∫ ω, ⟪X t ω, β⟫ * e t ω ∂P) + ∫ ω, (e t ω) ^ 2 ∂P :=
        integral_add (((hX₂ t).inner_const β).integrable_mul (hE₂ t)) (hE₂ t).integrable_sq
      simp_rw [hEq]
      rw [h1, hPred, zero_add]
    · have hEq := ((strictlyStationary_identDistrib hE hES t).comp
        (continuous_id.pow 2).measurable).integral_eq
      exact hEq.symm ▸ hσ
  have hQ : (Ch07.popGram P (X 0)).PosDef := (theorem_14_27 hY hInnov p 0).1
  refine ⟨hY₄, hInnov, hQ, ?_⟩
  -- the population cross moment equals `Q β`
  have hR : (Ch07.popCross P (X 0) (Y 0)).ofLp = Ch07.popGram P (X 0) *ᵥ β.ofLp := by
    funext i
    have hxi : MemLp (fun ω => X 0 ω i) 2 P := (hX₂ 0).eval_piLp i
    have hSplit (ω : Ω) : X 0 ω i * Y 0 ω =
        (∑ j, (X 0 ω i * X 0 ω j) * β j) + X 0 ω i * e 0 ω := by
      have hIn : ⟪X 0 ω, β⟫ = ∑ j, X 0 ω j * β j := by
        simp only [PiLp.inner_apply, Real.inner_apply]
      simp only [e, hIn]
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
      ring
    have hTerm (j : Fin (p + 1)) : Integrable (fun ω => (X 0 ω i * X 0 ω j) * β j) P :=
      (hxi.integrable_mul ((hX₂ 0).eval_piLp j)).mul_const _
    change (∫ ω, X 0 ω i * Y 0 ω ∂P) = ∑ j, (∫ ω, X 0 ω i * X 0 ω j ∂P) * β j
    have hc : (∫ ω, X 0 ω i * e 0 ω ∂P) = 0 := hCross 0 (hXj 0 i) hxi
    have h1 : (∫ ω, (∑ j, (X 0 ω i * X 0 ω j) * β j) + X 0 ω i * e 0 ω ∂P) =
        (∫ ω, ∑ j, (X 0 ω i * X 0 ω j) * β j ∂P) + ∫ ω, X 0 ω i * e 0 ω ∂P :=
      integral_add (integrable_finsetSum _ fun j _ => hTerm j) (hxi.integrable_mul (hE₂ 0))
    simp_rw [hSplit]
    rw [h1, hc, add_zero, integral_finsetSum _ fun j _ => hTerm j]
    simp only [integral_mul_const]
  have hd : IsUnit (Ch07.popGram P (X 0)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  change WithLp.toLp 2 ((Ch07.popGram P (X 0))⁻¹ *ᵥ (Ch07.popCross P (X 0) (Y 0)).ofLp) = β
  rw [hR, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 14.31. Under the hypotheses of `theorem_14_30` and
conditional homoskedasticity `E[e_0² | F_{-1}] = σ²`, the least-squares
autoregression coefficient satisfies `√n(α̂ - α) ⇒ N(0, σ² Q⁻¹)`. -/
theorem theorem_14_31_ar {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) (hErg : ErgodicProcess P Y)
    {F : ℤ → MeasurableSpace Ω} (hAdapt : ∀ t, StronglyMeasurable[F t] (Y t))
    (p : ℕ) (β : EuclideanSpace ℝ (Fin (p + 1)))
    (c : ℝ) (a : ℕ → ℝ) (ha : Summable (fun j => |a j|)) (σSq : ℝ) :
    let X := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let e := fun t ω => Y t ω - ⟪X t ω, β⟫
    MartingaleDifferenceSequence P F e →
    MemLp (e 0) 4 P →
    0 < (∫ ω, (e 0 ω) ^ 2 ∂P) →
    (∀ t : ℤ, Y t =ᵐ[P] fun ω => c + linearFilter a e t ω) →
    P[(fun ω => e 0 ω ^ 2) | F (0 - 1)] =ᵐ[P] (fun _ => σSq) →
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun n ω => Real.sqrt (n : ℝ) •
        (Ch07.olsEstimator (fun i : ℕ => Y i) (fun i : ℕ => X i) n ω - β))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (σSq • (Ch07.popGram P (X 0))⁻¹)) := by
  intro X e hM hE₀ hσ hRep hVar
  obtain ⟨hY₄, hCLT⟩ := theorem_14_30 hY hErg (F := F) hAdapt p β c a ha hM hE₀ hσ hRep
  obtain ⟨-, -, hQ, -⟩ := theorem_14_30_projection hY hErg (F := F) hAdapt p β c a ha hM hE₀ hσ hRep
  have hXj (j : Fin (p + 1)) : StronglyMeasurable[F (0 - 1)] (fun ω => lagRegressor Y p 0 ω j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact stronglyMeasurable_const
    · exact (hAdapt (0 - ((k : ℤ) + 1))).mono (hM.monotone (by omega))
  have hX₄ (j : Fin (p + 1)) : MemLp (fun ω => lagRegressor Y p 0 ω j) 4 P :=
    Fin.cases (memLp_const 1) (fun k => hY₄ _) j
  have h31 := theorem_14_31 (hM.le (0 - 1)) (fun ω => lagRegressor Y p 0 ω) (e 0) hXj hX₄ hE₀ σSq hVar
    (fun n ω => Real.sqrt (n : ℝ) •
      (Ch07.olsEstimator (fun i : ℕ => Y i) (fun i : ℕ => X i) n ω - β)) hQ
  have hS : (Matrix.of fun i j => ∫ ω, (lagRegressor Y p 0 ω i * lagRegressor Y p 0 ω j) * e 0 ω ^ 2 ∂P) =
      Matrix.of fun i j => ∫ ω, (e 0 ω • X 0 ω) i * (e 0 ω • X 0 ω) j ∂P := by
    ext i j
    simp only [Matrix.of_apply]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [PiLp.smul_apply, smul_eq_mul, X]
    ring
  refine (h31 ?_).2
  rw [hS]
  exact hCLT

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 14.33. Under the hypotheses of `theorem_14_30` (the
book's statement refers to Theorem 14.32 and is read here with the
conditions of Theorem 14.30), the HC0
covariance estimator is consistent and every coordinate with positive
asymptotic variance has a standard-normal studentized limit. -/
theorem theorem_14_33_mds {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) (hErg : ErgodicProcess P Y)
    {F : ℤ → MeasurableSpace Ω} (hAdapt : ∀ t, StronglyMeasurable[F t] (Y t))
    (p : ℕ) (β : EuclideanSpace ℝ (Fin (p + 1)))
    (c : ℝ) (a : ℕ → ℝ) (ha : Summable (fun j => |a j|)) :
    let X := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let e := fun t ω => Y t ω - ⟪X t ω, β⟫
    MartingaleDifferenceSequence P F e →
    MemLp (e 0) 4 P →
    0 < (∫ ω, (e 0 ω) ^ 2 ∂P) →
    (∀ t : ℤ, Y t =ᵐ[P] fun ω => c + linearFilter a e t ω) →
    let x := fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p (i : ℤ) ω)
    let y := fun i : ℕ => Y (i : ℤ)
    let V := Ch07.asympVarBeta P (y 0) (x 0)
    let Vhat := Ch07.varHatHC0 y x
    let b := fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator y x n ω - β)
    TendstoInMeasure P Vhat atTop (fun _ => V) ∧
    ∀ j : Fin (p + 1), 0 < V j j →
      TendstoInDistribution (m := fun _ : ℕ => mΩ) (fun n ω => b n ω j / Real.sqrt (Vhat n ω j j))
        atTop id (fun _ : ℕ => P) (gaussianReal 0 1) := by
  intro X e hM hE₀ hσ hRep x y V Vhat b
  obtain ⟨hY₄, hCLT⟩ := theorem_14_30 hY hErg (F := F) hAdapt p β c a ha hM hE₀ hσ hRep
  obtain ⟨-, hInnov, -, hβ⟩ := theorem_14_30_projection hY hErg (F := F) hAdapt p β c a ha hM hE₀ hσ hRep
  have h33 := theorem_14_33 hY hErg hInnov p hY₄
  have hβ'' : Ch07.projCoef P (Y ((0 : ℕ) : ℤ))
      (fun ω => WithLp.toLp 2 (lagRegressor Y p ((0 : ℕ) : ℤ) ω)) = β := hβ
  have hVeq : Ch07.asympVarBeta P (Y ((0 : ℕ) : ℤ))
      (fun ω => WithLp.toLp 2 (lagRegressor Y p ((0 : ℕ) : ℤ) ω)) =
      (Ch07.popGram P (X 0))⁻¹ * (Matrix.of fun i k => ∫ ω, (e 0 ω • X 0 ω) i * (e 0 ω • X 0 ω) k ∂P) *
        (Ch07.popGram P (X 0))⁻¹ := by
    unfold Ch07.asympVarBeta Ch07.scoreCov
    rw [hβ'']
    congr 2
    ext i k
    simp only [Matrix.of_apply]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [PiLp.smul_apply, smul_eq_mul, X, e, Nat.cast_zero]
    ring
  refine ⟨h33.1, fun j hj => ?_⟩
  have hb := h33.2
  rw [hβ''] at hb
  refine hb ?_ j hj
  rw [hVeq]
  exact hCLT

end Hansen_METRICS.Ch14
