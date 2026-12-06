import Hansen_METRICS.Ch16.GrangerMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Function
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal RealInnerProductSpace

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

private def grangerShiftEquiv (m : ℕ) (a : ℤ) : (ℤ → Fin m → ℝ) ≃ᵐ (ℤ → Fin m → ℝ) where
  toFun x t := x (t+a)
  invFun x t := x (t-a)
  left_inv x := funext fun t => congrArg x (by omega)
  right_inv x := funext fun t => congrArg x (by omega)
  measurable_toFun := Measurable.of_eval fun t => measurable_pi_apply (t+a)
  measurable_invFun := Measurable.of_eval fun t => measurable_pi_apply (t-a)

private theorem granger_shift_measure_preserving {ν : Measure (ℤ → Fin m → ℝ)}
    (hs : MeasurePreserving seriesTimeShift ν ν) (a : ℤ) :
    MeasurePreserving (grangerShiftEquiv m a) ν ν := by
  have hOne : MeasurePreserving (grangerShiftEquiv m 1) ν ν := hs
  have hMul (a b : ℤ) : (grangerShiftEquiv m (a+b) : _ → _) =
      (grangerShiftEquiv m a) ∘ (grangerShiftEquiv m b) := by
    funext x t
    change x (t+(a+b)) = x ((t+a)+b)
    rw [Int.add_assoc]
  have hNat (n : ℕ) : MeasurePreserving (grangerShiftEquiv m (n : ℤ)) ν ν := by
    induction n with
    | zero =>
      have heq : (grangerShiftEquiv m 0 : (ℤ → Fin m → ℝ) → _) = id := by
        funext x t
        change x (t+0) = x t
        rw [add_zero]
      rw [Nat.cast_zero, heq]
      exact MeasurePreserving.id ν
    | succ n ih =>
      rw [Nat.cast_succ, hMul]
      exact ih.comp hOne
  cases a with
  | ofNat a => exact hNat a
  | negSucc a =>
    have heq : (grangerShiftEquiv m (Int.negSucc a) : _ → _) =
        (grangerShiftEquiv m ((a+1 : ℕ) : ℤ)).symm := by
      funext x t
      change x (t + Int.negSucc a) = x (t - ((a+1 : ℕ) : ℤ))
      congr 1
    rw [heq]
    exact MeasurePreserving.symm _ (hNat (a+1))

/-- ECON Theorem 16.18. A shift-invariant path law gives the finite-dimensional stationarity used
by the square-integrable representation, for any modification of the paths. -/
theorem granger_path_to_finite [IsProbabilityMeasure P]
    (U : ℤ → TimeSeriesL2 P m) (Z : VectorSeries Ω m)
    (hU : ∀ t, U t =ᵐ[P] Z t)
    (hStat : MeasurePreserving seriesTimeShift (timeSeriesLaw P Z) (timeSeriesLaw P Z)) :
    StrictStationaryL2 U := by
  intro k times a
  let path (ω : Ω) (t : ℤ) := (Z t ω).ofLp
  have hPath : AEMeasurable path P := by
    apply AEMeasurable.of_eval
    intro t
    have ht := (Lp.aestronglyMeasurable (U t)).aemeasurable.congr (hU t)
    apply AEMeasurable.of_eval
    intro j
    exact (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) j).continuous.measurable
      |>.comp_aemeasurable ht
  let read (x : ℤ → Fin m → ℝ) (i : Fin k) := x (times i)
  have hRead : Measurable read := Measurable.of_eval fun i => measurable_pi_apply (times i)
  have hP (b : ℤ) : P.map (fun ω (i : Fin k) => (U (times i+b) ω).ofLp) =
      ((P.map path).map (grangerShiftEquiv m b)).map read := by
    rw [hRead.aemeasurable.map_map_of_aemeasurable
      (grangerShiftEquiv m b).measurable.aemeasurable,
      (hRead.comp (grangerShiftEquiv m b).measurable).aemeasurable.map_map_of_aemeasurable]
    · apply Measure.map_congr
      filter_upwards [ae_all_iff.mpr fun i : Fin k => hU (times i+b)] with ω hw
      funext i
      exact congrArg WithLp.ofLp (hw i)
    · exact hPath
  have hM b : (P.map path).map (grangerShiftEquiv m b) = P.map path :=
    (granger_shift_measure_preserving hStat b).map_eq
  rw [hP a, hM a]
  have h0 := hP 0
  simpa only [Int.add_zero, hM 0] using h0.symm

theorem granger_stationary_mean [IsProbabilityMeasure P] (U : ℤ → TimeSeriesL2 P m)
    (h : StrictStationaryL2 U) (t : ℤ) :
    (∫ ω, U t ω ∂P) = ∫ ω, U 0 ω ∂P :=
  (stationary_L2_identDistrib U h t).integral_eq

theorem granger_stationary_norm [IsProbabilityMeasure P] (U : ℤ → TimeSeriesL2 P m)
    (h : StrictStationaryL2 U) (t : ℤ) : ‖U t‖ = ‖U 0‖ := by
  simp only [Lp.norm_def, (stationary_L2_identDistrib U h t).eLpNorm_eq]

theorem granger_stationary_affine [IsProbabilityMeasure P]
    (U : ℤ → TimeSeriesL2 P m) (hU : StrictStationaryL2 U)
    (A : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (V : ℤ → TimeSeriesL2 P m)
    (hV : ∀ t, V t = woldApply A (U t) + constantTimeSeriesL2 P c) :
    StrictStationaryL2 V := by
  apply granger_path_to_finite V (fun t ω => V t ω) (fun _ => EventuallyEq.rfl)
  apply granger_affine_path_stationary U hU _ A c
  intro t
  rw [hV t]
  filter_upwards [Lp.coeFn_add (woldApply A (U t)) (constantTimeSeriesL2 P c),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp (U t),
    (memLp_const (μ := P) (p := 2) c).coeFn_toLp] with ω h₁ h₂ h₃
  exact h₁.trans (congrArg₂ (·+·) h₂ h₃)

theorem granger_stationary_crossMoment (U : ℤ → TimeSeriesL2 P m)
    (h : StrictStationaryL2 U) (t s a : ℤ) :
    innovationCrossMoment (U (t+a)) (U (s+a)) = innovationCrossMoment (U t) (U s) := by
  let times : Fin 2 → ℤ := ![t,s]
  let f (x : Fin 2 → Fin m → ℝ) (i j : Fin m) := x 0 i * x 1 j
  have hm (b : ℤ) : AEMeasurable (fun ω (i : Fin 2) => (U (times i+b) ω).ofLp) P := by
    apply AEMeasurable.of_eval
    intro i
    apply AEMeasurable.of_eval
    intro j
    exact ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) j).continuous.measurable
      |>.comp_aemeasurable (Lp.aestronglyMeasurable (U (times i+b))).aemeasurable)
  ext i j
  have hf : Measurable (fun x => f x i j) := by
    have h₁ : Measurable (fun x : Fin 2 → Fin m → ℝ => x 0 i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 2))
    have h₂ : Measurable (fun x : Fin 2 → Fin m → ℝ => x 1 j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply (1 : Fin 2))
    exact h₁.mul h₂
  have heq := congrArg (fun ν : Measure (Fin 2 → Fin m → ℝ) => ∫ x, f x i j ∂ν) (h times a)
  rw [integral_map (hm a) hf.aestronglyMeasurable,
    integral_map (by simpa only [Int.add_zero] using hm 0) hf.aestronglyMeasurable] at heq
  simpa only [innovationCrossMoment, f, times, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.of_apply] using heq

end Hansen_METRICS.Ch16
