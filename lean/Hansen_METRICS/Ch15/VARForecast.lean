import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # ECON Chapter 15: Multi-Step Vector Autoregression Forecasts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
namespace Hansen_METRICS.Ch15

/-- The companion operator maps a stacked vector of observations to the
autoregression in the first block and shifts the remaining blocks down. -/
def varCompanion {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) : (Fin (p + 1) → E) →ₗ[ℝ] (Fin (p + 1) → E) where
  toFun v := Fin.cons (∑ i, A i (v i)) (fun j : Fin p => v j.castSucc)
  map_add' v w := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Finset.sum_add_distrib]
    · rfl
  map_smul' c v := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Finset.smul_sum]
    · rfl

/-- The coefficient of the lag-`j` observation in the horizon-`h` forecast. -/
def varForecastCoefficient {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) (h : ℕ) (j : Fin (p + 1)) : E →ₗ[ℝ] E :=
  (LinearMap.proj 0).comp (((varCompanion A) ^ h).comp (LinearMap.single ℝ (fun _ => E) j))

/-- The causal response at horizon `h` to a unit innovation in the first block. -/
def varImpulseResponse {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) (h : ℕ) : E →ₗ[ℝ] E :=
  varForecastCoefficient A h 0

private lemma var_iteration {D : Type*} [AddCommMonoid D] [Module ℝ D]
    (F : D →ₗ[ℝ] D) (Z W : ℤ → D) (heq : ∀ t : ℤ, Z (t + 1) = F (Z t) + W (t + 1))
    (t : ℤ) (h : ℕ) :
    Z (t + (h : ℤ)) = (F ^ h) (Z t) +
      ∑ j ∈ Finset.range h, (F ^ j) (W (t + (h : ℤ) - (j : ℤ))) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hclock : t + ((h + 1 : ℕ) : ℤ) = (t + (h : ℤ)) + 1 := by push_cast; ring
    have hShift (j : ℕ) : t + ((h + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = t + (h : ℤ) - (j : ℤ) := by
      push_cast
      ring
    rw [hclock, heq, ih, map_add, map_sum, ← hclock, Finset.sum_range_succ']
    simp_rw [pow_succ', Module.End.mul_apply, hShift]
    simp [add_assoc]

private lemma var_companion_advance {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) (a : E) (Y e : ℤ → E)
    (hVar : ∀ t : ℤ, Y (t + 1) = a + (∑ i : Fin (p + 1), A i (Y (t - (i : ℤ)))) + e (t + 1)) :
    let Z := fun (t : ℤ) (i : Fin (p + 1)) => Y (t - (i : ℤ))
    let W := fun t => LinearMap.single ℝ (fun _ : Fin (p + 1) => E) 0 (a + e t)
    ∀ t, Z (t + 1) = varCompanion A (Z t) + W (t + 1) := by
  intro Z W t
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [Z, W, varCompanion, LinearMap.single_apply, Pi.single_eq_same, add_comm, add_left_comm, add_assoc]
      using hVar t
  · simp [Z, W, varCompanion, LinearMap.single_apply, Fin.succ_ne_zero]

set_option maxHeartbeats 500000 in
private lemma forecast_var_identity {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) (a : E) (Y e : ℤ → E)
    (hVar : ∀ t : ℤ, Y (t + 1) = a + (∑ i : Fin (p + 1), A i (Y (t - (i : ℤ)))) + e (t + 1))
    (t : ℤ) (h : ℕ) :
    let Θ := varImpulseResponse A
    let B := varForecastCoefficient A h
    let b := ∑ j ∈ Finset.range h, Θ j a
    let u := ∑ j ∈ Finset.range h, Θ j (e (t + (h : ℤ) - (j : ℤ)))
    Y (t + (h : ℤ)) = b + (∑ i : Fin (p + 1), B i (Y (t - (i : ℤ)))) + u ∧ B 0 = Θ h := by
  intro Θ B b u
  refine ⟨?_, rfl⟩
  let Z := fun (t : ℤ) (i : Fin (p + 1)) => Y (t - (i : ℤ))
  let W := fun t => LinearMap.single ℝ (fun _ : Fin (p + 1) => E) 0 (a + e t)
  have h := var_iteration (varCompanion A) Z W (var_companion_advance A a Y e hVar) t h
  have hProj := congrArg (LinearMap.proj 0 : (Fin (p + 1) → E) →ₗ[ℝ] E) h
  have hZ : Z t = ∑ j : Fin (p + 1), LinearMap.single ℝ (fun _ => E) j (Y (t - (j : ℤ))) := by
    exact (LinearMap.sum_single_apply (fun _ : Fin (p + 1) => E) (Z t)).symm
  rw [map_add, map_sum, hZ, map_sum, map_sum] at hProj
  simp only [Z, W, LinearMap.proj_apply, Fin.val_zero, Nat.cast_zero, sub_zero, map_add, Finset.sum_add_distrib] at hProj
  rw [hProj]
  simp only [Θ, B, b, u, varImpulseResponse, varForecastCoefficient, LinearMap.comp_apply, LinearMap.proj_apply]
  ac_rfl

private lemma apply_finite_vec {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin m → ℝ) (i : Fin m) : L v i = ∑ j, L (Pi.single j (1 : ℝ)) i * v j := by
  have hVec : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L v i = L (∑ j, v j • Pi.single j (1 : ℝ)) i := congrArg (fun x => L x i) hVec
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma forecast_component_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {f : Ω → Fin m → ℝ}
    (hf : ∀ j, MemLp (fun ω => f ω j) 2 P) (i : Fin m) :
    MemLp (fun ω => L (f ω) i) 2 P := by
  have hEq : (fun ω => L (f ω) i) = fun ω => ∑ j, L (Pi.single j (1 : ℝ)) i * f ω j :=
    funext fun ω => apply_finite_vec L (f ω) i
  rw [hEq]
  exact memLp_finsetSum _ fun j _ => (hf j).const_mul _

private lemma forecast_component_cross {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {f : Ω → Fin m → ℝ} {z : Ω → ℝ}
    (hf : ∀ j, MemLp (fun ω => f ω j) 2 P) (hz : MemLp z 2 P)
    (hCross : ∀ j, (∫ ω, f ω j * z ω ∂P) = 0) (i : Fin m) :
    (∫ ω, L (f ω) i * z ω ∂P) = 0 := by
  have hEq (ω : Ω) : L (f ω) i = ∑ j, L (Pi.single j (1 : ℝ)) i * f ω j :=
    apply_finite_vec L (f ω) i
  have hI (j : Fin m) : Integrable (fun ω => L (Pi.single j (1 : ℝ)) i * (f ω j * z ω)) P :=
    ((hf j).integrable_mul hz).const_mul _
  simp_rw [hEq, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => hI j)]
  simp only [integral_const_mul, hCross, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 750000 in
/-- ECON Theorem 15.12.
The multi-step predictive VAR has a finite future-innovation moving-average
error that is orthogonal to the intercept and the past. Its current-outcome
coefficient is the horizon-specific impulse response. -/
theorem theorem_15_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m p : ℕ} (A : Fin (p + 1) → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (a : Fin m → ℝ)
    (Y e : ℤ → Ω → Fin m → ℝ)
    (hVar : ∀ t : ℤ, Y (t + 1) =ᵐ[P] fun ω =>
      a + (∑ i : Fin (p + 1), A i (Y (t - (i : ℤ)) ω)) + e (t + 1) ω)
    (hY : ∀ t i, MemLp (fun ω => Y t ω i) 2 P) (he : ∀ t i, MemLp (fun ω => e t ω i) 2 P)
    (hZero : ∀ t i, (∫ ω, e t ω i ∂P) = 0)
    (hPast : ∀ s t : ℤ, s < t → ∀ i j, (∫ ω, e t ω i * Y s ω j ∂P) = 0)
    (t : ℤ) (h : ℕ) :
    let Θ := varImpulseResponse A
    let B := varForecastCoefficient A h
    let b := ∑ j ∈ Finset.range h, Θ j a
    let u := fun ω => ∑ j ∈ Finset.range h, Θ j (e (t + (h : ℤ) - (j : ℤ)) ω)
    (Y (t + (h : ℤ)) =ᵐ[P] fun ω => b + (∑ j : Fin (p + 1), B j (Y (t - (j : ℤ)) ω)) + u ω) ∧
    B 0 = Θ h ∧
    (∀ i, (∫ ω, u ω i ∂P) = 0) ∧
    (∀ s ≤ t, ∀ i j, (∫ ω, u ω i * Y s ω j ∂P) = 0) := by
  intro Θ B b u
  have hErrCross (i : Fin m) (z : Ω → ℝ) (hz : MemLp z 2 P)
      (hOrth : ∀ k < h, ∀ j, (∫ ω, e (t + (h : ℤ) - (k : ℤ)) ω j * z ω ∂P) = 0) :
      (∫ ω, u ω i * z ω ∂P) = 0 := by
    have hInt (k : ℕ) : Integrable (fun ω => Θ k (e (t + (h : ℤ) - (k : ℤ)) ω) i * z ω) P :=
      (forecast_component_memLp (Θ k) (he _) i).integrable_mul hz
    simp_rw [u, Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => hInt k]
    exact Finset.sum_eq_zero fun k hk => forecast_component_cross (Θ k) (he _) hz
      (hOrth k (Finset.mem_range.mp hk)) i
  refine ⟨?_, rfl, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hVar] with ω hω
    exact (forecast_var_identity A a (fun s => Y s ω) (fun s => e s ω) hω t h).1
  · intro i
    have h' := hErrCross i (fun _ => 1) (memLp_const 1) (fun k _ j => by simp only [mul_one, hZero])
    simpa only [mul_one] using h'
  · intro s hs i j
    apply hErrCross i _ (hY s j)
    intro k hk l
    have hK : (k : ℤ) < (h : ℤ) := by exact_mod_cast hk
    exact hPast s _ (by omega) l j

/-- ECON Theorem 15.12.
Block structure of companion powers applied to a first-block impulse. -/
theorem theorem_15_12_companion_power_single {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) (h : ℕ) (x : E) (i : Fin (p + 1)) :
    ((varCompanion A ^ h) (LinearMap.single ℝ (fun _ : Fin (p + 1) => E) 0 x)) i =
      if (i : ℕ) ≤ h then varImpulseResponse A (h - i) x else 0 := by
  induction h generalizing i with
  | zero =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [varImpulseResponse, varForecastCoefficient]
    · simp [LinearMap.single_apply, Fin.succ_ne_zero]
  | succ h ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero]
      rfl
    · rw [pow_succ', Module.End.mul_apply]
      change ((varCompanion A ^ h) (LinearMap.single ℝ (fun _ : Fin (p + 1) => E) 0 x))
        j.castSucc = _
      rw [ih j.castSucc]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hj : (j : ℕ) ≤ h
      · rw [ite_eq_left hj, ite_eq_left (by omega)]
        congr 2
        omega
      · rw [ite_eq_right hj, ite_eq_right (by omega)]

/-- ECON Theorem 15.12.
The companion impulse responses `Θ_h = J F^h J'` used for `B₁ = Θ_h` satisfy the Wold
recursion of Theorem 15.5: `Θ₀ = I` and `Θ_{h+1} = Σ_{ℓ=1}^{min(h+1,p+1)} A_ℓ Θ_{h+1-ℓ}`
(here `A j` is the lag-`j+1` coefficient). -/
theorem theorem_15_12_impulse_recursion {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (A : Fin (p + 1) → E →ₗ[ℝ] E) :
    varImpulseResponse A 0 = LinearMap.id ∧
    ∀ h : ℕ, varImpulseResponse A (h + 1) =
      ∑ j : Fin (p + 1), if (j : ℕ) ≤ h then A j ∘ₗ varImpulseResponse A (h - j) else 0 := by
  refine ⟨?_, fun h => ?_⟩
  · apply LinearMap.ext
    intro x
    simp [varImpulseResponse, varForecastCoefficient]
  · apply LinearMap.ext
    intro x
    have h1 : varImpulseResponse A (h + 1) x =
        ((varCompanion A ^ (h + 1)) (LinearMap.single ℝ (fun _ : Fin (p + 1) => E) 0 x)) 0 := rfl
    rw [h1, pow_succ', Module.End.mul_apply]
    change (∑ j, A j (((varCompanion A ^ h)
      (LinearMap.single ℝ (fun _ : Fin (p + 1) => E) 0 x)) j)) = _
    simp only [theorem_15_12_companion_power_single]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

end Hansen_METRICS.Ch15
