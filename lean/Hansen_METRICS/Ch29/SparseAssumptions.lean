import StatLean.HighDimensionalStatistics.Lasso.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic

noncomputable section

open Filter Matrix MeasureTheory Set StatLean.HighDimensionalStatistics
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch29

/-- ECON Assumption 29.1. The support of a finite-dimensional coefficient vector. -/
def coefficientSupport {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter fun i => b.ofLp i ≠ 0

/-- ECON Assumption 29.1. The restricted-eigenvalue event is measurable
for a measurable design matrix. -/
theorem measurableSet_restrictedEigenvalue {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} (hX : Measurable X)
    (S : Finset (Fin d)) (κ α : ℝ) :
    MeasurableSet {ω | RestrictedEigenvalue (X ω) S κ α} := by
  have hset : IsClosed {A : Matrix (Fin n) (Fin d) ℝ | RestrictedEigenvalue A S κ α} := by
    rw [show {A : Matrix (Fin n) (Fin d) ℝ | RestrictedEigenvalue A S κ α} =
      ⋂ v : reCone S α, {A | κ * ‖v.val‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖designMap A v.val‖ ^ 2} by
        ext A
        simp [RestrictedEigenvalue]]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    have hc : Continuous (fun A : Matrix (Fin n) (Fin d) ℝ => designMap A v.val) := by
      change Continuous (fun A : Matrix (Fin n) (Fin d) ℝ =>
        WithLp.toLp 2 (fun i => ∑ j, A i j * v.val.ofLp j))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (by fun_prop)
    exact continuous_const.mul (hc.norm.pow 2)
  exact hX hset.measurableSet

/-- ECON Assumption 29.1. The restricted-eigenvalue bound on the support cone
holds with probability approaching one. -/
structure Assumption29_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → ℕ) (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (d n)) ℝ)
    (β : ∀ n, EuclideanSpace ℝ (Fin (d n))) (c : ℝ) : Prop where
  constant_pos : 0 < c
  restricted_eigenvalue_probability :
    Tendsto (fun n => μ.real {ω | RestrictedEigenvalue (X n ω) (coefficientSupport (β n)) (c ^ 2) 3})
      atTop (𝓝 1)

/-- ECON Assumption 29.2. The infimum of the maximum coordinate error after
multiplying the residual coefficient by the normalized design Gram. -/
def approximateSparsityError {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d)) (K : ℕ) : ℝ :=
  let Q := (n : ℝ)⁻¹ • (Xᵀ * X)
  sInf ((fun b : EuclideanSpace ℝ (Fin d) => linfNorm (designMap Q (β - b))) ''
    {b | (coefficientSupport b).card ≤ K})

/-- ECON Assumption 29.2. With probability approaching one, all sparsity
levels have the stated polynomial approximation bound. -/
structure Assumption29_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ → ℕ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (d n)) ℝ)
    (β : ∀ n, EuclideanSpace ℝ (Fin (d n))) : Prop where
  polynomial_approximation :
    ∃ C s : ℝ, 0 ≤ C ∧ 1 < s ∧
      Tendsto (fun n => μ.real {ω | ∀ K : ℕ, 1 ≤ K → K ≤ d n →
        approximateSparsityError (X n ω) (β n) K ≤ C * (K : ℝ) ^ (-s)})
        atTop (𝓝 1)

end Hansen_METRICS.Ch29
