import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Ch15.PositivePartDominance

/-! # ECON Chapter 28: Group James-Stein Shrinkage -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open Hansen_PSE.Ch15
open scoped Matrix ProbabilityTheory BigOperators

noncomputable section

namespace Hansen_METRICS.Ch28

section Marginal

variable {K d : ℕ}

def coordinateBlock (ι : Fin d → Fin K)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => x (ι j))

private lemma gaussian_coordinateBlock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ι : Fin d → Fin K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosSemidef) {X : Ω → EuclideanSpace ℝ (Fin K)}
    (hX : HasLaw X (multivariateGaussian θ V) μ) :
    HasLaw (fun ω => coordinateBlock ι (X ω))
      (multivariateGaussian (coordinateBlock ι θ) (V.submatrix ι ι)) μ := by
  let B : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun i j => if j = ι i then 1 else 0
  have hMap (x : EuclideanSpace ℝ (Fin K)) : matrixToEuclideanCLMRect B x =
      coordinateBlock ι x := by
    apply (WithLp.ext_iff 2).mpr
    rw [ofLp_matrixToEuclideanCLMRect]
    funext i
    change (∑ j, (if j = ι i then (1 : ℝ) else 0) * x j) = x (ι i)
    simp [ite_mul]
  have hLeft (i : Fin d) (j : Fin K) : (B * V) i j = V (ι i) j := by
    change (∑ l, (if l = ι i then (1 : ℝ) else 0) * V l j) = V (ι i) j
    simp [ite_mul]
  have hMat : B * V * Bᵀ = V.submatrix ι ι := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hLeft]
    change (∑ l, V (ι i) l * (if l = ι j then (1 : ℝ) else 0)) = V (ι i) (ι j)
    simp [mul_ite]
  have h := Hansen_PSE.Ch05.theorem_5_15_hasLaw 0 B hV hX
  simpa only [zero_add, hMap, hMat] using h

end Marginal

section Group

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype G] [Nonempty G]

/-- ECON Theorem 28.15.
Under the separable block inverse-covariance weight, the group positive-part
James-Stein estimator has risk equal to the sum of the block risks and
strictly below the dimension of the full Gaussian mean. -/
theorem theorem_28_15 {K : ℕ} (d : G → ℕ) (partition : (Σ g, Fin (d g)) ≃ Fin K)
    (hDim : ∀ g, 3 ≤ d g) {θ : EuclideanSpace ℝ (Fin K)}
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    {X : Ω → EuclideanSpace ℝ (Fin K)} (hX : HasLaw X (multivariateGaussian θ V) μ) :
    let ι := fun (g : G) (j : Fin (d g)) => partition ⟨g, j⟩
    let Vg := fun g => V.submatrix (ι g) (ι g)
    let θg := fun g => coordinateBlock (ι g) θ
    let Xg := fun g ω => coordinateBlock (ι g) (X ω)
    let grouped := fun g ω => jsPlus (Vg g) (Xg g ω)
    let loss := fun (estimate : (g : G) → Ω → EuclideanSpace ℝ (Fin (d g))) ω =>
      ∑ g, wloss (Vg g) (θg g) (estimate g ω)
    (∫ ω, loss grouped ω ∂μ) = ∑ g, mse μ (Vg g) (θg g) (grouped g) ∧
    (∫ ω, loss Xg ω ∂μ) = (K : ℝ) ∧
    (∫ ω, loss grouped ω ∂μ) < ∫ ω, loss Xg ω ∂μ := by
  classical
  intro ι Vg θg Xg grouped loss
  have hInject (g : G) : Function.Injective (ι g) := by
    intro i j hij
    have he := partition.injective hij
    cases he
    rfl
  have hVg (g : G) : (Vg g).PosDef := hV.submatrix (hInject g)
  have hXg (g : G) : HasLaw (Xg g) (multivariateGaussian (θg g) (Vg g)) μ :=
    gaussian_coordinateBlock (ι g) hV.posSemidef hX
  have hInit (g : G) := Assumption15_1.of_hasLaw_multivariateGaussian (hVg g) (hXg g)
  have hBase (g : G) : mse μ (Vg g) (θg g) (Xg g) = (d g : ℝ) := theorem_15_1 (hInit g)
  have hBaseInt (g : G) : Integrable (fun ω => wloss (Vg g) (θg g) (Xg g ω)) μ :=
    (result_15_2_weighted_bias_variance (hVg g) (θg g) (hInit g).memLp).1
  have hPlusInt (g : G) : Integrable
      (fun x => wloss (Vg g) (θg g) (jsPlus (Vg g) x))
      (multivariateGaussian (θg g) (Vg g)) := (theorem_15_6 (hDim g) (hVg g) (θg g)).1
  have hGroupInt (g : G) : Integrable (fun ω => wloss (Vg g) (θg g) (grouped g ω)) μ := by
    have hInt := hPlusInt g
    rw [← (hXg g).map_eq] at hInt
    exact hInt.comp_aemeasurable (hXg g).aemeasurable
  have hGroup (g : G) : mse μ (Vg g) (θg g) (grouped g) < (d g : ℝ) := by
    have hK : (3 : ℝ) ≤ d g := by exact_mod_cast hDim g
    have hJS := (theorem_15_3 (hDim g) (hVg g) (θg g) ((d g : ℝ) - 2)).2.2.1
      ⟨by linarith, by linarith⟩
    have hPlus := (theorem_15_6 (hDim g) (hVg g) (θg g)).2.2
    unfold mse
    change ∫ ω, (fun x => wloss (Vg g) (θg g) (jsPlus (Vg g) x)) (Xg g ω) ∂μ < _
    rw [← integral_map (f := fun x => wloss (Vg g) (θg g) (jsPlus (Vg g) x))
      (hXg g).aemeasurable, (hXg g).map_eq]
    · exact hPlus.trans hJS
    · rw [(hXg g).map_eq]
      exact (hPlusInt g).aestronglyMeasurable
  have hTotal : (∑ g, (d g : ℝ)) = (K : ℝ) := by
    have h := Fintype.card_congr partition
    rw [Fintype.card_sigma, Fintype.card_fin] at h
    simp_rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hLoss (estimate : (g : G) → Ω → EuclideanSpace ℝ (Fin (d g)))
      (hInt : ∀ g, Integrable (fun ω => wloss (Vg g) (θg g) (estimate g ω)) μ) :
      (∫ ω, loss estimate ω ∂μ) = ∑ g, mse μ (Vg g) (θg g) (estimate g) :=
    integral_finsetSum _ (fun g _ => hInt g)
  have hGrouped := hLoss grouped hGroupInt
  have hUnshrunk := hLoss Xg hBaseInt
  simp_rw [hBase] at hUnshrunk
  rw [hTotal] at hUnshrunk
  refine ⟨hGrouped, hUnshrunk, ?_⟩
  rw [hGrouped, hUnshrunk, ← hTotal]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hGroup g)

end Group

end Hansen_METRICS.Ch28
