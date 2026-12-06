import StatLean.HighDimensionalStatistics.Lasso.DeterministicRate
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

noncomputable section

open Matrix StatLean.HighDimensionalStatistics
open scoped InnerProductSpace

namespace Hansen_METRICS.Ch29

private theorem support_l1_split {d : ℕ} (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x = l1Norm (restrict S x) + l1Norm (restrict Sᶜ x) := by
  rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
  exact (Finset.sum_add_sum_compl S (fun i => |x.ofLp i|)).symm

private theorem support_l1_decrease {d : ℕ} (S : Finset (Fin d))
    (β b : EuclideanSpace ℝ (Fin d)) (hS : ∀ i ∉ S, β.ofLp i = 0) :
    l1Norm β - l1Norm b ≤
      l1Norm (restrict S (b - β)) - l1Norm (restrict Sᶜ (b - β)) := by
  rw [support_l1_split S β, support_l1_split S b]
  simp only [l1Norm_restrict_eq_sum, WithLp.ofLp_sub, Pi.sub_apply]
  have hOuter : (∑ i ∈ Sᶜ, |β.ofLp i|) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hS i (Finset.mem_compl.mp hi)]
  have hOuter' : (∑ i ∈ Sᶜ, |b.ofLp i - β.ofLp i|) = ∑ i ∈ Sᶜ, |b.ofLp i| := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hS i (Finset.mem_compl.mp hi), sub_zero]
  have hInner : (∑ i ∈ S, |β.ofLp i|) ≤
      (∑ i ∈ S, |b.ofLp i|) + ∑ i ∈ S, |b.ofLp i - β.ofLp i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := abs_add_le (b.ofLp i) (β.ofLp i - b.ofLp i)
    rw [add_sub_cancel, abs_sub_comm (β.ofLp i)] at h
    exact h
  linarith

private theorem design_inner_transpose {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (e : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪e, designMap X v⟫_ℝ = ⟪v, designMap Xᵀ e⟫_ℝ := by
  unfold designMap
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint X
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [h]
  calc
    _ = ⟪X.toEuclideanLin.adjoint e, v⟫_ℝ :=
      (LinearMap.adjoint_inner_left (𝕜 := ℝ) _ v e).symm
    _ = _ := real_inner_comm _ _

/-- ECON Theorem 29.3. On the restricted-eigenvalue and score events, each
Lasso minimizer satisfies the prediction, ℓ¹ and ℓ² error inequalities. The
penalty here is the normalized criterion's penalty. -/
theorem lasso_event_bounds {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (β b : EuclideanSpace ℝ (Fin d)) (e : EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin d)) (hS : ∀ i ∉ S, β.ofLp i = 0)
    {κ lam : ℝ} (hn : 0 < n) (hκ : 0 < κ) (hlam : 0 < lam)
    (hRE : RestrictedEigenvalue X S κ 3)
    (hScore : (2 / (n : ℝ)) * linfNorm (designMap Xᵀ e) ≤ lam)
    (hb : IsLassoEstimator X (designMap X β + e) lam b) :
    let Δ := b - β
    let s : ℝ := S.card
    (1 / (n : ℝ)) * ‖designMap X Δ‖ ^ 2 ≤ 9 * lam ^ 2 * s / κ ∧
    l1Norm Δ ≤ 12 * lam * s / κ ∧
    ‖Δ‖ ≤ (3 / κ) * Real.sqrt s * lam := by
  let Δ := b - β
  let u := l1Norm (restrict S Δ)
  let v := l1Norm (restrict Sᶜ Δ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hResid : designMap X β + e - designMap X b = e - designMap X Δ := by
    simp only [Δ, map_sub]
    abel
  have hBasic : (1 / (2 * (n : ℝ))) * ‖designMap X Δ‖ ^ 2 ≤
      (1 / (n : ℝ)) * ⟪e, designMap X Δ⟫_ℝ + lam * (l1Norm β - l1Norm b) := by
    have h := hb β
    unfold lassoObjective at h
    rw [hResid, add_sub_cancel_left, norm_sub_sq_real] at h
    calc
      _ ≤ (1 / (2 * (n : ℝ))) * (2 * ⟪e, designMap X Δ⟫_ℝ) +
          lam * (l1Norm β - l1Norm b) := by linarith only [h]
      _ = _ := by ring
  have hNoise : (1 / (n : ℝ)) * ⟪e, designMap X Δ⟫_ℝ ≤ lam / 2 * l1Norm Δ := by
    rw [design_inner_transpose X e Δ]
    have hscale : (1 / (n : ℝ)) * linfNorm (designMap Xᵀ e) ≤ lam / 2 := by
      have h : 2 * ((1 / (n : ℝ)) * linfNorm (designMap Xᵀ e)) ≤ lam := by
        convert hScore using 1
        ring
      linarith
    calc
      _ ≤ (1 / (n : ℝ)) * |⟪Δ, designMap Xᵀ e⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * (l1Norm Δ * linfNorm (designMap Xᵀ e)) :=
        mul_le_mul_of_nonneg_left (abs_inner_le_l1Norm_mul_linfNorm Δ _) (by positivity)
      _ = ((1 / (n : ℝ)) * linfNorm (designMap Xᵀ e)) * l1Norm Δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (l1Norm_nonneg _)
  have hdec : lam * (l1Norm β - l1Norm b) ≤ lam * (u - v) :=
    mul_le_mul_of_nonneg_left (support_l1_decrease S β b hS) hlam.le
  have hsplit : l1Norm Δ = u + v := support_l1_split S Δ
  have hIneq : (1 / (2 * (n : ℝ))) * ‖designMap X Δ‖ ^ 2 + (lam / 2) * v ≤
      (3 * lam / 2) * u := by rw [hsplit] at hNoise; linarith only [hBasic, hNoise, hdec]
  have hPredNonneg : 0 ≤ (1 / (2 * (n : ℝ))) * ‖designMap X Δ‖ ^ 2 := by positivity
  have hvu : v ≤ 3 * u := by
    apply le_of_not_gt
    intro h
    have ht := mul_lt_mul_of_pos_left h (half_pos hlam)
    linarith only [hIneq, hPredNonneg, ht]
  have hNorm := lasso_l2_rate X β S e (designMap X β + e) lam κ b
    hn hκ hlam hRE hb rfl hS hScore
  let s : ℝ := S.card
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hu : u ≤ Real.sqrt s * ‖Δ‖ := l1Norm_restrict_le_sqrt_card_mul_norm S Δ
  have hu' : u ≤ 3 * lam * s / κ := by
    refine hu.trans ((mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg s)).trans_eq ?_)
    calc
      Real.sqrt s * (3 / κ * Real.sqrt s * lam) =
          3 * lam * (Real.sqrt s * Real.sqrt s) / κ := by ring
      _ = _ := by rw [Real.mul_self_sqrt hs]
  have hP0 : (1 / (n : ℝ)) * ‖designMap X Δ‖ ^ 2 ≤ 3 * lam * u := by
    have hV : 0 ≤ (lam / 2) * v := mul_nonneg (half_pos hlam).le (l1Norm_nonneg _)
    have hEq : (1 / (n : ℝ)) * ‖designMap X Δ‖ ^ 2 =
        2 * ((1 / (2 * (n : ℝ))) * ‖designMap X Δ‖ ^ 2) := by ring
    rw [hEq]
    linarith only [hIneq, hV]
  refine ⟨hP0.trans ((mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 3 * lam)).trans_eq
    (by ring)), ?_, hNorm⟩
  calc
    l1Norm Δ ≤ 4 * u := by rw [hsplit]; linarith
    _ ≤ 4 * (3 * lam * s / κ) := mul_le_mul_of_nonneg_left hu' (by norm_num)
    _ = _ := by ring

end Hansen_METRICS.Ch29
