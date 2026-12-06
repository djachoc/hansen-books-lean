import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A locally C⁴ map has its cubic Fréchet Taylor
polynomial with a uniform quartic bound in an open ball. This supplies
the quadratic and cubic terms of the normalized smooth statistic. -/
theorem edgeworth_local_cubic_frechet_taylor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiffAt ℝ 4 F 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ z : E, ‖z‖ < r →
      |F z - (F 0 + fderiv ℝ F 0 z +
        iteratedFDeriv ℝ 2 F 0 (fun _ => z)/2 +
        iteratedFDeriv ℝ 3 F 0 (fun _ => z)/6)| ≤ C*‖z‖^4 := by
  obtain ⟨U,hU,hLoc⟩ := hF.contDiffOn (m := 4) le_rfl (by simp)
  let C := ‖iteratedFDeriv ℝ 4 F 0‖+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDer : ∀ᶠ y : E in 𝓝 0, ‖iteratedFDeriv ℝ 4 F y‖ ≤ C := by
    have hh := (hF.continuousAt_iteratedFDeriv (by norm_num : (4 : ℕ∞ω) ≤ 4)).norm
    exact hh.eventually_le_const (by dsimp [C]; linarith)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hDer)
  let B := ball (0 : E) r
  have hB : IsOpen B := isOpen_ball
  have hFB : ContDiffOn ℝ 4 F B := hLoc.mono fun _ hy => (hBall hy).1
  refine ⟨r,C/6,hr,by positivity,?_⟩
  intro z hz
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  let G := F ∘ L
  let S := L ⁻¹' B
  let J := Icc (0 : ℝ) 1
  have hS : IsOpen S := hB.preimage L.continuous
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one
  have hL (t : ℝ) : L t = t • z := rfl
  have hSub : J ⊆ S := by
    intro t ht
    change L t ∈ ball (0 : E) r
    rw [mem_ball,dist_zero_right,hL,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
  have hGS : ContDiffOn ℝ 4 G S := hFB.comp L.contDiff.contDiffOn (fun _ h => h)
  have hWithin (j : ℕ) (hj : (j : ℕ∞ω) ≤ 4) (t : ℝ) (ht : t ∈ J) :
      iteratedDerivWithin j G J t =
        iteratedFDeriv ℝ j F (L t) (fun _ => z) := by
    have ht' : t ∈ S := hSub ht
    have hBt : L t ∈ B := ht'
    rw [iteratedDerivWithin_eq_iteratedDeriv hJ
      ((hGS.contDiffAt (hS.mem_nhds ht')).of_le hj) ht,
      ← iteratedDerivWithin_of_isOpen hS ht',iteratedDerivWithin_eq_iteratedFDerivWithin,
      L.iteratedFDerivWithin_comp_right hFB hB.uniqueDiffOn hS.uniqueDiffOn hBt hj,
      iteratedFDerivWithin_of_isOpen _ hB hBt,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp [hL]
  have hJ₀ : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have hJ₁ : (1 : ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have hBound (t : ℝ) (ht : t ∈ J) :
      ‖iteratedDerivWithin 4 G J t‖ ≤ C*‖z‖^4 := by
    rw [hWithin 4 (by norm_num) t ht]
    have hJt : L t ∈ B := hSub ht
    have hOp := (iteratedFDeriv ℝ 4 F (L t)).le_opNorm (fun _ => z)
    refine hOp.trans ?_
    simp only [Finset.prod_const,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hBall hJt).2) (by positivity)
  have hTaylor := taylor_mean_remainder_bound (n := 3) (f := G) zero_le_one
    (hGS.mono hSub) hJ₁ hBound
  have hEq : taylorWithinEval G 3 J 0 1 = F 0 + fderiv ℝ F 0 z +
      iteratedFDeriv ℝ 2 F 0 (fun _ => z)/2 +
      iteratedFDeriv ℝ 3 F 0 (fun _ => z)/6 := by
    simp only [taylorWithinEval_succ,taylor_within_zero_eval,sub_zero,one_pow,mul_one]
    rw [hWithin 1 (by norm_num) 0 hJ₀,hWithin 2 (by norm_num) 0 hJ₀,
      hWithin 3 (by norm_num) 0 hJ₀]
    simp [G,hL,iteratedFDeriv_one_apply,smul_eq_mul,Nat.factorial]
    ring
  have hG1 : G 1 = F z := by simp [G,hL]
  rw [hEq,hG1,Real.norm_eq_abs] at hTaylor
  convert hTaylor using 1 <;> norm_num <;> ring

end Hansen_PSE.Ch09.SmoothEdgeworth
