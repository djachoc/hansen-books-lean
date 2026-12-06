import Hansen_PSE.Ch09.Edgeworth.LocalSlope
import Hansen_PSE.Ch09.Edgeworth.LogWindow

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The n⁻² perturbation of a normalized row sum changes any locally
smooth normalized statistic by at most a constant times n⁻² on the
logarithmic window. -/
theorem edgeworth_normalized_statistic_gaussian_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiffAt ℝ 1 F 0) :
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    let h := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ z w : E,
      ‖w‖ ≤ R n → ‖z-w‖ ≤ ((n : ℝ)⁻¹)^2 →
      |F (h n • z)/(h n) - F (h n • w)/(h n)| ≤ K*((n : ℝ)⁻¹)^2 := by
  intro R h
  obtain ⟨K,S,hS,hL⟩ := hF.exists_lipschitzOnWith
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.1 hS
  have hRate : Tendsto (fun n : ℕ => (1+R n)*h n) atTop (𝓝 0) := by
    have hT := edgeworth_logarithmic_window_rate
      (show (0 : ℝ) ≤ 8 by norm_num) (show 0 < (1/2 : ℝ) by norm_num) 1
    simpa only [R,h,pow_one,div_eq_mul_inv,Real.sqrt_eq_rpow] using hT
  refine ⟨K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),hRate.eventually_lt_const hr] with n hn hRn
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h n := by dsimp [h]; positivity
  have hInv : ((n : ℝ)⁻¹)^2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hN)
  intro z w hw hzw
  have hz : ‖z‖ ≤ 1+R n := by
    have hz' := norm_add_le (z-w) w
    rw [sub_add_cancel] at hz'
    linarith
  have hw' : ‖w‖ ≤ 1+R n := by linarith
  have hMem {a : E} (ha : ‖a‖ ≤ 1+R n) : h n • a ∈ S := by
    apply hSub
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hh.le]
    exact (mul_le_mul_of_nonneg_left ha hh.le).trans_lt (by rwa [mul_comm])
  have h := lipschitzOnWith_iff_norm_sub_le.1 hL (hMem hz) (hMem hw')
  rw [Real.norm_eq_abs,← smul_sub,norm_smul,Real.norm_of_nonneg hh.le] at h
  rw [← sub_div,abs_div,abs_of_nonneg hh.le,div_le_iff₀ hh]
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzw hh.le)
    (by positivity : 0 ≤ (K : ℝ))).trans_eq (by ring))

end Hansen_PSE.Ch09.SmoothEdgeworth
