import Hansen_PSE.Ch09.Edgeworth.GaussianDiskSmoothing
import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope
import Hansen_PSE.Ch09.Edgeworth.FourierTailBounds

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The bandwidth used to smooth the normalized Edgeworth sum. -/
def edgeworthSmoothingBandwidth (n : ℕ) : ℝ := ((n : ℝ)^3)⁻¹

private theorem edgeworth_smoothing_bandwidth_rate :
    Tendsto (fun n : ℕ => (n : ℝ)*(edgeworthSmoothingBandwidth n)^2) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n : ℕ => (n : ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ)^5)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hPow
  refine hInv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold edgeworthSmoothingBandwidth
  field_simp [hN]

set_option backward.isDefEq.respectTransparency false in
/-- PSE Theorem 9.11. The residual of the Gaussian-smoothed power and
the unsmoothed two-term comparator is dominated on all complex disks by
one integrable envelope with integrated o(n⁻¹) error. Here the three
frequency bands are expressed in the original characteristic convention. -/
theorem edgeworth_smoothed_disk_three_band_envelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a d ρ K : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hK : 0 ≤ K)
    (φ Ψ : ℕ → E → E → ℂ → ℂ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hLow : ∀ᶠ n : ℕ in atTop, ∀ t v : E,
      ‖t‖ ≤ Real.sqrt ((4/a)*Real.log ((n : ℝ)+1)) → ‖v‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 → (n : ℝ)*‖φ n t v z-Ψ n t v z‖ ≤
        ε n * ((1+‖t‖)^9*Real.exp (-a*‖t‖^2)))
    (hMid : ∀ᶠ n : ℕ in atTop, ∀ t v : E,
      Real.sqrt ((4/a)*Real.log ((n : ℝ)+1)) ≤ ‖t‖ → ‖t‖ ≤ d*Real.sqrt (n : ℝ) →
      ‖v‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ n t v z‖ ≤ Real.exp (-a*‖t‖^2))
    (hHigh : ∀ᶠ n : ℕ in atTop, ∀ t v : E, d*Real.sqrt (n : ℝ) ≤ ‖t‖ →
      ‖v‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ n t v z‖ ≤ ρ^n)
    (hComp : ∀ n : ℕ, 0 < n → ∀ t v : E, ‖v‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖Ψ n t v z‖ ≤ K*((1+‖t‖)^6*Real.exp (-a*‖t‖^2))) :
    ∃ G : ℕ → E → ℝ, (∀ n, Integrable (G n) (volume : Measure E)) ∧ (∀ n t, 0 ≤ G n t) ∧
      Tendsto (fun n : ℕ => (n : ℝ)*∫ t, G n t) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t v : E, ‖v‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖φ n t v z * edgeworthGaussianDiskSmoothing (edgeworthSmoothingBandwidth n) t v z -
          Ψ n t v z‖ ≤ G n t := by
  let U := Real.exp (3/2)
  let P := fun t : E => (1+‖t‖)^9*Real.exp (-a*‖t‖^2)
  let r := fun n : ℕ => Real.sqrt ((4/a)*Real.log ((n : ℝ)+1))
  let S := fun n : ℕ => {t : E | r n ≤ ‖t‖}
  let H := fun (n : ℕ) (t : E) => ρ^n *
    Real.exp (-(1/4)*(edgeworthSmoothingBandwidth n)^2*‖t‖^2)
  let η := fun n : ℕ => U*|ε n|+K*(2+U)*((n : ℝ)*(edgeworthSmoothingBandwidth n)^2)
  let G := fun (n : ℕ) (t : E) => if n=0 then 0 else
    η n/(n : ℝ)*P t + (U+K)*(S n).indicator P t + U*H n t
  have hU : 0 ≤ U := Real.exp_nonneg _
  have hP₀ (t : E) : 0 ≤ P t := by dsimp [P]; positivity
  have hP : Integrable P (volume : Measure E) :=
    edgeworth_integrable_polynomial_gaussian_radial (μ := (volume : Measure E)) ha 9
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const continuous_norm.measurable
  have hH (n : ℕ) (hn : 0 < n) : Integrable (H n) (volume : Measure E) := by
    have hb : 0 < (1/4)*(edgeworthSmoothingBandwidth n)^2 := by
      have hN : 0 < (n : ℝ) := Nat.cast_pos.2 hn
      unfold edgeworthSmoothingBandwidth
      positivity
    have h := edgeworth_integrable_polynomial_gaussian_radial (E := E) (μ := volume) hb 0
    simp only [pow_zero, one_mul, neg_mul] at h
    simpa only [H,neg_mul] using h.const_mul (ρ^n)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, abs_zero, mul_zero, add_zero] using
      (hε.abs.const_mul U).add (edgeworth_smoothing_bandwidth_rate.const_mul (K*(2+U)))
  have hη₀ (n : ℕ) : 0 ≤ η n := by dsimp [η]; positivity
  refine ⟨G,?_,?_,?_,?_⟩
  · intro n
    by_cases hn : n=0
    · simp [G,hn]
    · have hEq : G n = ((fun x => η n/(n : ℝ)*P x) +
          (fun x => (U+K)*(S n).indicator P x)) + fun x => U*H n x := by
        funext t
        simp [G,hn]
      rw [hEq]
      exact ((hP.const_mul (η n/(n : ℝ))).add
        ((hP.indicator (hS n)).const_mul (U+K))).add
          ((hH n (Nat.pos_of_ne_zero hn)).const_mul U)
  · intro n t
    by_cases hn : n=0
    · simp [G,hn]
    · have hSP : 0 ≤ (S n).indicator P t := indicator_nonneg (fun t _ => hP₀ t) _
      simp only [G,ite_eq_right hn]
      exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg (hη₀ n) (Nat.cast_nonneg _)) (hP₀ t))
        (mul_nonneg (add_nonneg hU hK) hSP)) (mul_nonneg hU (by dsimp [H]; positivity))
  · have hL : Tendsto (fun n : ℕ => η n*∫ t, P t) atTop (𝓝 0) := by
      simpa only [zero_mul] using hη.mul_const (∫ t, P t)
    have hM₁ : Tendsto (fun n : ℕ => (n : ℝ)*∫ t in S n, P t) atTop (𝓝 0) :=
      edgeworth_polynomial_gaussian_tail_rate ha 9
    have hM : Tendsto (fun n : ℕ => (U+K)*((n : ℝ)*∫ t in S n, P t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hM₁.const_mul (U+K)
    have hHigh₁ : Tendsto (fun n : ℕ => (n : ℝ)*∫ t, H n t) atTop (𝓝 0) := by
      simpa only [H,edgeworthSmoothingBandwidth,pow_zero,one_mul] using
        edgeworth_gaussian_smoothed_cramer_envelope_rate (E := E) (μ := volume) (a := 1/4) hρ hρ₁ 0 3
    have hHi : Tendsto (fun n : ℕ => U*((n : ℝ)*∫ t, H n t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hHigh₁.const_mul U
    have hSum := (hL.add hM).add hHi
    apply (show Tendsto (fun n : ℕ => η n*(∫ t, P t)+(U+K)*((n : ℝ)*∫ t in S n, P t)+
          U*((n : ℝ)*∫ t, H n t)) atTop (𝓝 0) by simpa only [add_zero] using hSum).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h₁ := hP.const_mul (η n/(n : ℝ))
    have h₂ := (hP.indicator (hS n)).const_mul (U+K)
    have h₃ := (hH n hn).const_mul U
    have hsplit := integral_add (h₁.add h₂) h₃
    simp only [Pi.add_apply] at hsplit
    simp only [G,ite_eq_right hn.ne']
    rw [hsplit, integral_add h₁ h₂]
    simp only [integral_const_mul, integral_indicator (hS n)]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℕ),hLow,hMid,hHigh] with n hn hlow hmid hhigh
    intro t v hv z hz
    let σ := edgeworthSmoothingBandwidth n
    let W := edgeworthGaussianDiskSmoothing σ t v z
    let ψ := Ψ n t v z
    let ϕ := φ n t v z
    let L := 1+‖t‖
    have hL₁ : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
    have hN : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have hσ : 0 ≤ σ := inv_nonneg.2 (by positivity)
    have hσ₁ : σ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN₁)
    have hGauss := edgeworth_gaussian_smoothing_complex_disk_bounds hσ hσ₁ t v hv hz
    have hW : ‖W‖ ≤ U := hGauss.1.trans (mul_le_of_le_one_right hU
      (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))))
    have hψ : ‖ψ‖ ≤ K*(L^6*Real.exp (-a*‖t‖^2)) := hComp n hn t v hv z hz
    have hψP : ‖ψ‖ ≤ K*P t := hψ.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hL₁ (by decide)) (Real.exp_nonneg _)) hK)
    have hGhi₀ : 0 ≤ U*H n t := mul_nonneg hU (by dsimp [H]; positivity)
    have hGlo₀ : 0 ≤ η n/(n : ℝ)*P t := mul_nonneg (div_nonneg (hη₀ n) hN.le) (hP₀ _)
    have hGmid₀ : 0 ≤ (U+K)*(S n).indicator P t :=
      mul_nonneg (add_nonneg hU hK) (indicator_nonneg (fun t _ => hP₀ t) _)
    change ‖ϕ*W-ψ‖ ≤ G n t
    simp only [G,ite_eq_right hn.ne']
    by_cases ht : ‖t‖ ≤ r n
    · have hUp : ‖ϕ-ψ‖ ≤ (|ε n|/(n : ℝ))*P t := by
        apply le_of_mul_le_mul_left _ hN
        calc
          _ ≤ ε n * P t := hlow t v ht hv z hz
          _ ≤ |ε n| * P t := mul_le_mul_of_nonneg_right (le_abs_self _) (hP₀ _)
          _ = _ := by field_simp [hN.ne']
      have hΨW : ‖ψ*(W-1)‖ ≤ K*(2+U)*σ^2*P t := by
        rw [norm_mul]
        refine (mul_le_mul hψ hGauss.2 (norm_nonneg _) (by positivity)).trans ?_
        have hp : L^6*L^2 ≤ L^9 := by rw [← pow_add]; exact pow_le_pow_right₀ hL₁ (by decide)
        have hCoeff : 0 ≤ K*(2+U)*σ^2*Real.exp (-a*‖t‖^2) := by positivity
        have he := mul_le_mul_of_nonneg_left hp hCoeff
        convert he using 1 <;> dsimp only [P,L,U,σ] <;> ring
      rw [show ϕ*W-ψ = (ϕ-ψ)*W+ψ*(W-1) by ring]
      calc
        _ ≤ ‖(ϕ-ψ)*W‖+‖ψ*(W-1)‖ := norm_add_le _ _
        _ ≤ (|ε n|/(n : ℝ))*P t*U+K*(2+U)*σ^2*P t := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hUp hW (norm_nonneg _) (by positivity)) hΨW
        _ = η n/(n : ℝ)*P t := by dsimp [η,σ]; field_simp [hN.ne']
        _ ≤ _ := (le_add_of_nonneg_right hGmid₀).trans (le_add_of_nonneg_right hGhi₀)
    · have ht' : r n ≤ ‖t‖ := le_of_lt (lt_of_not_ge ht)
      have hSval : (S n).indicator P t = P t := indicator_of_mem (show t ∈ S n from ht') P
      rw [hSval]
      have hTr : ‖ϕ*W-ψ‖ ≤ ‖ϕ‖*‖W‖+‖ψ‖ := by rw [← norm_mul]; exact norm_sub_le _ _
      by_cases hmed : ‖t‖ ≤ d*Real.sqrt (n : ℝ)
      · have hϕ : ‖ϕ‖ ≤ P t := (hmid t v ht' hmed hv z hz).trans
          (le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ hL₁))
        refine (hTr.trans (add_le_add (mul_le_mul hϕ hW (norm_nonneg _) (hP₀ _)) hψP)).trans ?_
        rw [mul_comm (P t) U, ← add_mul]
        exact (le_add_of_nonneg_left hGlo₀).trans (le_add_of_nonneg_right hGhi₀)
      · have hϕ := hhigh t v (le_of_lt (lt_of_not_ge hmed)) hv z hz
        have hHi : ‖ϕ‖*‖W‖ ≤ U*H n t := by
          refine (mul_le_mul hϕ hGauss.1 (norm_nonneg _) (by positivity)).trans_eq ?_
          dsimp [H, σ, U]
          rw [show -((edgeworthSmoothingBandwidth n)^2*‖t‖^2/4) =
              -(1/4)*(edgeworthSmoothingBandwidth n)^2*‖t‖^2 by ring]
          ring
        refine (hTr.trans (add_le_add hHi hψP)).trans ?_
        have hK' : K*P t ≤ (U+K)*P t :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU) (hP₀ _)
        linarith [hK', hGlo₀]

end Hansen_PSE.Ch09.SmoothEdgeworth
