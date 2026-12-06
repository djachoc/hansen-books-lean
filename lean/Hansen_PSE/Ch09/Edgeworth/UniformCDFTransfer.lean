import Hansen_PSE.Ch09.Edgeworth.SmoothingTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. An L¹ density estimate controls every measurable sublevel event
against the corresponding signed comparator mass. -/
theorem edgeworth_density_event_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h₀ : 0 ≤ᵐ[μ] f) {S : Set Ω} (hS : MeasurableSet S) :
    |(μ.withDensity fun z => ENNReal.ofReal (f z)).real S - (∫ z in S, g z ∂μ)| ≤
      ∫ z, |f z-g z| ∂μ := by
  have hp : 0 ≤ᵐ[μ.restrict S] f := ae_restrict_of_ae h₀
  rw [measureReal_def,withDensity_apply _ hS,← ofReal_integral_eq_lintegral_ofReal hf.integrableOn hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),← integral_sub hf.integrableOn hg.integrableOn,
    ← Real.norm_eq_abs]
  have hi : Integrable (fun z => |f z-g z|) μ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hf.sub hg).norm
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans ?_
  · exact Filter.Eventually.of_forall fun z => by simp [Real.norm_eq_abs]
  · exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi

/-- PSE Theorem 9.11. A uniform error dominated by a sequence whose product with n
vanishes has the book's supremum little-o remainder. -/
theorem edgeworth_uniform_littleO_from_scaled_budget
    {e : ℕ → ℝ} (R : ℕ → ℝ → ℝ)
    (hBound : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |R n x| ≤ e n)
    (hRate : Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0)) :
    (fun n : ℕ => ⨆ x : ℝ, |R n x|) =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hBound,hRate.eventually_lt_const hc,eventually_gt_atTop (0 : ℕ)] with n hBn hRn hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hSup : (⨆ x : ℝ, |R n x|) ≤ e n := ciSup_le hBn
  have hLo : 0 ≤ (⨆ x : ℝ, |R n x|) :=
    (abs_nonneg (R n 0)).trans (le_ciSup ⟨e n, Set.forall_mem_range.2 hBn⟩ (0 : ℝ))
  simp only [Real.norm_of_nonneg hLo,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  apply hSup.trans
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hRn.le)

/-- PSE Theorem 9.11. The quantitative smoothing transfer keeps the same uniform
little-o remainder once all three error terms vanish after scaling. -/
theorem edgeworth_uniform_remove_smoothing_sequence
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (P n)]
    (X Y : ℕ → Ω → ℝ) (A : ℕ → ℝ → ℝ) (B : ℕ → Set Ω)
    (r e m : ℕ → ℝ)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ r n)
    (hClose : ∀ᶠ n : ℕ in atTop, ∀ ω ∉ B n, |X n ω-Y n ω| ≤ r n)
    (hY : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |(P n).real {ω | Y n ω ≤ x} - A n x| ≤ e n)
    (hMod : ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, |u-v| ≤ r n → |A n u-A n v| ≤ m n)
    (hERate : Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0))
    (hMRate : Tendsto (fun n : ℕ => (n : ℝ)*m n) atTop (𝓝 0))
    (hBRate : Tendsto (fun n : ℕ => (n : ℝ)*(P n).real (B n)) atTop (𝓝 0)) :
    (fun n : ℕ => ⨆ x : ℝ, |(P n).real {ω | X n ω ≤ x} - A n x|) =o[atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
  apply edgeworth_uniform_littleO_from_scaled_budget (e := fun n => e n + m n + (P n).real (B n))
  · filter_upwards [hr,hClose,hY,hMod] with n hrn hCn hYn hMn
    exact edgeworth_sublevel_remove_smoothing (P := P n) (X n) (Y n) (A n) (B n) hrn hCn hYn hMn
  · simpa only [mul_add,add_zero] using (hERate.add hMRate).add hBRate


/-- PSE Theorem 9.11. A uniform approximation on the log window extends to all cutoffs
once the comparator is close to its endpoint limits outside the window. -/
theorem edgeworth_uniform_from_central_window
    {G A : ℝ → ℝ} (hG : Monotone G) (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ 1)
    {R e t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hMid : ∀ x : ℝ, -R ≤ x → x ≤ R → |G x-A x| ≤ e)
    (hBot : ∀ x ≤ -R, |A x| ≤ t)
    (hTop : ∀ x ≥ R, |A x-1| ≤ t) :
    ∀ x : ℝ, |G x-A x| ≤ e+2*t := by
  intro x
  by_cases hLower : x ≤ -R
  · have hEndpoint := hMid (-R) le_rfl (by linarith)
    calc
      _ ≤ |G x|+|A x| := abs_sub _ _
      _ ≤ G (-R)+t := by rw [abs_of_nonneg (hG₀ x)]; exact add_le_add (hG hLower) (hBot x hLower)
      _ ≤ _ := by linarith [le_abs_self (A (-R)), hBot (-R) le_rfl,
        le_abs_self (G (-R)-A (-R))]
  · by_cases hUpper : R ≤ x
    · have hEndpoint := hMid R (by linarith) le_rfl
      have hU : |A x-1| = |1-A x| := abs_sub_comm _ _
      calc
        _ = |(G x-1)+(1-A x)| := by congr 1; ring
        _ ≤ |G x-1| + |1-A x| := abs_add_le _ _
        _ ≤ (1-G R)+t := by
          rw [abs_of_nonpos (sub_nonpos.2 (hG₁ x)),← hU]
          exact add_le_add (by linarith [hG hUpper]) (hTop x hUpper)
        _ ≤ _ := by linarith [le_abs_self (1-A R), hTop R le_rfl,
          abs_sub_comm (A R) 1,neg_le_abs (G R-A R)]
    · exact (hMid x (le_of_not_ge hLower) (le_of_not_ge hUpper)).trans (by linarith)

end Hansen_PSE.Ch09.SmoothEdgeworth
