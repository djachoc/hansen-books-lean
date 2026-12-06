import Hansen_PSE.Ch09.Edgeworth.JointCurvedIntegral
import Hansen_PSE.Ch09.Edgeworth.CurvedBoundarySandwich
import Hansen_PSE.Ch09.Edgeworth.WeightedBoundaryTaylor

noncomputable section

open Set MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A uniform error for scalar conditional expansions integrates against
the orthogonal law with no loss beyond the expected error envelope. -/
theorem edgeworth_joint_weighted_cutoff_remainder
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {c : Y → ℝ} (hc : Measurable c)
    {f : Y × ℝ → ℝ} (hf : Integrable f (ν.prod volume))
    {Q R : Y → ℝ} (hQ : Integrable Q ν) (hR : Integrable R ν)
    (hBound : ∀ᵐ y ∂ν, |(∫ t in Iic (c y), f (y,t)) - Q y| ≤ R y) :
    |(∫ z in {z : Y × ℝ | z.2 ≤ c z.1}, f z ∂(ν.prod volume)) -
      (∫ y, Q y ∂ν)| ≤ ∫ y, R y ∂ν := by
  rw [edgeworth_joint_curved_sublevel_fubini hc hf]
  let S := {z : Y × ℝ | z.2 ≤ c z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (hc.comp measurable_fst)
  have hI := (hf.indicator hS).integral_prod_left
  have hiEq (y : Y) : (∫ t : ℝ, S.indicator f (y,t)) = ∫ t in Iic (c y), f (y,t) := by
    rw [← integral_indicator measurableSet_Iic]
    rfl
  simp_rw [hiEq] at hI
  rw [← integral_sub hI hQ, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hR
  simpa only [Real.norm_eq_abs] using hBound

/-- PSE Theorem 9.11. The true smooth sublevel event can be compared with the explicit
approximate cutoff in a tube. Outside the tube the error is the tail of
the signed density. -/
theorem edgeworth_joint_curved_cutoff_disagreement
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {c : Y → ℝ} (hc : Measurable c)
    {f : Y × ℝ → ℝ} (hf : Integrable f (ν.prod volume))
    {F : Y × ℝ → ℝ} (hF : Measurable F)
    {W : Set Y} (hW : MeasurableSet W)
    {l u α x ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (hcW : ∀ y ∈ W, c y ∈ Icc l u)
    (hSlope : ∀ y ∈ W, ∀ a ∈ Icc l u, ∀ b ∈ Icc l u, a ≤ b → α*(b-a) ≤ F (y,b)-F (y,a))
    (hRes : ∀ y ∈ W, |F (y,c y)-x| ≤ ε)
    {M : Y → ℝ} (hM : Integrable M ν)
    (hBound : ∀ y t, |t-c y| ≤ ε/α → |f (y,t)| ≤ M y) :
    |(∫ z in {z | F z ≤ x}, f z ∂(ν.prod volume)) -
      (∫ z in {z : Y × ℝ | z.2 ≤ c z.1}, f z ∂(ν.prod volume))| ≤
      (∫ z in (W ×ˢ Icc l u)ᶜ, |f z| ∂(ν.prod volume)) + 2*(ε/α)*(∫ y, M y ∂ν) := by
  let T := (W ×ˢ Icc l u)ᶜ
  let U := {z : Y × ℝ | |z.2-c z.1| ≤ ε/α}
  have hT : MeasurableSet T := (hW.prod measurableSet_Icc).compl
  have hU : MeasurableSet U := by
    have hC : Measurable (fun z : Y × ℝ => c z.1) := hc.comp measurable_fst
    exact measurableSet_le (by fun_prop) measurable_const
  have hA : MeasurableSet {z | F z ≤ x} := measurableSet_le hF measurable_const
  have hB : MeasurableSet {z : Y × ℝ | z.2 ≤ c z.1} :=
    measurableSet_le measurable_snd (hc.comp measurable_fst)
  have hAgree (z : Y × ℝ) (hz : z ∉ T ∪ U) : F z ≤ x ↔ z.2 ≤ c z.1 := by
    have hzt : z ∉ T := fun hzT => hz (Or.inl hzT)
    have hzu : z ∉ U := fun hzU => hz (Or.inr hzU)
    have hw : z ∈ W ×ˢ Icc l u := by simpa [T] using hzt
    have hz' : ε/α < |z.2-c z.1| := lt_of_not_ge hzu
    have h := edgeworth_curved_sublevel_cutoff_sandwich hα hε (hcW z.1 hw.1)
      (hSlope z.1 hw.1) (hRes z.1 hw.1)
    constructor
    · intro hFz
      have hC := (h.2 ⟨hw.2,hFz⟩).2
      by_contra! hcZ
      rw [abs_of_pos (sub_pos.2 hcZ)] at hz'
      linarith
    · intro hC
      rw [abs_of_nonpos (sub_nonpos.2 hC)] at hz'
      have hLe : z.2 ≤ c z.1-ε/α := by linarith
      exact (h.1 ⟨hw.2,hLe⟩).2
  have h₀ := edgeworth_signed_sublevel_disagreement_bound hf hA hB (hT.union hU)
    (fun z hz => hAgree z hz)
  have hi : Integrable (fun z : Y × ℝ => |f z|) (ν.prod volume) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hTU : (∫ z in T ∪ U, |f z| ∂(ν.prod volume)) ≤
      (∫ z in T, |f z| ∂(ν.prod volume)) + (∫ z in U, |f z| ∂(ν.prod volume)) := by
    rw [← integral_indicator (hT.union hU),← integral_indicator hT,← integral_indicator hU,
      ← integral_add (hi.indicator hT) (hi.indicator hU)]
    apply integral_mono ((hi.indicator (hT.union hU))) ((hi.indicator hT).add (hi.indicator hU))
    intro z
    by_cases hzT : z ∈ T <;> by_cases hzU : z ∈ U <;> simp [hzT,hzU]
  have hStrip := edgeworth_joint_curved_strip_mass hc hf hM (div_nonneg hε hα.le) hBound
  exact h₀.trans (hTU.trans (add_le_add le_rfl hStrip))

end Hansen_PSE.Ch09.SmoothEdgeworth
