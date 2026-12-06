import Hansen_METRICS.Ch16.JohansenDeterministicReduction
import Hansen_METRICS.Ch16.JohansenObservedRecurrence
import Hansen_METRICS.Ch16.JohansenFiniteInput

/-! A measurable homogeneous representative and the original observed affine path. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Removing the deterministic affine term yields a measurable homogeneous
representative. Applying the inverse affine shift recovers all observed
dates simultaneously almost everywhere. -/
theorem johansen_affine_observed_homogeneous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (Y e : VectorSeries Ω m) (Y₂ E₂ : ℤ → TimeSeriesL2 P m)
    (hY₂ : ∀ t, Y₂ t =ᵐ[P] Y t) (hE₂ : ∀ t, E₂ t =ᵐ[P] e t)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hAp : Ap.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (hNonI2 : IsUnit (Apᵀ*(1-∑ i,Gp i)*Bp))
    (a b : EuclideanSpace ℝ (Fin m)) (hb : b.ofLp ∈ Set.range A.mulVec)
    (hModel : ∀ t : ℤ, Y₂ t-Y₂ (t-1) =
      woldApply (A*Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P (a+(t:ℝ) • b) + E₂ t +
        ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2))) :
    ∃ v w : EuclideanSpace ℝ (Fin m), ∃ Z : VectorSeries Ω m,
      (∀ t, Measurable (Z t)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℤ, Z t ω=Y t ω+v+(t:ℝ) • w) ∧
      (Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ)) w = b ∧
      (b = 0 → (Apᵀ*(1-∑ j,Gp j)) *ᵥ w.ofLp = -(Apᵀ *ᵥ a.ofLp) ∧
        (Apᵀ *ᵥ a.ofLp = 0 → w = 0)) ∧
      let Z₂ (t : ℤ) := Y₂ t+constantTimeSeriesL2 P (v+(t:ℝ) • w)
      (∀ t, Z₂ t =ᵐ[P] Z t) ∧
      (∀ t : ℤ, Z₂ t-Z₂ (t-1) =
        woldApply (A*Bᵀ) (Z₂ (t-1)) + E₂ t +
          ∑ i : Fin p, woldApply (Gp i) (Z₂ (t-i.val-1)-Z₂ (t-i.val-2))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℤ, Z t ω-Z (t-1) ω =
        Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Z (t-1) ω) + e t ω +
          ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
            (Z (t-i.val-1) ω-Z (t-i.val-2) ω)) := by
  obtain ⟨v,w,hw,hD,hRec⟩ := johansen_remove_affine_deterministic_terms_with_loading hr
    A B Ap Bp hA hB hAp hOA hOB Gp hNonI2 Y₂ E₂ a b hb hModel
  let Z₂ (t : ℤ) := Y₂ t+constantTimeSeriesL2 P (v+(t:ℝ) • w)
  let Z (t : ℤ) := (Lp.aestronglyMeasurable (Z₂ t)).aemeasurable.mk (Z₂ t)
  have hZ (t : ℤ) : Measurable (Z t) :=
    (Lp.aestronglyMeasurable (Z₂ t)).aemeasurable.measurable_mk
  have hZ₂ (t : ℤ) : Z₂ t =ᵐ[P] Z t :=
    (Lp.aestronglyMeasurable (Z₂ t)).aemeasurable.ae_eq_mk
  have hMatch : ∀ᵐ ω ∂P, ∀ t : ℤ, Z t ω=Y t ω+v+(t:ℝ) • w := by
    apply ae_all_iff.mpr
    intro t
    let c := v+(t:ℝ) • w
    filter_upwards [hZ₂ t,Lp.coeFn_add (Y₂ t) (constantTimeSeriesL2 P c),hY₂ t,
      (memLp_const c : MemLp (fun _ : Ω => c) 2 P).coeFn_toLp] with ω h₁ h₂ h₃ h₄
    have hc : constantTimeSeriesL2 P c ω = c := h₄
    rw [← h₁,h₂]
    simp only [Pi.add_apply,h₃,hc,c,add_assoc]
  have hPath := johansen_observed_recurrence_ae Z e Z₂ E₂ hZ₂ hE₂ A B Gp 0 0
    (fun t => by simpa only [smul_zero,add_zero,granger_constant_zero] using hRec t)
  exact ⟨v,w,Z,hZ,hMatch,hw,hD,hZ₂,hRec,by simpa only [smul_zero,add_zero] using hPath⟩

end Hansen_METRICS.Ch16
