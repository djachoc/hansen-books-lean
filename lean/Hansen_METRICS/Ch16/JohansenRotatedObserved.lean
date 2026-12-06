import Hansen_METRICS.Ch16.GrangerVECMRecurrence

/-! Cointegrating and difference coordinates of the observed L² state. -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The rotated state recovers the observed cointegrating coordinates and,
with one extra delay, the observed differences simultaneously at all dates. -/
theorem johansen_rotated_observed_coordinates_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ*Bp = 0)
    (Y : VectorSeries Ω m) (Y₂ : ℤ → TimeSeriesL2 P m)
    (hY : ∀ t, Y₂ t =ᵐ[P] Y t) :
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y₂
    ∀ᵐ ω ∂P, ∀ t : ℤ,
      Bᵀ *ᵥ (V t ω).ofLp = Bᵀ *ᵥ (Y t ω).ofLp ∧
      V t ω - Matrix.toEuclideanCLM (𝕜:=ℝ) (grangerProjection B) (V (t-1) ω) =
        Y t ω-Y (t-1) ω := by
  intro V
  apply ae_all_iff.mpr
  intro t
  let M := grangerProjection B
  let Mp := grangerProjection Bp
  let L := Matrix.toEuclideanCLM (𝕜:=ℝ) M
  let Lp' := Matrix.toEuclideanCLM (𝕜:=ℝ) Mp
  let D := Y₂ t-Y₂ (t-1)
  have hD : D =ᵐ[P] (fun ω => Y t ω-Y (t-1) ω) := by
    filter_upwards [Lp.coeFn_sub (Y₂ t) (Y₂ (t-1)), hY t,hY (t-1)] with ω h₁ h₂ h₃
    simpa only [D,Pi.sub_apply,h₂,h₃] using h₁
  have hCoin : ∀ᵐ ω ∂P, Bᵀ *ᵥ (V t ω).ofLp = Bᵀ *ᵥ (Y t ω).ofLp := by
    filter_upwards [Lp.coeFn_add (woldApply M (Y₂ t)) (woldApply Mp D),
      L.coeFn_compLp (Y₂ t), Lp'.coeFn_compLp D,hY t] with ω h₁ h₂ h₃ h₄
    change V t ω = _ at h₁
    rw [h₁,Pi.add_apply,show woldApply M (Y₂ t) ω = _ from h₂,show woldApply Mp D ω = _ from h₃,h₄]
    simp only [WithLp.ofLp_add,L,Lp',Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_add,
      Matrix.mulVec_mulVec,M,Mp,granger_read_proj_self B hB,granger_read_proj_other B Bp hOrth,
      Matrix.zero_mulVec,add_zero]
  filter_upwards [hCoin,hD,Lp.coeFn_sub (V t) (woldApply M (V (t-1))),
    L.coeFn_compLp (V (t-1))] with ω h₁ h₂ h₃ h₄
  refine ⟨h₁,?_⟩
  have hRec : V t-woldApply M (V (t-1)) = D :=
    granger_rotated_difference hr B Bp hB hBp hOrth Y₂ t
  have hValue := congrArg (fun z : TimeSeriesL2 P m => z ω) hRec
  change (V t-woldApply M (V (t-1))) ω = D ω at hValue
  rw [h₃,Pi.sub_apply,show woldApply M (V (t-1)) ω = _ from h₄,h₂] at hValue
  exact hValue

end Hansen_METRICS.Ch16
