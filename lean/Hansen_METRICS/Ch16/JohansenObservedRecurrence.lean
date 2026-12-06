import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Hansen_METRICS.Ch16.GrangerRepresentation

/-! The almost-sure pointwise form of the observed finite VECM. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The L² VECM recurrence holds simultaneously at every integer date for the
original observed series. -/
theorem johansen_observed_recurrence_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ}
    (Y e : VectorSeries Ω m) (Y₂ E : ℤ → TimeSeriesL2 P m)
    (hY : ∀ t, Y₂ t =ᵐ[P] Y t) (hE : ∀ t, E t =ᵐ[P] e t)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m))
    (hRec : ∀ t : ℤ, Y₂ t - Y₂ (t-1) =
      woldApply (A * Bᵀ) (Y₂ (t-1)) + constantTimeSeriesL2 P (a + (t:ℝ) • b) + E t +
      ∑ i : Fin p, woldApply (Gp i) (Y₂ (t-i.val-1)-Y₂ (t-i.val-2))) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, Y t ω - Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) + (a + (t:ℝ) • b) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y (t-i.val-1) ω-Y (t-i.val-2) ω) := by
  apply ae_all_iff.mpr
  intro t
  let D (i : Fin p) := Y₂ (t-i.val-1)-Y₂ (t-i.val-2)
  let L := woldApply (A*Bᵀ) (Y₂ (t-1))
  let K := constantTimeSeriesL2 P (a+(t:ℝ) • b)
  let S := ∑ i, woldApply (Gp i) (D i)
  have hK : K =ᵐ[P] fun _ => a+(t:ℝ) • b := MemLp.coeFn_toLp _
  have hG (i : Fin p) : woldApply (Gp i) (D i) =ᵐ[P] fun ω =>
      Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i) (Y (t-i.val-1) ω-Y (t-i.val-2) ω) := by
    filter_upwards [(Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)).coeFn_compLp (D i),
      Lp.coeFn_sub (Y₂ (t-i.val-1)) (Y₂ (t-i.val-2)),hY (t-i.val-1),hY (t-i.val-2)] with ω h₁ h₂ h₃ h₄
    change woldApply (Gp i) (D i) ω = _ at h₁
    simp only [Pi.sub_apply] at h₂
    rw [h₁,show D i ω = _ from h₂,h₃,h₄]
  have hL : L =ᵐ[P] fun ω => Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) := by
    filter_upwards [(Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ)).coeFn_compLp (Y₂ (t-1)),
      hY (t-1)] with ω h₁ h₂
    change L ω = _ at h₁
    rw [h₁,h₂]
  have hS : S =ᵐ[P] fun ω => ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
      (Y (t-i.val-1) ω-Y (t-i.val-2) ω) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => woldApply (Gp i) (D i)),
      ae_all_iff.mpr hG] with ω h₁ h₂
    change S ω = _ at h₁
    rw [h₁,Finset.sum_apply]
    exact sum_congr rfl fun i _ => h₂ i
  filter_upwards [hY t,hY (t-1),hE t,hL,hK,hS,Lp.coeFn_sub (Y₂ t) (Y₂ (t-1)),
    Lp.coeFn_add L K,Lp.coeFn_add (L+K) (E t),Lp.coeFn_add (L+K+E t) S] with
    ω hy hy' he hl hk hs hsub hadd₁ hadd₂ hadd₃
  have hRec' : Y₂ t-Y₂ (t-1) = L+K+E t+S := hRec t
  have hPoint := congrArg (fun f : TimeSeriesL2 P m => f ω) hRec'
  change (Y₂ t-Y₂ (t-1)) ω = (L+K+E t+S) ω at hPoint
  simp only [Pi.add_apply,Pi.sub_apply] at hsub hadd₁ hadd₂ hadd₃
  rw [hsub,hadd₃,hadd₂,hadd₁,hy,hy',hl,hk,he,hs] at hPoint
  exact hPoint

end Hansen_METRICS.Ch16
