import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The joint signed mass below a measurable curved cutoff is the
integral of its scalar conditional sublevel integrals. -/
theorem edgeworth_joint_curved_sublevel_fubini
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {c : Y → ℝ} (hc : Measurable c)
    {f : Y × ℝ → ℝ} (hf : Integrable f (ν.prod volume)) :
    (∫ z in {z : Y × ℝ | z.2 ≤ c z.1}, f z ∂(ν.prod volume)) =
      ∫ y, (∫ t in Iic (c y), f (y,t)) ∂ν := by
  let S := {z : Y × ℝ | z.2 ≤ c z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (hc.comp measurable_fst)
  rw [← integral_indicator hS, integral_prod _ (hf.indicator hS)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (∫ t : ℝ, S.indicator f (y,t)) = ∫ t in Iic (c y), f (y,t)
  rw [← integral_indicator measurableSet_Iic]
  congr 1

/-- PSE Theorem 9.11. A conditional density bounded by an integrable function in the
orthogonal coordinates gives joint absolute signed mass of order
the width of a curved cutoff strip. -/
theorem edgeworth_joint_curved_strip_mass
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {c : Y → ℝ} (hc : Measurable c)
    {f : Y × ℝ → ℝ} (hf : Integrable f (ν.prod volume))
    {M : Y → ℝ} (hM : Integrable M ν)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hBound : ∀ y t, |t-c y| ≤ δ → |f (y,t)| ≤ M y) :
    (∫ z in {z : Y × ℝ | |z.2-c z.1| ≤ δ}, |f z| ∂(ν.prod volume)) ≤
      2*δ * ∫ y, M y ∂ν := by
  let S := {z : Y × ℝ | |z.2-c z.1| ≤ δ}
  have hA : Measurable (fun z : Y × ℝ => |z.2-c z.1|) := by
    have hg : Measurable (fun z : Y × ℝ => c z.1) := hc.comp measurable_fst
    fun_prop
  have hS : MeasurableSet S := measurableSet_le hA measurable_const
  have hI : Integrable (fun z => |f z|) (ν.prod volume) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hStrip := hI.indicator hS
  rw [← integral_indicator hS,integral_prod _ hStrip,← integral_const_mul]
  apply integral_mono_ae hStrip.integral_prod_left (hM.const_mul (2*δ))
  filter_upwards [hI.prod_right_ae] with y hy
  let T := Icc (c y-δ) (c y+δ)
  have hEq : (fun t : ℝ => S.indicator (fun z => |f z|) (y,t)) =
      T.indicator (fun t => |f (y,t)|) := by
    funext t
    have hTest : |t-c y| ≤ δ ↔ t ∈ T := by
      change _ ↔ (c y-δ ≤ t ∧ t ≤ c y+δ)
      rw [abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    by_cases ht : t ∈ T
    · rw [indicator_of_mem (show (y,t) ∈ S from hTest.2 ht),indicator_of_mem ht]
    · rw [indicator_of_notMem (show (y,t) ∉ S from fun h => ht (hTest.1 h)),
        indicator_of_notMem ht]
  rw [hEq,integral_indicator measurableSet_Icc]
  have hTfinite : (volume : Measure ℝ) T ≠ ∞ := by simp [T,Real.volume_Icc]
  have hK : IntegrableOn (fun _ : ℝ => M y) T := integrableOn_const hTfinite
  refine (setIntegral_mono_on hy.integrableOn hK measurableSet_Icc (fun t ht => ?_)).trans_eq ?_
  · have hp : |t-c y| ≤ δ := by
      change c y-δ ≤ t ∧ t ≤ c y+δ at ht
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]
    exact hBound y t hp
  · rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : c y-δ ≤ c y+δ),smul_eq_mul]
    ring

end Hansen_PSE.Ch09.SmoothEdgeworth
