import Hansen_PSE.Ch09.Edgeworth.ComplexPhase
import Hansen_PSE.Ch09.Edgeworth.CramerTruncation
import Hansen_PSE.Ch09.Edgeworth.FourierTailBounds
import Hansen_PSE.Ch09.Edgeworth.IntermediateDisk

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The intermediate actual clipped characteristic
power obeys Gaussian damping over the complex unit directional disk. -/
theorem edgeworth_actual_clipped_power_intermediate_frequency
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hI : ∀ v : E, Integrable (fun x => ⟪v,x⟫_ℝ) μ)
    (hM : ∀ v : E, (∫ x, ⟪v,x⟫_ℝ ∂μ) = 0)
    {a d : ℝ} (ha : 0 < a)
    (hGauss : ∀ w : E, ‖w‖ ≤ d → ‖charFun μ w‖ ≤ Real.exp (-(a*‖w‖^2)))
    {n : ℕ} (hn : 0 < n) (t v : E) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hR₁ : 1 ≤ ‖t‖) (hWindow : ‖t‖ ≤ d*Real.sqrt (n : ℝ))
    (hSmall : a*‖t‖^2/(n : ℝ) ≤ 1)
    (hLarge : 12*(∫ x : E, ‖x‖^2 ∂μ)*Real.exp 1/a ≤ ‖t‖) :
    ‖(edgeworthClippedDiskCharacteristic μ id n t v z)^n‖ ≤ Real.exp (-(a*‖t‖^2/2)) := by
  let N : ℝ := n
  let s := (Real.sqrt N)⁻¹
  let m := ∫ x : E, ‖x‖^2 ∂μ
  let T := {x : E | ‖x‖ ≤ Real.sqrt N}
  let f (x : E) := ⟪t,x⟫_ℝ
  let g (x : E) := ⟪v,x⟫_ℝ
  let A := T.indicator (fun x => s*f x)
  let B := T.indicator (fun x => s*g x)
  let F := fun x => exp ((A x : ℂ)*I)
  let G := fun x => exp (((s*f x : ℝ) : ℂ)*I)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hsS : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hs₀ : 0 ≤ s := inv_nonneg.2 hsS.le
  have hsSq : s^2 = N⁻¹ := by dsimp [s]; rw [inv_pow, Real.sq_sqrt hN.le]
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => by positivity
  have hT : MeasurableSet T := measurableSet_le measurable_norm measurable_const
  have hf : Measurable f := (continuous_const.inner continuous_id).measurable
  have hg : Measurable g := (continuous_const.inner continuous_id).measurable
  have hA : Measurable A := (hf.const_mul s).indicator hT
  have hχ : edgeworthClippedDiskCharacteristic μ id n t v z =
      (∫ x, exp (((A x : ℂ)+z*(B x : ℂ))*I) ∂μ) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp [edgeworthClippedDiskCharacteristic,edgeworthComplexPhase]
    have hT' : {x : E | ‖x‖ ≤ Real.sqrt (n : ℝ)} = T := rfl
    rw [hT']
    by_cases hx : x ∈ T
    · simp only [A,B,indicator_of_mem hx,f,g,Complex.ofReal_mul]
      change exp ((s : ℂ)*(((f x : ℂ)+z*(g x : ℂ))*I)) =
        exp ((((s : ℂ)*(f x : ℂ))+z*((s : ℂ)*(g x : ℂ)))*I)
      congr 1
      ring
    · simp [A,B,indicator_of_notMem hx]
  have hDist := edgeworth_clipped_directional_intermediate_disk (μ := μ)
    measurable_norm hf hg (fun x => norm_nonneg _) h₂ (hI v) (hM v) (norm_nonneg t)
    (abs_real_inner_le_norm t) (fun x => (abs_real_inner_le_norm v x).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)) hN hz
  change ‖(∫ x, exp (((A x : ℂ)+z*(B x : ℂ))*I) ∂μ) - (∫ x, F x ∂μ)‖ ≤ _ at hDist
  rw [← hχ] at hDist
  have hG : (∫ x, G x ∂μ) = charFun μ (s • t) := by
    rw [charFun_apply]
    congr 1
    funext x
    dsimp [G,f]
    rw [real_inner_smul_right, real_inner_comm x t]
  have hGs : ‖s • t‖ ≤ d := by
    rw [norm_smul, Real.norm_of_nonneg hs₀]
    have hh := (div_le_iff₀ hsS).2 hWindow
    simpa [s,div_eq_mul_inv,mul_comm] using hh
  have hNormG : ‖∫ x, G x ∂μ‖ ≤ Real.exp (-(a*‖t‖^2/N)) := by
    rw [hG]
    have hExp : ‖s • t‖^2 = ‖t‖^2/N := by
      rw [norm_smul, Real.norm_of_nonneg hs₀, mul_pow, hsSq, div_eq_mul_inv, mul_comm]
    have h := hGauss (s • t) hGs
    rw [hExp] at h
    convert h using 2
    ring
  have hFNorm (x : E) : ‖F x‖ = 1 := by simp [F, Complex.norm_exp, Complex.mul_re]
  have hGNorm (x : E) : ‖G x‖ = 1 := by simp [G, Complex.norm_exp, Complex.mul_re]
  have hFI : Integrable F μ := Integrable.of_bound (by dsimp [F]; fun_prop) 1
    (Eventually.of_forall fun x => (hFNorm x).le)
  have hGI : Integrable G μ := Integrable.of_bound (by dsimp [G]; fun_prop) 1
    (Eventually.of_forall fun x => (hGNorm x).le)
  have hFG (x : E) : ‖F x - G x‖ ≤ (2/N)*‖x‖^2 := by
    by_cases hx : x ∈ T
    · simp only [F,G,A,indicator_of_mem hx,sub_self,norm_zero]
      positivity
    · have hx' : Real.sqrt N ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
      have hSq := pow_le_pow_left₀ hsS.le hx' 2
      rw [Real.sq_sqrt hN.le] at hSq
      calc
        _ ≤ ‖F x‖+‖G x‖ := norm_sub_le _ _
        _ = 2 := by rw [hFNorm,hGNorm]; norm_num
        _ = (2/N)*N := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity)
  have hDiff : ‖(∫ x, F x ∂μ) - (∫ x, G x ∂μ)‖ ≤ (2/N)*m := by
    rw [← integral_sub hFI hGI]
    have hh := norm_integral_le_of_norm_le (h₂.const_mul (2/N)) (Eventually.of_forall hFG)
    rwa [integral_const_mul] at hh
  have hbound : ‖edgeworthClippedDiskCharacteristic μ id n t v z‖ ≤
      Real.exp (-(a*‖t‖^2/(2*N))) := by
    calc
      _ ≤ ‖edgeworthClippedDiskCharacteristic μ id n t v z - (∫ x, F x ∂μ)‖ +
          ‖(∫ x, F x ∂μ) - (∫ x, G x ∂μ)‖ + ‖∫ x, G x ∂μ‖ := by
        have hh := (norm_le_norm_sub_add (edgeworthClippedDiskCharacteristic μ id n t v z)
          (∫ x, F x ∂μ)).trans (add_le_add le_rfl
          (norm_le_norm_sub_add (∫ x, F x ∂μ) (∫ x, G x ∂μ)))
        simpa only [add_assoc] using hh
      _ ≤ (‖t‖+2)/N*m + (2/N)*m + Real.exp (-(a*‖t‖^2/N)) :=
        add_le_add (add_le_add hDist hDiff) hNormG
      _ ≤ Real.exp (-(a*‖t‖^2/N)) + (3*m)*(‖t‖+1)/N := by
        have hLin : ‖t‖+4 ≤ 3*(‖t‖+1) := by linarith
        have h := mul_le_mul_of_nonneg_right hLin (div_nonneg hm₀ hN.le)
        convert add_le_add_left h (Real.exp (-(a*‖t‖^2/N))) using 1 <;> ring
      _ ≤ _ := edgeworth_intermediate_gaussian_absorption ha (by positivity) hN hR₁
        (by convert hLarge using 1; ring) hSmall
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  dsimp [N]
  field_simp [hN.ne']

end Hansen_PSE.Ch09.SmoothEdgeworth
