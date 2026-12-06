import Hansen_PSE.Ch09.Edgeworth.JointCutoffTransfer
import Hansen_PSE.Ch09.Edgeworth.UniformCutoffMass

noncomputable section

open Set MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The joint signed law on a curved sublevel event has the integrated
second-order conditional approximation, with an explicit local error,
a cutoff-location strip, and the signed mass outside the window. -/
theorem edgeworth_joint_restricted_curved_mass
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f₀ f₁ f₂ : Y × ℝ → ℝ}
    (hI₀ : Integrable f₀ (ν.prod volume)) (hI₁ : Integrable f₁ (ν.prod volume))
    (hI₂ : Integrable f₂ (ν.prod volume))
    {F : Y × ℝ → ℝ} (hF : Measurable F)
    {u v D : Y → ℝ} (huₘ : Measurable u) (hvₘ : Measurable v)
    {W : Set Y} (hW : MeasurableSet W)
    {l r h x M ε : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hu : ∀ y ∈ W, |u y| ≤ M) (hv : ∀ y ∈ W, |v y| ≤ 2*M^2)
    (hD : ∀ y ∈ W, |D y| ≤ M) (hf : ∀ y ∈ W, |f₁ (y,x)| ≤ M)
    (hc : ∀ y ∈ W, x+h*u y+h^2*v y ∈ Icc l r)
    (hSlope : ∀ y ∈ W, ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, a ≤ b →
      (1/2 : ℝ)*(b-a) ≤ F (y,b)-F (y,a))
    (hRes : ∀ y ∈ W, |F (y,x+h*u y+h^2*v y)-x| ≤ ε)
    (hLocal₀ : ∀ y ∈ W, ∀ t, |t-x| ≤ 3*h*M^2 →
      |f₀ (y,t)-f₀ (y,x)-D y*(t-x)| ≤ M*(t-x)^2)
    (hLocal₁ : ∀ y ∈ W, ∀ t, |t-x| ≤ 3*h*M^2 → |f₁ (y,t)-f₁ (y,x)| ≤ M*|t-x|)
    (hLocal₂ : ∀ y ∈ W, ∀ t, |t-x| ≤ 3*h*M^2 → |f₂ (y,t)| ≤ M)
    {B : Y → ℝ} (hB : Integrable B ν)
    (hBand : ∀ y t, |t-(x+h*u y+h^2*v y)| ≤ 2*ε →
      |f₀ (y,t)+h*f₁ (y,t)+h^2*f₂ (y,t)| ≤ B y)
    {E : Y → ℝ} (hE : Integrable E ν) :
    let f := fun p => f₀ p+h*f₁ p+h^2*f₂ p
    let Q := fun y =>
      (∫ t in Iic x, f₀ (y,t)) +
      h*((∫ t in Iic x, f₁ (y,t))+f₀ (y,x)*u y) +
      h^2*((∫ t in Iic x, f₂ (y,t))+f₁ (y,x)*u y+f₀ (y,x)*v y+D y*(u y)^2/2)
    Integrable Q ν →
    (∀ᵐ y ∂ν, y ∉ W →
      |(∫ t in Iic (x+h*u y+h^2*v y), f (y,t))-Q y| ≤ E y) →
      |(∫ z in {z | F z ≤ x}, f z ∂(ν.prod volume))-(∫ y, Q y ∂ν)| ≤
      (∫ z in (W ×ˢ Icc l r)ᶜ, |f z| ∂(ν.prod volume)) +
        4*ε*(∫ y, B y ∂ν) + (45*h^3*M^7*ν.real W + ∫ y in Wᶜ, E y ∂ν) := by
  intro f Q hQ hOutside
  let c := fun y => x+h*u y+h^2*v y
  let J := {z : Y × ℝ | z.2 ≤ c z.1}
  have hCₘ : Measurable c := by dsimp [c]; fun_prop
  have hI : Integrable f (ν.prod volume) := (hI₀.add (hI₁.const_mul h)).add (hI₂.const_mul (h^2))
  have hMain := edgeworth_joint_curved_cutoff_disagreement hCₘ hI hF hW
    (show 0 < (1/2 : ℝ) by norm_num) hε hc hSlope hRes hB
    (fun y t ht => hBand y t (by convert ht using 1; ring))
  rw [show ε/(1/2 : ℝ) = 2*ε by ring,show 2*(2*ε)=4*ε by ring] at hMain
  let R : ℝ := 45*h^3*M^7
  let Bound := W.indicator (fun _ : Y => R)+Wᶜ.indicator E
  have hBR : Integrable Bound ν :=
    ((integrable_const R).indicator hW).add (hE.indicator hW.compl)
  have hWindow := edgeworth_joint_weighted_cutoff_remainder hCₘ hI hQ
    hBR (by
      filter_upwards [hI₀.prod_right_ae,hI₁.prod_right_ae,hI₂.prod_right_ae,hOutside]
        with y hy₀ hy₁ hy₂ hyOutside
      by_cases hy : y ∈ W
      ·
        have hm := edgeworth_weighted_cutoff_uniform_numeric_bound
          hy₀ hy₁ hy₂ hh hh₁ hM (hu y hy) (hv y hy) (hD y hy) (hf y hy)
          (hLocal₀ y hy) (hLocal₁ y hy) (hLocal₂ y hy)
        have hu_eq : c y = x+(h*u y+h^2*v y) := by dsimp [c]; ring
        have hAdd := integral_add (μ := volume.restrict (Iic (c y)))
          (hy₀.add (hy₁.const_mul h)).integrableOn (hy₂.const_mul (h^2)).integrableOn
        have hAdd' := integral_add (μ := volume.restrict (Iic (c y)))
          hy₀.integrableOn (hy₁.const_mul h).integrableOn
        simp only [Pi.add_apply] at hAdd hAdd'
        dsimp only [f]
        rw [hAdd,hAdd',integral_const_mul,integral_const_mul,hu_eq]
        simpa [Bound,hy,Pi.add_apply,R] using hm
      · simpa [Bound,hy,Pi.add_apply,c] using hyOutside hy)
  have hBoundIntegral : (∫ y, Bound y ∂ν) = R*ν.real W + ∫ y in Wᶜ, E y ∂ν := by
    change (∫ y, W.indicator (fun _ : Y => R) y + Wᶜ.indicator E y ∂ν) = _
    rw [integral_add ((integrable_const R).indicator hW) (hE.indicator hW.compl),
      integral_indicator hW,integral_indicator hW.compl,setIntegral_const,smul_eq_mul]
    ring
  rw [hBoundIntegral] at hWindow
  let U := ∫ z in {z | F z ≤ x}, f z ∂(ν.prod volume)
  let V := ∫ z in J, f z ∂(ν.prod volume)
  let Qm := ∫ y, Q y ∂ν
  change |U-Qm| ≤ _
  have hSum : U-Qm = (U-V)+(V-Qm) := by ring
  rw [hSum]
  exact (abs_add_le _ _).trans (add_le_add hMain hWindow)

end Hansen_PSE.Ch09.SmoothEdgeworth
