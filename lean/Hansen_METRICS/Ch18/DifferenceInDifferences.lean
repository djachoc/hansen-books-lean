import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open BigOperators Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace Hansen_METRICS.Ch18

noncomputable section

def centerWeight {α : Type*} [Fintype α] (i j : α) : ℝ := by
  classical
  exact (if i = j then 1 else 0) - (Fintype.card α : ℝ)⁻¹

private theorem sum_centerWeight {α : Type*} [Fintype α] [Nonempty α] (i : α) :
    ∑ j, centerWeight i j = 0 := by
  classical
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [centerWeight, Finset.sum_sub_distrib, hcard]

/-- ECON Theorem 18.1. The balanced-panel projection that removes additive unit and time
effects. The product of the two centering weights gives the usual double demeaning. -/
def doubleWithin {I T : Type*} [Fintype I] [Fintype T]
    (V : I → T → ℝ) (i : I) (t : T) : ℝ :=
  ∑ j, ∑ s, (centerWeight i j * centerWeight t s) * V j s

private theorem doubleWithin_add {I T : Type*} [Fintype I] [Fintype T]
    (U V : I → T → ℝ) (i : I) (t : T) :
    doubleWithin (fun j s => U j s + V j s) i t =
      doubleWithin U i t + doubleWithin V i t := by
  simp [doubleWithin, mul_add, Finset.sum_add_distrib]

private theorem doubleWithin_sum_mul {I T K : Type*} [Fintype I] [Fintype T] [Fintype K]
    (V : I → T → K → ℝ) (b : K → ℝ) (i : I) (t : T) :
    doubleWithin (fun j s => ∑ k, V j s k * b k) i t =
      ∑ k, doubleWithin (fun j s => V j s k) i t * b k := by
  simp only [doubleWithin, Finset.mul_sum]
  calc
    (∑ j, ∑ s, ∑ k, (centerWeight i j * centerWeight t s) * (V j s k * b k)) =
        ∑ j, ∑ k, ∑ s, (centerWeight i j * centerWeight t s) * (V j s k * b k) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ j, ∑ s, (centerWeight i j * centerWeight t s) * (V j s k * b k) :=
      Finset.sum_comm
    _ = ∑ k, (∑ j, ∑ s, centerWeight i j * centerWeight t s * V j s k) * b k := by
      simp only [Finset.sum_mul, mul_assoc]

private theorem doubleWithin_fixedEffects {I T : Type*}
    [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]
    (a : I → ℝ) (b : T → ℝ) (i : I) (t : T) :
    doubleWithin (fun j s => a j + b s) i t = 0 := by
  rw [doubleWithin_add]
  have ha : doubleWithin (fun j _ : _ => a j) i t = 0 := by
    unfold doubleWithin
    apply Finset.sum_eq_zero
    intro j _
    calc
      (∑ s, centerWeight i j * centerWeight t s * a j) =
        (centerWeight i j * a j) * ∑ s, centerWeight t s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun s _ => by ring)
      _ = 0 := by rw [sum_centerWeight, mul_zero]
  have hb : doubleWithin (fun _ s => b s) i t = 0 := by
    unfold doubleWithin
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    calc
      (∑ j, centerWeight i j * centerWeight t s * b s) =
        (∑ j, centerWeight i j) * (centerWeight t s * b s) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by rw [sum_centerWeight, zero_mul]
  rw [ha, hb, zero_add]

private theorem within_memLp {I T Ω : Type*} [Fintype I] [Fintype T] [MeasurableSpace Ω]
    {P : Measure Ω} {U : I → T → Ω → ℝ} (h : ∀ i t, MemLp (U i t) 2 P)
    (i : I) (t : T) : MemLp (fun ω => doubleWithin (fun j s => U j s ω) i t) 2 P := by
  unfold doubleWithin
  refine memLp_finsetSum Finset.univ fun j _ => ?_
  exact memLp_finsetSum Finset.univ (fun s _ =>
    (h j s).const_mul (centerWeight i j * centerWeight t s))

private theorem integral_mul_eq_zero_of_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f e : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (he : Integrable e P) (hfe : Integrable (f * e) P)
    (hmean : P[e | m] =ᵐ[P] (0 : Ω → ℝ)) :
    ∫ ω, f ω * e ω ∂P = 0 := by
  have htrim : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  change (∫ ω, (f * e) ω ∂P) = 0
  rw [← integral_condExp hm]
  calc
    (∫ ω, P[f * e | m] ω ∂P) = ∫ ω, (f * P[e | m]) ω ∂P :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfe he)
    _ = ∫ _ω : Ω, (0 : ℝ) ∂P := integral_congr_ae (by
      filter_upwards [hmean] with ω hω
      simp [hω])
    _ = 0 := integral_zero _ _

private theorem integral_mul_eq_zero_of_condIndep {Ω W : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → W} {d e : Ω → ℝ}
    (hX : Measurable X) (hd : Measurable d) (he : Measurable e)
    (he₁ : Integrable e P) (hde : Integrable (d * e) P)
    (hCI : d ⟂ᵢ[X, hX; P] e)
    (hmean : P[e | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) :
    ∫ ω, d ω * e ω ∂P = 0 := by
  let Z := fun ω => (X ω, d ω)
  have hZ : Measurable Z := hX.prodMk hd
  have hcond := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight he hd hX).1 hCI
  have hcond' := ae_of_ae_map hZ.aemeasurable hcond
  have hdrop : P[e | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    apply (condExp_ae_eq_integral_condDistrib' hZ he₁).trans
    refine (Filter.EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib' hX he₁).symm).trans hmean
    filter_upwards [hcond'] with ω hω
    change (∫ x, x ∂condDistrib e Z P (Z ω)) = ∫ x, x ∂condDistrib e X P (X ω)
    rw [hω, Kernel.prodMkRight_apply]
  have hdZ : Measurable[MeasurableSpace.comap Z inferInstance] d :=
    measurable_snd.comp (Measurable.of_comap_le le_rfl)
  exact integral_mul_eq_zero_of_condExp hZ.comap_le hdZ.stronglyMeasurable he₁ hde hdrop

private theorem integral_doubleWithin_mul_eq_zero {I T Ω : Type*} [Fintype I] [Fintype T]
    [MeasurableSpace Ω] {P : Measure Ω} {Z E : I → T → Ω → ℝ}
    (hZ : ∀ j s, MemLp (Z j s) 2 P) (hE : ∀ j s, MemLp (E j s) 2 P)
    (hpair : ∀ j s j' s', ∫ ω, Z j s ω * E j' s' ω ∂P = 0)
    (i : I) (t : T) :
    ∫ ω, doubleWithin (fun j s => Z j s ω) i t *
      doubleWithin (fun j s => E j s ω) i t ∂P = 0 := by
  let w : I → T → ℝ := fun j s => centerWeight i j * centerWeight t s
  let f : I → T → I → T → Ω → ℝ := fun j s j' s' ω =>
    (w j s * w j' s') * (Z j s ω * E j' s' ω)
  have hi (j : I) (s : T) (j' : I) (s' : T) : Integrable (f j s j' s') P :=
    ((hZ j s).integrable_mul (hE j' s')).const_mul _
  have hi₁ (j : I) (s : T) (j' : I) : Integrable (fun ω => ∑ s', f j s j' s' ω) P :=
    integrable_finsetSum Finset.univ (fun s' _ => hi j s j' s')
  have hi₂ (j : I) (s : T) : Integrable (fun ω => ∑ j', ∑ s', f j s j' s' ω) P :=
    integrable_finsetSum Finset.univ (fun j' _ => hi₁ j s j')
  have hi₃ (j : I) : Integrable (fun ω => ∑ s, ∑ j', ∑ s', f j s j' s' ω) P :=
    integrable_finsetSum Finset.univ (fun s _ => hi₂ j s)
  have hexp (ω : Ω) : doubleWithin (fun j s => Z j s ω) i t *
      doubleWithin (fun j s => E j s ω) i t =
      ∑ j, ∑ s, ∑ j', ∑ s', f j s j' s' ω := by
    simp only [doubleWithin, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun s' _ => ?_
    dsimp [f, w]
    ring
  simp_rw [hexp, integral_finsetSum _ (fun j _ => hi₃ j),
    integral_finsetSum _ (fun s _ => hi₂ _ s), integral_finsetSum _ (fun j' _ => hi₁ _ _ j'),
    integral_finsetSum _ (fun s' _ => hi _ _ _ s'), f, integral_const_mul, hpair, mul_zero,
    Finset.sum_const_zero]


def panelRegressor {I T Ω : Type*} {k : ℕ}
    (D : I → T → Ω → ℝ) (X : I → T → Ω → (Fin k → ℝ))
    (i : I) (t : T) (ω : Ω) : Sum Unit (Fin k) → ℝ :=
  Sum.elim (fun _ => D i t ω) (X i t ω)

private theorem panelRegressor_memLp {I T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {D : I → T → Ω → ℝ} {X : I → T → Ω → (Fin k → ℝ)}
    (hD₂ : ∀ i t, MemLp (D i t) 2 P)
    (hX₂ : ∀ i t j, MemLp (fun ω => X i t ω j) 2 P) (i : I) (t : T)
    (j : Sum Unit (Fin k)) :
    MemLp (fun ω => panelRegressor D X i t ω j) 2 P := by
  cases j with
  | inl _ => exact hD₂ i t
  | inr l => exact hX₂ i t l

private theorem panelRegressor_error_orthogonal
    {I T Ω : Type*} [Fintype T] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {D E : I → T → Ω → ℝ} {X : I → T → Ω → (Fin k → ℝ)}
    (hD : ∀ i t, Measurable (D i t)) (hE : ∀ i t, Measurable (E i t))
    (hX : ∀ i, Measurable (fun ω t => X i t ω : Ω → T → Fin k → ℝ))
    (hD₂ : ∀ i t, MemLp (D i t) 2 P) (hE₂ : ∀ i t, MemLp (E i t) 2 P)
    (hX₂ : ∀ i t j, MemLp (fun ω => X i t ω j) 2 P)
    (hInd : iIndepFun (fun i ω => ((fun t => D i t ω), (fun t => X i t ω),
      (fun t => E i t ω))) P)
    (hMean : ∀ i s, P[E i s | MeasurableSpace.comap (fun ω t => X i t ω) inferInstance] =ᵐ[P] 0)
    (hCI : ∀ i t s, (D i t) ⟂ᵢ[(fun ω t' => X i t' ω), hX i; P] (E i s))
    (i : I) (t : T) (i' : I) (s : T) (j : Sum Unit (Fin k)) :
    ∫ ω, panelRegressor D X i t ω j * E i' s ω ∂P = 0 := by
  have hE₁ := (hE₂ i' s).integrable (by norm_num)
  have hZE := (panelRegressor_memLp hD₂ hX₂ i t j).integrable_mul (hE₂ i' s)
  by_cases hij : i = i'
  · subst i'
    cases j with
    | inl _ =>
      exact integral_mul_eq_zero_of_condIndep (hX i) (hD i t) (hE i s)
        hE₁ hZE (hCI i t s) (hMean i s)
    | inr l =>
      have hXm : Measurable[MeasurableSpace.comap (fun ω t => X i t ω) inferInstance]
          (fun ω => X i t ω l) :=
        (show Measurable (fun x : T → Fin k → ℝ => x t l) by fun_prop).comp
          (Measurable.of_comap_le le_rfl)
      exact integral_mul_eq_zero_of_condExp (hX i).comap_le hXm.stronglyMeasurable
        hE₁ hZE (hMean i s)
  · have he0 : ∫ ω, E i' s ω ∂P = 0 := by
      have htrim : IsFiniteMeasure (P.trim (hX i').comap_le) := isFiniteMeasure_trim _
      rw [← integral_condExp (hX i').comap_le, integral_congr_ae (hMean i' s)]
      simp
    have hf : Measurable (fun v : (T → ℝ) × (T → Fin k → ℝ) × (T → ℝ) =>
        j.elim (fun _ => v.1 t) (fun l => v.2.1 t l)) := by
      cases j <;> dsimp <;> fun_prop
    have hg : Measurable (fun v : (T → ℝ) × (T → Fin k → ℝ) × (T → ℝ) => v.2.2 s) := by
      fun_prop
    have hsep : IndepFun (fun ω => panelRegressor D X i t ω j) (E i' s) P :=
      (hInd.indepFun hij).comp hf hg
    have hir := hsep.integral_mul_eq_mul_integral
      (panelRegressor_memLp hD₂ hX₂ i t j).aestronglyMeasurable (hE₂ i' s).aestronglyMeasurable
    rw [he0, mul_zero] at hir
    exact hir


def panelGram {I T Ω K : Type*} [Fintype I] [Fintype T] [MeasurableSpace Ω]
    (P : Measure Ω) (Z : I → T → Ω → K → ℝ) : Matrix K K ℝ :=
  fun j l => ∑ i, ∑ t, ∫ ω, Z i t ω j * Z i t ω l ∂P

def panelMoment {I T Ω K : Type*} [Fintype I] [Fintype T] [MeasurableSpace Ω]
    (P : Measure Ω) (Z : I → T → Ω → K → ℝ) (Y : I → T → Ω → ℝ) : K → ℝ :=
  fun j => ∑ i, ∑ t, ∫ ω, Z i t ω j * Y i t ω ∂P

private theorem panelMoment_eq_mulVec {I T Ω K : Type*}
    [Fintype I] [Fintype T] [Fintype K] [MeasurableSpace Ω] {P : Measure Ω}
    (Z : I → T → Ω → K → ℝ) (E : I → T → Ω → ℝ)
    (hZ₂ : ∀ i t j, MemLp (fun ω => Z i t ω j) 2 P)
    (hE₂ : ∀ i t, MemLp (E i t) 2 P)
    (horth : ∀ i t j, ∫ ω, Z i t ω j * E i t ω ∂P = 0) (b : K → ℝ) :
    panelMoment P Z (fun i t ω => (∑ l, Z i t ω l * b l) + E i t ω) =
      panelGram P Z *ᵥ b := by
  have hcoord (i : I) (t : T) (j : K) :
      (∫ ω, Z i t ω j * ((∑ l, Z i t ω l * b l) + E i t ω) ∂P) =
        ∑ l, (∫ ω, Z i t ω j * Z i t ω l ∂P) * b l := by
    have hprod (l : K) : Integrable (fun ω => (Z i t ω j * Z i t ω l) * b l) P :=
      ((hZ₂ i t j).integrable_mul (hZ₂ i t l)).mul_const _
    have hsum := integrable_finsetSum Finset.univ (fun l _ => hprod l)
    have he : Integrable (fun ω => Z i t ω j * E i t ω) P :=
      (hZ₂ i t j).integrable_mul (hE₂ i t)
    have halg (ω : Ω) : Z i t ω j * ((∑ l, Z i t ω l * b l) + E i t ω) =
        (∑ l, (Z i t ω j * Z i t ω l) * b l) + Z i t ω j * E i t ω := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    simp_rw [halg]
    rw [integral_add hsum he, horth, add_zero, integral_finsetSum _ (fun l _ => hprod l)]
    simp only [integral_mul_const]
  funext j
  simp_rw [panelMoment, hcoord, Matrix.mulVec, dotProduct, panelGram, Finset.sum_mul]
  calc
    (∑ i, ∑ t, ∑ l, (∫ ω, Z i t ω j * Z i t ω l ∂P) * b l) =
        ∑ i, ∑ l, ∑ t, (∫ ω, Z i t ω j * Z i t ω l ∂P) * b l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ l, ∑ i, ∑ t, (∫ ω, Z i t ω j * Z i t ω l ∂P) * b l := Finset.sum_comm

def fittedPanel {I T Ω K : Type*} [Fintype K]
    (Z : I → T → Ω → K → ℝ) (b : K → ℝ) : I → T → Ω → ℝ :=
  fun i t ω => ∑ l, Z i t ω l * b l

private theorem panelNormalIdentification {I T Ω K : Type*}
    [Fintype I] [Fintype T] [Fintype K] [DecidableEq K] [MeasurableSpace Ω] {P : Measure Ω}
    (Z : I → T → Ω → K → ℝ) (Y E : I → T → Ω → ℝ) (β₀ : K → ℝ)
    (hZ₂ : ∀ i t j, MemLp (fun ω => Z i t ω j) 2 P)
    (hE₂ : ∀ i t, MemLp (E i t) 2 P)
    (horth : ∀ i t j, ∫ ω, Z i t ω j * E i t ω ∂P = 0)
    (hY : ∀ i t ω, Y i t ω = fittedPanel Z β₀ i t ω + E i t ω)
    (hQ : (panelGram P Z).PosDef) :
    (∀ b : K → ℝ, panelMoment P Z (Y - fittedPanel Z b) = 0 ↔ b = β₀) ∧
      β₀ = (panelGram P Z)⁻¹ *ᵥ panelMoment P Z Y := by
  let Q := panelGram P Z
  have hdet := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hInv (b : K → ℝ) : Q⁻¹ *ᵥ (Q *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mulVec]
  constructor
  · intro b
    have hid : Y - fittedPanel Z b =
        fun i t ω => fittedPanel Z (β₀ - b) i t ω + E i t ω := by
      funext i t ω
      simp only [Pi.sub_apply, hY, fittedPanel, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hid]
    unfold fittedPanel
    rw [panelMoment_eq_mulVec Z E hZ₂ hE₂ horth]
    constructor
    · intro h
      change Q *ᵥ (β₀ - b) = 0 at h
      have h' := hInv (β₀ - b)
      rw [h, Matrix.mulVec_zero] at h'
      exact (sub_eq_zero.mp h'.symm).symm
    · intro h
      subst b
      simp
  · have hY' : Y = fun i t ω => fittedPanel Z β₀ i t ω + E i t ω := by
      funext i t ω
      exact hY i t ω
    rw [hY']
    unfold fittedPanel
    rw [panelMoment_eq_mulVec Z E hZ₂ hE₂ horth]
    exact (hInv β₀).symm

set_option maxHeartbeats 750000 in
/-- ECON Theorem 18.1. The population normal-equation coefficient for the balanced panel
with two-way fixed effects is the structural coefficient. Treatment contrasts hold under
the potential-outcome model that keeps the included covariates fixed. -/
theorem theorem_18_1 {I T Ω : Type*} [Fintype I] [Fintype T] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    (hI : 2 ≤ Fintype.card I) (hT : 2 ≤ Fintype.card T)
    (D E : I → T → Ω → ℝ) (X : I → T → Ω → (Fin k → ℝ))
    (a : I → Ω → ℝ) (c : T → Ω → ℝ) (θ : ℝ) (β : Fin k → ℝ)
    (hD : ∀ i t, Measurable (D i t)) (hE : ∀ i t, Measurable (E i t))
    (hX : ∀ i, Measurable (fun ω t => X i t ω : Ω → T → Fin k → ℝ))
    (hD₂ : ∀ i t, MemLp (D i t) 2 P) (hE₂ : ∀ i t, MemLp (E i t) 2 P)
    (hX₂ : ∀ i t j, MemLp (fun ω => X i t ω j) 2 P)
    (hInd : iIndepFun (fun i ω => ((fun t => D i t ω), (fun t => X i t ω),
      (fun t => E i t ω))) P)
    (hMean : ∀ i s, P[E i s | MeasurableSpace.comap (fun ω t => X i t ω) inferInstance] =ᵐ[P] 0)
    (hCI : ∀ i t s, (D i t) ⟂ᵢ[(fun ω t' => X i t' ω), hX i; P] (E i s)) :

    let Z := panelRegressor D X
    let β₀ : Sum Unit (Fin k) → ℝ := Sum.elim (fun _ => θ) β
    let Y : I → T → Ω → ℝ := fun i t ω =>
      fittedPanel Z β₀ i t ω + (a i ω + c t ω) + E i t ω
    let Zd : I → T → Ω → Sum Unit (Fin k) → ℝ :=
      fun i t ω j => doubleWithin (fun ii tt => Z ii tt ω j) i t
    let Yd : I → T → Ω → ℝ := fun i t ω => doubleWithin (fun ii tt => Y ii tt ω) i t
    let Q := panelGram P Zd
    Q.PosDef →
      (∀ b : Sum Unit (Fin k) → ℝ,
        panelMoment P Zd (Yd - fittedPanel Zd b) = 0 ↔ b = β₀) ∧
      β₀ = Q⁻¹ *ᵥ panelMoment P Zd Yd ∧
      (∀ i t ω, let potential := fun d : ℝ =>
          θ * d + (∑ j, X i t ω j * β j) + a i ω + c t ω + E i t ω
        potential 1 - potential 0 = θ) := by
  classical
  let Z := panelRegressor D X
  let β₀ : Sum Unit (Fin k) → ℝ := Sum.elim (fun _ => θ) β
  let Y : I → T → Ω → ℝ := fun i t ω =>
    fittedPanel Z β₀ i t ω + (a i ω + c t ω) + E i t ω
  let Zd : I → T → Ω → Sum Unit (Fin k) → ℝ :=
    fun i t ω j => doubleWithin (fun ii tt => Z ii tt ω j) i t
  let Yd : I → T → Ω → ℝ := fun i t ω => doubleWithin (fun ii tt => Y ii tt ω) i t
  let Ed : I → T → Ω → ℝ := fun i t ω => doubleWithin (fun ii tt => E ii tt ω) i t
  change (panelGram P Zd).PosDef → _
  intro hQ
  have hIn : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have hTn : Nonempty T := Fintype.card_pos_iff.1 (by omega)
  have hZ₂ (i : I) (t : T) (j : Sum Unit (Fin k)) : MemLp (fun ω => Z i t ω j) 2 P :=
    panelRegressor_memLp hD₂ hX₂ i t j
  have hZd₂ (i : I) (t : T) (j : Sum Unit (Fin k)) : MemLp (fun ω => Zd i t ω j) 2 P :=
    within_memLp (fun ii tt => hZ₂ ii tt j) i t
  have hEd₂ (i : I) (t : T) : MemLp (Ed i t) 2 P := within_memLp hE₂ i t
  have hYd (i : I) (t : T) (ω : Ω) : Yd i t ω =
      fittedPanel Zd β₀ i t ω + Ed i t ω := by
    dsimp only [Yd, Y, fittedPanel]
    rw [doubleWithin_add, doubleWithin_add, doubleWithin_fixedEffects,
      add_zero, doubleWithin_sum_mul]
  have horth (i : I) (t : T) (j : Sum Unit (Fin k)) :
      ∫ ω, Zd i t ω j * Ed i t ω ∂P = 0 :=
    integral_doubleWithin_mul_eq_zero (fun ii tt => hZ₂ ii tt j) hE₂
      (fun ii tt ii' tt' =>
        panelRegressor_error_orthogonal hD hE hX hD₂ hE₂ hX₂ hInd hMean hCI ii tt ii' tt' j) i t
  obtain ⟨hnormal, hinv⟩ := panelNormalIdentification Zd Yd Ed β₀ hZd₂ hEd₂ horth hYd hQ
  refine ⟨hnormal, hinv, ?_⟩
  intro i t ω
  dsimp
  ring

def controlAverage {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, u i

private theorem centeredSumSquares {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (m : ℝ) :
    (∑ i, (u i - controlAverage u) ^ 2) =
      (∑ i, (u i - m) ^ 2) - (n : ℝ) * (controlAverage u - m) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsum : (∑ i, (u i - m)) = (n : ℝ) * (controlAverage u - m) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      controlAverage, mul_sub, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  have halg (i : Fin n) :
      (u i - controlAverage u) ^ 2 =
        (u i - m) ^ 2 - (u i - m) * (2 * (controlAverage u - m)) +
          (controlAverage u - m) ^ 2 := by ring
  simp only [halg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem clusterDID_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : n ≠ 0) (v : Option (Fin n) → Ω → ℝ)
    (hv₂ : ∀ i, MemLp (v i) 2 P) (hInd : iIndepFun v P)
    (m σ2 d : ℝ) (hMean : ∀ i, (∫ ω, v i ω ∂P) = m)
    (hVar : ∀ i, Var[v i; P] = σ2) :
    Var[(fun ω => v none ω - controlAverage fun i => v (some i) ω); P] =
      σ2 * ((n : ℝ) + 1) / n ∧
    (∫ ω, d / (n : ℝ)^2 * ∑ i, (v (some i) ω - controlAverage fun j => v (some j) ω)^2 ∂P) =
      d * ((n : ℝ) - 1) * σ2 / (n : ℝ)^2 := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let s : Ω → ℝ := fun ω => ∑ i : Fin n, v (some i) ω
  let a : Ω → ℝ := fun ω => controlAverage (fun i => v (some i) ω)
  have hs₂ : MemLp s 2 P := memLp_finsetSum Finset.univ (fun i _ => hv₂ (some i))
  have ha₂ : MemLp a 2 P := hs₂.const_mul _
  have ha_mean : (∫ ω, a ω ∂P) = m := by
    change (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, v (some i) ω ∂P) = m
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hv₂ (some i)).integrable (by norm_num))]
    simp [hMean, ← mul_assoc, inv_mul_cancel₀ hn']
  have hs_var : Var[s; P] = (n : ℝ) * σ2 := by
    change variance (fun ω => ∑ i : Fin n, v (some i) ω) P = _
    simp only [← Finset.sum_apply]
    rw [IndepFun.variance_sum (fun i _ => hv₂ (some i))]
    · simp [hVar]
    · intro i _ j _ hij
      exact hInd.indepFun (fun h => hij (Option.some.inj h))
  have ha_var : Var[a; P] = σ2 / n := by
    change variance (fun ω => (n : ℝ)⁻¹ * s ω) P = _
    rw [variance_const_mul, hs_var]
    field_simp
  refine ⟨?_, ?_⟩
  · let w := fun (i : Option (Fin n)) (ω : Ω) =>
      (if i.isNone then (1 : ℝ) else -(n : ℝ)⁻¹) * v i ω
    have hw₂ (i : Option (Fin n)) : MemLp (w i) 2 P := (hv₂ i).const_mul _
    have hwInd : iIndepFun w P := hInd.comp (fun i x => (if i.isNone then (1 : ℝ)
      else -(n : ℝ)⁻¹) * x) (fun _ => by fun_prop)
    have hsum : (fun ω => v none ω - controlAverage fun i => v (some i) ω) =
        ∑ i, w i := by
      funext ω
      simp only [Finset.sum_apply, Fintype.sum_option, w, Option.isNone_none, ↓reduceIte,
        one_mul, Option.isNone_some, Bool.false_eq_true, neg_mul, Finset.sum_neg_distrib,
        ← Finset.mul_sum, controlAverage, sub_eq_add_neg]
    rw [hsum, IndepFun.variance_sum (fun i _ => hw₂ i)]
    · simp only [w, variance_const_mul, hVar, Fintype.sum_option, Option.isNone_none,
        ↓reduceIte, one_pow, one_mul, Option.isNone_some, Bool.false_eq_true,
        neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro i _ j _ hij
      exact hwInd.indepFun hij
  · have hpow (g : Ω → ℝ) (hg : MemLp g 2 P) :
        Integrable (fun ω => (g ω - m)^2) P := by
      have h := hg.sub (memLp_const m)
      simp only [pow_two]
      change Integrable ((g - fun _ => m) * (g - fun _ => m)) P
      exact h.integrable_mul h
    have hmeanpow (i : Fin n) : (∫ ω, (v (some i) ω - m)^2 ∂P) = σ2 := by
      have hv := variance_eq_integral (hv₂ (some i)).aemeasurable
      rw [hMean, hVar] at hv
      exact hv.symm
    have hapow : (∫ ω, (a ω - m)^2 ∂P) = σ2 / n := by
      have hv := variance_eq_integral ha₂.aemeasurable
      rw [ha_mean, ha_var] at hv
      exact hv.symm
    have hpoint (ω : Ω) :
        (∑ i, (v (some i) ω - controlAverage fun j => v (some j) ω)^2) =
          (∑ i, (v (some i) ω - m)^2) - (n : ℝ) * (a ω - m)^2 :=
      centeredSumSquares hn _ m
    simp_rw [hpoint]
    rw [integral_const_mul, integral_sub (integrable_finsetSum _ (fun i _ => hpow _ (hv₂ (some i))))
      ((hpow _ ha₂).const_mul _), integral_finsetSum _ (fun i _ => hpow _ (hv₂ (some i))),
      integral_const_mul, hapow]
    simp only [hmeanpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

def periodAverage {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t, u t

def unitPeriodAverage {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ)
    (i : Option (Fin n)) (p : Bool) : ℝ :=
  if p then periodAverage (fun t : Fin post => Y i (.inr t))
  else periodAverage (fun t : Fin pre => Y i (.inl t))

def cellAverage {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (g p : Bool) : ℝ :=
  if g then unitPeriodAverage Y none p
  else controlAverage (fun i => unitPeriodAverage Y (some i) p)

def cellSize (n pre post : ℕ) (c : Bool × Bool) : ℝ :=
  (if c.1 then 1 else (n : ℝ)) * (if c.2 then (post : ℝ) else (pre : ℝ))

def cellScore {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ)
    (i : Option (Fin n)) (c : Bool × Bool) : ℝ :=
  if i.isNone = c.1 then
    if c.2 then ∑ t : Fin post, (Y i (.inr t) - cellAverage Y c.1 c.2)
    else ∑ t : Fin pre, (Y i (.inl t) - cellAverage Y c.1 c.2)
  else 0

private theorem periodSum_sub {m : ℕ} (hm : m ≠ 0) (u : Fin m → ℝ) (c : ℝ) :
    (∑ t, (u t - c)) = (m : ℝ) * (periodAverage u - c) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, periodAverage, mul_sub, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]

private theorem cellScore_eq {n pre post : ℕ}
    (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ)
    (i : Option (Fin n)) (g p : Bool) :
    cellScore Y i (g, p) = if i.isNone = g then
      (if p then (post : ℝ) else (pre : ℝ)) * (unitPeriodAverage Y i p - cellAverage Y g p)
      else 0 := by
  by_cases hg : i.isNone = g
  · cases p
    · simpa only [cellScore, hg, ↓reduceIte, Bool.false_eq_true, unitPeriodAverage] using
        periodSum_sub hp (fun t : Fin pre => Y i (.inl t)) (cellAverage Y g false)
    · simpa only [cellScore, hg, ↓reduceIte, unitPeriodAverage] using
        periodSum_sub hq (fun t : Fin post => Y i (.inr t)) (cellAverage Y g true)
  · simp [cellScore, hg]

private theorem cellScore_treated_eq_zero {n pre post : ℕ}
    (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (c : Bool × Bool) :
    cellScore Y none c = 0 := by
  rcases c with ⟨g, p⟩
  cases g <;> simp [cellScore_eq hp hq, cellAverage]

private theorem cellScore_treatedCoordinate_eq_zero {n pre post : ℕ}
    (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) (p : Bool) :
    cellScore Y i (true, p) = 0 := by
  cases i with
  | none => exact cellScore_treated_eq_zero hp hq Y _
  | some _ => simp [cellScore]

private theorem controlAverage_sub {n : ℕ} (u v : Fin n → ℝ) :
    controlAverage (fun i => u i - v i) = controlAverage u - controlAverage v := by
  simp [controlAverage, Finset.sum_sub_distrib, mul_sub]

def normalizedCellScore {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ)
    (i : Option (Fin n)) (c : Bool × Bool) : ℝ :=
  (cellSize n pre post c)⁻¹ * cellScore Y i c

private theorem normalizedCellScore_control {n pre post : ℕ}
    (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Fin n) (p : Bool) :
    normalizedCellScore Y (some i) (false, p) =
      (n : ℝ)⁻¹ * (unitPeriodAverage Y (some i) p - cellAverage Y false p) := by
  have hp' : (pre : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [normalizedCellScore, cellScore_eq hp hq, Option.isNone_some, ↓reduceIte,
    cellSize, Bool.false_eq_true]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    field_simp

def unitGain {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) : ℝ :=
  unitPeriodAverage Y i true - unitPeriodAverage Y i false

def contrastCellScore {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) : ℝ :=
  (normalizedCellScore Y i (true, true) - normalizedCellScore Y i (true, false)) -
    (normalizedCellScore Y i (false, true) - normalizedCellScore Y i (false, false))

private theorem contrastCellScore_control {n pre post : ℕ}
    (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Fin n) :
    contrastCellScore Y (some i) =
      -(n : ℝ)⁻¹ * (unitGain Y (some i) - controlAverage (fun j => unitGain Y (some j))) := by
  unfold contrastCellScore
  rw [normalizedCellScore_control hn hp hq, normalizedCellScore_control hn hp hq]
  simp only [normalizedCellScore, cellScore_treatedCoordinate_eq_zero hp hq, mul_zero,
    sub_self, zero_sub, unitGain, controlAverage_sub, cellAverage, Bool.false_eq_true, ↓reduceIte]
  ring

private theorem contrastCellScore_treated {n pre post : ℕ}
    (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) :
    contrastCellScore Y none = 0 := by
  simp [contrastCellScore, normalizedCellScore, cellScore_treated_eq_zero hp hq]

def clusteredCellCovariance {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (d : ℝ) :
    Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun c c' => d * ∑ i, normalizedCellScore Y i c * normalizedCellScore Y i c'

private theorem clusteredCellCovariance_singular {n pre post : ℕ}
    (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (d : ℝ) :
    (clusteredCellCovariance Y d).det = 0 ∧
      (∀ p, clusteredCellCovariance Y d (true, p) (true, p) = 0) := by
  have hr (p : Bool) (c' : Bool × Bool) :
      clusteredCellCovariance Y d (true, p) c' = 0 := by
    simp [clusteredCellCovariance, normalizedCellScore, cellScore_treatedCoordinate_eq_zero hp hq]
  exact ⟨Matrix.det_eq_zero_of_row_eq_zero (true, false) (hr false), fun p => hr p _⟩

private theorem contrastCellVariance_eq {n pre post : ℕ}
    (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (d : ℝ) :
    d * (∑ i, (contrastCellScore Y i)^2) =
      d / (n : ℝ)^2 * ∑ i, (unitGain Y (some i) - controlAverage (fun j => unitGain Y (some j)))^2 := by
  rw [Fintype.sum_option, contrastCellScore_treated hp hq, zero_pow (by decide : 2 ≠ 0), zero_add]
  simp_rw [contrastCellScore_control hn hp hq, mul_pow, neg_sq, inv_pow, ← Finset.mul_sum]
  ring

def centered {I : Type*} [Fintype I] (f : I → ℝ) (i : I) : ℝ :=
  ∑ j, centerWeight i j * f j

private theorem centered_eq {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    centered f i = f i - (Fintype.card I : ℝ)⁻¹ * ∑ j, f j := by
  classical
  simp [centered, centerWeight, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem doubleWithin_centered {I T : Type*} [Fintype I] [Fintype T]
    (V : I → T → ℝ) (i : I) (t : T) :
    doubleWithin V i t = centered (fun j => centered (V j) t) i := by
  unfold doubleWithin centered
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

private theorem weighted_centered {T : Type*} [Fintype T]
    (w y : T → ℝ) (hw : ∑ t, w t = 0) :
    (∑ t, w t * centered y t) = ∑ t, w t * y t := by
  simp only [centered_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
    zero_mul, sub_zero]

private theorem weighted_doubleWithin {I T : Type*} [Fintype I] [Fintype T]
    (w : T → ℝ) (hw : ∑ t, w t = 0) (Y : I → T → ℝ) (i : I) :
    (∑ t, w t * doubleWithin Y i t) =
      centered (fun j => ∑ t, w t * Y j t) i := by
  simp only [doubleWithin_centered, centered]
  calc
    (∑ t, w t * ∑ j, centerWeight i j * ∑ s, centerWeight t s * Y j s) =
        ∑ t, ∑ j, w t * (centerWeight i j * ∑ s, centerWeight t s * Y j s) := by
      simp only [Finset.mul_sum]
    _ = ∑ j, ∑ t, w t * (centerWeight i j * ∑ s, centerWeight t s * Y j s) := Finset.sum_comm
    _ = ∑ j, centerWeight i j * ∑ t, w t * Y j t := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      have hwY := weighted_centered w (Y j) hw
      have hmove (t : T) : w t * (centerWeight i j * ∑ s, centerWeight t s * Y j s) =
          centerWeight i j * (w t * ∑ s, centerWeight t s * Y j s) := by ring
      simp_rw [hmove]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact congrArg (fun x => centerWeight i j * x) hwY

def treatUnit {n : ℕ} (i : Option (Fin n)) : ℝ := if i.isNone then 1 else 0

def postPeriod {pre post : ℕ} (t : Fin pre ⊕ Fin post) : ℝ :=
  t.elim (fun _ => 0) (fun _ => 1)

def unitWeight {n : ℕ} (i : Option (Fin n)) : ℝ :=
  treatUnit i - ((n : ℝ) + 1)⁻¹

def periodWeight {pre post : ℕ} (t : Fin pre ⊕ Fin post) : ℝ :=
  postPeriod t - (post : ℝ) / ((pre : ℝ) + post)

private theorem treatUnit_centered {n : ℕ} (i : Option (Fin n)) :
    centered treatUnit i = unitWeight i := by
  rw [centered_eq]
  simp [unitWeight, treatUnit]

private theorem postPeriod_centered {pre post : ℕ} (t : Fin pre ⊕ Fin post) :
    centered postPeriod t = periodWeight t := by
  rw [centered_eq]
  simp [periodWeight, postPeriod, Fintype.sum_sum_type, div_eq_mul_inv, mul_comm]

private theorem doubleWithin_treatment {n pre post : ℕ} (i : Option (Fin n))
    (t : Fin pre ⊕ Fin post) :
    doubleWithin (fun j s => treatUnit j * postPeriod s) i t = unitWeight i * periodWeight t := by
  simp only [doubleWithin_centered, centered]
  calc
    (∑ j, centerWeight i j * ∑ s, centerWeight t s * (treatUnit j * postPeriod s)) =
        ∑ j, (centerWeight i j * treatUnit j) * ∑ s, centerWeight t s * postPeriod s := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [← Finset.sum_mul]
      exact congrArg₂ (· * ·) (treatUnit_centered i) (postPeriod_centered t)

private theorem periodWeight_sum_zero {pre post : ℕ} (hp : pre ≠ 0) :
    (∑ t : Fin pre ⊕ Fin post, periodWeight t) = 0 := by
  have hN : ((pre : ℝ) + post) ≠ 0 := by
    have h : 0 < (pre : ℝ) := by positivity
    positivity
  simp only [Fintype.sum_sum_type, periodWeight, postPeriod, Sum.elim_inl, Sum.elim_inr,
    zero_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

def periodFactor (pre post : ℕ) : ℝ := (pre : ℝ) * post / ((pre : ℝ) + post)

private theorem periodWeighted_gain {n pre post : ℕ} (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) :
    (∑ t, periodWeight t * Y i t) = periodFactor pre post * unitGain Y i := by
  have hp' : (pre : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  have hN : ((pre : ℝ) + post) ≠ 0 := by
    have h : 0 < (pre : ℝ) := by positivity
    positivity
  simp only [Fintype.sum_sum_type, periodWeight, postPeriod, Sum.elim_inl, Sum.elim_inr,
    zero_sub, ← Finset.mul_sum, periodFactor, unitGain, unitPeriodAverage, ↓reduceIte,
    Bool.false_eq_true, periodAverage]
  field_simp
  ring

private theorem periodWeight_square_sum {n pre post : ℕ} (hp : pre ≠ 0) (hq : post ≠ 0) :
    (∑ t : Fin pre ⊕ Fin post, (periodWeight t)^2) = periodFactor pre post := by
  have hcent := weighted_centered (periodWeight (pre := pre) (post := post))
    postPeriod (periodWeight_sum_zero (post := post) hp)
  simp only [postPeriod_centered, ← pow_two] at hcent
  rw [hcent, periodWeighted_gain (n := n) hp hq (fun _ t => postPeriod t) none]
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  simp [unitGain, unitPeriodAverage, periodAverage, postPeriod, hq']

private theorem unitWeight_centered_gain {n : ℕ} (hn : n ≠ 0) (u : Option (Fin n) → ℝ) :
    (∑ i, unitWeight i * centered u i) =
      ((n : ℝ) / ((n : ℝ) + 1)) * (u none - controlAverage (fun i => u (some i))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hw : (∑ i : Option (Fin n), unitWeight i) = 0 := by
    simp only [Fintype.sum_option, unitWeight, treatUnit, Option.isNone_none, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, zero_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [weighted_centered unitWeight u hw]
  simp only [Fintype.sum_option, unitWeight, treatUnit, Option.isNone_none, Option.isNone_some,
    Bool.false_eq_true, ↓reduceIte, zero_sub, ← Finset.mul_sum, controlAverage]
  field_simp
  ring

private theorem unitWeight_square_sum {n : ℕ} (hn : n ≠ 0) :
    (∑ i : Option (Fin n), (unitWeight i)^2) = (n : ℝ) / ((n : ℝ) + 1) := by
  have h := unitWeight_centered_gain hn treatUnit
  simp only [treatUnit_centered, ← pow_two] at h
  simpa [controlAverage, treatUnit] using h

def withinTreatment {n pre post : ℕ} (i : Option (Fin n)) (t : Fin pre ⊕ Fin post) : ℝ :=
  doubleWithin (fun j s => treatUnit j * postPeriod s) i t

def withinOutcome {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ)
    (i : Option (Fin n)) (t : Fin pre ⊕ Fin post) : ℝ :=
  doubleWithin Y i t

def withinBread (n pre post : ℕ) : ℝ :=
  ∑ i : Option (Fin n), ∑ t : Fin pre ⊕ Fin post, (withinTreatment i t)^2

def withinSlope {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) : ℝ :=
  (∑ i, ∑ t, withinTreatment i t * withinOutcome Y i t) / withinBread n pre post

def normalizedWithinScore {n pre post : ℕ}
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) : ℝ :=
  (∑ t, withinTreatment i t * (withinOutcome Y i t - withinTreatment i t * withinSlope Y)) /
    withinBread n pre post

private theorem withinBread_eq {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0) :
    withinBread n pre post = ((n : ℝ) / ((n : ℝ) + 1)) * periodFactor pre post := by
  simp only [withinBread, withinTreatment, doubleWithin_treatment, mul_pow, ← Finset.mul_sum,
    periodWeight_square_sum (n := n) hp hq, ← Finset.sum_mul, unitWeight_square_sum hn]

private theorem withinCross_eq {n pre post : ℕ} (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) :
    (∑ t, withinTreatment i t * withinOutcome Y i t) =
      unitWeight i * (periodFactor pre post * centered (unitGain Y) i) := by
  simp only [withinTreatment, withinOutcome, doubleWithin_treatment, mul_assoc, ← Finset.mul_sum]
  rw [weighted_doubleWithin _ (periodWeight_sum_zero hp), centered]
  simp_rw [periodWeighted_gain hp hq, mul_left_comm (centerWeight _ _) (periodFactor _ _),
    ← Finset.mul_sum]
  rfl

private theorem withinSlope_eq_DiD {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) :
    withinSlope Y = unitGain Y none - controlAverage (fun i => unitGain Y (some i)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp' : (pre : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  have hK : periodFactor pre post ≠ 0 := by unfold periodFactor; positivity
  unfold withinSlope
  simp only [withinCross_eq hp hq, mul_left_comm _ (periodFactor pre post), ← Finset.mul_sum,
    unitWeight_centered_gain hn, withinBread_eq hn hp hq]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem centered_after_DiD {n : ℕ} (hn : n ≠ 0) (u : Option (Fin n) → ℝ)
    (i : Option (Fin n)) :
    centered u i - unitWeight i * (u none - controlAverage (fun j => u (some j))) =
      match i with
      | none => 0
      | some j => u (some j) - controlAverage (fun j => u (some j)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcard : (Fintype.card (Option (Fin n)) : ℝ) = (n : ℝ) + 1 := by simp
  cases i <;> simp only [centered_eq, hcard, Fintype.sum_option, unitWeight, treatUnit,
    Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, controlAverage]
  all_goals field_simp
  all_goals ring

private theorem normalizedWithinScore_eq {n pre post : ℕ}
    (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (i : Option (Fin n)) :
    normalizedWithinScore Y i = contrastCellScore Y i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp' : (pre : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  have hK : periodFactor pre post ≠ 0 := by unfold periodFactor; positivity
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsq : (∑ t : Fin pre ⊕ Fin post, (withinTreatment i t)^2) =
      (unitWeight i)^2 * periodFactor pre post := by
    simp only [withinTreatment, doubleWithin_treatment, mul_pow, ← Finset.mul_sum,
      periodWeight_square_sum (n := n) hp hq]
  have hnum :
      (∑ t, withinTreatment i t * (withinOutcome Y i t - withinTreatment i t * withinSlope Y)) =
        unitWeight i * periodFactor pre post *
          (centered (unitGain Y) i - unitWeight i * withinSlope Y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← pow_two, ← Finset.sum_mul]
    rw [withinCross_eq hp hq, hsq]
    ring
  unfold normalizedWithinScore
  rw [hnum, withinBread_eq hn hp hq, withinSlope_eq_DiD hn hp hq, centered_after_DiD hn]
  cases i with
  | none => simp [contrastCellScore_treated hp hq]
  | some j =>
    rw [contrastCellScore_control hn hp hq]
    simp only [unitWeight, treatUnit, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_sub]
    field_simp

def cellIndicator {n pre post : ℕ}
    (i : Option (Fin n)) (t : Fin pre ⊕ Fin post) (c : Bool × Bool) : ℝ :=
  if i.isNone = c.1 ∧ t.isRight = c.2 then 1 else 0

def cellGram (n pre post : ℕ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun c c' => ∑ i : Option (Fin n), ∑ t : Fin pre ⊕ Fin post,
    cellIndicator i t c * cellIndicator i t c'

private theorem cellGram_eq (n pre post : ℕ) :
    cellGram n pre post = Matrix.diagonal (cellSize n pre post) := by
  ext c c'
  rcases c with ⟨g,p⟩
  rcases c' with ⟨g',p'⟩
  cases g <;> cases p <;> cases g' <;> cases p' <;>
    simp [cellGram, cellIndicator, cellSize, Fintype.sum_sum_type]

private theorem cellGram_unit {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0) :
    IsUnit (cellGram n pre post) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [cellGram_eq, Matrix.det_diagonal]
  apply isUnit_iff_ne_zero.2
  apply Finset.prod_ne_zero_iff.2
  intro c _
  obtain ⟨g,p⟩ := c
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp' : (pre : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  cases g <;> cases p <;> simp [cellSize, hn', hp', hq']


private theorem cellSize_ne_zero {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (c : Bool × Bool) : cellSize n pre post c ≠ 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp' : (pre : ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (post : ℝ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨g,p⟩ := c
  cases g <;> cases p <;> simp [cellSize, hn', hp', hq']

def cellMeat {n pre post : ℕ} (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) :
    Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun c c' => ∑ i, cellScore Y i c * cellScore Y i c'

private theorem clusteredCellCovariance_sandwich {n pre post : ℕ}
    (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (d : ℝ) :
    clusteredCellCovariance Y d = d • ((cellGram n pre post)⁻¹ * cellMeat Y * (cellGram n pre post)⁻¹) := by
  have hinv : (cellGram n pre post)⁻¹ = Matrix.diagonal (fun c => (cellSize n pre post c)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [cellGram_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    exact inv_mul_cancel₀ (cellSize_ne_zero hn hp hq c)
  rw [hinv]
  ext c c'
  change d * (∑ i, normalizedCellScore Y i c * normalizedCellScore Y i c') =
    d * ((Matrix.diagonal (fun a => (cellSize n pre post a)⁻¹) * cellMeat Y) *
      Matrix.diagonal (fun a => (cellSize n pre post a)⁻¹)) c c'
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, cellMeat, normalizedCellScore,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  funext i
  ring

private theorem cellMean_normal {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (c : Bool × Bool) :
    ∑ i, cellScore Y i c = 0 := by
  obtain ⟨g,p⟩ := c
  cases g with
  | true => simp [cellScore_treatedCoordinate_eq_zero hp hq]
  | false =>
    rw [Fintype.sum_option, cellScore_treated_eq_zero hp hq, zero_add]
    simp only [cellScore_eq hp hq, Option.isNone_some, ↓reduceIte, ← Finset.mul_sum,
      cellAverage, Bool.false_eq_true]
    have h := periodSum_sub hn (fun i => unitPeriodAverage Y (some i) p)
      (controlAverage (fun j => unitPeriodAverage Y (some j) p))
    change (∑ i, (unitPeriodAverage Y (some i) p -
      controlAverage (fun j => unitPeriodAverage Y (some j) p))) =
        (n : ℝ) * (controlAverage (fun i => unitPeriodAverage Y (some i) p) -
          controlAverage (fun i => unitPeriodAverage Y (some i) p)) at h
    simp only [h, sub_self, mul_zero]

/-- ECON Result (18.9 cluster-robust variance degeneracy with a single treated unit).
The treated-cell cluster scores vanish and the cell-basis covariance is singular.
Both regressions report the same variance for the treatment contrast. Under independent
clusters with a common mean and variance, the exact expected reported variance uses only
the control variance, while the true variance also includes that of the treated unit. -/
theorem result_18_9_cluster_robust_variance_degeneracy
    {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0)
    (Y : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) (d : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : Option (Fin n) → Ω → ℝ) (hv₂ : ∀ i, MemLp (v i) 2 P)
    (hInd : iIndepFun v P) (m σ2 : ℝ)
    (hMean : ∀ i, (∫ ω, v i ω ∂P) = m) (hVar : ∀ i, Var[v i; P] = σ2) :
    IsUnit (cellGram n pre post) ∧ (∀ c, (∑ i, cellScore Y i c) = 0) ∧
    (∀ c, cellScore Y none c = 0) ∧
    (∀ i p, cellScore Y i (true, p) = 0) ∧
    clusteredCellCovariance Y d = d • ((cellGram n pre post)⁻¹ * cellMeat Y * (cellGram n pre post)⁻¹) ∧
    (clusteredCellCovariance Y d).det = 0 ∧
    (∀ p, clusteredCellCovariance Y d (true, p) (true, p) = 0) ∧
    withinSlope Y = unitGain Y none - controlAverage (fun i => unitGain Y (some i)) ∧
    (d * (∑ i, (contrastCellScore Y i)^2) =
      d / (n : ℝ)^2 * ∑ i, (unitGain Y (some i) - controlAverage (fun j => unitGain Y (some j)))^2) ∧
    (d * (∑ i, (normalizedWithinScore Y i)^2) =
      d / (n : ℝ)^2 * ∑ i, (unitGain Y (some i) - controlAverage (fun j => unitGain Y (some j)))^2) ∧
    Var[(fun ω => v none ω - controlAverage fun i => v (some i) ω); P] =
      σ2 * ((n : ℝ) + 1) / n ∧
    (∫ ω, d / (n : ℝ)^2 * ∑ i, (v (some i) ω - controlAverage fun j => v (some j) ω)^2 ∂P) =
      d * ((n : ℝ) - 1) * σ2 / (n : ℝ)^2 := by
  obtain ⟨hdet, hdiag⟩ := clusteredCellCovariance_singular hp hq Y d
  refine ⟨cellGram_unit hn hp hq, cellMean_normal hn hp hq Y,
    cellScore_treated_eq_zero hp hq Y, cellScore_treatedCoordinate_eq_zero hp hq Y,
    clusteredCellCovariance_sandwich hn hp hq Y d, hdet, hdiag, withinSlope_eq_DiD hn hp hq Y, contrastCellVariance_eq hn hp hq Y d, ?_,
    clusterDID_moments hn v hv₂ hInd m σ2 d hMean hVar⟩
  simp_rw [normalizedWithinScore_eq hn hp hq]
  exact contrastCellVariance_eq hn hp hq Y d


/-- ECON Result (18.9 cluster-robust variance degeneracy with a single treated unit).
Linked form of part (c). For a random panel whose unit gains are
`ΔȲ_i = θ·1{i treated} + v_i` with independent `v_i` of common mean and variance `σ²`, the
TWFE within estimator `θ̂ = Σ D̈ Ÿ / Σ D̈²` equals `θ + v_0 - v̄_ctrl`, has variance
`σ² (n+1)/n`, and the cluster-robust variance `d Σ_i (Σ_t D̈_it ε̂_it / Σ D̈²)²` has
expectation `d (n-1) σ² / n²` (here `n = N - 1` controls). -/
theorem result_18_9_cluster_robust_variance_degeneracy_linked
    {n pre post : ℕ} (hn : n ≠ 0) (hp : pre ≠ 0) (hq : post ≠ 0) (d θ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Yω : Ω → Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ)
    (v : Option (Fin n) → Ω → ℝ) (hv₂ : ∀ i, MemLp (v i) 2 P)
    (hInd : iIndepFun v P) (m σ2 : ℝ)
    (hMean : ∀ i, (∫ ω, v i ω ∂P) = m) (hVar : ∀ i, Var[v i; P] = σ2)
    (hGain : ∀ ω i,
      (post : ℝ)⁻¹ * (∑ t : Fin post, Yω ω i (.inr t)) -
        (pre : ℝ)⁻¹ * (∑ t : Fin pre, Yω ω i (.inl t)) =
      (if i.isNone then θ else 0) + v i ω) :
    let Dd : Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ := fun i t =>
      doubleWithin (fun j s => (if j.isNone then (1 : ℝ) else 0) *
        Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) s) i t
    let bread : ℝ := ∑ i, ∑ t, (Dd i t) ^ 2
    let θhat : (Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) → ℝ := fun Y =>
      (∑ i, ∑ t, Dd i t * doubleWithin Y i t) / bread
    let Vhat : (Option (Fin n) → (Fin pre ⊕ Fin post) → ℝ) → ℝ := fun Y =>
      d * ∑ i, ((∑ t, Dd i t * (doubleWithin Y i t - Dd i t * θhat Y)) / bread) ^ 2
    (∀ ω, θhat (Yω ω) = θ + (v none ω - (n : ℝ)⁻¹ * ∑ i, v (some i) ω)) ∧
    Var[fun ω => θhat (Yω ω); P] = σ2 * ((n : ℝ) + 1) / n ∧
    (∫ ω, Vhat (Yω ω) ∂P) = d * ((n : ℝ) - 1) * σ2 / (n : ℝ) ^ 2 := by
  intro Dd bread θhat Vhat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hvarZ, hintZ⟩ :=
    result_18_9_cluster_robust_variance_degeneracy hn hp hq (fun _ _ => (0 : ℝ)) d v hv₂ hInd
      m σ2 hMean hVar
  have hθ (ω : Ω) : θhat (Yω ω) = θ + (v none ω - (n : ℝ)⁻¹ * ∑ i, v (some i) ω) := by
    obtain ⟨-, -, -, -, -, -, -, hslope, -⟩ :=
      result_18_9_cluster_robust_variance_degeneracy hn hp hq (Yω ω) d v hv₂ hInd m σ2 hMean hVar
    have h1 : θhat (Yω ω) =
        ((post : ℝ)⁻¹ * (∑ t : Fin post, Yω ω none (.inr t)) -
          (pre : ℝ)⁻¹ * (∑ t : Fin pre, Yω ω none (.inl t))) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((post : ℝ)⁻¹ * (∑ t : Fin post, Yω ω (some i) (.inr t)) -
          (pre : ℝ)⁻¹ * (∑ t : Fin pre, Yω ω (some i) (.inl t))) := hslope
    rw [h1]
    simp only [hGain, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      zero_add]
    ring
  have hV (ω : Ω) : Vhat (Yω ω) =
      d / (n : ℝ) ^ 2 * ∑ i : Fin n, (v (some i) ω - (n : ℝ)⁻¹ * ∑ j, v (some j) ω) ^ 2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hscore, -⟩ :=
      result_18_9_cluster_robust_variance_degeneracy hn hp hq (Yω ω) d v hv₂ hInd m σ2 hMean hVar
    have h2 : Vhat (Yω ω) = d / (n : ℝ) ^ 2 * ∑ i : Fin n,
        (((post : ℝ)⁻¹ * (∑ t : Fin post, Yω ω (some i) (.inr t)) -
          (pre : ℝ)⁻¹ * (∑ t : Fin pre, Yω ω (some i) (.inl t))) -
        (n : ℝ)⁻¹ * ∑ j : Fin n, ((post : ℝ)⁻¹ * (∑ t : Fin post, Yω ω (some j) (.inr t)) -
          (pre : ℝ)⁻¹ * (∑ t : Fin pre, Yω ω (some j) (.inl t)))) ^ 2 := hscore
    rw [h2]
    simp only [hGain, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_add]
  refine ⟨hθ, ?_, ?_⟩
  · have hZ : MemLp (fun ω => v none ω - (n : ℝ)⁻¹ * ∑ i, v (some i) ω) 2 P :=
      (hv₂ none).sub ((memLp_finsetSum Finset.univ (fun i _ => hv₂ (some i))).const_mul _)
    have hfun : (fun ω => θhat (Yω ω)) =
        fun ω => (v none ω - (n : ℝ)⁻¹ * ∑ i, v (some i) ω) + θ := by
      funext ω
      rw [hθ ω]
      ring
    rw [hfun, variance_add_const hZ.aestronglyMeasurable θ]
    exact hvarZ
  · rw [integral_congr_ae (Eventually.of_forall hV)]
    exact hintZ

/-- ECON Result (18.9 cluster-robust variance degeneracy with a single treated unit).
The quotient of the expected reported variance and the true variance cancels the
common positive cluster variance. -/
theorem clusteredDiDBiasRatio {n : ℕ} (hn : n ≠ 0) (d σ2 : ℝ) (hσ2 : 0 < σ2) :
    (d * ((n : ℝ) - 1) * σ2 / (n : ℝ)^2) / (σ2 * ((n : ℝ) + 1) / n) =
      d * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- ECON Result (18.9 cluster-robust variance degeneracy with a single treated unit).
For a nonnegative bounded degrees-of-freedom adjustment, the ratio of expected
reported variance to true variance tends to zero as the number of controls grows. -/
theorem clusteredDiDBiasRatio_tendsto_zero (D : ℕ → ℝ) (C : ℝ)
    (hD₀ : ∀ n, 0 ≤ D n) (hD₁ : ∀ n, D n ≤ C) :
    Tendsto (fun n : ℕ => D n * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have hInf : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hBound : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hInf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (mul_nonneg (hD₀ n) (sub_nonneg.mpr hn')) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn'
    have hN : 0 < (n : ℝ) + 1 := by positivity
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hN.le
    apply (div_le_iff₀ hpos).2
    calc
      D n * ((n : ℝ) - 1) ≤ D n * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (hD₀ n)
      _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right (hD₁ n) hpos.le

end

end Hansen_METRICS.Ch18

