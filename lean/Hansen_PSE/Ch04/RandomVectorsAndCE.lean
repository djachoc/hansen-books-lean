import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Density
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin

/-!
PSE Chapter 4, Part 3: Vector Inequalities, Random Vectors, Transformations, Convolutions,
Conditional Expectation Existence, and Identification (Sections 4.18-4.26).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch04

/-! ### Sections 4.18-4.20: Deterministic Vector Inequalities and Multivariate Covariance Matrices -/

/-- PSE Theorem 4.17.
Scalar triangle inequality for a finite sum: `|∑ j ∈ s, x j| ≤ ∑ j ∈ s, |x j|`. -/
theorem theorem_4_17 {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    |∑ j ∈ s, x j| ≤ ∑ j ∈ s, |x j| :=
  Finset.abs_sum_le_sum_abs x s

/-- PSE Theorem 4.17.
Specialization of the finite-sum triangle inequality to `Fin m`. -/
theorem theorem_4_17_fin {m : ℕ} (x : Fin m → ℝ) :
    |∑ j : Fin m, x j| ≤ ∑ j : Fin m, |x j| :=
  Finset.abs_sum_le_sum_abs x Finset.univ

/-- PSE Theorem 4.18.
Euclidean-to-`ℓ₁` norm bound: for `x : EuclideanSpace ℝ (Fin m)`, `‖x‖ ≤ ∑ i, |x i|`. -/
theorem theorem_4_18 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ∑ i : Fin m, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have hsum_nn : 0 ≤ ∑ i : Fin m, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.sqrt_le_left hsum_nn]
  simpa only [Real.norm_eq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin m => |x i|)
      (fun i _ => abs_nonneg _)

/-- PSE Theorem 4.19.
Schwarz inequality on `EuclideanSpace ℝ (Fin m)`: `|⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖`. -/
theorem theorem_4_19 {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y

/-- PSE Theorem 4.19.
Coordinate dot-product form of the Schwarz inequality on `EuclideanSpace ℝ (Fin m)`:
`|∑ i, x i * y i| ≤ ‖x‖ * ‖y‖`. -/
theorem theorem_4_19_sum {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    |∑ i : Fin m, x i * y i| ≤ ‖x‖ * ‖y‖ := by
  have h := abs_real_inner_le_norm x y
  rw [PiLp.inner_apply] at h
  convert h using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- PSE Theorem 4.20.
Euclidean triangle inequality on `EuclideanSpace ℝ (Fin m)`: `‖x + y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem theorem_4_20 {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

/-- PSE Theorem 4.21.
`m × m` covariance matrix (Definition 4.21) of a random vector `X : Ω → EuclideanSpace ℝ (Fin m)`
with entries `Σ_{i j} = cov[X · i, X · j; P]`. -/
def covMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; P]

/-- PSE Theorem 4.21.
For any square-integrable random vector `X : Ω → EuclideanSpace ℝ (Fin m)` (`MemLp X 2 P`), its
covariance matrix `Σ = covMatrix X P` is symmetric (`Σᵀ = Σ`) and positive semidefinite
(`Σ.PosSemidef`). -/
theorem theorem_4_21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {m : ℕ} {X : Ω → EuclideanSpace ℝ (Fin m)} (hX : MemLp X 2 P) :
    (covMatrix X P).transpose = covMatrix X P ∧ (covMatrix X P).PosSemidef := by
  have hsymm : (covMatrix X P).transpose = covMatrix X P := by
    ext i j
    simp [covMatrix, covariance_comm]
  refine ⟨hsymm, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  · have hXi : ∀ i : Fin m, MemLp (fun ω => X ω i) 2 P := hX.eval_piLp
    have haX : ∀ i : Fin m, MemLp (fun ω => a i * X ω i) 2 P := fun i => (hXi i).const_mul (a i)
    have hquad : star a ⬝ᵥ (covMatrix X P *ᵥ a) =
        cov[fun ω => ∑ i : Fin m, a i * X ω i, fun ω => ∑ j : Fin m, a j * X ω j; P] := by
      rw [covariance_fun_sum_fun_sum haX haX]
      simp only [star_trivial, dotProduct, mulVec, covMatrix, of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    rw [hquad, covariance]
    exact integral_nonneg fun ω => mul_self_nonneg _

/-- PSE Theorem 4.22.
Mean and covariance matrix of a linear transformation `A X` (`Matrix.toEuclideanLin A ∘ X`) of a
square-integrable random vector `X : Ω → EuclideanSpace ℝ (Fin m)` by `A : Matrix (Fin q) (Fin m) ℝ`:
`𝔼[A X] = A (𝔼[X])` and `covMatrix (A X) P = A * covMatrix X P * Aᵀ`. -/
theorem theorem_4_22 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m q : ℕ} {X : Ω → EuclideanSpace ℝ (Fin m)} (hX : MemLp X 2 P)
    (A : Matrix (Fin q) (Fin m) ℝ) :
    (∫ ω, Matrix.toEuclideanLin A (X ω) ∂P) = Matrix.toEuclideanLin A (∫ ω, X ω ∂P) ∧
      covMatrix (fun ω => Matrix.toEuclideanLin A (X ω)) P =
        A * covMatrix X P * A.transpose := by
  have hXi : ∀ j : Fin m, MemLp (fun ω => X ω j) 2 P := hX.eval_piLp
  have hX_int : Integrable X P := hX.integrable one_le_two
  have h_apply : ∀ (x : EuclideanSpace ℝ (Fin m)) (r : Fin q),
      (Matrix.toEuclideanLin A x) r = ∑ j : Fin m, A r j * x j := by
    intro x r
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    exact L.integral_comp_comm hX_int
  · ext r s
    simp only [covMatrix, of_apply, h_apply]
    have hrX : ∀ j : Fin m, MemLp (fun ω => A r j * X ω j) 2 P := fun j => (hXi j).const_mul _
    have hsX : ∀ k : Fin m, MemLp (fun ω => A s k * X ω k) 2 P := fun k => (hXi k).const_mul _
    rw [covariance_fun_sum_fun_sum hrX hsX, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring

/-- PSE Theorem 4.22.
Mean part under `Integrable X P` alone (`𝔼‖X‖ < ∞` suffices):
`𝔼[A X] = A 𝔼[X]`. -/
theorem theorem_4_22_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m q : ℕ} {X : Ω → EuclideanSpace ℝ (Fin m)} (hX : Integrable X P)
    (A : Matrix (Fin q) (Fin m) ℝ) :
    (∫ ω, Matrix.toEuclideanLin A (X ω) ∂P) = Matrix.toEuclideanLin A (∫ ω, X ω ∂P) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.integral_comp_comm hX

/-- PSE Theorem 4.23.
A random vector `X : Ω → EuclideanSpace ℝ (Fin m)` is Bochner integrable (`𝔼‖X‖ < ∞`) if and only
if every coordinate `ω ↦ X ω j` is integrable (`𝔼|X_j| < ∞` for all `j`). -/
theorem theorem_4_23 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin m)) :
    Integrable X P ↔ ∀ j : Fin m, Integrable (fun ω => X ω j) P :=
  integrable_piLp_iff

/-! ### Sections 4.22-4.26: Multivariate Jacobian, Convolution, Conditional Expectation, Identification -/

/-- PSE Theorem 4.24.
Multivariate change-of-variables density formula on `EuclideanSpace ℝ (Fin m)`:
if `X` has density `pdf X P volume`, `g` is Borel measurable and injective, `V = range g`, `h` is
left-inverse to `g` on `ℝ^m` (so `h = g⁻¹` on `V` and `InjOn h V`), and `h` has Fréchet derivative
`h' y` within `V` at every `y ∈ V`, then `P.map (g ∘ X)` has Lebesgue density
`y ↦ V.indicator (fun y => ENNReal.ofReal |(h' y).det| * pdf X P volume (h y)) y`. -/
theorem theorem_4_24 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin m)} [HasPDF X P volume]
    {g h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {h' : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hg_meas : Measurable g) (hg_inj : Function.Injective g)
    (hinv : ∀ x, h (g x) = x)
    (hh' : ∀ y ∈ range g, HasFDerivWithinAt h (h' y) (range g) y) :
    P.map (g ∘ X) =
      volume.withDensity (fun y =>
        (range g).indicator
          (fun y => ENNReal.ofReal |(h' y).det| * pdf X P volume (h y)) y) := by
  let V : Set (EuclideanSpace ℝ (Fin m)) := range g
  have hV_meas : MeasurableSet V := by
    rw [show V = g '' univ from image_univ.symm]
    exact MeasurableSet.univ.image_of_measurable_injOn hg_meas hg_inj.injOn
  have hh_inj : InjOn h V := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
    rw [hinv x₁, hinv x₂] at heq
    rw [heq]
  have hX_aem : AEMeasurable X P := HasPDF.aemeasurable X P volume
  rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hX_aem]
  ext B hB
  rw [Measure.map_apply hg_meas hB,
    map_eq_setLIntegral_pdf X P volume (hg_meas hB),
    withDensity_apply _ hB]
  have hpre : g ⁻¹' B = h '' (B ∩ V) := by
    ext x
    constructor
    · intro hx
      exact ⟨g x, ⟨hx, ⟨x, rfl⟩⟩, hinv x⟩
    · rintro ⟨y, ⟨hyB, ⟨x₀, rfl⟩⟩, rfl⟩
      rwa [hinv x₀]
  have hBV_meas : MeasurableSet (B ∩ V) := hB.inter hV_meas
  rw [hpre,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBV_meas
      (fun y hy => (hh' y hy.2).mono inter_subset_right) (hh_inj.mono inter_subset_right),
    lintegral_indicator hV_meas, Measure.restrict_restrict hV_meas, inter_comm V B]

/-- PSE Theorem 4.24.
Version on a Borel set `U` with `P[X ∈ U] = 1` (`g` need only be one-to-one on `U`):
if `g` is Borel and injective on `U`, `h (g x) = x` for `x ∈ U`, and `h` has derivative `h' y`
within `V = g '' U` at every `y ∈ V`, then `g ∘ X` has Lebesgue density
`V.indicator (fun y => ENNReal.ofReal |(h' y).det| * pdf X P volume (h y))`. -/
theorem theorem_4_24_on {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin m)} [HasPDF X P volume]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : MeasurableSet U) (hXU : P (X ⁻¹' Uᶜ) = 0)
    {g h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {h' : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hg_meas : Measurable g) (hg_inj : InjOn g U)
    (hinv : ∀ x ∈ U, h (g x) = x)
    (hh' : ∀ y ∈ g '' U, HasFDerivWithinAt h (h' y) (g '' U) y) :
    P.map (g ∘ X) =
      volume.withDensity (fun y =>
        (g '' U).indicator
          (fun y => ENNReal.ofReal |(h' y).det| * pdf X P volume (h y)) y) := by
  have hV_meas : MeasurableSet (g '' U) := hU.image_of_measurable_injOn hg_meas hg_inj
  have hh_inj : InjOn h (g '' U) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [hinv x₁ hx₁, hinv x₂ hx₂] at heq
    rw [heq]
  have hX_aem : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hUc : P.map X Uᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX_aem hU.compl]
    exact hXU
  rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hX_aem]
  ext B hB
  rw [Measure.map_apply hg_meas hB, ← measure_inter_conull hUc,
    map_eq_setLIntegral_pdf X P volume ((hg_meas hB).inter hU),
    withDensity_apply _ hB]
  have hpre : g ⁻¹' B ∩ U = h '' (B ∩ g '' U) := by
    ext x
    constructor
    · rintro ⟨hxB, hxU⟩
      exact ⟨g x, ⟨hxB, x, hxU, rfl⟩, hinv x hxU⟩
    · rintro ⟨y, ⟨hyB, x₀, hx₀U, rfl⟩, rfl⟩
      rw [hinv x₀ hx₀U]
      exact ⟨hyB, hx₀U⟩
  have hBV_meas : MeasurableSet (B ∩ g '' U) := hB.inter hV_meas
  rw [hpre,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBV_meas
      (fun y hy => (hh' y hy.2).mono inter_subset_right) (hh_inj.mono inter_subset_right),
    lintegral_indicator hV_meas, Measure.restrict_restrict hV_meas, inter_comm (g '' U) B]

/-- PSE Theorem 4.25.
Convolution theorem: if `X` and `Y` are independent real random variables with Lebesgue densities
under a probability measure `P`, then `X + Y` has a Lebesgue density satisfying
`pdf (X + Y) P volume =ᵐ[volume] pdf X P volume ⋆ₗ[volume] pdf Y P volume`, and convolution is
commutative (`pdf X P volume ⋆ₗ[volume] pdf Y P volume = pdf Y P volume ⋆ₗ[volume] pdf X P volume`). -/
theorem theorem_4_25 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) [HasPDF X P volume] [HasPDF Y P volume] :
    HasPDF (X + Y) P volume ∧
      (pdf (X + Y) P volume =ᵐ[volume] (pdf X P volume ⋆ₗ[volume] pdf Y P volume)) ∧
      (pdf X P volume ⋆ₗ[volume] pdf Y P volume) = (pdf Y P volume ⋆ₗ[volume] pdf X P volume) :=
  ⟨hXY.add_hasPDF, hXY.pdf_add_eq_lconvolution_pdf, lconvolution_comm⟩

/-- PSE Theorem 4.26.
Existence and almost-everywhere uniqueness of the conditional expectation function:
for measurable `X : Ω → EuclideanSpace ℝ (Fin k)` and integrable `Y : Ω → ℝ` on a probability
space `(Ω, P)`, there exists a Borel-measurable `m : EuclideanSpace ℝ (Fin k) → ℝ` with
`Integrable (m ∘ X) P` satisfying `(4.8)` `∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, m (X ω) ∂P`
for every Borel set `A`, and any measurable `h` with `Integrable (h ∘ X) P` satisfying `(4.8)`
agrees with `m` `(P.map X)`-almost everywhere (`m =ᵐ[P.map X] h`). -/
theorem theorem_4_26 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∃ m : EuclideanSpace ℝ (Fin k) → ℝ,
      Measurable m ∧ Integrable (m ∘ X) P ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
        ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, m (X ω) ∂P) ∧
      (∀ h : EuclideanSpace ℝ (Fin k) → ℝ, Measurable h → Integrable (h ∘ X) P →
        (∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
          ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, h (X ω) ∂P) →
        m =ᵐ[P.map X] h) := by
  obtain ⟨m, hm_sm, hm_eq⟩ :=
    (stronglyMeasurable_condExp (μ := P) (m := MeasurableSpace.comap X inferInstance)
      (f := Y)).exists_eq_measurable_comp
  have hm : Measurable m := hm_sm.measurable
  have hmX_int : Integrable (m ∘ X) P := by
    rw [← hm_eq]
    exact integrable_condExp
  have hm_set : ∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
      ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, m (X ω) ∂P := by
    intro A hA
    have hce := setIntegral_condExp (μ := P) hX.comap_le hY ⟨A, hA, rfl⟩
    rw [hm_eq] at hce
    exact hce.symm
  refine ⟨m, hm, hmX_int, hm_set, ?_⟩
  intro h hh hhX_int hh_set
  have hh_ce : h ∘ X =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hY
      (fun s _ _ => hhX_int.integrableOn) ?_ ?_
    · rintro s ⟨A, hA, rfl⟩ _
      exact (hh_set A hA).symm
    · exact (hh.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
  have hm_ae_P : ∀ᵐ ω ∂P, m (X ω) = h (X ω) := by
    rw [hm_eq] at hh_ce
    exact hh_ce.symm
  have h_eq_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin k) | m x = h x} :=
    measurableSet_eq_fun hm hh
  exact (ae_map_iff hX.aemeasurable h_eq_meas).mpr hm_ae_P

/-- PSE Theorem 4.27.
Point identification predicate (Definition 4.23): a parameter map `τ : S → Θ` on a collection of
structures `S` with observation-law map `M : S → F` is identified if `τ` factors through the
observable law `M` (`∃ g : F → Θ, ∀ s, τ s = g (M s)`). -/
def IsIdentified {S F Θ : Type*} (M : S → F) (τ : S → Θ) : Prop :=
  ∃ g : F → Θ, ∀ s : S, τ s = g (M s)

/-- PSE Theorem 4.27.
Equivalence between functional identification (`∃ g, ∀ s, τ s = g (M s)`) and uniqueness of `τ s`
for each observable law `M s` (`M s₁ = M s₂ → τ s₁ = τ s₂`). -/
theorem isIdentified_iff {S F Θ : Type*} [Nonempty Θ] (M : S → F) (τ : S → Θ) :
    IsIdentified M τ ↔ ∀ s₁ s₂ : S, M s₁ = M s₂ → τ s₁ = τ s₂ := by
  constructor
  · rintro ⟨g, hg⟩ s₁ s₂ hM
    rw [hg s₁, hg s₂, hM]
  · intro hinj
    classical
    let defaultΘ : Θ := Classical.arbitrary Θ
    refine ⟨fun f => if h : ∃ s : S, M s = f then τ (Classical.choose h) else defaultΘ, fun s => ?_⟩
    have hex : ∃ s' : S, M s' = M s := ⟨s, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hinj s (Classical.choose hex) (Classical.choose_spec hex).symm

/-- PSE Theorem 4.27.
Identification of the conditional expectation function from the joint distribution:
if `(Y, X)` on `(Ω, P)` and `(Y', X')` on `(Ω', P')` share the same joint law
`P.map (fun ω => (Y ω, X ω)) = P'.map (fun ω' => (Y' ω', X' ω'))` with `Integrable Y P`, and
`m, m'` are Borel-measurable conditional expectation functions satisfying `(4.8)` on `(Ω, P)` and
`(Ω', P')` respectively, then `m =ᵐ[P.map X] m'`. -/
theorem theorem_4_27 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → ℝ}
    {X' : Ω' → EuclideanSpace ℝ (Fin k)} {Y' : Ω' → ℝ}
    (hX : Measurable X) (hY_meas : Measurable Y)
    (hX' : Measurable X') (hY'_meas : Measurable Y')
    (hlaw : P.map (fun ω => (Y ω, X ω)) = P'.map (fun ω' => (Y' ω', X' ω')))
    (hY : Integrable Y P)
    {m m' : EuclideanSpace ℝ (Fin k) → ℝ}
    (hm : Measurable m) (hm_int : Integrable (m ∘ X) P)
    (hm_eq : ∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
      ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, m (X ω) ∂P)
    (hm' : Measurable m') (hm'_int : Integrable (m' ∘ X') P')
    (hm'_eq : ∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
      ∫ ω' in X' ⁻¹' A, Y' ω' ∂P' = ∫ ω' in X' ⁻¹' A, m' (X' ω') ∂P') :
    m =ᵐ[P.map X] m' := by
  have hlaw_X : P.map X = P'.map X' := by
    have h1 : P.map X = (P.map (fun ω => (Y ω, X ω))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hY_meas.prodMk hX)]
      rfl
    have h2 : P'.map X' = (P'.map (fun ω' => (Y' ω', X' ω'))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hY'_meas.prodMk hX')]
      rfl
    rw [h1, hlaw, ← h2]
  have hm'_int_P : Integrable (m' ∘ X) P := by
    have hi : Integrable m' (P'.map X') :=
      (integrable_map_measure hm'.aestronglyMeasurable hX'.aemeasurable).mpr hm'_int
    rw [← hlaw_X] at hi
    exact (integrable_map_measure hm'.aestronglyMeasurable hX.aemeasurable).mp hi
  have hm'_eq_P : ∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
      ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ ω in X ⁻¹' A, m' (X ω) ∂P := by
    intro A hA
    let φ : ℝ × EuclideanSpace ℝ (Fin k) → ℝ :=
      ((univ : Set ℝ) ×ˢ A).indicator fun p => p.1
    have hφ_meas : Measurable φ := measurable_fst.indicator (MeasurableSet.univ.prod hA)
    have hLHS : ∫ ω in X ⁻¹' A, Y ω ∂P = ∫ p, φ p ∂P.map (fun ω => (Y ω, X ω)) := by
      rw [integral_map (hY_meas.prodMk hX).aemeasurable hφ_meas.aestronglyMeasurable,
        ← integral_indicator (hX hA)]
      congr 1 with ω
      by_cases hω : X ω ∈ A <;> simp [φ, hω]
    have hLHS' : ∫ ω' in X' ⁻¹' A, Y' ω' ∂P' = ∫ p, φ p ∂P'.map (fun ω' => (Y' ω', X' ω')) := by
      rw [integral_map (hY'_meas.prodMk hX').aemeasurable hφ_meas.aestronglyMeasurable,
        ← integral_indicator (hX' hA)]
      congr 1 with ω'
      by_cases hω' : X' ω' ∈ A <;> simp [φ, hω']
    have hRHS : ∫ ω in X ⁻¹' A, m' (X ω) ∂P = ∫ x in A, m' x ∂P.map X := by
      rw [setIntegral_map hA hm'.aestronglyMeasurable hX.aemeasurable]
    have hRHS' : ∫ ω' in X' ⁻¹' A, m' (X' ω') ∂P' = ∫ x in A, m' x ∂P'.map X' := by
      rw [setIntegral_map hA hm'.aestronglyMeasurable hX'.aemeasurable]
    rw [hLHS, hlaw, ← hLHS', hm'_eq A hA, hRHS', ← hlaw_X, ← hRHS]
  obtain ⟨m₀, _, _, _, huniq⟩ := theorem_4_26 P hX hY
  have h1 : m₀ =ᵐ[P.map X] m := huniq m hm hm_int hm_eq
  have h2 : m₀ =ᵐ[P.map X] m' := huniq m' hm' hm'_int_P hm'_eq_P
  exact h1.symm.trans h2

/-- PSE Theorem 4.27.
Model structure for an integrable scalar outcome `Y` and `k`-dimensional covariate `X` with
marginal covariate law `μX`. -/
structure CEModelOn (k : ℕ) (μX : Measure (EuclideanSpace ℝ (Fin k))) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [hP : IsProbabilityMeasure P]
  X : Ω → EuclideanSpace ℝ (Fin k)
  Y : Ω → ℝ
  hX : Measurable X
  hY_meas : Measurable Y
  hY_int : Integrable Y P
  hμX : P.map X = μX

attribute [instance] CEModelOn.mΩ CEModelOn.hP

/-- PSE Theorem 4.27.
Canonical `μX`-almost-everywhere equivalence class `[m]` of the conditional expectation function
associated with `s : CEModelOn k μX`. -/
def CEModelOn.ceClass {k : ℕ} {μX : Measure (EuclideanSpace ℝ (Fin k))}
    (s : CEModelOn k μX) : EuclideanSpace ℝ (Fin k) →ₘ[μX] ℝ :=
  AEEqFun.mk (Classical.choose (theorem_4_26 s.P s.hX s.hY_int))
    (Classical.choose_spec (theorem_4_26 s.P s.hX s.hY_int)).1.aestronglyMeasurable

/-- PSE Theorem 4.27.
Law-level identification (`IsIdentified`) of `[m] ∈ L⁰(μX)` from the joint Borel probability law
`P.map (fun ω => (Y ω, X ω))`. -/
theorem theorem_4_27_identified {k : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin k))) :
    IsIdentified
      (fun s : CEModelOn k μX => s.P.map (fun ω => (s.Y ω, s.X ω)))
      CEModelOn.ceClass := by
  rw [isIdentified_iff]
  intro s₁ s₂ hlaw
  let m₁ : EuclideanSpace ℝ (Fin k) → ℝ := Classical.choose (theorem_4_26 s₁.P s₁.hX s₁.hY_int)
  let m₂ : EuclideanSpace ℝ (Fin k) → ℝ := Classical.choose (theorem_4_26 s₂.P s₂.hX s₂.hY_int)
  have hspec₁ := Classical.choose_spec (theorem_4_26 s₁.P s₁.hX s₁.hY_int)
  have hspec₂ := Classical.choose_spec (theorem_4_26 s₂.P s₂.hX s₂.hY_int)
  have hae : m₁ =ᵐ[s₁.P.map s₁.X] m₂ :=
    theorem_4_27 s₁.P s₂.P s₁.hX s₁.hY_meas s₂.hX s₂.hY_meas hlaw s₁.hY_int
      hspec₁.1 hspec₁.2.1 hspec₁.2.2.1 hspec₂.1 hspec₂.2.1 hspec₂.2.2.1
  have hae' : m₁ =ᵐ[μX] m₂ := s₁.hμX ▸ hae
  exact AEEqFun.mk_eq_mk.mpr hae'

end Hansen_PSE.Ch04
