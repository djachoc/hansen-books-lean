import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Order.Compact

noncomputable section

open Filter Set Metric MeasureTheory ProbabilityTheory
open scoped Matrix Topology Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12

private def quadraticIV {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

private theorem quadraticIV_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (x : Fin d → ℝ) : quadraticIV A (c • x) = c^2 * quadraticIV A x := by
  rw [quadraticIV, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp [smul_eq_mul, pow_two, mul_assoc, quadraticIV]

private theorem continuous_quadraticIV (d : ℕ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => quadraticIV p.1 p.2) := by
  simp only [quadraticIV, dotProduct, Matrix.mulVec]
  fun_prop

/-- The minimum generalized Rayleigh quotient of the numerator and denominator matrices. -/
def minimumIVRayleigh {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin d → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x))}

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
The finite-sample quotient admits precisely the vectors with positive quadratic denominator. -/
def positiveIVRayleigh {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin d → ℝ, 0 < x ⬝ᵥ (B *ᵥ x) ∧
    r = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x))}

private theorem minimumIVRayleigh_eq_sphere {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    minimumIVRayleigh A B =
      sInf ((fun x => quadraticIV A x / quadraticIV B x) '' sphere (0 : Fin d → ℝ) 1) := by
  unfold minimumIVRayleigh
  congr 1
  ext r
  constructor
  · rintro ⟨x,hx,rfl⟩
    let c : ℝ := ‖x‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
    refine ⟨c • x, ?_, ?_⟩
    · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
    · change quadraticIV A (c • x) / quadraticIV B (c • x) = _
      rw [quadraticIV_smul, quadraticIV_smul, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]
      rfl
  · rintro ⟨x,hx,rfl⟩
    have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
    exact ⟨x, hx₀, rfl⟩

/-- On the domain where the denominator matrix is positive definite, the
minimum generalized Rayleigh quotient is jointly continuous at each pair. -/
theorem continuousAt_minimumIVRayleigh {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) :
    ContinuousAt (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      minimumIVRayleigh p.1 p.2) (A,B) := by
  let S := sphere (0 : Fin d → ℝ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hS₀ : S.Nonempty := by
    let j : Fin d := ⟨0,hd⟩
    refine ⟨Pi.single j 1, ?_⟩
    rw [show S = sphere (0 : Fin d → ℝ) 1 from rfl, mem_sphere, dist_zero_right, Pi.norm_single]
    norm_num
  have hcontB : Continuous (quadraticIV B) :=
    (continuous_quadraticIV d).comp (continuous_const.prodMk continuous_id)
  have hpos (x : Fin d → ℝ) (hx : x ∈ S) : 0 < quadraticIV B x := by
    apply Matrix.PosDef.dotProduct_mulVec_pos hB
    rintro rfl
    simp [S] at hx
  obtain ⟨z,hz,hzmin⟩ := hS.exists_isMinOn hS₀ hcontB.continuousOn
  let c : ℝ := quadraticIV B z / 2
  have hc : 0 < c := half_pos (hpos z hz)
  have hbound (x : Fin d → ℝ) (hx : x ∈ S) : c < quadraticIV B x :=
    (half_lt_self (hpos z hz)).trans_le (hzmin hx)
  let f (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :=
    quadraticIV p.1 x / max c (quadraticIV p.2 x)
  have hn : Continuous (fun p : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) =>
      quadraticIV p.1.1 p.2) :=
    (continuous_quadraticIV d).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hden : Continuous (fun p : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) =>
      quadraticIV p.1.2 p.2) :=
    (continuous_quadraticIV d).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hf : Continuous (Function.uncurry f) :=
    hn.div (continuous_const.max hden) (fun _ => (hc.trans_le (le_max_left _ _)).ne')
  have hInf := hS.continuous_sInf (f := f) hf
  have hdom : IsOpen
      {p : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) |
        c < quadraticIV p.1.2 p.2} := isOpen_lt continuous_const hden
  have hsub : ({(A,B)} : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)) ×ˢ S ⊆
      {p | c < quadraticIV p.1.2 p.2} := by
    rintro ⟨p,x⟩ ⟨(rfl : p = (A,B)), hx⟩
    exact hbound x hx
  obtain ⟨U,V,hU,_,hAU,hSV,hUV⟩ := generalized_tube_lemma isCompact_singleton hS hdom hsub
  have hAt : (A,B) ∈ U := hAU (mem_singleton _)
  have heq (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) (hp : p ∈ U) :
      sInf (f p '' S) = minimumIVRayleigh p.1 p.2 := by
    rw [minimumIVRayleigh_eq_sphere]
    congr 1
    apply image_congr
    intro x hx
    have hbnd : c < quadraticIV p.2 x := hUV (mk_mem_prod hp (hSV hx))
    simp [f, max_eq_right hbnd.le]
  have hh := hInf.continuousAt (x := (A,B))
  change Tendsto (fun p => sInf (f p '' S)) (𝓝 (A,B)) (𝓝 (sInf (f (A,B) '' S))) at hh
  rw [heq _ hAt] at hh
  have hNear : ∀ᶠ p in 𝓝 (A,B), p ∈ U := hU.mem_nhds hAt
  exact hh.congr' (hNear.mono heq)


/-- The 2SLS and weak-limit Gram matrices are singular whenever the
number of instruments is smaller than the number of regressors. -/
theorem inverse_weakIV_gram_of_lt {k ℓ : ℕ} (horder : ℓ < k)
    (A : Matrix (Fin k) (Fin ℓ) ℝ) (B : Matrix (Fin ℓ) (Fin k) ℝ) :
    (A * B)⁻¹ = 0 := by
  apply Matrix.nonsing_inv_apply_not_isUnit
  intro h
  have hrank : (A * B).rank = k := by
    simpa using Matrix.rank_of_isUnit (A * B) ((Matrix.isUnit_iff_isUnit_det _).2 h)
  have hbound := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  omega


/-- The generalized Rayleigh infimum agrees with the positive-denominator
form used by the finite-sample LIML definition when the denominator is positive definite. -/
theorem minimumIVRayleigh_eq_positive_denominator {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) :
    minimumIVRayleigh A B = sInf {r : ℝ | ∃ x : Fin d → ℝ, 0 < x ⬝ᵥ (B *ᵥ x) ∧
      r = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x))} := by
  unfold minimumIVRayleigh
  congr 1
  ext r
  constructor
  · rintro ⟨x,hx,hr⟩
    exact ⟨x,hB.dotProduct_mulVec_pos hx,hr⟩
  · rintro ⟨x,hx,hr⟩
    refine ⟨x, ?_, hr⟩
    intro hzero
    simp [hzero] at hx

set_option maxHeartbeats 450000 in
/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
The positive-denominator sample quotient is continuous at a positive definite limiting denominator. -/
theorem continuousAt_positiveIVRayleigh {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) :
    ContinuousAt (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      positiveIVRayleigh p.1 p.2) (A,B) := by
  let S := sphere (0 : Fin d → ℝ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hO : IsOpen {p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) | 0 < quadraticIV p.1 p.2} :=
    isOpen_lt continuous_const (continuous_quadraticIV d)
  have hsub : ({B} : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ S ⊆
      {p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) | 0 < quadraticIV p.1 p.2} := by
    rintro ⟨M,x⟩ ⟨(rfl : M = B), hx⟩
    apply hB.dotProduct_mulVec_pos
    rintro rfl
    simp [S] at hx
  obtain ⟨U,V,hU,_,hBU,hSV,hUV⟩ := generalized_tube_lemma isCompact_singleton hS hO hsub
  have hEq (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) (hp : p.2 ∈ U) :
      minimumIVRayleigh p.1 p.2 = positiveIVRayleigh p.1 p.2 := by
    unfold minimumIVRayleigh positiveIVRayleigh
    congr 1
    ext r
    constructor
    · rintro ⟨x,hx,hr⟩
      refine ⟨x, ?_, hr⟩
      let c := ‖x‖⁻¹
      have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
      have hX : c • x ∈ S := by
        rw [show S = sphere (0 : Fin d → ℝ) 1 from rfl, mem_sphere, dist_zero_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
      have hPos : 0 < quadraticIV p.2 (c • x) := hUV (mk_mem_prod hp (hSV hX))
      rw [quadraticIV_smul] at hPos
      exact pos_of_mul_pos_right hPos (sq_nonneg c)
    · rintro ⟨x,hx,hr⟩
      refine ⟨x, ?_, hr⟩
      rintro rfl
      simp at hx
  have hb : B ∈ U := hBU (mem_singleton _)
  have hNear : ∀ᶠ p in 𝓝 (A,B), p.2 ∈ U :=
    continuous_snd.continuousAt.eventually (hU.mem_nhds hb)
  have hC := continuousAt_minimumIVRayleigh hd A B hB
  rw [ContinuousAt] at hC ⊢
  rw [← hEq _ hb]
  exact hC.congr' (hNear.mono hEq)

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
Multiplying the sample numerator and denominator by the same positive scalar leaves the quotient unchanged. -/
theorem positiveIVRayleigh_smul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 < c) :
    positiveIVRayleigh (c • A) (c • B) = positiveIVRayleigh A B := by
  unfold positiveIVRayleigh
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_pos_iff_of_pos_left hc, mul_div_mul_left _ _ hc.ne']

/-- ECON Theorem 12.18. The shifted finite-sample Rayleigh quotient is
measurable, including the totalized cases of empty and unbounded quotients. -/
theorem measurable_positiveIVRayleigh {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      positiveIVRayleigh p.1 p.2) := by
  let E := Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  let _ : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  let _ : OpensMeasurableSpace E :=
    inferInstanceAs (OpensMeasurableSpace ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))
  let Q (p : E) (x : Fin d → ℝ) := quadraticIV p.1 x / quadraticIV p.2 x
  let S (p : E) := {r : ℝ | ∃ x : Fin d → ℝ, 0 < quadraticIV p.2 x ∧ r = Q p x}
  let below (r : ℝ) := {p : E | ∃ x : Fin d → ℝ, 0 < quadraticIV p.2 x ∧ Q p x < r}
  let good := {p : E | (S p).Nonempty ∧ BddBelow (S p)}
  have h₁ (x : Fin d → ℝ) : Continuous (fun p : E => quadraticIV p.1 x) :=
    (continuous_quadraticIV d).comp (continuous_fst.prodMk continuous_const)
  have h₂ (x : Fin d → ℝ) : Continuous (fun p : E => quadraticIV p.2 x) :=
    (continuous_quadraticIV d).comp (continuous_snd.prodMk continuous_const)
  have hBelow (r : ℝ) : IsOpen (below r) := by
    have hEq : below r = ⋃ x : Fin d → ℝ,
        {p : E | 0 < quadraticIV p.2 x} ∩ {p : E | quadraticIV p.1 x < r * quadraticIV p.2 x} := by
      ext p
      constructor
      · rintro ⟨x, hx, hq⟩
        exact mem_iUnion.mpr ⟨x, hx, (div_lt_iff₀ hx).mp hq⟩
      · intro hp
        obtain ⟨x, hx, hq⟩ := mem_iUnion.mp hp
        exact ⟨x, hx, (div_lt_iff₀ hx).mpr hq⟩
    rw [hEq]
    exact isOpen_iUnion fun x => (isOpen_lt continuous_const (h₂ x)).inter
      (isOpen_lt (h₁ x) (continuous_const.mul (h₂ x)))
  have hNE : MeasurableSet {p : E | (S p).Nonempty} := by
    have hEq : {p : E | (S p).Nonempty} = ⋃ x : Fin d → ℝ, {p : E | 0 < quadraticIV p.2 x} := by
      ext p
      constructor
      · rintro ⟨r, x, hx, _⟩
        exact mem_iUnion.mpr ⟨x, hx⟩
      · intro hp
        obtain ⟨x,hx⟩ := mem_iUnion.mp hp
        exact ⟨Q p x, x, hx, rfl⟩
    rw [hEq]
    exact (isOpen_iUnion fun x => isOpen_lt continuous_const (h₂ x)).measurableSet
  have hBound : MeasurableSet {p : E | BddBelow (S p)} := by
    have hEq : {p : E | BddBelow (S p)} = ⋃ j : ℤ, (below (j : ℝ))ᶜ := by
      ext p
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨j, hj⟩ := exists_int_lt r
        refine mem_iUnion.mpr ⟨j, ?_⟩
        rintro ⟨x, hx, hq⟩
        exact (hr (show Q p x ∈ S p from ⟨x, hx, rfl⟩)).not_gt (hq.trans hj)
      · intro hp
        obtain ⟨j, hj⟩ := mem_iUnion.mp hp
        refine ⟨(j : ℝ), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact le_of_not_gt fun hq => hj ⟨x, hx, hq⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun j => (hBelow _).measurableSet.compl
  have hg : MeasurableSet good := hNE.inter hBound
  apply measurable_of_Iio
  intro r
  have hEq : (fun p : E => positiveIVRayleigh p.1 p.2) ⁻¹' Iio r =
      (good ∩ below r) ∪ (if 0 < r then goodᶜ else ∅) := by
    ext p
    by_cases hp : p ∈ good
    · have h : (S p).Nonempty ∧ BddBelow (S p) := hp
      have ht : sInf (S p) < r ↔ p ∈ below r := by
        rw [csInf_lt_iff h.2 h.1]
        constructor
        · rintro ⟨_, ⟨x,hx,rfl⟩, hq⟩
          exact ⟨x, hx, hq⟩
        · rintro ⟨x,hx,hq⟩
          exact ⟨Q p x, ⟨x,hx,rfl⟩, hq⟩
      change sInf (S p) < r ↔ _
      by_cases hr : 0 < r
      · rw [ite_eq_left hr]
        simpa only [hp, mem_union, mem_inter_iff, mem_compl_iff, not_true_eq_false,
          true_and, or_false] using ht
      · rw [ite_eq_right hr]
        simpa only [hp, mem_union, mem_inter_iff, mem_empty_iff_false, true_and, or_false] using ht
    · have hs : sInf (S p) = 0 := by
        by_cases hn : (S p).Nonempty
        · exact Real.sInf_of_not_bddBelow fun hb => hp ⟨hn,hb⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty]
      change sInf (S p) < r ↔ _
      rw [hs]
      by_cases hr : 0 < r <;> simp [hr, hp]
  rw [hEq]
  apply (hg.inter (hBelow r).measurableSet).union
  split
  · exact hg.compl
  · exact MeasurableSet.empty

/-- ECON Theorem 12.18. Multiplying only the numerator by a positive
scalar multiplies the finite-sample Rayleigh quotient by that scalar. -/
theorem positiveIVRayleigh_num_smul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}
    (hc : 0 < c) : positiveIVRayleigh (c • A) B = c * positiveIVRayleigh A B := by
  let R (A : Matrix (Fin d) (Fin d) ℝ) := {r : ℝ | ∃ x : Fin d → ℝ, 0 < quadraticIV B x ∧
    r = quadraticIV A x / quadraticIV B x}
  let f : ℝ ≃o ℝ := OrderIso.mulLeft₀ c hc
  have hEq : R (c • A) = f '' R A := by
    ext r
    have hs (x : Fin d → ℝ) : quadraticIV (c • A) x = c * quadraticIV A x := by
      simp only [quadraticIV, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_, ⟨x,hx,rfl⟩, by rw [hs, mul_div_assoc]; rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,by rw [hs, mul_div_assoc]; rfl⟩
  change sInf (R (c • A)) = f (sInf (R A))
  rw [hEq]
  by_cases hn : (R A).Nonempty
  · by_cases hb : BddBelow (R A)
    · exact (f.map_csInf' hn hb).symm
    · have hnb : ¬ BddBelow (f '' R A) := by
        rintro ⟨b,hb'⟩
        apply hb
        exact ⟨f.symm b, fun r hr => f.symm_apply_le.mpr (hb' ⟨r,hr,rfl⟩)⟩
      rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow hnb]
      exact (mul_zero c).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, Real.sInf_empty]
    exact (mul_zero c).symm

/-- An attained lower bound for all admissible Rayleigh ratios determines
the matrix pencil's generalized minimum. -/
theorem minimumIVRayleigh_eq_of_attained {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ}
    (hlow : ∀ x : Fin d → ℝ, x ≠ 0 → r ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x)))
    (hattained : ∃ x : Fin d → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x))) :
    minimumIVRayleigh A B = r := by
  apply IsLeast.csInf_eq
  exact ⟨hattained, fun _ ⟨x,hx,hq⟩ => hq ▸ hlow x hx⟩

/-- ECON Theorem 12.18. With a positive definite denominator, the generalized
Rayleigh infimum is attained and bounds every nonzero direction from below. -/
theorem minimumIVRayleigh_spec {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) :
    (∀ x : Fin d → ℝ, x ≠ 0 →
      minimumIVRayleigh A B ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x))) ∧
      ∃ x : Fin d → ℝ, x ≠ 0 ∧
        minimumIVRayleigh A B = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x)) := by
  let S := sphere (0 : Fin d → ℝ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hNonempty : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ 1, ?_⟩
    rw [show S = sphere (0 : Fin d → ℝ) 1 from rfl, mem_sphere, dist_zero_right, Pi.norm_single]
    norm_num
  have hNe (x : Fin d → ℝ) (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    simp [S] at hx
  let q (x : Fin d → ℝ) := quadraticIV A x / quadraticIV B x
  have hc (M : Matrix (Fin d) (Fin d) ℝ) : Continuous (quadraticIV M) :=
    (continuous_quadraticIV d).comp (continuous_const.prodMk continuous_id)
  have hC : ContinuousOn q S := (hc A).continuousOn.div (hc B).continuousOn fun x hx =>
    (hB.dotProduct_mulVec_pos (hNe x hx)).ne'
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hNonempty hC
  have hleast : IsLeast (q '' S) (q z) :=
    ⟨⟨z, hz, rfl⟩, fun _ ⟨x, hx, hq⟩ => hq ▸ hmin hx⟩
  refine ⟨fun x hx => ?_, ⟨z, hNe z hz, ?_⟩⟩
  · rw [minimumIVRayleigh_eq_sphere, hleast.csInf_eq]
    let c := ‖x‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hm : c • x ∈ S := by
      rw [show S = sphere (0 : Fin d → ℝ) 1 from rfl, mem_sphere, dist_zero_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
    have h := hmin hm
    change q z ≤ quadraticIV A (c • x) / quadraticIV B (c • x) at h
    rwa [quadraticIV_smul, quadraticIV_smul, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')] at h
  · rw [minimumIVRayleigh_eq_sphere, hleast.csInf_eq]
    rfl

/-- ECON Theorem 12.18. Subtracting the minimum generalized eigenvalue
times the denominator from a symmetric numerator gives a semidefinite pencil. -/
theorem minimumIVRayleigh_adjusted_posSemidef {d : ℕ} (hd : 0 < d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hB : B.PosDef) :
    (A - minimumIVRayleigh A B • B).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hA.sub (hB.isHermitian.smul (by rfl)), fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hRatio := (minimumIVRayleigh_spec hd A B hB).1 x hx
  have h := (le_div_iff₀ (hB.dotProduct_mulVec_pos hx)).mp hRatio
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using h

/-- The totalized estimator is zero with fewer instruments than regressors. -/
theorem twoSLSEstimator_eq_zero_of_underidentified {Ω : Type*} {k ℓ : ℕ}
    (horder : ℓ < k) (Y : ℕ → Ω → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (n : ℕ) (ω : Ω) : twoSLSEstimator Y X Z n ω = 0 := by
  unfold twoSLSEstimator
  let A := sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹
  let B := sampleCrossMat Z X n ω
  have h := inverse_weakIV_gram_of_lt horder A B
  simp [A, B] at h
  simp [h]

/-- With fewer instruments than regressors, the totalized 2SLS coefficient
minus a nonzero structural parameter cannot have zero as its limiting law. -/
theorem not_underidentified_2sls_zero_limit {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {k ℓ : ℕ} (horder : ℓ < k)
    (Y : ℕ → ℕ → Ω → ℝ)
    (X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    {β : EuclideanSpace ℝ (Fin k)} (hβ : β ≠ 0) :
    ¬ TendstoInDistribution (fun n ω => twoSLSEstimator (Y n) (X n) Z n ω - β)
      atTop (fun _ : Ω' => 0) (fun _ => P) P' := by
  intro h
  have hExact : (fun n ω => twoSLSEstimator (Y n) (X n) Z n ω - β) =
      (fun (_ : ℕ) (_ : Ω) => -β) := by
    funext n ω
    rw [twoSLSEstimator_eq_zero_of_underidentified horder, zero_sub]
  rw [hExact] at h
  have hConst : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) => -β)
      atTop (fun _ : Ω => -β) (fun _ => P) P :=
    tendstoInDistribution_const measurable_const.aemeasurable
  have heq := tendstoInDistribution_unique _ hConst h
  have hDirac : Measure.dirac (-β) = Measure.dirac 0 := by simpa using heq
  exact hβ (neg_eq_zero.mp (dirac_eq_dirac_iff.mp hDirac))

end Hansen_METRICS.Ch12



