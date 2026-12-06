import Hansen_METRICS.Ch15.VARStability
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # ECON Chapter 15: Stationarity of Higher-Order Vector Autoregressions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Hansen_METRICS.Ch14
open Filter MeasureTheory
open scoped Matrix ENNReal Topology
noncomputable section
namespace Hansen_METRICS.Ch15

private def matrixCompanion {𝕜 : Type*} [RCLike 𝕜] {m p : ℕ}
    (A : Fin (p + 1) → Matrix (Fin m) (Fin m) 𝕜) :
    (Fin (p + 1) → Fin m → 𝕜) →L[𝕜] (Fin (p + 1) → Fin m → 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.cons (∑ i, A i *ᵥ v i) fun j : Fin p => v j.castSucc
      map_add' := by
        intro v w
        funext j
        refine Fin.cases ?_ (fun _ => rfl) j
        simp [Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        funext j
        refine Fin.cases ?_ (fun _ => rfl) j
        simp [Matrix.mulVec_smul, Finset.smul_sum] }

private def toComplexMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofReal

/-- ECON Theorem 15.10. The normalized matrix lag polynomial, evaluated at a
complex argument. -/
def varLagPencil {m p : ℕ} (A : Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ := 1 - ∑ i : Fin (p + 1), z ^ ((i : ℕ) + 1) • toComplexMat (A i)

private lemma companion_spectrum_below_one {m p : ℕ}
    (A : Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ)
    (hRoot : ∀ z : ℂ, ‖z‖ ≤ 1 → (varLagPencil A z).det ≠ 0) :
    spectralRadius ℂ (matrixCompanion (fun i => toComplexMat (A i))) < 1 := by
  let F := matrixCompanion (fun i => toComplexMat (A i))
  change spectralRadius ℂ F < 1
  have hSmall (lam : ℂ) (hLam : lam ∈ spectrum ℂ F) : ‖lam‖ < 1 := by
    by_contra! hNorm
    have hN : lam ≠ 0 := fun h => by
      have h' : (1 : ℝ) ≤ 0 := by simpa [h] using hNorm
      linarith
    have hInv : ‖lam⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hNorm
    have hEig : Module.End.HasEigenvalue (F : Module.End ℂ (Fin (p + 1) → Fin m → ℂ)) lam := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, ← ContinuousLinearMap.spectrum_eq]
      exact hLam
    obtain ⟨v, hv⟩ := hEig.exists_hasEigenvector
    obtain ⟨hvM, hvN⟩ := Module.End.hasEigenvector_iff.mp hv
    have hvE := Module.End.mem_eigenspace_iff.mp hvM
    have hTail (i : Fin p) : v i.castSucc = lam • v i.succ := congrFun hvE i.succ
    have hHead : (∑ i, toComplexMat (A i) *ᵥ v i) = lam • v 0 := congrFun hvE 0
    have hCoord (i : Fin (p + 1)) : v i = lam⁻¹ ^ (i : ℕ) • v 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        change v i.castSucc = lam⁻¹ ^ (i : ℕ) • v 0 at ih
        calc
          v i.succ = lam⁻¹ • v i.castSucc := by
            rw [hTail i, smul_smul, inv_mul_cancel₀ hN, one_smul]
          _ = _ := by rw [ih, smul_smul, Fin.val_succ, pow_succ, mul_comm]
    have hv0 : v 0 ≠ 0 := by
      intro h
      apply hvN
      funext i
      rw [hCoord i, h, smul_zero]
      rfl
    let M := varLagPencil A lam⁻¹
    have hPoly : M *ᵥ v 0 = 0 := by
      have hSum : (∑ i : Fin (p + 1), lam⁻¹ ^ ((i : ℕ) + 1) • (toComplexMat (A i) *ᵥ v 0)) = v 0 := by
        calc
          (∑ i : Fin (p + 1), lam⁻¹ ^ ((i : ℕ) + 1) • (toComplexMat (A i) *ᵥ v 0)) =
              lam⁻¹ • ∑ i, toComplexMat (A i) *ᵥ v i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hCoord i, Matrix.mulVec_smul, smul_smul, pow_succ, mul_comm]
          _ = v 0 := by rw [hHead, smul_smul, inv_mul_cancel₀ hN, one_smul]
      simp only [M, varLagPencil, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
        Matrix.smul_mulVec, hSum, sub_self]
    have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hRoot lam⁻¹ hInv)
    have hvZ := congrArg (fun x => M⁻¹ *ᵥ x) hPoly
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec, Matrix.mulVec_zero] at hvZ
    exact hv0 hvZ
  by_cases hEmpty : (spectrum ℂ F).Nonempty
  · obtain ⟨z, hz, hMax⟩ := (spectrum.isCompact F).exists_isMaxOn hEmpty continuous_norm.continuousOn
    have hzLt : ENNReal.ofReal ‖z‖ < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (hSmall z hz)
    refine lt_of_le_of_lt ?_ hzLt
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun w hw => ?_
    change ‖w‖ₑ ≤ ENNReal.ofReal ‖z‖
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hMax hw)
  · rw [spectralRadius_eq_of_unital]
    have hVoid : spectrum ℂ F = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
    simp [hVoid]

private def castStack {m p : ℕ} :
    (Fin (p + 1) → Fin m → ℝ) →L[ℝ] (Fin (p + 1) → Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i j => (v i j : ℂ)
      map_add' := by
        intro x y
        funext i j
        exact Complex.ofReal_add _ _
      map_smul' := by
        intro c x
        funext i j
        change (↑(c * x i j) : ℂ) = c • (x i j : ℂ)
        simp [Complex.real_smul] }

private lemma castStack_norm {m p : ℕ} (v : Fin (p + 1) → Fin m → ℝ) :
    ‖castStack v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    change ‖(v i j : ℂ)‖ ≤ ‖v‖
    rw [Complex.norm_real]
    exact (norm_le_pi_norm (v i) j).trans (norm_le_pi_norm v i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    have h := (norm_le_pi_norm (castStack v i) j).trans (norm_le_pi_norm (castStack v) i)
    change ‖(v i j : ℂ)‖ ≤ ‖castStack v‖ at h
    simpa only [Complex.norm_real] using h

private lemma castStack_intertwines {m p : ℕ} (A : Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin (p + 1) → Fin m → ℝ) :
    matrixCompanion (fun i => toComplexMat (A i)) (castStack v) = castStack (matrixCompanion A v) := by
  funext i j
  refine Fin.cases ?_ (fun _ => rfl) i
  change (∑ k, toComplexMat (A k) *ᵥ (fun l => (v k l : ℂ))) j =
    (((∑ k, A k *ᵥ v k) : Fin m → ℝ) j : ℂ)
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, toComplexMat, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

set_option maxHeartbeats 950000 in
/-- ECON Theorem 15.7.
A vector autoregression whose determinant has no roots in the closed
unit disc admits a causal, strictly stationary and ergodic solution.
The solution uses the first block of the companion resolvent and filter. -/
theorem theorem_15_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m p : ℕ} {e : ℤ → Ω → Fin m → ℝ} (hMeas : ∀ t, Measurable (e t))
    (hErg : ErgodicProcess P e) (hInt : Integrable (e 0) P)
    (A : Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ)
    (hRoot : ∀ z : ℂ, ‖z‖ ≤ 1 → (varLagPencil A z).det ≠ 0) :
    ∃ Y : ℤ → Ω → Fin m → ℝ,
      (∀ t, Measurable (Y t)) ∧ StrictlyStationary P Y ∧ ErgodicProcess P Y ∧
      (∀ t : ℤ, Y (t + 1) =ᵐ[P] fun ω =>
        a + (∑ i : Fin (p + 1), A i *ᵥ Y (t - (i : ℤ)) ω) + e (t + 1) ω) := by
  let F := matrixCompanion A
  let Fc := matrixCompanion (fun i => toComplexMat (A i))
  let embed := (LinearMap.single ℝ (fun _ : Fin (p + 1) => Fin m → ℝ) 0).toContinuousLinearMap
  let u := fun t ω => embed (e t ω)
  let μ := ∑' n : ℕ, (F ^ n) (embed a)
  let Z := fun t ω => μ + vectorLinearFilter (fun n => F ^ n) u t ω
  let Y := fun t ω => Z t ω 0
  have hφ : Measurable (fun v : ℕ → Fin m → ℝ => embed (v 0)) :=
    embed.continuous.measurable.comp (measurable_pi_apply 0)
  have hu (t : ℤ) : Measurable (u t) := embed.continuous.measurable.comp (hMeas t)
  have huE : ErgodicProcess P u := by
    simpa only [sub_zero, Nat.cast_zero] using theorem_14_5 hMeas hErg hφ
  obtain ⟨hAbs, hStat, hE, hRec, _, _⟩ :=
    theorem_15_6 hu huE (embed.integrable_comp hInt) F Fc castStack castStack_norm
      (castStack_intertwines A) (companion_spectrum_below_one A hRoot) (embed a)
  have hZm (t : ℤ) : Measurable (Z t) :=
    measurable_const.add (Measurable.tsum fun j => (F ^ j).continuous.measurable.comp (hu _))
  have hψ : Measurable (fun v : ℕ → Fin (p + 1) → Fin m → ℝ => v 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  refine ⟨Y, fun t => (measurable_pi_apply 0).comp (hZm t), ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero, sub_zero] using theorem_14_2 hZm hStat hψ
  · simpa only [Nat.cast_zero, sub_zero] using theorem_14_5 hZm hE hψ
  · have hRec' : SatisfiesVAR1 P F (embed a) Z u := hRec
    have hAll := ae_all_iff.mpr hRec'
    intro t
    filter_upwards [hAll] with ω hω
    have hShift (s : ℤ) (i : Fin p) : Z s ω i.succ = Z (s - 1) ω i.castSucc := by
      have h := congrFun (hω s) i.succ
      change Z s ω i.succ = embed a i.succ + (F (Z (s - 1) ω)) i.succ + embed (e s ω) i.succ at h
      have hEmb (x : Fin m → ℝ) : embed x i.succ = 0 := by
        change LinearMap.single ℝ (fun _ : Fin (p + 1) => Fin m → ℝ) 0 x i.succ = 0
        rw [LinearMap.single_apply]
        simp [Fin.succ_ne_zero]
      have hf : (F (Z (s - 1) ω)) i.succ = Z (s - 1) ω i.castSucc := rfl
      simpa only [hEmb, hf, zero_add, add_zero] using h
    have hCoord (s : ℤ) (i : Fin (p + 1)) : Z s ω i = Y (s - (i : ℤ)) ω := by
      induction i using Fin.induction generalizing s with
      | zero => simp [Y]
      | succ i ih =>
        have hLag : s - 1 - (i.castSucc : ℤ) = s - (i.succ : ℤ) := by
          change s - 1 - (i.val : ℤ) = s - ((i.val + 1 : ℕ) : ℤ)
          push_cast
          ring
        rw [hShift, ih, hLag]
    have hHead := congrFun (hω (t + 1)) 0
    have ht : t + 1 - 1 = t := by omega
    change Y (t + 1) ω = embed a 0 + (F (Z (t + 1 - 1) ω)) 0 + embed (e (t + 1) ω) 0 at hHead
    have hEmb (x : Fin m → ℝ) : embed x 0 = x := by
      change LinearMap.single ℝ (fun _ : Fin (p + 1) => Fin m → ℝ) 0 x 0 = x
      rw [LinearMap.single_apply, Pi.single_eq_same]
    have hf : (F (Z t ω)) 0 = ∑ i, A i *ᵥ Z t ω i := rfl
    rw [ht, hEmb, hEmb, hf] at hHead
    simp_rw [hCoord] at hHead
    exact hHead

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 15.10. A uniformly integrable-in-norm bilateral solution
agrees almost surely with a measurable causal readout of the innovations
and inherits their available moments. -/
theorem var_bounded_solution_causal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} (Y e : ℤ → Ω → Fin m → ℝ)
    (hMeas : ∀ t, Measurable (e t)) (hErg : ErgodicProcess P e)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hMoment : MemLp (e 0) r P)
    (a : Fin m → ℝ) (A : Fin (p+1) → Matrix (Fin m) (Fin m) ℝ)
    (hRoot : ∀ z : ℂ, ‖z‖ ≤ 1 → (varLagPencil A z).det ≠ 0)
    (hAR : ∀ t : ℤ, Y (t+1) =ᵐ[P] fun ω =>
      a + (∑ i : Fin (p+1), A i *ᵥ Y (t - (i : ℤ)) ω) + e (t+1) ω)
    (hBound : ∃ C : ℝ, ∀ t, Integrable (Y t) P ∧ (∫ ω, ‖Y t ω‖ ∂P) ≤ C) :
    (∃ φ : (ℕ → Fin m → ℝ) → Fin m → ℝ, Measurable φ ∧
      (∀ᵐ ω ∂P, ∀ t : ℤ, Y t ω = φ (fun j : ℕ => e (t-j) ω))) ∧
      (∀ t : ℤ, MemLp (Y t) r P) := by
  let V := Fin (p+1) → Fin m → ℝ
  let F := matrixCompanion A
  let Fc := matrixCompanion (fun i => toComplexMat (A i))
  let embed := (LinearMap.single ℝ (fun _ : Fin (p + 1) => Fin m → ℝ) 0).toContinuousLinearMap
  let u := fun t ω => embed (e t ω)
  let m₀ := ∑' n : ℕ, (F ^ n) (embed a)
  let Z := fun t ω => m₀ + vectorLinearFilter (fun n => F ^ n) u t ω
  let S (t : ℤ) (ω : Ω) : V := fun i => Y (t-(i : ℤ)) ω
  have hu (t : ℤ) : Measurable (u t) := embed.continuous.measurable.comp (hMeas t)
  have hue : ErgodicProcess P u := by
    have hφ : Measurable (fun v : ℕ → Fin m → ℝ => embed (v 0)) :=
      embed.continuous.measurable.comp (measurable_pi_apply 0)
    simpa only [sub_zero, Nat.cast_zero] using theorem_14_5 hMeas hErg hφ
  have hρ := companion_spectrum_below_one A hRoot
  have hNorm := summable_powers_of_complex_extension F Fc castStack castStack_norm
    (castStack_intertwines A) hρ
  have hULp : MemLp (u 0) r P := embed.comp_memLp' hMoment
  obtain ⟨_, _, _, _, _, _, hUni⟩ := theorem_15_6 hu hue (hULp.integrable hr)
    F Fc castStack castStack_norm (castStack_intertwines A) hρ (embed a)
  have hHead (x : Fin m → ℝ) : embed x 0 = x := by
    change LinearMap.single ℝ (fun _ : Fin (p+1) => Fin m → ℝ) 0 x 0 = x
    rw [LinearMap.single_apply, Pi.single_eq_same]
  have hTail (x : Fin m → ℝ) (i : Fin p) : embed x i.succ = 0 := by
    change LinearMap.single ℝ (fun _ : Fin (p+1) => Fin m → ℝ) 0 x i.succ = 0
    rw [LinearMap.single_apply]
    simp [Fin.succ_ne_zero]
  have hSRec : SatisfiesVAR1 P F (embed a) S u := by
    intro t
    have hARt := hAR (t-1)
    rw [show (t-1)+1 = t by omega] at hARt
    filter_upwards [hARt] with ω hω
    funext i
    cases i using Fin.cases with
    | zero =>
      change Y (t-0) ω = embed a 0 + (∑ k, A k *ᵥ Y (t-1-(k : ℤ)) ω) + embed (e t ω) 0
      rwa [sub_zero, hHead, hHead]
    | succ i =>
      change Y (t-(i.succ : ℤ)) ω =
        embed a i.succ + Y (t-1-(i.castSucc : ℤ)) ω + embed (e t ω) i.succ
      rw [hTail, hTail, zero_add, add_zero]
      congr 1
      change t - ((i.val+1 : ℕ) : ℤ) = t - 1 - (i.val : ℤ)
      push_cast
      omega
  obtain ⟨C, hC⟩ := hBound
  have hSInt (t : ℤ) : Integrable (S t) P := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_eval fun i => memLp_one_iff_integrable.mpr (hC (t-(i : ℤ))).1
  have hSBound (t : ℤ) : (∫ ω, ‖S t ω‖ ∂P) ≤ (p+1 : ℕ) * C := by
    have hP (ω : Ω) : ‖S t ω‖ ≤ ∑ i : Fin (p+1), ‖Y (t-(i : ℤ)) ω‖ := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      intro i
      exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hI (i : Fin (p+1)) : Integrable (fun ω => ‖Y (t-(i : ℤ)) ω‖) P :=
      (hC (t-(i : ℤ))).1.norm
    calc
      _ ≤ ∫ ω, ∑ i : Fin (p+1), ‖Y (t-(i : ℤ)) ω‖ ∂P :=
        integral_mono (hSInt t).norm (integrable_finsetSum _ fun i _ => hI i) hP
      _ ≤ _ := by
        rw [integral_finsetSum _ (fun i _ => hI i)]
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin (p+1) => C)
            fun i _ => (hC (t-(i : ℤ))).2)
  have hUniS : ∀ᵐ ω ∂P, ∀ t : ℤ, S t ω = Z t ω :=
    hUni S hSRec hSInt ⟨(p+1 : ℕ) * C, hSBound⟩
  let φ (v : ℕ → Fin m → ℝ) := (m₀ + ∑' j : ℕ, (F ^ j) (embed (v j))) 0
  have hφ : Measurable φ := (measurable_pi_apply 0).comp
    (measurable_const.add (Measurable.tsum fun j =>
      (F ^ j).continuous.measurable.comp (embed.continuous.measurable.comp (measurable_pi_apply j))))
  refine ⟨⟨φ, hφ, ?_⟩, fun t => ?_⟩
  · filter_upwards [hUniS] with ω hω
    intro t
    simpa only [S, Fin.val_zero, Nat.cast_zero, sub_zero, Z, vectorLinearFilter, u, φ] using
      congrFun (hω t) 0
  let f (j : ℕ) (ω : Ω) := (F ^ j) (u (t-j) ω)
  have hULp' (j : ℕ) : MemLp (u (t-j)) r P :=
    (strictlyStationary_identDistrib hu hue.toMeasurePreserving (t-j)).memLp_iff.mpr hULp
  have hf (j : ℕ) : MemLp (f j) r P := (F ^ j).comp_memLp' (hULp' j)
  have hEnorm (j : ℕ) : eLpNorm (f j) r P ≤ ‖F ^ j‖ₑ * eLpNorm (u 0) r P := by
    rw [← (strictlyStationary_identDistrib hu hue.toMeasurePreserving (t-j)).eLpNorm_eq r,
      ← ofReal_norm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf j).aestronglyMeasurable
      (Eventually.of_forall fun ω => (F ^ j).le_opNorm (u (t-j) ω)) r
  let _ : Fact (1 ≤ r) := ⟨hr⟩
  let L (j : ℕ) := (hf j).toLp (f j)
  have hSum : (∑' j : ℕ, ‖L j‖ₑ) ≠ ∞ := by
    apply ne_of_lt
    simp only [L, Lp.enorm_toLp]
    refine (ENNReal.tsum_le_tsum hEnorm).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_enorm_ne_top_iff_summable_norm.mpr hNorm).lt_top
      hULp.eLpNorm_lt_top
  have hLP : MemLp (vectorLinearFilter (fun n => F ^ n) u t) r P := by
    apply (Lp.memLp (∑' j, L j)).ae_eq
    filter_upwards [Lp.coeFn_tsum hSum,
      ae_all_iff.mpr (fun j => (hf j).coeFn_toLp)] with ω hω hTerms
    exact hω.trans (tsum_congr hTerms)
  let eval₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p+1) => Fin m → ℝ) 0
  have hZLp : MemLp (fun ω => Z t ω 0) r P :=
    eval₀.comp_memLp' ((memLp_const m₀).add hLP)
  apply hZLp.ae_eq
  filter_upwards [hUniS] with ω hω
  simpa only [S, Fin.val_zero, Nat.cast_zero, sub_zero] using (congrFun (hω t) 0).symm

end Hansen_METRICS.Ch15
