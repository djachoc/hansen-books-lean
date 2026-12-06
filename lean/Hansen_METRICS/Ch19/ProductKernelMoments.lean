import Hansen_METRICS.Ch19.InteriorLimits
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Population moment identities for the anisotropic product kernel. -/

noncomputable section

open MeasureTheory

namespace Hansen_METRICS.Ch19

/-- The unscaled product kernel on normalized Euclidean coordinates. -/
def unitProductKernel {d : ℕ} (K : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j, K (u j)

/-- Fubini factors product-kernel monomial moments into their coordinate moments. -/
theorem unitProductKernel_monomial {d : ℕ} (K : ℝ → ℝ) (a : Fin d → ℕ) (q : ℕ) :
    (∫ u : EuclideanSpace ℝ (Fin d), (unitProductKernel K u) ^ q * ∏ j, (u j) ^ a j) =
      ∏ j, ∫ v : ℝ, (K v) ^ q * v ^ a j := by
  let G : (Fin d → ℝ) → ℝ := fun u => ∏ j, (K (u j)) ^ q * (u j) ^ a j
  have h := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp'
    (f := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) G
  calc
    _ = ∫ u : EuclideanSpace ℝ (Fin d), G u.ofLp := by
      congr 1
      funext u
      simp only [G, unitProductKernel, Finset.prod_pow, Finset.prod_mul_distrib]
    _ = ∫ u : Fin d → ℝ, G u := h
    _ = _ := integral_fintype_prod_volume_eq_prod (fun (j : Fin d) (v : ℝ) => K v ^ q * v ^ a j)

/-- The product kernel has unit mass. -/
theorem unitProductKernel_mass {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    (∫ u : EuclideanSpace ℝ (Fin d), unitProductKernel K u) = 1 := by
  simpa [hK.mass] using unitProductKernel_monomial K (fun _ : Fin d => 0) 1

/-- Every first coordinate moment of the product kernel vanishes. -/
theorem unitProductKernel_first {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (j : Fin d) : (∫ u : EuclideanSpace ℝ (Fin d), unitProductKernel K u * u j) = 0 := by
  classical
  let a : Fin d → ℕ := fun i => if i = j then 1 else 0
  have hmono (u : EuclideanSpace ℝ (Fin d)) : ∏ i, u i ^ a i = u j := by
    rw [Finset.prod_eq_single j]
    · simp [a]
    · intro i _ hij
      simp [a, hij]
    · simp
  simpa only [pow_one, hmono] using (unitProductKernel_monomial K a 1).trans
    (Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [a] using kernel_first_moment hK))

/-- The diagonal second moments are one and the off-diagonal moments vanish. -/
theorem unitProductKernel_second {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (j l : Fin d) : (∫ u : EuclideanSpace ℝ (Fin d), unitProductKernel K u * (u j * u l)) =
      if j = l then 1 else 0 := by
  classical
  let a (j i : Fin d) : ℕ := if i = j then 1 else 0
  have hmono (j : Fin d) (u : EuclideanSpace ℝ (Fin d)) : ∏ i, u i ^ a j i = u j := by
    rw [Finset.prod_eq_single j]
    · simp [a]
    · intro i _ hij
      simp [a, hij]
    · simp
  have h := unitProductKernel_monomial K (fun i => a j i + a l i) 1
  simp_rw [pow_one, pow_add, Finset.prod_mul_distrib, hmono] at h
  rw [h]
  by_cases hjl : j = l
  · subst l
    simp only [ite_true, eq_self]
    apply Finset.prod_eq_one
    intro i _
    by_cases hij : i = j
    · subst i
      simpa [a, mul_comm, sq] using hK.second_moment
    · simp [a, hij, hK.mass]
  · simp only [hjl, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [a, hjl] using kernel_first_moment hK)

/-- The squared product kernel integrates to the coordinate roughness raised to the dimension. -/
theorem unitProductKernel_roughness {d : ℕ} (K : ℝ → ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d), (unitProductKernel K u)^2) = (kernelRoughness K)^d := by
  simpa [kernelRoughness] using unitProductKernel_monomial K (fun _ : Fin d => 0) 2

/-- The anisotropic affine change of variables multiplies volume by the product of the bandwidths. -/
theorem productKernel_changeOfVariables {d : ℕ} {h : Fin d → ℝ} (hh : ∀ j, 0 < h j)
    (x : Fin d → ℝ) {G : (Fin d → ℝ) → ℝ} (hG : Measurable G) :
    (∫ u : Fin d → ℝ, G (fun j => x j + h j * u j)) =
      (∏ j, h j)⁻¹ * ∫ z, G z := by
  let A := Matrix.toLin' (Matrix.diagonal h)
  have hA (u : Fin d → ℝ) (j : Fin d) : A u j = h j * u j := by
    simp [A, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hAm : Measurable A := by
    apply Measurable.of_eval
    intro j
    simp only [hA]
    exact measurable_const.mul (measurable_pi_apply j)
  have hpos : 0 < ∏ j, h j := Finset.prod_pos fun j _ => hh j
  have hdet : (Matrix.diagonal h).det ≠ 0 := by
    simpa only [Matrix.det_diagonal] using hpos.ne'
  have hmap : Measure.map A volume = ENNReal.ofReal (∏ j, h j)⁻¹ • volume := by
    simpa only [A, Matrix.det_diagonal, abs_of_pos (inv_pos.mpr hpos)] using
      Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  let T := fun z : Fin d → ℝ => G (x + z)
  have hT : Measurable T := hG.comp (measurable_const.add measurable_id)
  calc
    _ = ∫ u : Fin d → ℝ, T (A u) := by
      congr 1
      funext u
      congr 1
      funext j
      simp only [Pi.add_apply, hA]
    _ = ∫ v, T v ∂(Measure.map A volume) :=
      (integral_map hAm.aemeasurable hT.aestronglyMeasurable).symm
    _ = (∏ j, h j)⁻¹ * ∫ v, T v := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]
    _ = _ := by rw [integral_add_left_eq_self G x]

end Hansen_METRICS.Ch19
