import Hansen_METRICS.Ch14.StableLagPolynomial
import Hansen_METRICS.Ch14.ARMAStability

/-! ECON Chapter 14: the autoregressive polynomial, its complex factorization
and its inverse on the closed unit disc (Theorem 14.24 for `arPoly`). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open StatLean.TimeSeries
open scoped ENNReal Topology NNReal

noncomputable section

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.24. Over the complex numbers the autoregressive polynomial
factors as `∏ (1 - z / r_i)` over its roots `r_i` (with multiplicity), and there
are at most `p` of them. -/
theorem theorem_14_24_arPoly_factor {p : ℕ} (b : Fin p → ℝ) :
    ∃ (d : ℕ) (r : Fin d → ℂ), d ≤ p ∧ (∀ i, Polynomial.aeval (r i) (arPoly b) = 0) ∧
      (∀ z : ℂ, Polynomial.aeval z (arPoly b) = 0 → ∃ i, r i = z) ∧
      ∀ z : ℂ, Polynomial.aeval z (arPoly b) = ∏ i : Fin d, (1 - z / r i) := by
  classical
  set Q : Polynomial ℂ := (arPoly b).map (algebraMap ℝ ℂ) with hQdef
  have hEval (z : ℂ) : Polynomial.aeval z (arPoly b) = Q.eval z := by
    rw [hQdef, Polynomial.eval_map, Polynomial.aeval_def]
  have hQ0 : Q.eval 0 = 1 := by
    rw [← hEval]
    simp [arPoly]
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hQ0
    exact zero_ne_one hQ0
  have hDeg : Q.natDegree ≤ p := by
    refine Polynomial.natDegree_map_le.trans ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [arPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    rw [ite_eq_right (by omega), mul_zero]
  set s := Q.roots with hs
  have hne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx h0
    have hr := (Polynomial.mem_roots hQne).mp hx
    rw [Polynomial.IsRoot.def, h0, hQ0] at hr
    exact one_ne_zero hr
  have hSplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := Q) IsAlgClosed.card_roots_eq_natDegree
  have hFactor (z : ℂ) : Q.eval z = Q.leadingCoeff * (s.map fun x => z - x).prod := by
    conv_lhs => rw [← hSplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro x _
    simp
  have hProd (z : ℂ) : (s.map fun x => z - x).prod =
      (s.map fun x => -x).prod * (s.map fun x => 1 - z / x).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    have hx0 := hne x hx
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hC : Q.leadingCoeff * (s.map fun x => -x).prod = 1 := by
    have h := hFactor 0
    rw [hQ0] at h
    simpa using h.symm
  have hMain (z : ℂ) : Q.eval z = (s.map fun x => 1 - z / x).prod := by
    rw [hFactor, hProd, ← mul_assoc, hC, one_mul]
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = s := ⟨s.toList, Multiset.coe_toList s⟩
  have hList (f : ℂ → ℂ) : (s.map f).prod = ∏ i : Fin l.length, f l[i] := by
    rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.map_ofFn]
    rfl
  have hMem (i : Fin l.length) : l[i] ∈ s := by
    rw [← hl, Multiset.mem_coe]
    exact List.getElem_mem _
  refine ⟨l.length, fun i => l[i], ?_, fun i => ?_, fun z hz => ?_, fun z => ?_⟩
  · have hc : l.length = Multiset.card s := by rw [← hl, Multiset.coe_card]
    rw [hc, hs, IsAlgClosed.card_roots_eq_natDegree]
    exact hDeg
  · rw [hEval]
    exact (Polynomial.mem_roots hQne).mp (hMem i)
  · rw [hEval] at hz
    have hzs : z ∈ s := (Polynomial.mem_roots hQne).mpr hz
    rw [← hl, Multiset.mem_coe] at hzs
    obtain ⟨n, hn, hnz⟩ := List.getElem_of_mem hzs
    exact ⟨⟨n, hn⟩, hnz⟩
  · rw [hEval, hMain, hList]

/-- ECON Theorem 14.24. For the autoregressive polynomial itself: if it has no
root in the closed unit disc, its roots `r_i` (at most `p`, with multiplicity)
satisfy `|r_i| > 1`, and with `λ = max |r_i⁻¹|` the inverse
`α(z)⁻¹ = ∑ b_j z^j` holds on the closed unit disc with
`|b_j| ≤ (j+1)^p λ^j` and `∑ |b_j| < ∞`. -/
theorem theorem_14_24_arPoly {p : ℕ} (b : Fin p → ℝ) (hB : NoRootClosedDisc b) :
    ∃ (d : ℕ) (r : Fin d → ℂ), d ≤ p ∧
      (∀ i, 1 < ‖r i‖ ∧ Polynomial.aeval (r i) (arPoly b) = 0) ∧
      (∀ z : ℂ, Polynomial.aeval z (arPoly b) = 0 → ∃ i, r i = z) ∧
      (∀ z : ℂ, Polynomial.aeval z (arPoly b) = ∏ i, (1 - z / r i)) ∧
      let l : ℝ := ((Finset.univ : Finset (Fin d)).sup (fun i => ‖(r i)⁻¹‖₊) : ℝ≥0)
      let B := lagInverseCoefficients d (fun i => (r i)⁻¹)
      (∀ j : ℕ, ‖B j‖ ≤ ((j : ℝ) + 1) ^ p * l ^ j) ∧ Summable (fun j => ‖B j‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 →
        HasSum (fun j : ℕ => B j * z ^ j) (Polynomial.aeval z (arPoly b))⁻¹ := by
  obtain ⟨d, r, hd, hRoot, hAll, hFac⟩ := theorem_14_24_arPoly_factor b
  have hOut (i : Fin d) : 1 < ‖r i‖ := lt_of_not_ge fun h => hB (r i) h (hRoot i)
  have h := theorem_14_24 r hOut
  dsimp only at h
  obtain ⟨hBound, hSum, hHas⟩ := h
  refine ⟨d, r, hd, fun i => ⟨hOut i, hRoot i⟩, hAll, hFac, ?_⟩
  intro l B
  refine ⟨fun j => (hBound j).trans ?_, hSum, fun z hz => ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg (NNReal.coe_nonneg _) _)
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
    exact pow_le_pow_right₀ hj hd
  · rw [hFac z]
    exact hHas z hz

end Hansen_METRICS.Ch14
