import Hansen_METRICS.Ch20.SeriesApproximation
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Interval.Set.Union

/-! Population point evaluation and the knot spacing reduction for series envelopes. -/

noncomputable section

open Set MeasureTheory
open scoped Matrix MatrixOrder ENNReal Polynomial

namespace Hansen_METRICS.Ch20

/-- A measurable basis with positive definite Gram matrix has square-integrable coordinates. -/
theorem series_memLp_of_posDef {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hm : Measurable X) (hQ : (seriesGram P X).PosDef)
    (j : Fin k) : MemLp (fun x => X x j) 2 P := by
  refine (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp hm).aestronglyMeasurable).2 ?_
  apply Integrable.of_integral_ne_zero
  have hpos : 0 < seriesGram P X j j := hQ.diag_pos
  simpa only [seriesGram, pow_two, Function.comp_apply] using hpos.ne'

/-- A common population L² point-evaluation bound bounds the whitened series envelope. -/
theorem seriesEnvelope_le_of_pointEvaluation {S : Type*} [MeasurableSpace S] [Nonempty S]
    {P : Measure S} {k : ℕ} {X : S → Fin k → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hQ : (seriesGram P X).PosDef)
    (hbound : ∀ b x, |seriesPredictor X b x| ≤ C *
      Real.sqrt (∫ z, (seriesPredictor X b z)^2 ∂P)) : seriesEnvelope P X ≤ C := by
  classical
  let A := (CFC.sqrt (seriesGram P X))⁻¹
  let W := fun x => (whitenedSeries P X x).ofLp
  have hW : ∀ j, MemLp (fun x => W x j) 2 P := by
    intro j
    change MemLp (fun x => (A *ᵥ X x) j) 2 P
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ (fun i _ => (hX i).const_mul (A j i))
  have hG : seriesGram P W = 1 := whitenedSeries_orthonormal hQ hX
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x, rfl⟩
  let w := whitenedSeries P X x
  let b := Aᵀ *ᵥ w.ofLp
  have hrep (z : S) : seriesPredictor X b z = seriesPredictor W w.ofLp z := by
    change X z ⬝ᵥ (Aᵀ *ᵥ w.ofLp) = (A *ᵥ X z) ⬝ᵥ w.ofLp
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  have hs : w.ofLp ⬝ᵥ w.ofLp = ‖w‖^2 := by
    exact real_inner_self_eq_norm_sq w
  have hval : seriesPredictor W w.ofLp x = ‖w‖^2 := hs
  have hlen : (∫ z, (seriesPredictor W w.ofLp z)^2 ∂P) = ‖w‖^2 := by
    rw [series_predictor_second_moment hW, hG, Matrix.one_mulVec, hs]
  have h := hbound b x
  simp_rw [hrep] at h
  rw [hval, abs_of_nonneg (sq_nonneg _), hlen, Real.sqrt_sq (norm_nonneg w), pow_two] at h
  change ‖w‖ ≤ C
  rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw
  · rwa [← hw]
  · exact le_of_mul_le_mul_right h hw

/-- A density bounded below compares Lebesgue and population L² norms on the support. -/
theorem series_density_lower_secondMoment {a b c : ℝ} {f : ℝ → ℝ≥0∞} {T : Set ℝ}
    (hc : 0 ≤ c) (hf : ∀ᵐ x ∂volume.restrict (Icc a b), ENNReal.ofReal c ≤ f x)
    (hT : T ⊆ Icc a b)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun x : Icc a b => (g x)^2)
      ((volume.withDensity f).comap (Subtype.val : Icc a b → ℝ))) :
    c * (∫ x in T, (g x)^2) ≤ ∫ x : Icc a b, (g x)^2
      ∂((volume.withDensity f).comap (Subtype.val : Icc a b → ℝ)) := by
  let P := (volume.withDensity f).comap (Subtype.val : Icc a b → ℝ)
  have hmap : P.map (Subtype.val : Icc a b → ℝ) = (volume.withDensity f).restrict (Icc a b) :=
    map_comap_subtype_coe measurableSet_Icc _
  have hm : ENNReal.ofReal c • volume.restrict (Icc a b) ≤ P.map (Subtype.val : Icc a b → ℝ) := by
    rw [hmap, restrict_withDensity measurableSet_Icc, ← withDensity_const]
    exact withDensity_mono hf
  have hlocal : ENNReal.ofReal c • volume.restrict T ≤ P.map (Subtype.val : Icc a b → ℝ) :=
    le_trans (by gcongr) hm
  have hsq : Measurable (fun x => (g x)^2) := hg.pow_const _
  have hi : Integrable (fun x => (g x)^2) (P.map (Subtype.val : Icc a b → ℝ)) :=
    (integrable_map_measure hsq.aestronglyMeasurable measurable_subtype_coe.aemeasurable).2 hgi
  calc
    _ = ∫ x, (g x)^2 ∂(ENNReal.ofReal c • volume.restrict T) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    _ ≤ ∫ x, (g x)^2 ∂(P.map (Subtype.val : Icc a b → ℝ)) :=
      integral_mono_measure hlocal (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    _ = _ := integral_map measurable_subtype_coe.aemeasurable hsq.aestronglyMeasurable

/-- Every predictor in the monomial sieve has a representing polynomial of degree below its size. -/
theorem seriesPolynomialBasis_represents {a b : ℝ} {K : ℕ} (β : Fin K → ℝ) :
    ∃ p : ℝ[X], p.degree < K ∧ ∀ x : Icc a b,
      seriesPredictor (seriesPolynomialBasis a b K) β x = p.eval (x : ℝ) := by
  let p : ℝ[X] := ∑ j : Fin K, Polynomial.monomial (j : ℕ) (β j)
  refine ⟨p, (Polynomial.degree_lt_iff_coeff_zero p K).2 ?_, ?_⟩
  · intro m hm
    simp only [p, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    simp [Polynomial.coeff_monomial, show (j : ℕ) ≠ m by omega]
  · intro x
    simp only [p, seriesPredictor, seriesPolynomialBasis, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, mul_comm]

private theorem knot_width_sum (N : ℕ) (τ : Fin (N+1) → ℝ) :
    (∑ i : Fin N, (τ i.succ - τ i.castSucc)) = τ (Fin.last N) - τ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    let ρ : Fin (N+1) → ℝ := fun i => τ i.succ
    change τ (Fin.succ 0) - τ 0 + (∑ i : Fin N, (ρ i.succ - ρ i.castSucc)) =
      τ (Fin.last (N+1)) - τ 0
    rw [ih ρ]
    change τ (Fin.succ 0) - τ 0 + (τ (Fin.last (N+1)) - τ (Fin.succ 0)) = _
    ring

/-- Under the mesh-ratio bound, every cell width is at least the mean width divided by the ratio. -/
theorem series_cell_width_bound {N : ℕ} {τ : Fin (N+1) → ℝ} {C : ℝ}
    (hmesh : SeriesMeshRatio τ C) (j : Fin N) :
    τ (Fin.last N) - τ 0 ≤ (N : ℝ) * C * (τ j.succ - τ j.castSucc) := by
  rw [← knot_width_sum N τ]
  calc
    _ ≤ ∑ _ : Fin N, C * (τ j.succ - τ j.castSucc) := Finset.sum_le_sum (fun i _ => hmesh i j)
    _ = _ := by simp [mul_assoc]

/-- The half-open cells and the last right endpoint cover the closed knot interval. -/
theorem series_knot_cell {N : ℕ} (hN : 0 < N) {τ : Fin (N+1) → ℝ} (hτ : Monotone τ)
    {x : ℝ} (hx : x ∈ Icc (τ 0) (τ (Fin.last N))) :
    ∃ j : Fin N, τ j.castSucc ≤ x ∧
      (x < τ j.succ ∨ ((j : ℕ) + 1 = N ∧ x = τ j.succ)) := by
  rcases hx.2.lt_or_eq with hlt | heq
  · let u (i : ℕ) := τ ⟨min i N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hu0 : u 0 = τ 0 := rfl
    have huN : u N = τ (Fin.last N) := by simp [u, Fin.last]
    have hx' : x ∈ Ico (u 0) (u N) := by rw [hu0, huN]; exact ⟨hx.1, hlt⟩
    have hcover := Ico_subset_biUnion_Ico N u hx'
    simp only [mem_iUnion, Finset.mem_range] at hcover
    obtain ⟨i, hi, hcell⟩ := hcover
    let j : Fin N := ⟨i, hi⟩
    have hleft : u i = τ j.castSucc := by simp [u, j, min_eq_left hi.le]
    have hright : u (i+1) = τ j.succ := by simp [u, j, min_eq_left (Nat.succ_le_of_lt hi)]
    rw [hleft, hright] at hcell
    exact ⟨j, hcell.1, Or.inl hcell.2⟩
  · let j : Fin N := ⟨N-1, by omega⟩
    have hj : (j : ℕ) + 1 = N := by dsimp [j]; omega
    have hlast : j.succ = Fin.last N := Fin.ext hj
    refine ⟨j, ?_, Or.inr ⟨hj, heq.trans (congrArg τ hlast.symm)⟩⟩
    rw [heq, ← hlast]
    exact hτ (show j.castSucc.val ≤ j.succ.val by simp)

end Hansen_METRICS.Ch20
