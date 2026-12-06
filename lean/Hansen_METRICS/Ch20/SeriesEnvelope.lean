import Hansen_METRICS.Ch20.PolynomialPointEvaluation
import Hansen_METRICS.Ch20.SeriesEnvelopeBounds
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Set MeasureTheory
open scoped ENNReal Polynomial

namespace Hansen_METRICS.Ch20

private theorem sievePredictor_memLp {S : Type*} [MeasurableSpace S] {P : Measure S}
    {k : ℕ} {X : S → Fin k → ℝ} (hX : ∀ j, MemLp (fun x => X x j) 2 P)
    (β : Fin k → ℝ) : MemLp (seriesPredictor X β) 2 P := by
  unfold seriesPredictor
  exact memLp_finsetSum Finset.univ fun j _ => (hX j).mul_const _

/-- ECON Theorem 20.3. A density bounded away from zero gives a polynomial
leverage envelope linear in dimension and a quasi-uniform spline envelope
proportional to the square root of dimension. -/
theorem theorem_20_3 :
    (∀ {a b : ℝ}, a < b → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∀ c : ℝ, 0 < c → (∀ᵐ x ∂volume.restrict (Icc a b), ENNReal.ofReal c ≤ f x) →
      ∀ K : ℕ, 0 < K →
        let P := (volume.withDensity f).comap (Subtype.val : Icc a b → ℝ)
        IsProbabilityMeasure P →
          (seriesGram P (seriesPolynomialBasis a b K)).PosDef →
            seriesEnvelope P (seriesPolynomialBasis a b K) ≤ (K : ℝ) / Real.sqrt (c * (b-a))) ∧
    (∀ (p : ℕ) (C : ℝ), 1 ≤ C →
      ∃ D : ℝ, 0 < D ∧ ∀ {a b : ℝ}, a < b → ∀ {N : ℕ}, 0 < N →
        ∀ τ : Fin (N+1) → ℝ, StrictMono τ → τ 0 = a → τ (Fin.last N) = b →
        SeriesMeshRatio τ C →
        ∀ X : Icc a b → Fin (N+p) → ℝ, Measurable X → SeriesSplineSpanning τ X →
        ∀ f : ℝ → ℝ≥0∞, Measurable f → ∀ c : ℝ, 0 < c →
        (∀ᵐ x ∂volume.restrict (Icc a b), ENNReal.ofReal c ≤ f x) →
        let P := (volume.withDensity f).comap (Subtype.val : Icc a b → ℝ)
        IsProbabilityMeasure P → (seriesGram P X).PosDef →
          seriesEnvelope P X ≤ D * Real.sqrt (((N + p : ℕ) : ℝ) / (c * (b-a)))) := by
  suffices hPoly : ∀ {a b : ℝ}, a < b → ∀ K : ℕ, 0 < K → ∀ q : ℝ[X], q.degree < K →
      ∀ x ∈ Icc a b, |q.eval x| ≤ (K : ℝ) *
        Real.sqrt ((∫ z in Icc a b, (q.eval z)^2) / (b-a)) by
    constructor
    · intro a b hab f hf c hc hd K hK P hP hQ
      let X := seriesPolynomialBasis a b K
      let : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
      have hX : Measurable X := by
        apply Measurable.of_eval
        intro j
        exact measurable_subtype_coe.pow_const (j : ℕ)
      apply seriesEnvelope_le_of_pointEvaluation (by positivity) (series_memLp_of_posDef hX hQ) hQ
      intro β x
      obtain ⟨q, hq, hrep⟩ := seriesPolynomialBasis_represents (a := a) (b := b) β
      have hi₂ : MemLp (fun z : Icc a b => q.eval (z : ℝ)) 2 P := by
        rw [← funext hrep]
        exact sievePredictor_memLp (series_memLp_of_posDef hX hQ) β
      have hi := hi₂.integrable_sq
      have hweighted := series_density_lower_secondMoment hc.le hd (Subset.rfl) q.continuous.measurable hi
      have hw : 0 < b-a := sub_pos.mpr hab
      have hratio : (∫ z in Icc a b, (q.eval z)^2) / (b-a) ≤
          (∫ z : Icc a b, (q.eval (z : ℝ))^2 ∂P) / (c * (b-a)) := by
        apply (div_le_div_iff₀ hw (mul_pos hc hw)).2
        calc
          _ = (c * (∫ z in Icc a b, (q.eval z)^2)) * (b-a) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hweighted hw.le
      have hnn : 0 ≤ ∫ z : Icc a b, (q.eval (z : ℝ))^2 ∂P := integral_nonneg fun _ => sq_nonneg _
      rw [show seriesPredictor X β = (fun z : Icc a b => q.eval (z : ℝ)) from funext hrep]
      calc
        _ ≤ (K : ℝ) * Real.sqrt ((∫ z in Icc a b, (q.eval z)^2) / (b-a)) :=
          hPoly hab K hK q hq x x.property
        _ ≤ (K : ℝ) * Real.sqrt ((∫ z : Icc a b, (q.eval (z : ℝ))^2 ∂P) / (c * (b-a))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (Nat.cast_nonneg _)
        _ = _ := by rw [Real.sqrt_div hnn]; ring
    · intro p C hC
      let B : ℝ := ((p+1 : ℕ) : ℝ)
      refine ⟨B * Real.sqrt C, by dsimp [B]; positivity, ?_⟩
      intro a b hab N hN τ hτ ha hb hMesh X hX hSpan f hf c hc hd P hP hQ
      let : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
      have hX₂ := series_memLp_of_posDef hX hQ
      apply seriesEnvelope_le_of_pointEvaluation (by positivity) hX₂ hQ
      intro β x
      obtain ⟨F, hF, hFrep⟩ := (hSpan (seriesPredictor X β)).1 ⟨β, rfl⟩
      have hx : (x : ℝ) ∈ Icc (τ 0) (τ (Fin.last N)) := by rw [ha, hb]; exact x.property
      obtain ⟨j, hj₁, hj₂⟩ := series_knot_cell hN hτ.monotone hx
      let l := τ j.castSucc
      let u := τ j.succ
      have hlu : l < u := hτ (show j.castSucc.val < j.succ.val by simp)
      obtain ⟨q, hq, hrep⟩ := hF.2 j
      have hq' : q.degree < p+1 := hq.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p))
      have hxj : (x : ℝ) ∈ Icc l u := ⟨hj₁, hj₂.elim le_of_lt (fun h => h.2.le)⟩
      have hxval : seriesPredictor X β x = q.eval (x : ℝ) := (hFrep x).symm.trans (hrep x hj₁ hj₂)
      let e : Icc a b → ℝ := Subtype.val
      let g := Function.extend e (seriesPredictor X β) (fun _ => (0 : ℝ))
      have he := MeasurableEmbedding.subtype_coe (s := Icc a b) measurableSet_Icc
      have hg : Measurable g := he.measurable_extend (by
        unfold seriesPredictor
        exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hX).mul_const _)
        measurable_const
      have hge (w : Icc a b) : g w = seriesPredictor X β w := he.injective.extend_apply _ _ _
      have hi : Integrable (fun w : Icc a b => (g w)^2) P := by
        simp_rw [hge]
        exact (sievePredictor_memLp hX₂ β).integrable_sq
      have hsub : Ico l u ⊆ Icc a b := by
        intro t ht
        have hlo := hτ.monotone (Fin.zero_le j.castSucc)
        have hhi := hτ.monotone (Fin.le_last j.succ)
        rw [ha] at hlo
        rw [hb] at hhi
        refine ⟨?_, ?_⟩
        · exact hlo.trans ht.1
        · exact ht.2.le.trans hhi
      have hcell : (∫ z in Icc l u, (q.eval z)^2) = ∫ z in Ico l u, (g z)^2 := by
        rw [← restrict_Ico_eq_restrict_Icc]
        apply setIntegral_congr_fun measurableSet_Ico
        intro z hz
        exact congrArg (fun t : ℝ => t^2) ((hrep z hz.1 (Or.inl hz.2)).symm.trans
          ((hFrep ⟨z, hsub hz⟩).trans (hge ⟨z, hsub hz⟩).symm))
      have hweighted := series_density_lower_secondMoment hc.le hd hsub hg hi
      simp_rw [hge, ← hcell] at hweighted
      have hwidth := series_cell_width_bound hMesh j
      rw [ha, hb] at hwidth
      let M := ∫ z, (seriesPredictor X β z)^2 ∂P
      let J := ∫ z in Icc l u, (q.eval z)^2
      let V := ((N+p : ℕ) : ℝ) / (c * (b-a))
      have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
      have hV : 0 ≤ V := by dsimp [V]; positivity
      have hC₀ : 0 ≤ C := zero_le_one.trans hC
      have hratio : J / (u-l) ≤ C * V * M := by
        have hw : 0 < b-a := sub_pos.mpr hab
        have hcl : 0 < u-l := sub_pos.mpr hlu
        have hcast : (N : ℝ) ≤ ((N+p : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N p
        have hw' : b-a ≤ ((N+p : ℕ) : ℝ) * C * (u-l) :=
          hwidth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hC₀) hcl.le)
        have hcmp : J * (c * (b-a)) ≤ (C * ((N+p : ℕ) : ℝ) * M) * (u-l) := calc
          _ = (c * J) * (b-a) := by ring
          _ ≤ M * (b-a) := mul_le_mul_of_nonneg_right hweighted hw.le
          _ ≤ M * (((N+p : ℕ) : ℝ) * C * (u-l)) := mul_le_mul_of_nonneg_left hw' hM
          _ = _ := by ring
        calc
          _ ≤ (C * ((N+p : ℕ) : ℝ) * M) / (c * (b-a)) :=
            (div_le_div_iff₀ hcl (mul_pos hc hw)).2 hcmp
          _ = _ := by dsimp [V]; ring
      rw [hxval]
      calc
        _ ≤ B * Real.sqrt (J / (u-l)) := hPoly hlu (p+1) (Nat.succ_pos p) q hq' x hxj
        _ ≤ B * Real.sqrt (C * V * M) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (by dsimp [B]; positivity)
        _ = _ := by rw [Real.sqrt_mul (mul_nonneg hC₀ hV), Real.sqrt_mul hC₀]; ring
  exact polynomial_interval_pointEvaluation

end Hansen_METRICS.Ch20
