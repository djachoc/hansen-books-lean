import Hansen_METRICS.Ch16.EngleGrangerWeightedLagEnvelope

noncomputable section

open Filter MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

private def egWeighted_lpCoordinate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) : TimeSeriesL2 P m →L[ℝ] Lp ℝ 2 P :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).compLpL 2 P

private theorem egWeighted_lpCoordinate_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) (X : TimeSeriesL2 P m) :
    ∀ᵐ ω ∂P, egWeighted_lpCoordinate i X ω = (X ω).ofLp i :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem egWeighted_memLp_coordinate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) (X : TimeSeriesL2 P m) :
    MemLp (fun ω => (X ω).ofLp i) 2 P :=
  (memLp_congr_ae (egWeighted_lpCoordinate_ae i X)).1 (Lp.memLp (egWeighted_lpCoordinate i X))

private theorem egWeighted_innovationCrossMoment_eq_inner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (X Y : TimeSeriesL2 P m) (i j : Fin m) :
    innovationCrossMoment X Y i j = ⟪egWeighted_lpCoordinate i X, egWeighted_lpCoordinate j Y⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold innovationCrossMoment
  apply integral_congr_ae
  filter_upwards [egWeighted_lpCoordinate_ae i X, egWeighted_lpCoordinate_ae j Y] with ω hX hY
  simp only [Real.inner_apply, hX, hY]

private theorem egWeighted_innovationCrossMoment_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {X Y : ℕ → TimeSeriesL2 P m} {u v : TimeSeriesL2 P m}
    (hX : HasSum X u) (hY : HasSum Y v) (i j : Fin m) :
    innovationCrossMoment u v i j = ∑' a, ∑' b, innovationCrossMoment (X a) (Y b) i j := by
  simp only [egWeighted_innovationCrossMoment_eq_inner]
  have ha := (hX.mapL (egWeighted_lpCoordinate i)).mapL (innerSLFlip ℝ (egWeighted_lpCoordinate j v))
  have hb (a : ℕ) := (hY.mapL (egWeighted_lpCoordinate j)).mapL (innerSL ℝ (egWeighted_lpCoordinate i (X a)))
  have hba (a : ℕ) : (∑' b, ⟪egWeighted_lpCoordinate i (X a), egWeighted_lpCoordinate j (Y b)⟫) =
      ⟪egWeighted_lpCoordinate i (X a), egWeighted_lpCoordinate j v⟫ := (hb a).tsum_eq
  simp_rw [hba]
  exact ha.tsum_eq.symm

private theorem egWeighted_hasSum_matrix_entry {ι : Type*} {m : ℕ}
    {f : ι → Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hf : HasSum f A) (i j : Fin m) : HasSum (fun x => f x i j) (A i j) :=
  hf.map (Matrix.entryLinearMap ℝ ℝ i j) (continuous_id.matrix_elem i j)

private theorem egWeighted_movingAverage_lag_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (U E : ℤ → TimeSeriesL2 P m) (psi : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ t, U t =ᵐ[P] u t)
    (hWhite : ∀ t s, innovationCrossMoment (E t) (E s) =
      if t = s then innovationCrossMoment (E 0) (E 0) else 0)
    (hRep : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (psi j) (E (t-j))) (U t))
    (h : ℤ) :
    let f (p : ℕ × ℕ) := psi p.1 * innovationCrossMoment (E 0) (E 0) * (psi p.2)ᵀ
    let lag (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
    Summable f → seriesLagCovariance P u h = ∑' p : {p // lag p = h}, f p.1 := by
  intro f lag hF
  ext i j
  have hae : seriesLagCovariance P u h i j = innovationCrossMoment (U 0) (U (-h)) i j := by
    apply integral_congr_ae
    filter_upwards [hU 0, hU (-h)] with ω h0 hh
    rw [h0, hh]
  let s : Set (ℕ × ℕ) := {p | lag p = h}
  let g (p : ℕ × ℕ) := s.indicator (fun q => f q i j) p
  have hEntry : Summable (fun p => f p i j) := (egWeighted_hasSum_matrix_entry hF.hasSum i j).summable
  have hG : Summable g := hEntry.indicator s
  have hTerm (a b : ℕ) :
      innovationCrossMoment (woldApply (psi a) (E (0 - a)))
        (woldApply (psi b) (E (-h - b))) i j = g (a,b) := by
    rw [innovationCrossMoment_woldApply, hWhite]
    have ht : (0 : ℤ) - (a : ℤ) = -h - (b : ℤ) ↔ lag (a,b) = h := by
      change 0 - (a : ℤ) = -h - (b : ℤ) ↔ (a : ℤ) - (b : ℤ) = h
      omega
    by_cases hp : lag (a,b) = h
    · have hs : (a,b) ∈ s := hp
      rw [ite_eq_left (ht.mpr hp)]
      simp [g, hs, f]
    · have hs : (a,b) ∉ s := hp
      rw [ite_eq_right (fun he => hp (ht.mp he))]
      simp [g, hs]
  have hFiber : Summable (fun p : {p // lag p = h} => f p.1) :=
    hF.subtype (fun p => lag p = h)
  calc
    _ = ∑' a, ∑' b, g (a,b) := by
      rw [hae, egWeighted_innovationCrossMoment_tsum (hRep 0) (hRep (-h))]
      simp_rw [hTerm]
    _ = ∑' p, g p :=
      (hG.tsum_prod' fun a => hG.comp_injective (show Function.Injective (fun b => (a,b)) from
        fun _ _ hb => congrArg Prod.snd hb)).symm
    _ = ∑' p : {p // lag p = h}, f p.1 i j := (tsum_subtype s _).symm
    _ = _ := (egWeighted_hasSum_matrix_entry hFiber.hasSum i j).tsum_eq


/-- ECON Theorem 16.20. The original weighted Wold summability gives a
finite second weighted absolute moment for the actual matrix autocovariances. -/
theorem engleGranger_wold_lag_covariance_weighted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (U E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖)) :
    Summable fun l : ℤ => (|(l:ℝ)|+1)^2*‖seriesLagCovariance P u l‖ := by
  have hθ : Summable (fun j => ‖θ j‖) := by
    apply hAbs.of_nonneg_of_le (fun j => norm_nonneg (θ j))
    intro j
    apply le_mul_of_one_le_left (norm_nonneg _)
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith only [hj,sq_nonneg (j:ℝ)]
  let S := innovationCrossMoment (E 0) (E 0)
  have hLeft : Summable (fun j => ‖θ j * S‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _) (hθ.mul_right ‖S‖)
  have hRight : Summable (fun j => ‖(θ j)ᵀ‖) := hθ.congr fun j => by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]
  have hf : Summable (fun p : ℕ × ℕ => θ p.1*S*(θ p.2)ᵀ) :=
    (Summable.mul_norm (f := fun j => θ j*S) (g := fun j => (θ j)ᵀ) hLeft hRight).of_norm
  apply engleGranger_weighted_lag_envelope θ S hAbs
  intro h
  exact egWeighted_movingAverage_lag_covariance u U E θ hU hW.white_noise hW.wold_representation h hf

end Hansen_METRICS.Ch16
