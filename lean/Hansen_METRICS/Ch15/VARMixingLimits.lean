import Hansen_METRICS.Ch15.VARScoreLimit
import Hansen_METRICS.Ch15.VARScoreProcess
import Hansen_METRICS.Ch14.MixingCLT

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open Hansen_METRICS.Ch14 Hansen_PSE.Common
open scoped Topology ENNReal Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch15

private lemma var_half_moment_holder {r : ℝ} (hr : 0 < r) :
    ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal r) (ENNReal.ofReal (r / 2)) := by
  constructor
  have hh : 0 < r / 2 := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_inv_of_pos hh,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hr.ne']
  norm_num

set_option maxHeartbeats 3900000 in
private theorem mixing_window_var_limit {Ω W I J : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace W] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {Y : ℤ → Ω → W} (hY : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y)
    {q : ℕ} {r : ℝ} (hr : 4 < r) (hMix : Summable (fun l => alphaMix P Y l ^ (1 - 4/r)))
    (readX : (Fin (q+1) → W) → I → ℝ) (readZ : (Fin (q+1) → W) → J → ℝ)
    (hreadX : Measurable readX) (hreadZ : Measurable readZ) :
    let X : ℤ → Ω → I → ℝ := fun t ω => readX (fun k => Y (t-k.val) ω)
    let Z : ℤ → Ω → J → ℝ := fun t ω => readZ (fun k => Y (t-k.val) ω)
    let Q := Ch02.gramMatrix P (X 0)
    let R : Matrix I J ℝ := Matrix.of fun i j => ∫ ω, X 0 ω i * Z 0 ω j ∂P
    let A := Q⁻¹ * R
    let E := fun t ω => Z t ω - Aᵀ *ᵥ X t ω
    let Γ := fun l : ℤ => (Matrix.of fun (i j : J × I) =>
      ∫ ω, (X (-l) ω i.2 * E (-l) ω i.1) * (X 0 ω j.2 * E 0 ω j.1) ∂P)
    (∀ i, MemLp (fun ω => X 0 ω i) (ENNReal.ofReal r) P) →
    (∀ j, MemLp (fun ω => Z 0 ω j) (ENNReal.ofReal r) P) → Q.PosDef →
    Summable (fun l : ℤ => ‖Γ l‖) ∧
      TendstoInDistribution (m := fun _ : ℕ => mΩ)
        (fun n ω => Real.sqrt (n : ℝ) • (WithLp.toLp 2 fun p : J × I =>
          ((varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω - A) p.2 p.1))
        atTop id (fun _ => P) (multivariateGaussian 0
          (varScoreBread Q⁻¹ * (∑' l, Γ l) * varScoreBread Q⁻¹)) := by
  intro X Z Q R A E Γ hXr hZr hQ
  let win (t : ℤ) (ω : Ω) (j : Fin (q+1)) := Y (t - j.val) ω
  have hW (t : ℤ) : Measurable (win t) := measurable_pi_iff.mpr fun _ => hY _
  have hX (t : ℤ) : Measurable (X t) := hreadX.comp (hW t)
  have hZ (t : ℤ) : Measurable (Z t) := hreadZ.comp (hW t)
  let idx := (Fintype.equivFin (J × I)).symm
  let g (v : Fin (q+1) → W) : EuclideanSpace ℝ (Fin (Fintype.card (J × I))) :=
    WithLp.toLp 2 fun i =>
      readX v (idx i).2 * (readZ v - Aᵀ *ᵥ readX v) (idx i).1
  have hg : Measurable g := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    change Measurable (fun v => readX v (idx i).2 *
      (readZ v (idx i).1 - ∑ j, A j (idx i).1 * readX v j))
    exact (hreadX.eval (a := (idx i).2)).mul ((hreadZ.eval (a := (idx i).1)).sub
      (Finset.measurable_sum _ fun j _ => measurable_const.mul (hreadX.eval (a := j))))
  let U (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (J × I) :=
    WithLp.toLp 2 fun p => X t ω p.2 * E t ω p.1
  let Uf (t : ℤ) (ω : Ω) := g (win t ω)
  have hUf (t : ℤ) : Measurable (Uf t) := hg.comp (hW t)
  have hstat : StrictlyStationary P Uf := by
    let select (v : ℕ → W) (j : Fin (q+1)) := v j.val
    have hsel : Measurable select := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
    exact theorem_14_2 hY hErg.toMeasurePreserving (hg.comp hsel)
  have hr₀ : 0 < r := by linarith
  have hr₂ : 2 < r / 2 := by linarith
  have hPow : 0 < 1 - 4 / r := by
    have := (div_lt_one hr₀).mpr hr
    linarith
  have hMixUf : Summable (fun l => alphaMix P Uf l ^ (1 - 2 / (r / 2))) := by
    rw [show 1 - 2 / (r / 2) = 1 - 4 / r by ring]
    exact (theorem_14_12 Y hg).2.1 _ hPow hMix
  let _ := var_half_moment_holder hr₀
  have hEr (j : J) : MemLp (fun ω => E 0 ω j) (ENNReal.ofReal r) P := by
    change MemLp (fun ω => Z 0 ω j - ∑ i, A i j * X 0 ω i) (ENNReal.ofReal r) P
    exact (hZr j).sub (memLp_finsetSum Finset.univ fun i _ => (hXr i).const_mul _)
  have hMom : MemLp (Uf 0) (ENNReal.ofReal (r / 2)) P := by
    apply memLp_piLp_iff.mpr
    intro k
    exact (hXr (idx k).2).mul (hEr (idx k).1)
  have h₂ (t : ℤ) : MemLp (Uf t) 2 P :=
    ((strictlyStationary_identDistrib hUf hstat t).memLp_iff.mpr hMom).mono_exponent
      (by exact_mod_cast ENNReal.ofReal_le_ofReal hr₂.le)
  have hXR (i : I) : MemLp (fun ω => X 0 ω i) 2 P :=
    (hXr i).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ r))
  have hZR (j : J) : MemLp (fun ω => Z 0 ω j) 2 P :=
    (hZr j).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ r))
  have hB : Q * A = R :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
  have hMean (i : I) (j : J) : (∫ ω, X 0 ω i * E 0 ω j ∂P) = 0 := by
    have hInt (k : I) : Integrable (fun ω => (X 0 ω i * X 0 ω k) * A k j) P := by
      simpa only [Pi.mul_apply] using ((hXR i).integrable_mul (hXR k)).mul_const (A k j)
    have hPt (ω : Ω) : X 0 ω i * E 0 ω j =
        X 0 ω i * Z 0 ω j - ∑ k, (X 0 ω i * X 0 ω k) * A k j := by
      change X 0 ω i * (Z 0 ω j - ∑ k, A k j * X 0 ω k) = _
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hPt]
    have hCross : Integrable (fun ω => X 0 ω i * Z 0 ω j) P := (hXR i).integrable_mul (hZR j)
    rw [integral_sub hCross
        (integrable_finsetSum _ fun k _ => hInt k),
      integral_finsetSum _ fun k _ => hInt k]
    simp only [integral_mul_const]
    exact sub_eq_zero.mpr (by
      simpa only [Matrix.mul_apply, Ch02.gramMatrix, Matrix.of_apply, R, Q] using
        (congrArg (fun M : Matrix I J ℝ => M i j) hB).symm)
  have hMcoord (k : Fin (Fintype.card (J × I))) : (∫ ω, Uf 0 ω k ∂P) = 0 :=
    hMean (idx k).2 (idx k).1
  have hMeanUf : (∫ ω, Uf 0 ω ∂P) = 0 := by
    ext k
    let L : EuclideanSpace ℝ (Fin (Fintype.card (J × I))) →L[ℝ] ℝ := EuclideanSpace.proj k
    change L (∫ ω, Uf 0 ω ∂P) = 0
    rw [← L.integral_comp_comm ((h₂ 0).integrable one_le_two)]
    exact hMcoord k
  have hGram : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X X n ω) atTop (𝓝 Q) := by
    let readHist (v : ℕ → W) := readX (fun j : Fin (q+1) => v j.val)
    have hRHist : Measurable readHist :=
      hreadX.comp (measurable_pi_iff.mpr fun j : Fin (q+1) => measurable_pi_apply j.val)
    have hReadHist (t : ℤ) (ω : Ω) : readHist (fun k : ℕ => Y (t-k) ω) = X t ω := rfl
    have hI (i j : I) :
        Integrable (fun ω =>
          readHist (fun k : ℕ => Y (0-k) ω) i * readHist (fun k : ℕ => Y (0-k) ω) j) P := by
      simp only [hReadHist]
      exact (hXR i).integrable_mul (hXR j)
    simpa only [hReadHist, Q, Ch02.gramMatrix] using
      sampleMoment_tendsto_ae hY hErg hRHist hRHist hI
  let Cf := fun (l : ℤ) => Matrix.of fun i j =>
    cov[fun ω => Uf 0 ω i, fun ω => Uf l ω j; P]
  let Vf := Matrix.of fun i j => ∑' l : ℤ, Cf l i j
  obtain ⟨hCovSum, hCovLim⟩ := result_14_13_of_mixing hUf hstat hr₂ hMom hMixUf
  have hVf : Vf.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCovLim
    (Eventually.of_forall fun n =>
      covMatrix_posSemidef ((memLp_finsetSum (Finset.range n) (fun i _ => h₂ i)).const_smul
        (Real.sqrt (n : ℝ))⁻¹))
  have hΓ (l : ℤ) (i j : J × I) : Γ l i j = Cf l (idx.symm i) (idx.symm j) := by
    let L (k : Fin (Fintype.card (J × I))) :
        EuclideanSpace ℝ (Fin (Fintype.card (J × I))) →L[ℝ] ℝ := EuclideanSpace.proj k
    let a := idx.symm i
    let b := idx.symm j
    have hL (t : ℤ) (k : Fin (Fintype.card (J × I))) :
        MemLp (fun ω => Uf t ω k) 2 P := (L k).comp_memLp' (h₂ t)
    have hlag := strictlyStationary_covariance_lag hUf hstat
      (L a).continuous.measurable (L b).continuous.measurable (-l) 0
    change cov[fun ω => Uf (-l) ω a, fun ω => Uf 0 ω b; P] =
      cov[fun ω => Uf 0 ω a, fun ω => Uf (0 - -l) ω b; P] at hlag
    rw [zero_sub, neg_neg, covariance_eq_sub (hL (-l) a) (hL 0 b), hMcoord, mul_zero, sub_zero] at hlag
    have hUfU (t : ℤ) (p : J × I) (ω : Ω) : Uf t ω (idx.symm p) = U t ω p := by
      change X t ω (idx (idx.symm p)).2 * E t ω (idx (idx.symm p)).1 = _
      rw [Equiv.apply_symm_apply]
    simpa only [a, b, Γ, Cf, Matrix.of_apply, hUfU, Pi.mul_apply, U, WithLp.ofLp_toLp] using hlag
  have hEntry (i j : J × I) : Summable (fun l : ℤ => |Γ l i j|) := by
    simp_rw [hΓ]
    exact hCovSum (idx.symm i) (idx.symm j)
  have hV : (∑' l : ℤ, Γ l) = Vf.submatrix idx.symm idx.symm := by
    have h : HasSum Γ (Matrix.of (fun i j => ∑' l : ℤ, Γ l i j)) :=
      Pi.hasSum.mpr (fun i => Pi.hasSum.mpr fun j => (summable_abs_iff.mp (hEntry i j)).hasSum)
    rw [h.tsum_eq]
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Vf, hΓ]
  have hScoreF := (theorem_14_15 hUf hstat hMeanUf hr₂ hMom hMixUf).2
  have hScore := var_reindex_score_limit idx U hVf hScoreF
  exact ⟨var_summable_frobenius Γ hEntry,
    var_limit_of_score_limit hX hZ A hQ (hV ▸ hVf.submatrix idx.symm) hGram (hV ▸ hScore)⟩

set_option maxHeartbeats 800000 in
/-- ECON Theorem 15.11.
Under strong mixing and the stated moments, the projection
VAR coefficient matrix has the vectorized Gaussian least-squares limit
with the long-run covariance of its population scores. -/
theorem theorem_15_11 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y e : ℤ → Ω → Fin m → ℝ)
    (hMeas : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y)
    (hInnov : PositiveVectorInnovations P Y e) (p : ℕ)
    {r : ℝ} (hr : 4 < r) (hMoment : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l : ℕ => alphaMix P Y (l + 1) ^ (1 - 4 / r))) :
    let I := Option (Fin p × Fin m)
    let X : ℤ → Ω → I → ℝ := varLagRegressor Y p
    let Z : ℤ → Ω → Fin m → ℝ := Y
    let Q := Ch02.gramMatrix P (X 0)
    let R : Matrix I (Fin m) ℝ := Matrix.of fun i j => ∫ ω, X 0 ω i * Z 0 ω j ∂P
    let popA := Q⁻¹ * R
    let E := fun t ω => Z t ω - popAᵀ *ᵥ X t ω
    let D : Matrix (Fin m × I) (Fin m × I) ℝ := Matrix.of fun i j =>
      if i.1 = j.1 then Q⁻¹ i.2 j.2 else 0
    let Γ := fun l : ℤ => (Matrix.of fun (i j : Fin m × I) =>
      ∫ ω, (X (-l) ω i.2 * E (-l) ω i.1) * (X 0 ω j.2 * E 0 ω j.1) ∂P)
    let V := ∑' l : ℤ, Γ l
    let fit := fun (n : ℕ) ω =>
      (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω
    Summable (fun l : ℤ => ‖Γ l‖) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (WithLp.toLp 2 (fun i : Fin m × I => (fit n ω - popA) i.2 i.1) :
          EuclideanSpace ℝ (Fin m × I)))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (D * V * D)) := by
  intro I X Z Q R A E D Γ V fit
  let readX (v : Fin (p+1) → Fin m → ℝ) : Option (Fin p × Fin m) → ℝ
    | none => 1
    | some (j,k) => v j.succ k
  let readZ (v : Fin (p+1) → Fin m → ℝ) := v 0
  have hmX : Measurable readX := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | none => exact measurable_const
    | some i => exact (measurable_pi_apply i.1.succ).eval (a := i.2)
  have hmZ : Measurable readZ := measurable_pi_apply 0
  have hx : (fun t ω => readX (fun k : Fin (p+1) => Y (t-k.val) ω)) = X := by
    funext t ω i
    cases i with
    | none => rfl
    | some i => simp [readX, X, varLagRegressor]
  have hz : (fun t ω => readZ (fun k : Fin (p+1) => Y (t-k.val) ω)) = Z := by
    funext t ω
    simp [readZ, Z]
  have hYr (t : ℤ) : MemLp (Y t) (ENNReal.ofReal r) P :=
    (strictlyStationary_identDistrib hMeas hErg.toMeasurePreserving t).memLp_iff.mpr hMoment
  have hY₂ (t : ℤ) (i : Fin m) : MemLp (fun ω => Y t ω i) 2 P :=
    ((hYr t).eval i).mono_exponent
      (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ r))
  have hXr (i : I) : MemLp (fun ω => X 0 ω i) (ENNReal.ofReal r) P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact (hYr _).eval i.2
  have hQ : Q.PosDef := (theorem_15_8 hY₂ hInnov p 0).1
  have hMix' : Summable (fun l => alphaMix P Y l ^ (1 - 4/r)) :=
    (summable_nat_add_iff 1).mp hMix
  have h := mixing_window_var_limit hMeas hErg hr hMix' readX readZ hmX hmZ
  have hxe (t : ℤ) (ω : Ω) : readX (fun k : Fin (p+1) => Y (t-k.val) ω) = X t ω :=
    congrFun (congrFun hx t) ω
  have hze (t : ℤ) (ω : Ω) : readZ (fun k : Fin (p+1) => Y (t-k.val) ω) = Z t ω :=
    congrFun (congrFun hz t) ω
  simp only [hxe, hze] at h
  exact h hXr (fun j => hMoment.eval j) hQ


set_option maxHeartbeats 800000 in
/-- ECON Theorem 15.13.
Under strong mixing and the stated moments, the h-step predictive
VAR coefficient matrix has the vectorized Gaussian least-squares limit
with the long-run covariance of its population scores. -/
theorem theorem_15_13 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y e : ℤ → Ω → Fin m → ℝ)
    (hMeas : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y)
    (hInnov : PositiveVectorInnovations P Y e) (p : ℕ) (h : ℕ)
    {r : ℝ} (hr : 4 < r) (hMoment : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l : ℕ => alphaMix P Y (l + 1) ^ (1 - 4 / r))) :
    let I := Option (Fin (p + 1) × Fin m)
    let X : ℤ → Ω → I → ℝ := fun t ω => varLagRegressor Y (p + 1) (t + 1) ω
    let Z : ℤ → Ω → Fin m → ℝ := fun t ω => Y (t + h) ω
    let Q := Ch02.gramMatrix P (X 0)
    let R : Matrix I (Fin m) ℝ := Matrix.of fun i j => ∫ ω, X 0 ω i * Z 0 ω j ∂P
    let popA := Q⁻¹ * R
    let E := fun t ω => Z t ω - popAᵀ *ᵥ X t ω
    let D : Matrix (Fin m × I) (Fin m × I) ℝ := Matrix.of fun i j =>
      if i.1 = j.1 then Q⁻¹ i.2 j.2 else 0
    let Γ := fun l : ℤ => (Matrix.of fun (i j : Fin m × I) =>
      ∫ ω, (X (-l) ω i.2 * E (-l) ω i.1) * (X 0 ω j.2 * E 0 ω j.1) ∂P)
    let V := ∑' l : ℤ, Γ l
    let fit := fun (n : ℕ) ω =>
      (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω
    Summable (fun l : ℤ => ‖Γ l‖) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (WithLp.toLp 2 (fun i : Fin m × I => (fit n ω - popA) i.2 i.1) :
          EuclideanSpace ℝ (Fin m × I)))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (D * V * D)) := by
  intro I X Z Q R A E D Γ V fit
  let W (t : ℤ) := Y (t + h)
  let readX (v : Fin (p+h+1) → Fin m → ℝ) : Option (Fin (p+1) × Fin m) → ℝ
    | none => 1
    | some (j,k) => v ⟨h+j.val, by have := j.isLt; omega⟩ k
  let readZ (v : Fin (p+h+1) → Fin m → ℝ) := v 0
  have hmX : Measurable readX := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | none => exact measurable_const
    | some i =>
      exact (measurable_pi_apply (⟨h+i.1.val, by have := i.1.isLt; omega⟩ :
        Fin (p+h+1))).eval (a := i.2)
  have hmZ : Measurable readZ := measurable_pi_apply 0
  have hx : (fun t ω => readX (fun k : Fin (p+h+1) => W (t-k.val) ω)) = X := by
    funext t ω i
    cases i with
    | none => rfl
    | some i =>
      change Y (t - ((h+i.1.val : ℕ) : ℤ) + (h : ℤ)) ω i.2 =
        Y (t+1 - ((i.1.val : ℤ) + 1)) ω i.2
      congr 1
      omega
  have hz : (fun t ω => readZ (fun k : Fin (p+h+1) => W (t-k.val) ω)) = Z := by
    funext t ω
    simp [readZ, W, Z]
  have hYr (t : ℤ) : MemLp (Y t) (ENNReal.ofReal r) P :=
    (strictlyStationary_identDistrib hMeas hErg.toMeasurePreserving t).memLp_iff.mpr hMoment
  have hY₂ (t : ℤ) (i : Fin m) : MemLp (fun ω => Y t ω i) 2 P :=
    ((hYr t).eval i).mono_exponent
      (by exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : 2 ≤ r))
  have hXr (i : I) : MemLp (fun ω => X 0 ω i) (ENNReal.ofReal r) P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact (hYr _).eval i.2
  have hQ : Q.PosDef := (theorem_15_8 hY₂ hInnov (p+1) 1).1
  have hMix' : Summable (fun l => alphaMix P W l ^ (1 - 4/r)) := by
    simp only [W, var_shifted_alphaMix]
    exact (summable_nat_add_iff 1).mp hMix
  have h' := mixing_window_var_limit (Y := W) (fun t => hMeas (t + h))
    (var_shifted_ergodic hMeas hErg h) hr hMix' readX readZ hmX hmZ
  have hxe (t : ℤ) (ω : Ω) : readX (fun k : Fin (p+h+1) => W (t-k.val) ω) = X t ω :=
    congrFun (congrFun hx t) ω
  have hze (t : ℤ) (ω : Ω) : readZ (fun k : Fin (p+h+1) => W (t-k.val) ω) = Z t ω :=
    congrFun (congrFun hz t) ω
  simp only [hxe, hze] at h'
  exact h' hXr (fun j => by simpa only [Z, zero_add] using (hYr h).eval j) hQ


set_option maxHeartbeats 800000 in
/-- Multi-step projection normality with positive definite finite-window Gram matrix. -/
theorem theorem_15_13_of_posDef {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : ℤ → Ω → Fin m → ℝ)
    (hMeas : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y)
    (p : ℕ) (h : ℕ)
    (hQpos : (Ch02.gramMatrix P (varLagRegressor Y (p + 1) 1)).PosDef)
    {r : ℝ} (hr : 4 < r) (hMoment : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l : ℕ => alphaMix P Y (l + 1) ^ (1 - 4 / r))) :
    let I := Option (Fin (p + 1) × Fin m)
    let X : ℤ → Ω → I → ℝ := fun t ω => varLagRegressor Y (p + 1) (t + 1) ω
    let Z : ℤ → Ω → Fin m → ℝ := fun t ω => Y (t + h) ω
    let Q := Ch02.gramMatrix P (X 0)
    let R : Matrix I (Fin m) ℝ := Matrix.of fun i j => ∫ ω, X 0 ω i * Z 0 ω j ∂P
    let popA := Q⁻¹ * R
    let E := fun t ω => Z t ω - popAᵀ *ᵥ X t ω
    let D : Matrix (Fin m × I) (Fin m × I) ℝ := Matrix.of fun i j =>
      if i.1 = j.1 then Q⁻¹ i.2 j.2 else 0
    let Γ := fun l : ℤ => (Matrix.of fun (i j : Fin m × I) =>
      ∫ ω, (X (-l) ω i.2 * E (-l) ω i.1) * (X 0 ω j.2 * E 0 ω j.1) ∂P)
    let V := ∑' l : ℤ, Γ l
    let fit := fun (n : ℕ) ω =>
      (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω
    Summable (fun l : ℤ => ‖Γ l‖) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (WithLp.toLp 2 (fun i : Fin m × I => (fit n ω - popA) i.2 i.1) :
          EuclideanSpace ℝ (Fin m × I)))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (D * V * D)) := by
  intro I X Z Q R A E D Γ V fit
  let W (t : ℤ) := Y (t + h)
  let readX (v : Fin (p+h+1) → Fin m → ℝ) : Option (Fin (p+1) × Fin m) → ℝ
    | none => 1
    | some (j,k) => v ⟨h+j.val, by have := j.isLt; omega⟩ k
  let readZ (v : Fin (p+h+1) → Fin m → ℝ) := v 0
  have hmX : Measurable readX := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | none => exact measurable_const
    | some i =>
      exact (measurable_pi_apply (⟨h+i.1.val, by have := i.1.isLt; omega⟩ :
        Fin (p+h+1))).eval (a := i.2)
  have hmZ : Measurable readZ := measurable_pi_apply 0
  have hx : (fun t ω => readX (fun k : Fin (p+h+1) => W (t-k.val) ω)) = X := by
    funext t ω i
    cases i with
    | none => rfl
    | some i =>
      change Y (t - ((h+i.1.val : ℕ) : ℤ) + (h : ℤ)) ω i.2 =
        Y (t+1 - ((i.1.val : ℤ) + 1)) ω i.2
      congr 1
      omega
  have hz : (fun t ω => readZ (fun k : Fin (p+h+1) => W (t-k.val) ω)) = Z := by
    funext t ω
    simp [readZ, W, Z]
  have hYr (t : ℤ) : MemLp (Y t) (ENNReal.ofReal r) P :=
    (strictlyStationary_identDistrib hMeas hErg.toMeasurePreserving t).memLp_iff.mpr hMoment
  have hXr (i : I) : MemLp (fun ω => X 0 ω i) (ENNReal.ofReal r) P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact (hYr _).eval i.2
  have hQ : Q.PosDef := hQpos
  have hMix' : Summable (fun l => alphaMix P W l ^ (1 - 4/r)) := by
    simp only [W, var_shifted_alphaMix]
    exact (summable_nat_add_iff 1).mp hMix
  have h' := mixing_window_var_limit (Y := W) (fun t => hMeas (t + h))
    (var_shifted_ergodic hMeas hErg h) hr hMix' readX readZ hmX hmZ
  have hxe (t : ℤ) (ω : Ω) : readX (fun k : Fin (p+h+1) => W (t-k.val) ω) = X t ω :=
    congrFun (congrFun hx t) ω
  have hze (t : ℤ) (ω : Ω) : readZ (fun k : Fin (p+h+1) => W (t-k.val) ω) = Z t ω :=
    congrFun (congrFun hz t) ω
  simp only [hxe, hze] at h'
  exact h' hXr (fun j => by simpa only [Z, zero_add] using (hYr h).eval j) hQ


set_option maxHeartbeats 800000 in
/-- ECON Theorem 15.11. The projection VAR least-squares limit under the
hypothesis `Q > 0` (the regressor second-moment matrix is
positive definite) in place of a positive-definite Wold innovation covariance.
`Q > 0` can hold with a singular innovation covariance, for example
`Y_t = (u_t, u_{t-5})` with `u` i.i.d. and one lag. -/
theorem theorem_15_11_of_posDef {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : ℤ → Ω → Fin m → ℝ)
    (hMeas : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y) (p : ℕ)
    (hQpos : (Ch02.gramMatrix P (varLagRegressor Y p 0)).PosDef)
    {r : ℝ} (hr : 4 < r) (hMoment : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l : ℕ => alphaMix P Y (l + 1) ^ (1 - 4 / r))) :
    let I := Option (Fin p × Fin m)
    let X : ℤ → Ω → I → ℝ := varLagRegressor Y p
    let Z : ℤ → Ω → Fin m → ℝ := Y
    let Q := Ch02.gramMatrix P (X 0)
    let R : Matrix I (Fin m) ℝ := Matrix.of fun i j => ∫ ω, X 0 ω i * Z 0 ω j ∂P
    let popA := Q⁻¹ * R
    let E := fun t ω => Z t ω - popAᵀ *ᵥ X t ω
    let D : Matrix (Fin m × I) (Fin m × I) ℝ := Matrix.of fun i j =>
      if i.1 = j.1 then Q⁻¹ i.2 j.2 else 0
    let Γ := fun l : ℤ => (Matrix.of fun (i j : Fin m × I) =>
      ∫ ω, (X (-l) ω i.2 * E (-l) ω i.1) * (X 0 ω j.2 * E 0 ω j.1) ∂P)
    let V := ∑' l : ℤ, Γ l
    let fit := fun (n : ℕ) ω =>
      (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Z n ω
    Summable (fun l : ℤ => ‖Γ l‖) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (WithLp.toLp 2 (fun i : Fin m × I => (fit n ω - popA) i.2 i.1) :
          EuclideanSpace ℝ (Fin m × I)))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (D * V * D)) := by
  intro I X Z Q R A E D Γ V fit
  let readX (v : Fin (p+1) → Fin m → ℝ) : Option (Fin p × Fin m) → ℝ
    | none => 1
    | some (j,k) => v j.succ k
  let readZ (v : Fin (p+1) → Fin m → ℝ) := v 0
  have hmX : Measurable readX := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | none => exact measurable_const
    | some i => exact (measurable_pi_apply i.1.succ).eval (a := i.2)
  have hmZ : Measurable readZ := measurable_pi_apply 0
  have hx : (fun t ω => readX (fun k : Fin (p+1) => Y (t-k.val) ω)) = X := by
    funext t ω i
    cases i with
    | none => rfl
    | some i => simp [readX, X, varLagRegressor]
  have hz : (fun t ω => readZ (fun k : Fin (p+1) => Y (t-k.val) ω)) = Z := by
    funext t ω
    simp [readZ, Z]
  have hYr (t : ℤ) : MemLp (Y t) (ENNReal.ofReal r) P :=
    (strictlyStationary_identDistrib hMeas hErg.toMeasurePreserving t).memLp_iff.mpr hMoment
  have hXr (i : I) : MemLp (fun ω => X 0 ω i) (ENNReal.ofReal r) P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact (hYr _).eval i.2
  have hMix' : Summable (fun l => alphaMix P Y l ^ (1 - 4/r)) :=
    (summable_nat_add_iff 1).mp hMix
  have h := mixing_window_var_limit hMeas hErg hr hMix' readX readZ hmX hmZ
  have hxe (t : ℤ) (ω : Ω) : readX (fun k : Fin (p+1) => Y (t-k.val) ω) = X t ω :=
    congrFun (congrFun hx t) ω
  have hze (t : ℤ) (ω : Ω) : readZ (fun k : Fin (p+1) => Y (t-k.val) ω) = Z t ω :=
    congrFun (congrFun hz t) ω
  simp only [hxe, hze] at h
  exact h hXr (fun j => hMoment.eval j) hQpos

end Hansen_METRICS.Ch15

