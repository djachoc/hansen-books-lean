import Hansen_METRICS.Ch16.EngleGrangerVectorLagGram
import Hansen_METRICS.Ch16.EngleGrangerDeterministicRecoding
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.CointegratingProjectedScore
import Hansen_METRICS.Ch16.CointegratingGridMoments
import Hansen_METRICS.Ch16.BrownianAffineRank

import Hansen_METRICS.Ch16.JohansenStepPathMeasurability

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- The design indices of the first-stage cointegrating regression. -/
abbrev EngleGrangerFitIndex (m : ℕ) (trend : Bool) :=
  Fin (if trend then 2 else 1) ⊕ Fin m

/-- The normalized first-stage design evaluated on a path. -/
def engleGrangerFitFeature {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) (t : UnitTime) :
    EngleGrangerFitIndex m trend → ℝ
  | .inl i => if i.val = 0 then 1 else t
  | .inr j => p (t,j.succ)

private def egFitFeaturePath {m : ℕ} (trend : Bool) (i : EngleGrangerFitIndex m trend)
    (p : UnitPath (m+1)) : UnitPath 1 :=
  match i with
  | .inl j => if j.val = 0 then 1 else clockPath 1 id
  | .inr j => selectPathCoordinates (fun _ => j.succ) p

private theorem egFitFeaturePath_apply {m : ℕ} (trend : Bool)
    (i : EngleGrangerFitIndex m trend) (p : UnitPath (m+1)) (t : UnitTime) (j : Fin 1) :
    egFitFeaturePath trend i p (t,j) = engleGrangerFitFeature trend p t i := by
  cases i with
  | inl k => by_cases h : k.val = 0 <;> simp [egFitFeaturePath,engleGrangerFitFeature,h,clockPath]
  | inr k => rfl

private theorem egFitFeaturePath_continuous {m : ℕ} (trend : Bool)
    (i : EngleGrangerFitIndex m trend) :
    Continuous (egFitFeaturePath trend i) := by
  cases i with
  | inl k => exact continuous_const
  | inr k =>
    change Continuous (selectPathCoordinates (fun _ : Fin 1 => k.succ))
    exact continuous_cointegratingSelectedPath _

private theorem egFitFeature_continuous_time {m : ℕ} (trend : Bool) {p : UnitPath (m+1)}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (i : EngleGrangerFitIndex m trend) :
    Continuous (fun t : UnitTime => engleGrangerFitFeature trend p t i) := by
  cases i with
  | inl k =>
    by_cases hk : k.val = 0
    · simpa only [engleGrangerFitFeature,ite_eq_left hk] using (continuous_const : Continuous (fun _ : UnitTime => (1:ℝ)))
    · simpa only [engleGrangerFitFeature,ite_eq_right hk] using (continuous_subtype_val : Continuous (fun t : UnitTime => (t:ℝ)))
  | inr k => exact hp k.succ

/-- The normalized first-stage Gram and score computed on the right observation grid. -/
def engleGrangerFitGrid {m : ℕ} (n : ℕ) (trend : Bool) (p : UnitPath (m+1)) :
    Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ) :=
  (fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n,
    engleGrangerFitFeature trend p (cointegratingGridTime n t) i *
    engleGrangerFitFeature trend p (cointegratingGridTime n t) j,
  fun i => (n:ℝ)⁻¹ * ∑ t : Fin n,
    engleGrangerFitFeature trend p (cointegratingGridTime n t) i * p (cointegratingGridTime n t,0))

/-- The integrated first-stage Gram and score of the Brownian path. -/
def engleGrangerFitLimit {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) :
    Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ) :=
  (fun i j => unitPathCrossMoment (egFitFeaturePath trend i p) (egFitFeaturePath trend j p) 0 0,
  fun i => unitPathCrossMoment (egFitFeaturePath trend i p)
    (selectPathCoordinates (fun _ : Fin 1 => (0 : Fin (m+1))) p) 0 0)

private theorem egFitGridProduct_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a b : ℕ → UnitPath 1} {A B : UnitPath 1}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hA : Continuous (fun t : UnitTime => A (t,0)))
    (hB : Continuous (fun t : UnitTime => B (t,0))) :
    Tendsto (fun k => ((N k:ℕ):ℝ)⁻¹ * ∑ t : Fin (N k),
      a k (cointegratingGridTime (N k) t,0) * b k (cointegratingGridTime (N k) t,0))
      atTop (𝓝 (unitPathCrossMoment A B 0 0)) := by
  have hcont (i : Fin 1) : Continuous (fun t : UnitTime => (A*B) (t,i)) := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact hA.mul hB
  have h := cointegrating_grid_mean_tendsto hN (ha.mul hb) hcont
    (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have h' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto.comp h
  have he : (unitPathIntegral (fun _ => 1) 0 1 (A*B)).ofLp 0 = unitPathCrossMoment A B 0 0 := by
    change (∫ t in (0:ℝ)..1, 1*unitPathCoordinate (A*B) 0 t) = _
    simp only [one_mul,unitPathCrossMoment]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [unitPathCoordinate,dite_eq_left ht]
    rfl
  rw [← he]
  change Tendsto (fun k => (weightedLevelGridReadout (fun _ => 1) (N k) 0 (N k) (N k) (a k*b k)).ofLp 0)
    atTop (𝓝 ((unitPathIntegral (fun _ => 1) 0 1 (A*B)).ofLp 0)) at h'
  simp only [weightedLevelGridReadout,Nat.zero_add,one_mul,WithLp.ofLp_toLp] at h'
  exact h'

/-- The normalized first-stage moments converge along uniformly
converging paths and sample sizes tending to infinity. -/
theorem engleGranger_fit_grid_tendsto {m : ℕ} (trend : Bool) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {p : UnitPath (m+1)} {z : ℕ → UnitPath (m+1)}
    (hz : Tendsto z atTop (𝓝 p)) (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) :
    Tendsto (fun k => engleGrangerFitGrid (N k) trend (z k)) atTop (𝓝 (engleGrangerFitLimit trend p)) := by
  refine (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => ?_)
  · have h := egFitGridProduct_tendsto hN
      ((egFitFeaturePath_continuous trend i).continuousAt.tendsto.comp hz)
      ((egFitFeaturePath_continuous trend j).continuousAt.tendsto.comp hz)
      (by simpa only [egFitFeaturePath_apply] using egFitFeature_continuous_time trend hp i)
      (by simpa only [egFitFeaturePath_apply] using egFitFeature_continuous_time trend hp j)
    simpa only [Function.comp_apply,engleGrangerFitGrid,engleGrangerFitLimit,egFitFeaturePath_apply] using h
  · have h := egFitGridProduct_tendsto hN
      ((egFitFeaturePath_continuous trend i).continuousAt.tendsto.comp hz)
      ((continuous_cointegratingSelectedPath (fun _ : Fin 1 => (0 : Fin (m+1)))).continuousAt.tendsto.comp hz)
      (by simpa only [egFitFeaturePath_apply] using egFitFeature_continuous_time trend hp i)
      (hp 0)
    simpa only [Function.comp_apply,engleGrangerFitGrid,engleGrangerFitLimit,egFitFeaturePath_apply,selectPathCoordinates] using h

private theorem egFitFeature_independent {m : ℕ} (trend : Bool) (p : UnitPath (m+1))
    (hp : ∀ c : Fin (m+1) → ℝ,
      (∃ a b : ℝ, ∀ t : UnitTime, (∑ i, c i * p (t,i)) = a+(t:ℝ)*b) → c = 0)
    (c : EngleGrangerFitIndex m trend → ℝ)
    (hc : ∀ t : UnitTime, (∑ i, c i * engleGrangerFitFeature trend p t i) = 0) : c = 0 := by
  let b : Fin (m+1) → ℝ := Fin.cases 0 (fun j => c (Sum.inr j))
  let a₀ := -∑ i : Fin (if trend then 2 else 1), if i.val = 0 then c (Sum.inl i) else 0
  let a₁ := -∑ i : Fin (if trend then 2 else 1), if i.val = 0 then 0 else c (Sum.inl i)
  have hPoly (t : UnitTime) :
      (∑ i : Fin (if trend then 2 else 1), c (Sum.inl i) * engleGrangerFitFeature trend p t (Sum.inl i)) =
        -a₀-(t:ℝ)*a₁ := by
    unfold a₀ a₁
    rw [neg_neg, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val = 0 <;> simp [engleGrangerFitFeature,h,mul_comm]
  have hb : b = 0 := by
    apply hp
    refine ⟨a₀,a₁,fun t => ?_⟩
    have hh := hc t
    rw [Fintype.sum_sum_type,hPoly] at hh
    simp only [b,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]
    change -a₀-(t:ℝ)*a₁ + (∑ j : Fin m, c (Sum.inr j)*p (t,j.succ)) = 0 at hh
    linarith only [hh]
  have hb' (j : Fin m) : c (Sum.inr j) = 0 := congrFun hb j.succ
  have hDet (t : UnitTime) : (∑ i : Fin (if trend then 2 else 1),
      c (Sum.inl i) * engleGrangerFitFeature trend p t (Sum.inl i)) = 0 := by
    simpa only [Fintype.sum_sum_type,hb',zero_mul,Finset.sum_const_zero,add_zero] using hc t
  funext i
  cases i with
  | inr j => exact hb' j
  | inl j =>
    let t₀ : UnitTime := ⟨0,by norm_num [UnitTime]⟩
    let t₁ : UnitTime := ⟨1,by norm_num [UnitTime]⟩
    cases trend
    · have h := hDet t₀
      change Fin 1 at j
      fin_cases j
      simpa [engleGrangerFitFeature,t₀] using h
    · have h₀ : c (Sum.inl (0:Fin 2)) = 0 := by
        simpa [t₀,engleGrangerFitFeature,Fin.sum_univ_two] using hDet t₀
      have h₁ : c (Sum.inl (1:Fin 2)) = 0 := by
        simpa [t₁,engleGrangerFitFeature,Fin.sum_univ_two,h₀] using hDet t₁
      fin_cases j
      · exact h₀
      · exact h₁

/-- The normalized Brownian first-stage Gram is almost surely invertible. -/
theorem engleGranger_fit_limit_gram_isUnit_ae {m : ℕ} (trend : Bool)
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef) :
    ∀ᵐ p ∂ν, IsUnit (engleGrangerFitLimit trend p).1 := by
  filter_upwards [hB.continuous_paths,brownian_ae_no_nonzero_affine_combination hB hS] with p hp hInd
  let k := (if trend then 2 else 1)+m
  let f : EngleGrangerFitIndex m trend ≃ Fin k := finSumFinEquiv
  let X : UnitPath k := ⟨fun (t,j) => engleGrangerFitFeature trend p t (f.symm j),
    memℓp_infty ⟨max 1 ‖p‖,by
      rintro _ ⟨⟨t,j⟩,rfl⟩
      change ‖engleGrangerFitFeature trend p t (f.symm j)‖ ≤ max 1 ‖p‖
      cases h : f.symm j with
      | inr i =>
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p (t,i.succ)).trans (le_max_right _ _)
      | inl i =>
        simp only [engleGrangerFitFeature]
        by_cases h₀ : i.val = 0
        · rw [ite_eq_left h₀,norm_one]
          exact le_max_left _ _
        · rw [ite_eq_right h₀,Real.norm_eq_abs,abs_of_nonneg t.property.1]
          exact t.property.2.trans (le_max_left _ _)⟩⟩
  have hX (t : UnitTime) (j : Fin k) :
      X (t,j) = engleGrangerFitFeature trend p t (f.symm j) := rfl
  have hP : (unitPathCrossMoment X X).PosDef := by
    apply unitPathCrossMoment_posDef_of_no_linear_combination
      (fun i => egFitFeature_continuous_time trend hp (f.symm i))
    intro c hc
    have h := egFitFeature_independent trend p hInd (fun i => c (f i)) (fun t => ?_)
    · funext j
      simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h (f.symm j)
    · have he := Equiv.sum_comp f.symm (fun i => c (f i) * engleGrangerFitFeature trend p t i)
      rw [← he]
      simpa only [Equiv.apply_symm_apply,hX] using hc t
  have he : (engleGrangerFitLimit trend p).1 = (unitPathCrossMoment X X).submatrix f f := by
    ext i j
    change (∫ t in (0:ℝ)..1, unitPathCoordinate (egFitFeaturePath trend i p) 0 t *
        unitPathCoordinate (egFitFeaturePath trend j p) 0 t) =
      (∫ t in (0:ℝ)..1, unitPathCoordinate X (f i) t * unitPathCoordinate X (f j) t)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [unitPathCoordinate,dite_eq_left ht,hX,Equiv.symm_apply_apply,egFitFeaturePath_apply]
  rw [he]
  exact (hP.submatrix f.injective).isUnit

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- First-stage moments evaluated on the actual normalized sample path. -/
def engleGrangerFitMoments {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (n : ℕ) (ω : Ω) :
    Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ) :=
  engleGrangerFitGrid n trend (normalizedLevelPath Y n ω)

def engleGrangerFitSolve {m : ℕ} {trend : Bool}
    (z : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ)) : EngleGrangerFitIndex m trend → ℝ :=
  z.1⁻¹ *ᵥ z.2

/-- Recoding the physical rows to the normalized design divides each
regressor by a deterministic column scale (one, n, or sqrt n). -/
def engleGrangerFitScale {m : ℕ} (n : ℕ) {trend : Bool} :
    EngleGrangerFitIndex m trend → ℝ
  | Sum.inl i => if i.val = 0 then 1 else n
  | Sum.inr _ => Real.sqrt n

private theorem egFitScale_ne_zero {m n : ℕ} {trend : Bool} (hn : 0 < n)
    (j : EngleGrangerFitIndex m trend) : engleGrangerFitScale n j ≠ 0 := by
  cases j with
  | inl j =>
    simp only [engleGrangerFitScale]
    split_ifs <;> positivity
  | inr j => exact (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'

theorem engleGranger_normalized_level_grid_apply {Ω : Type*} {m n : ℕ}
    (Y : VectorSeries Ω (m+1)) (ω : Ω) (i : Fin n) (j : Fin (m+1)) :
    normalizedLevelPath Y n ω (cointegratingGridTime n i,j) =
      (Real.sqrt n)⁻¹ * (Y ((i.val:ℤ)+1) ω).ofLp j := by
  change (((Real.sqrt n)⁻¹ • Y (seriesGridIndex n (levelGridTime n (i.val+1))) ω) :
    EuclideanSpace ℝ (Fin (m+1))).ofLp j = _
  rw [seriesGridIndex_levelGridTime,min_eq_right (Nat.succ_le_of_lt i.isLt),Nat.cast_succ]
  rfl

private theorem egFit_raw_design_eq {Ω : Type*} {n m : ℕ} (hn : 0 < n)
    (Y : VectorSeries Ω (m+1)) (trend : Bool) (ω : Ω) :
    let p := normalizedLevelPath Y n ω
    let A : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
      fun i => engleGrangerFitFeature trend p (cointegratingGridTime n i)
    let X : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
      fun i => cointegratingDesign trend (fun t => Y t ω) ((i.val:ℤ)+1)
    X = A * Matrix.diagonal (engleGrangerFitScale n) := by
  intro p A X
  ext i j
  refine Eq.trans ?_ (Matrix.mul_diagonal (engleGrangerFitScale n) A i j).symm
  cases j with
  | inl j =>
    by_cases hj : j = 0
    · subst j
      simp [X,A,cointegratingDesign,engleGrangerFitFeature,engleGrangerFitScale]
    · have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [X,A,cointegratingDesign,engleGrangerFitFeature,engleGrangerFitScale,hj,hval,cointegratingGridTime_val,
        Nat.cast_succ]
      field_simp
  | inr j =>
    simp only [X,A,engleGrangerFitFeature,engleGrangerFitScale,p,engleGranger_normalized_level_grid_apply]
    change (Y ((i.val:ℤ)+1) ω).ofLp j.succ =
      ((Real.sqrt n)⁻¹ * (Y ((i.val:ℤ)+1) ω).ofLp j.succ) * Real.sqrt n
    field_simp [(Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne']
/-- ECON Theorem 16.20. On the nonsingular normalized design event, its
solution equals the scaled fitted coefficients of the actual first stage. -/
theorem engleGranger_fit_sample_scaling {Ω : Type*} {n m : ℕ} (hn : 0 < n)
    (Y : VectorSeries Ω (m+1)) (trend : Bool) (ω : Ω)
    (hRank : IsUnit (engleGrangerFitMoments Y trend n ω).1.det) :
    (let X : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
      fun i => cointegratingDesign trend (fun t => Y t ω) ((i.val:ℤ)+1)
     IsUnit (Xᵀ * X).det) ∧
    ∀ j : EngleGrangerFitIndex m trend,
      engleGrangerFitScale n j * cointegratingCoefficient n trend (fun t => Y t ω) j =
      Real.sqrt n * engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω) j := by
  let p := normalizedLevelPath Y n ω
  let A : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
    fun i => engleGrangerFitFeature trend p (cointegratingGridTime n i)
  let v : Fin n → ℝ := fun i => p (cointegratingGridTime n i,0)
  let K := Matrix.diagonal (engleGrangerFitScale (m := m) (trend := trend) n)
  let X : Matrix (Fin n) (EngleGrangerFitIndex m trend) ℝ :=
    fun i => cointegratingDesign trend (fun t => Y t ω) ((i.val:ℤ)+1)
  let y : Fin n → ℝ := fun i => (Y ((i.val:ℤ)+1) ω).ofLp 0
  let b := engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω)
  have hX : X = A * K := egFit_raw_design_eq hn Y trend ω
  have hy : y = Real.sqrt n • v := by
    funext i
    simp only [y,v,p,engleGranger_normalized_level_grid_apply,Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ ((Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'),one_mul]
  have hPair : engleGrangerFitMoments Y trend n ω =
      ((n:ℝ)⁻¹ • (Aᵀ * A), (n:ℝ)⁻¹ • (Aᵀ *ᵥ v)) := by
    unfold engleGrangerFitMoments engleGrangerFitGrid
    apply Prod.ext
    · ext i j
      rfl
    · funext i
      rfl
  have hA : IsUnit (Aᵀ * A).det := by
    rw [hPair,Matrix.det_smul] at hRank
    exact isUnit_of_mul_isUnit_right hRank
  have hK : IsUnit K.det := by
    change IsUnit (Matrix.diagonal (engleGrangerFitScale (m:=m) (trend:=trend) n)).det
    rw [Matrix.det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => egFitScale_ne_zero hn j)
  have hXunit : IsUnit (Xᵀ * X).det := by
    rw [hX,Matrix.transpose_mul,show Kᵀ*Aᵀ*(A*K) = (Kᵀ*(Aᵀ*A))*K by simp only [Matrix.mul_assoc],
      Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hK.mul hA).mul hK
  have hCoef : K *ᵥ Ch03.olsCoef X y = Ch03.olsCoef A y := by
    have h := engleGranger_ols_recode A hA K hK y 0
    simpa only [Matrix.mulVec_zero,add_zero,← hX] using h
  have hSolve : Ch03.olsCoef A v = b := by
    have hnn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let c : ℝˣ := Units.mk0 (n:ℝ)⁻¹ (inv_ne_zero hnn)
    have hinv := Matrix.inv_smul' (Aᵀ*A) c hA
    change (((n:ℝ)⁻¹ • (Aᵀ*A))⁻¹) = (↑(c⁻¹):ℝ) • (Aᵀ*A)⁻¹ at hinv
    rw [Units.val_inv_eq_inv_val] at hinv
    change (((n:ℝ)⁻¹ • (Aᵀ*A))⁻¹) = ((n:ℝ)⁻¹)⁻¹ • (Aᵀ*A)⁻¹ at hinv
    unfold b engleGrangerFitSolve Ch03.olsCoef
    rw [hPair,hinv,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,inv_inv,
      mul_inv_cancel₀ hnn,one_smul]
  refine ⟨hXunit,fun j => ?_⟩
  have h := congrFun hCoef j
  change (K *ᵥ Ch03.olsCoef X y) j = _ at h
  dsimp only [K] at h
  rw [Matrix.mulVec_diagonal] at h
  have hR : Ch03.olsCoef A y = Real.sqrt n • b := by
    rw [hy,← hSolve]
    unfold Ch03.olsCoef
    rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
  rw [hR,Pi.smul_apply,smul_eq_mul] at h
  exact h

/-- Direction and time coefficient for a fitted residual, written in
terms of its normalized least-squares solve. -/
def engleGrangerFitResidualDirection {m : ℕ} {trend : Bool}
    (b : EngleGrangerFitIndex m trend → ℝ) : Fin (m+1) → ℝ :=
  Fin.cases 1 (fun j => -b (Sum.inr j))

def engleGrangerFitTime {m : ℕ} {trend : Bool}
    (b : EngleGrangerFitIndex m trend → ℝ) : ℝ :=
  if h : trend = true then b (Sum.inl ⟨1,by simp [h]⟩) else 0

/-- ECON Theorem 16.20. Exact fitted-residual formula on the full-rank
event, including the intercept and the fitted trend. -/
theorem engleGranger_fit_residual_on_rank {Ω : Type*} {n m : ℕ} (hn : 0 < n)
    (Y : VectorSeries Ω (m+1)) (trend : Bool) (ω : Ω)
    (hRank : IsUnit (engleGrangerFitMoments Y trend n ω).1.det) (t : ℤ) :
    let b := engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω)
    let c := engleGrangerFitResidualDirection b
    cointegratingResidual n trend (fun t => Y t ω) t =
      engleGrangerDirection c (Y t ω) -
        Real.sqrt n*b (Sum.inl 0) - (t:ℝ)*((Real.sqrt n)⁻¹*engleGrangerFitTime b) := by
  intro b c
  have hS (j) := (engleGranger_fit_sample_scaling hn Y trend ω hRank).2 j
  have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
  let β := cointegratingCoefficient n trend (fun t => Y t ω)
  have hβ (j : Fin m) : β (Sum.inr j) = b (Sum.inr j) := by
    have h := hS (Sum.inr j)
    change Real.sqrt n*β (Sum.inr j) = Real.sqrt n*b (Sum.inr j) at h
    exact mul_left_cancel₀ hs h
  have hβ₀ : β (Sum.inl 0) = Real.sqrt n * b (Sum.inl 0) := by
    simpa [engleGrangerFitScale,β,b] using hS (Sum.inl 0)
  have hy : engleGrangerDirection c (Y t ω) = (Y t ω).ofLp 0 -
      ∑ j : Fin m, (Y t ω).ofLp j.succ * β (Sum.inr j) := by
    simp only [engleGrangerDirection,c,engleGrangerFitResidualDirection,Fin.sum_univ_succ,
      Fin.cases_zero,Fin.cases_succ,one_mul,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,hβ,mul_comm]
  rw [hy]
  unfold cointegratingResidual
  change (Y t ω).ofLp 0 - cointegratingDesign trend (fun t => Y t ω) t ⬝ᵥ β = _
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [cointegratingDesign]
  cases trend with
  | false =>
    change (Y t ω).ofLp 0 - ((∑ i : Fin 1, ((if i.val = 0 then 1 else (t:ℝ))*β (Sum.inl i))) + _) = _
    simp [engleGrangerFitTime,hβ₀]
    ring
  | true =>
    have hβ₁ : β (Sum.inl (1:Fin 2)) = (Real.sqrt n)⁻¹ * b (Sum.inl 1) := by
      have h := hS (Sum.inl (1:Fin 2))
      change (n:ℝ)*β (Sum.inl 1) = Real.sqrt n*b (Sum.inl 1) at h
      apply (eq_inv_mul_iff_mul_eq₀ hs).2
      apply mul_left_cancel₀ hs
      rw [← mul_assoc,← pow_two, Real.sq_sqrt (Nat.cast_nonneg _),h]
    change (Y t ω).ofLp 0 - ((∑ i : Fin 2, ((if i.val = 0 then 1 else (t:ℝ))*β (Sum.inl i))) + _) = _
    simp [Fin.sum_univ_two,engleGrangerFitTime,hβ₀,hβ₁]
    ring

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem egFitFeature_eval_continuous {m : ℕ} (trend : Bool)
    (t : UnitTime) (i : EngleGrangerFitIndex m trend) :
    Continuous (fun p : UnitPath (m+1) => engleGrangerFitFeature trend p t i) := by
  cases i with
  | inl j => exact continuous_const
  | inr j => exact continuous_cointegrating_path_value t j.succ

private theorem egFitGrid_continuous {m : ℕ} (n : ℕ) (trend : Bool) :
    Continuous (engleGrangerFitGrid (m:=m) n trend) := by
  apply Continuous.prodMk
  · apply continuous_matrix
    intro i j
    exact continuous_const.mul (continuous_finsetSum _ (fun t _ =>
      (egFitFeature_eval_continuous trend (cointegratingGridTime n t) i).mul (egFitFeature_eval_continuous trend _ j)))
  · apply continuous_pi
    intro i
    exact continuous_const.mul (continuous_finsetSum _ (fun t _ =>
      (egFitFeature_eval_continuous trend (cointegratingGridTime n t) i).mul (continuous_cointegrating_path_value _ 0)))

private theorem egFitMoments_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t))
    (n : ℕ) (trend : Bool) : Measurable (engleGrangerFitMoments Y trend n) := by
  have hYj (i : Fin n) (j : Fin (m+1)) :
      Measurable (fun ω => normalizedLevelPath Y n ω (cointegratingGridTime n i,j)) := by
    simp_rw [engleGranger_normalized_level_grid_apply]
    exact measurable_const.mul ((EuclideanSpace.proj j).continuous.measurable.comp (hY _))
  have hF (t : Fin n) (i : EngleGrangerFitIndex m trend) : Measurable (fun ω =>
      engleGrangerFitFeature trend (normalizedLevelPath Y n ω) (cointegratingGridTime n t) i) := by
    cases i with
    | inl i => exact measurable_const
    | inr i => exact hYj t i.succ
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact measurable_const.mul (Finset.measurable_sum _ (fun t _ => (hF t i).mul (hF t j)))
  · apply measurable_pi_iff.2
    intro i
    exact measurable_const.mul (Finset.measurable_sum _ (fun t _ => (hF t i).mul (hYj t 0)))

private theorem egFitSolve_measurable {m : ℕ} {trend : Bool} :
    Measurable (engleGrangerFitSolve (m:=m) (trend:=trend)) := by
  apply measurable_pi_iff.2
  intro i
  unfold engleGrangerFitSolve
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.measurable_sum _ (fun j _ => by
    apply Measurable.mul _ ((measurable_pi_apply j).comp measurable_snd)
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (continuous_id.matrix_det.measurable.inv.comp measurable_fst).mul
      ((((continuous_apply j).comp (continuous_apply i)).comp continuous_id.matrix_adjugate).measurable.comp
        measurable_fst))

private theorem egFitSolve_continuousAt {m : ℕ} {trend : Bool}
    (z : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ)) (h : IsUnit z.1) :
    ContinuousAt engleGrangerFitSolve z := by
  have hd : z.1.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det z.1).mp h)
  have hInv := continuousAt_matrix_inv z.1
    (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hd)
  apply continuousAt_pi.2
  intro i
  unfold engleGrangerFitSolve
  simp only [Matrix.mulVec,dotProduct]
  refine tendsto_finsetSum _ (fun j _ => ?_)
  have h1 : Continuous (fun A : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous (fun w : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ) => w.2 j) := (continuous_apply j).comp continuous_snd
  exact (h1.continuousAt.tendsto.comp (hInv.tendsto.comp continuous_fst.continuousAt.tendsto)).mul
    h2.continuousAt.tendsto
private theorem egOuterReal_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ} (h : WeakConvergesOuter (fun _ => P) X ν) :
    ADFBoundedInProb P X := by
  intro ε hε
  let C (M : ℕ) := {x : ℝ | (M:ℝ) ≤ |x|}
  have hC (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_abs
  have hAnti : Antitone C := by
    intro n m hm x hx
    exact (show (n:ℝ) ≤ (m:ℝ) from Nat.cast_le.mpr hm).trans hx
  have hEmpty : (⋂ M, C M) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨M,hM⟩ := exists_nat_gt |x|
    exact not_le_of_gt hM ((Set.mem_iInter.mp hx) M)
  have hν := tendsto_measure_iInter_atTop (μ := ν) (fun M => (hC M).measurableSet.nullMeasurableSet)
      hAnti ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at hν
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨M,hM⟩ := (hν.eventually (Iio_mem_nhds hε')).exists
  have hB := (limsup_outerMeasureStar_preimage_isClosed_le h (hC M)).trans_lt hM
  refine ⟨M, (eventually_lt_of_limsup_lt hB).mono fun n hn => ?_⟩
  have hsub : {ω | (M:ℝ) < |X n ω|} ⊆ X n ⁻¹' C M := by
    intro x hx
    change (M:ℝ) < |X n x| at hx
    change (M:ℝ) ≤ |X n x|
    exact hx.le
  exact ((measure_mono hsub).trans (measure_le_outerMeasureStar _ _)).trans hn.le

/-- ECON Theorem 16.20. The normalized first-stage coefficient vector is
tight, and the guard for the exact residual recoding has probability tending to one. -/
theorem engleGranger_fit_guard_and_tightness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (hY : ∀ t, Measurable (Y t))
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    let G := engleGrangerFitMoments Y trend
    (Tendsto (fun n => P {ω | ¬IsUnit (G n ω).1.det}) atTop (𝓝 0)) ∧
    ∀ j, ADFBoundedInProb P (fun n ω => engleGrangerFitSolve (G n ω) j) := by
  intro G
  let H := engleGrangerFitLimit (m:=m) trend
  let _ : IsProbabilityMeasure ν := hB.probability
  have hH : AEMeasurable H ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n => engleGrangerFitGrid (m:=m) n trend)
      (fun n => (egFitGrid_continuous n trend).measurable.aemeasurable)
    filter_upwards [hB.continuous_paths] with p hp
    exact engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp
  let _ : IsProbabilityMeasure (ν.map H) := (Measure.isProbabilityMeasure_map_iff hH).mpr inferInstance
  have hMe (n : ℕ) : Measurable (G n) := egFitMoments_measurable Y hY n trend
  have hWeak : WeakConvergesOuter (fun _ => P) G (ν.map H) :=
    outer_weakConverges_varying_readout hPath hH hMe
      (Eventually.of_forall fun _ => Filter.EventuallyEq.rfl)
      (hB.continuous_paths.mono fun _ hp _ _ hN hz => engleGranger_fit_grid_tendsto trend hN hz hp)
  let F := {z : Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
      (EngleGrangerFitIndex m trend → ℝ) | z.1.det = 0}
  have hF : IsClosed F := isClosed_eq continuous_fst.matrix_det continuous_const
  have hRank := engleGranger_fit_limit_gram_isUnit_ae trend hB hS
  have hF₀ : (ν.map H) F = 0 := by
    rw [Measure.map_apply_of_aemeasurable hH hF.measurableSet]
    have h : ∀ᵐ p ∂ν, p ∉ H ⁻¹' F := by
      filter_upwards [hRank] with p hp
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    rw [ae_iff] at h
    rwa [show {p | ¬ p ∉ H ⁻¹' F} = H ⁻¹' F by ext p; simp] at h
  have hL := limsup_outerMeasureStar_preimage_isClosed_le hWeak hF
  rw [hF₀] at hL
  refine ⟨?_,fun j => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [eventually_lt_of_limsup_lt (hL.trans_lt hε)] with n hn
    have he : {ω | ¬IsUnit (G n ω).1.det} = G n ⁻¹' F := by
      ext ω
      simp [F,isUnit_iff_ne_zero]
    rw [he]
    exact (measure_le_outerMeasureStar P (G n ⁻¹' F)).trans hn.le
  · have hAC : ∀ᵐ z ∂ν.map H, ContinuousAt engleGrangerFitSolve z := by
      have h : ∀ᵐ z ∂ν.map H, z ∉ F := by
        rw [ae_iff, show {p | ¬ p ∉ F} = F by ext p; simp]
        exact hF₀
      filter_upwards [h] with z hz
      apply egFitSolve_continuousAt
      exact (Matrix.isUnit_iff_isUnit_det z.1).mpr (isUnit_iff_ne_zero.mpr hz)
    have hReadMe := egFitSolve_measurable (m:=m) (trend:=trend)
    have hSol := outer_weakConverges_ae_continuous_readout hWeak hReadMe
      (fun n => hReadMe.comp (hMe n)) hAC
    let _ : IsProbabilityMeasure ((ν.map H).map (engleGrangerFitSolve (m:=m) (trend:=trend))) :=
      (Measure.isProbabilityMeasure_map_iff hReadMe.aemeasurable).mpr inferInstance
    have hR := hSol.continuous_comp (continuous_apply j)
    have hMej : Measurable (fun b : EngleGrangerFitIndex m trend → ℝ => b j) := (continuous_apply j).measurable
    let _ : IsProbabilityMeasure (((ν.map H).map (engleGrangerFitSolve (m:=m) (trend:=trend))).map
      (fun x => x j)) := (Measure.isProbabilityMeasure_map_iff hMej.aemeasurable).mpr inferInstance
    exact egOuterReal_bounded hR

end Hansen_METRICS.Ch16


noncomputable section

open Filter MeasureTheory Matrix Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The normalized level path and its estimated
first-stage coefficient vector have a joint Brownian readout. The two
sample deterministic cases use the same guarded varying-limit argument. -/
theorem engleGranger_fit_path_coeff_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (hY : ∀ t, Measurable (Y t))
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => (normalizedLevelPath Y n ω,engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω)))
      (ν.map fun p => (p,engleGrangerFitSolve (engleGrangerFitLimit trend p))) := by
  let G (n : ℕ) (ω : Ω) := (normalizedLevelPath Y n ω,engleGrangerFitMoments Y trend n ω)
  let H (p : UnitPath (m+1)) := (p,engleGrangerFitLimit trend p)
  let R (v : UnitPath (m+1) × (Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
        (EngleGrangerFitIndex m trend → ℝ))) := (v.1,engleGrangerFitSolve v.2)
  let _ : IsProbabilityMeasure ν := hB.probability
  have hH : AEMeasurable H ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n (p : UnitPath (m+1)) => (p,engleGrangerFitGrid (m:=m) n trend p))
      (fun n => (continuous_id.prodMk (egFitGrid_continuous n trend)).measurable.aemeasurable)
    filter_upwards [hB.continuous_paths] with p hp
    exact tendsto_const_nhds.prodMk_nhds
      (engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp)
  let _ : IsProbabilityMeasure (ν.map H) := (Measure.isProbabilityMeasure_map_iff hH).mpr inferInstance
  have hYMe (n : ℕ) : Measurable (normalizedLevelPath Y n) := by
    apply measurable_seriesStepPath
    exact fun t => (hY t).const_smul ((Real.sqrt (n:ℝ))⁻¹ : ℝ)
  have hMe (n : ℕ) : Measurable (G n) := (hYMe n).prodMk (egFitMoments_measurable Y hY n trend)
  have hWeak : WeakConvergesOuter (fun _ => P) G (ν.map H) :=
    outer_weakConverges_varying_readout hPath hH
      (G := fun n p => (p,engleGrangerFitGrid n trend p)) hMe
      (Eventually.of_forall fun _ => Filter.EventuallyEq.rfl)
      (hB.continuous_paths.mono fun _ hp _ _ hN hz =>
        hz.prodMk_nhds (engleGranger_fit_grid_tendsto trend hN hz hp))
  have hReadMe : Measurable R := measurable_fst.prodMk
    ((egFitSolve_measurable (m:=m) (trend:=trend)).comp measurable_snd)
  have hRank := engleGranger_fit_limit_gram_isUnit_ae trend hB hS
  let F := {z : UnitPath (m+1) × (Matrix (EngleGrangerFitIndex m trend) (EngleGrangerFitIndex m trend) ℝ ×
        (EngleGrangerFitIndex m trend → ℝ)) | z.2.1.det = 0}
  have hF : IsClosed F := isClosed_eq (continuous_fst.comp continuous_snd).matrix_det continuous_const
  have hF0 : (ν.map H) F = 0 := by
    rw [Measure.map_apply_of_aemeasurable hH hF.measurableSet]
    have h : ∀ᵐ p ∂ν, p ∉ H ⁻¹' F := by
      filter_upwards [hRank] with p hp
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    rw [ae_iff] at h
    rwa [show {p | ¬ p ∉ H ⁻¹' F} = H ⁻¹' F by ext p; simp] at h
  have hAC : ∀ᵐ z ∂ν.map H, ContinuousAt R z := by
    have h : ∀ᵐ z ∂ν.map H, z ∉ F := by
      rw [ae_iff, show {z | ¬ z ∉ F} = F by ext z; simp]
      exact hF0
    filter_upwards [h] with z hz
    exact continuousAt_fst.prodMk ((egFitSolve_continuousAt z.2
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))).comp continuousAt_snd)
  have h := outer_weakConverges_ae_continuous_readout hWeak hReadMe (fun n => hReadMe.comp (hMe n)) hAC
  have hMap : (ν.map H).map R = ν.map (R ∘ H) := AEMeasurable.map_map_of_aemeasurable hReadMe.aemeasurable hH
  rw [hMap] at h
  exact h

end Hansen_METRICS.Ch16


noncomputable section


open Filter MeasureTheory Matrix Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Project the level path in its fitted residual
coefficient direction and subtract the normalized intercept and trend. -/
def engleGrangerFitResidualPath {m : ℕ} (trend : Bool)
    (z : UnitPath (m+1) × (EngleGrangerFitIndex m trend → ℝ)) : UnitPath 1 :=
  removeAffinePath
    (∑ j, engleGrangerFitResidualDirection z.2 j • selectPathCoordinates (fun _ : Fin 1 => j) z.1)
    (fun _ => z.2 (Sum.inl 0)) (fun _ => engleGrangerFitTime z.2)

/-- The fitted residual path is a continuous joint readout of the level
path and the normalized first-stage coefficients. -/
theorem engleGranger_fit_residual_path_continuous {m : ℕ} (trend : Bool) :
    Continuous (engleGrangerFitResidualPath (m := m) trend) := by
  let F (z : UnitPath (m+1) × (EngleGrangerFitIndex m trend → ℝ)) :
      UnitPath 1 × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (∑ j, engleGrangerFitResidualDirection z.2 j • selectPathCoordinates (fun _ : Fin 1 => j) z.1,
      (fun _ => z.2 (Sum.inl 0)), fun _ => engleGrangerFitTime z.2)
  have hF : Continuous F := by
    apply Continuous.prodMk
    · apply continuous_finsetSum
      intro j _
      have hC : Continuous (fun z : UnitPath (m+1) × (EngleGrangerFitIndex m trend → ℝ) =>
          engleGrangerFitResidualDirection z.2 j) := by
        refine Fin.cases ?_ (fun j => ?_) j
        · exact continuous_const
        · exact ((continuous_apply (Sum.inr j)).comp continuous_snd).neg
      have hP : Continuous (fun z : UnitPath (m+1) × (EngleGrangerFitIndex m trend → ℝ) =>
          selectPathCoordinates (fun _ : Fin 1 => j) z.1) :=
        (continuous_cointegratingSelectedPath _).comp continuous_fst
      exact hC.smul hP
    · apply Continuous.prodMk
      · exact continuous_pi fun _ => (continuous_apply (Sum.inl 0)).comp continuous_snd
      · apply continuous_pi
        intro i
        cases trend
        · exact continuous_const
        · exact (continuous_apply (Sum.inl (1:Fin 2))).comp continuous_snd
  exact continuous_cointegrating_removeAffine.comp hF

/-- ECON Theorem 16.20. The actual fitted residuals on the sample grid
are the fitted uniform-path readout at each grid point on the rank guard. -/
theorem engleGranger_fit_residual_path_grid {Ω : Type*} {m n : ℕ} (hn : 0 < n)
    (Y : VectorSeries Ω (m+1)) (trend : Bool) (ω : Ω)
    (hRank : IsUnit (engleGrangerFitMoments Y trend n ω).1.det) (t : ℕ) (ht : t ≤ n) :
    let β := engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω)
    engleGrangerFitResidualPath trend (normalizedLevelPath Y n ω,β) (levelGridTime n t,0) =
      (Real.sqrt n)⁻¹*cointegratingResidual n trend (fun t => Y t ω) t := by
  intro β
  let p := normalizedLevelPath Y n ω
  let c := engleGrangerFitResidualDirection β
  have hp (j : Fin (m+1)) : p (levelGridTime n t,j) = (Real.sqrt n)⁻¹ * (Y t ω).ofLp j := by
    change ((Real.sqrt n)⁻¹ • Y ((seriesGridIndex n (levelGridTime n t)).val:ℤ) ω).ofLp j = _
    rw [seriesGridIndex_levelGridTime,min_eq_right ht]
    rfl
  have hClock : ((levelGridTime n t : UnitTime):ℝ) = (t:ℝ)/n := by
    change ((min n t:ℕ):ℝ)/n = _
    rw [min_eq_right ht]
  have hR := engleGranger_fit_residual_on_rank hn Y trend ω hRank (t:ℤ)
  change cointegratingResidual n trend (fun t => Y t ω) t = engleGrangerDirection c (Y t ω) -
    Real.sqrt n*β (Sum.inl 0) - (t:ℝ)*((Real.sqrt n)⁻¹*engleGrangerFitTime β) at hR
  change engleGrangerFitResidualPath trend (p,β) (levelGridTime n t,0) = _
  change (∑ j, c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (levelGridTime n t,0) -
    β (Sum.inl 0) - ((levelGridTime n t : UnitTime):ℝ)*engleGrangerFitTime β = _
  rw [lp.coeFn_sum,Finset.sum_apply,hClock,hR]
  have hAt (j : Fin (m+1)) : (c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (levelGridTime n t,0) =
      c j*p (levelGridTime n t,j) := rfl
  simp_rw [hAt,hp]
  have hSum : (∑ j, c j*((Real.sqrt n)⁻¹*(Y t ω).ofLp j)) =
      (Real.sqrt n)⁻¹*engleGrangerDirection c (Y t ω) := by
    rw [engleGrangerDirection,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hSum]
  have hs : (Real.sqrt (n:ℝ)) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
  have he : ((Real.sqrt (n:ℝ))⁻¹)^2 = (n:ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  have hInv : (Real.sqrt (n:ℝ))⁻¹*Real.sqrt n = 1 := inv_mul_cancel₀ hs
  rw [mul_sub,mul_sub,← mul_assoc,hInv,one_mul]
  rw [div_eq_mul_inv,← he]
  ring

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Uniform norms of the normalized level paths are
bounded in probability by weak convergence in the uniform path space. -/
theorem engleGranger_level_path_norm_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    {S : Matrix (Fin m) (Fin m) ℝ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw S ν)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    ADFBoundedInProb P (fun n ω => ‖normalizedLevelPath Y n ω‖) := by
  let _ : IsProbabilityMeasure ν := hB.probability
  have hC : Continuous (fun p : UnitPath m => ‖p‖) := continuous_norm
  let _ : IsProbabilityMeasure (ν.map (fun p => ‖p‖)) :=
    (Measure.isProbabilityMeasure_map_iff hC.measurable.aemeasurable).mpr inferInstance
  exact egOuterReal_bounded (hPath.continuous_comp continuous_norm)

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- The coefficient direction and its residual path as a joint readout. -/
def engleGrangerFitPathReadout {m : ℕ} (trend : Bool) :
    UnitPath (m+1) × (EngleGrangerFitIndex m trend → ℝ) → (Fin (m+1) → ℝ) × UnitPath 1 :=
  fun z => (engleGrangerFitResidualDirection z.2,engleGrangerFitResidualPath trend z)

private theorem egFitPathReadout_continuous {m : ℕ} (trend : Bool) :
    Continuous (engleGrangerFitPathReadout (m := m) trend) := by
  unfold engleGrangerFitPathReadout
  apply Continuous.prodMk _ (engleGranger_fit_residual_path_continuous trend)
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact continuous_const
  · exact ((continuous_apply (Sum.inr j)).comp continuous_snd).neg

/-- ECON Theorem 16.20. The estimated direction and the fitted residual
path converge jointly to their Brownian first-stage readouts. -/
theorem engleGranger_fit_residual_direction_path_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (hY : ∀ t, Measurable (Y t))
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => engleGrangerFitPathReadout trend
        (normalizedLevelPath Y n ω,engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω)))
      ((ν.map (fun p => (p,engleGrangerFitSolve (engleGrangerFitLimit trend p)))).map
        (engleGrangerFitPathReadout trend)) := by
  let H (p : UnitPath (m+1)) := (p,engleGrangerFitSolve (engleGrangerFitLimit trend p))
  let Q (n : ℕ) (ω : Ω) := (normalizedLevelPath Y n ω,engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω))
  let R := engleGrangerFitPathReadout (m := m) trend
  let _ : IsProbabilityMeasure ν := hB.probability
  have hLim : AEMeasurable (engleGrangerFitLimit trend) ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n => engleGrangerFitGrid (m:=m) n trend)
      (fun n => (egFitGrid_continuous n trend).measurable.aemeasurable)
    filter_upwards [hB.continuous_paths] with p hp
    exact engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp
  have hSolve := egFitSolve_measurable (m := m) (trend := trend)
  have hH : AEMeasurable H ν := measurable_id.aemeasurable.prodMk (hSolve.comp_aemeasurable hLim)
  let _ : IsProbabilityMeasure (ν.map H) := (Measure.isProbabilityMeasure_map_iff hH).2 inferInstance
  have hQ (n : ℕ) : Measurable (Q n) := by
    apply Measurable.prodMk
    · apply measurable_seriesStepPath
      intro t
      exact (hY t).const_smul ((Real.sqrt (n:ℝ))⁻¹ : ℝ)
    · exact hSolve.comp (egFitMoments_measurable Y hY n trend)
  have h : WeakConvergesOuter (fun _ => P) Q (ν.map H) := engleGranger_fit_path_coeff_weak Y trend hY hB hS hPath
  have hR : Continuous R := egFitPathReadout_continuous trend
  exact outer_weakConverges_ae_continuous_readout (P := P) (ν := ν.map H) (g := R) (X := Q)
    h hR.measurable (fun n => hR.measurable.comp (hQ n)) (ae_of_all _ fun _ => hR.continuousAt)

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- Actual sample path after removal of the fitted first-stage regression. -/
def engleGrangerSampleResidualPath {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (n : ℕ) (ω : Ω) : UnitPath 1 :=
  engleGrangerFitResidualPath trend
    (normalizedLevelPath Y n ω,engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω))

/-- Brownian path after the continuous-time first-stage projection. -/
def engleGrangerBrownianResidualPath {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) : UnitPath 1 :=
  engleGrangerFitResidualPath trend (p,engleGrangerFitSolve (engleGrangerFitLimit trend p))

theorem engleGranger_sample_residual_path_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (trend : Bool) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (engleGrangerSampleResidualPath Y trend n) := by
  apply (engleGranger_fit_residual_path_continuous trend).measurable.comp
  apply Measurable.prodMk
  · apply measurable_seriesStepPath
    exact fun t => (hY t).const_smul ((Real.sqrt (n:ℝ))⁻¹ : ℝ)
  · exact (egFitSolve_measurable (m := m) (trend := trend)).comp (egFitMoments_measurable Y hY n trend)

private theorem egFitResidualPath_eval_continuous {m : ℕ} (trend : Bool) (p : UnitPath (m+1))
    (β : EngleGrangerFitIndex m trend → ℝ)
    (hp : ∀ j : Fin (m+1), Continuous (fun t : UnitTime => p (t,j))) :
    Continuous (fun t : UnitTime => engleGrangerFitResidualPath trend (p,β) (t,0)) := by
  let c := engleGrangerFitResidualDirection β
  have he (t : UnitTime) : engleGrangerFitResidualPath trend (p,β) (t,0) =
      (∑ j, c j*p (t,j))-β (Sum.inl 0)-(t:ℝ)*engleGrangerFitTime β := by
    change (∑ j, c j • selectPathCoordinates (fun _ : Fin 1 => j) p) (t,0) - _ - _ = _
    rw [lp.coeFn_sum,Finset.sum_apply]
    rfl
  simp_rw [he]
  apply Continuous.sub (Continuous.sub ?_ continuous_const) (continuous_subtype_val.mul continuous_const)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hp j)

/-- ECON Theorem 16.20. The realized fitted residual paths converge to
the Brownian residual path and the latter has continuous sample paths. -/
theorem engleGranger_sample_residual_path_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (hY : ∀ t, Measurable (Y t))
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    AEMeasurable (engleGrangerBrownianResidualPath trend) ν ∧
    WeakConvergesOuter (fun _ => P) (engleGrangerSampleResidualPath Y trend)
      (ν.map (engleGrangerBrownianResidualPath trend)) ∧
    (∀ᵐ p ∂ν.map (engleGrangerBrownianResidualPath trend), Continuous (fun t : UnitTime => p (t,0))) := by
  let H (p : UnitPath (m+1)) := (p,engleGrangerFitSolve (engleGrangerFitLimit trend p))
  let Q (n : ℕ) (ω : Ω) := (normalizedLevelPath Y n ω,engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω))
  let R := engleGrangerFitResidualPath (m := m) trend
  let _ : IsProbabilityMeasure ν := hB.probability
  have hLim : AEMeasurable (engleGrangerFitLimit trend) ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n => engleGrangerFitGrid (m:=m) n trend)
      (fun n => (egFitGrid_continuous n trend).measurable.aemeasurable)
    filter_upwards [hB.continuous_paths] with p hp
    exact engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp
  have hSolve := egFitSolve_measurable (m := m) (trend := trend)
  have hH : AEMeasurable H ν := measurable_id.aemeasurable.prodMk (hSolve.comp_aemeasurable hLim)
  let _ : IsProbabilityMeasure (ν.map H) := (Measure.isProbabilityMeasure_map_iff hH).2 inferInstance
  have hR : Continuous R := engleGranger_fit_residual_path_continuous trend
  have hRead : AEMeasurable (R ∘ H) ν := hR.measurable.comp_aemeasurable hH
  refine ⟨hRead, ?_, ?_⟩
  · have hQ (n : ℕ) : Measurable (R ∘ Q n) :=
      engleGranger_sample_residual_path_measurable Y trend hY n
    have h : WeakConvergesOuter (fun _ => P) Q (ν.map H) :=
      engleGranger_fit_path_coeff_weak Y trend hY hB hS hPath
    have hW := outer_weakConverges_ae_continuous_readout (P := P) (ν := ν.map H) (g := R) (X := Q)
      h hR.measurable hQ (ae_of_all _ fun _ => hR.continuousAt)
    rw [AEMeasurable.map_map_of_aemeasurable hR.measurable.aemeasurable hH] at hW
    exact hW
  · change ∀ᵐ p ∂ν.map (R ∘ H), Continuous (fun t : UnitTime => p (t,0))
    have hMe : MeasurableSet {p : UnitPath 1 | Continuous (fun t : UnitTime => p (t,0))} := by
      convert (isClosed_continuousUnitPaths 1).measurableSet using 1
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h j
        have hj : j = 0 := Fin.eq_zero j
        simpa only [hj] using h
      · intro h
        exact h 0
    apply (ae_map_iff hRead hMe).2
    filter_upwards [hB.continuous_paths] with p hp
    exact egFitResidualPath_eval_continuous trend p _ hp

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- The actual fitted direction and its normalized residual path. -/
def engleGrangerSampleDirectionPath {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (n : ℕ) (ω : Ω) : (Fin (m+1) → ℝ) × UnitPath 1 :=
  engleGrangerFitPathReadout trend
    (normalizedLevelPath Y n ω,engleGrangerFitSolve (engleGrangerFitMoments Y trend n ω))

/-- The joint Brownian regression direction and residual path. -/
def engleGrangerBrownianDirectionPath {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) :
    (Fin (m+1) → ℝ) × UnitPath 1 :=
  engleGrangerFitPathReadout trend (p,engleGrangerFitSolve (engleGrangerFitLimit trend p))

theorem engleGranger_sample_direction_path_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (trend : Bool) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (engleGrangerSampleDirectionPath Y trend n) := by
  apply (egFitPathReadout_continuous trend).measurable.comp
  apply Measurable.prodMk
  · apply measurable_seriesStepPath
    exact fun t => (hY t).const_smul ((Real.sqrt (n:ℝ))⁻¹ : ℝ)
  · exact (egFitSolve_measurable (m := m) (trend := trend)).comp (egFitMoments_measurable Y hY n trend)

/-- ECON Theorem 16.20. The joint limiting direction and level path law
has continuous residual paths. -/
theorem engleGranger_sample_direction_path_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω (m+1))
    (trend : Bool) (hY : ∀ t, Measurable (Y t))
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    let H := engleGrangerBrownianDirectionPath (m := m) trend
    AEMeasurable H ν ∧ WeakConvergesOuter (fun _ => P) (engleGrangerSampleDirectionPath Y trend)
      (ν.map H) ∧ (∀ᵐ z ∂ν.map H, Continuous (fun t : UnitTime => z.2 (t,0))) := by
  intro H
  let K (p : UnitPath (m+1)) := (p,engleGrangerFitSolve (engleGrangerFitLimit trend p))
  let R := engleGrangerFitPathReadout (m := m) trend
  let _ : IsProbabilityMeasure ν := hB.probability
  have hLim : AEMeasurable (engleGrangerFitLimit trend) ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n => engleGrangerFitGrid (m:=m) n trend)
      (fun n => (egFitGrid_continuous n trend).measurable.aemeasurable)
    filter_upwards [hB.continuous_paths] with p hp
    exact engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp
  have hK : AEMeasurable K ν := measurable_id.aemeasurable.prodMk
    ((egFitSolve_measurable (m := m) (trend := trend)).comp_aemeasurable hLim)
  have hR : Measurable R := (egFitPathReadout_continuous trend).measurable
  have hMe : AEMeasurable H ν := hR.comp_aemeasurable hK
  have hW := engleGranger_fit_residual_direction_path_weak Y trend hY hB hS hPath
  rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hK] at hW
  refine ⟨hMe,hW,?_⟩
  have hMeSet : MeasurableSet {z : (Fin (m+1) → ℝ) × UnitPath 1 |
      Continuous (fun t : UnitTime => z.2 (t,0))} := by
    convert (isClosed_continuousUnitPaths 1).measurableSet.preimage measurable_snd using 1
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_preimage]
    constructor
    · intro h j
      simpa only [Fin.eq_zero j] using h
    · intro h
      exact h 0
  apply (ae_map_iff hMe hMeSet).2
  filter_upwards [hB.continuous_paths] with p hp
  exact egFitResidualPath_eval_continuous trend p _ hp

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

theorem engleGranger_brownian_direction_path_aemeasurable {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (trend : Bool) :
    AEMeasurable (engleGrangerBrownianDirectionPath trend) ν := by
  have hLim : AEMeasurable (engleGrangerFitLimit trend) ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n => engleGrangerFitGrid (m:=m) n trend)
      (fun n => (egFitGrid_continuous n trend).measurable.aemeasurable)
    filter_upwards [hB.continuous_paths] with p hp
    exact engleGranger_fit_grid_tendsto trend tendsto_id tendsto_const_nhds hp
  exact (egFitPathReadout_continuous trend).measurable.comp_aemeasurable
    (measurable_id.aemeasurable.prodMk ((egFitSolve_measurable (m := m) (trend := trend)).comp_aemeasurable hLim))

theorem engleGranger_brownian_residual_path_continuous_ae {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (trend : Bool) :
    ∀ᵐ p ∂ν, Continuous (fun t : UnitTime => engleGrangerBrownianResidualPath trend p (t,0)) := by
  filter_upwards [hB.continuous_paths] with p hp
  exact egFitResidualPath_eval_continuous trend p _ hp

end Hansen_METRICS.Ch16
