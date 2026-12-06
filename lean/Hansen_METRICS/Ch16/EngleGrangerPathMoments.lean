import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.CointegratingProjectedScore
import Hansen_METRICS.Ch14.OLSScoreLimit
import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Hansen_METRICS.Ch16.EngleGrangerP1Sample

noncomputable section

open Set Filter MeasureTheory Matrix AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology Matrix ENNReal

namespace Hansen_METRICS.Ch16

abbrev ResidualMoments (m : ℕ) := (Fin m → ℝ) × ℝ × ℝ × ℝ

/-- ECON Theorem 16.20. Fitted slopes, normalized endpoints, and normalized left-grid residual sum of squares. -/
def engleGrangerSamplePathMoments {m : ℕ} (n : ℕ)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) : ResidualMoments m :=
  let R := cointegratingResidual n false Y
  (fun j => cointegratingCoefficient n false Y (Sum.inr j),
    (Real.sqrt n)⁻¹ * R 0, (Real.sqrt n)⁻¹ * R n,
    ((n:ℝ)^2)⁻¹ * ∑ i : Fin n, (R i.val)^2)

/-- ECON Theorem 16.20. Brownian counterparts of the intercept-only first-stage residual moments. -/
def engleGrangerBrownianPathMoments {m : ℕ} (p : UnitPath (m+1)) : ResidualMoments m :=
  let (b,v) := brownianCointegratingResidual false p
  (b, unitPathCoordinate v 0 0, unitPathCoordinate v 0 1, scalarPathSquareIntegral v)

private def atZero : UnitTime := ⟨0, by norm_num [UnitTime]⟩
private def atOne : UnitTime := ⟨1, by norm_num [UnitTime]⟩

private def gridDemean {m : ℕ} (n : ℕ) (p : UnitPath m) : UnitPath m :=
  removeAffinePath p (cointegratingGridAffine n false p 0) 0

private theorem gridDemean_apply {m : ℕ} (n : ℕ) (p : UnitPath m) (t : UnitTime) (j : Fin m) :
    gridDemean n p (t,j) = p (t,j) -
      (n:ℝ)⁻¹ * ∑ i : Fin n, p (cointegratingGridTime n i,j) := by
  simp [gridDemean,removeAffinePath,cointegratingGridAffine,cointegratingCoefRows,
    weightedLevelGridReadout,cointegratingGridTime]

private def gridCross {m : ℕ} (n : ℕ) (p : UnitPath m) (i j : Fin m) : ℝ :=
  (n:ℝ)⁻¹ * ∑ t : Fin n, p (cointegratingGridTime n t,i) * p (cointegratingGridTime n t,j)

private theorem gridCross_tendsto {m : ℕ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {p : UnitPath m} {q : ℕ → UnitPath m} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (i j : Fin m) :
    Tendsto (fun k => gridCross (N k) (q k) i j) atTop (𝓝 (unitPathCrossMoment p p i j)) := by
  let f (w : UnitPath m) : UnitPath 1 :=
    selectPathCoordinates (fun _ => i) w * selectPathCoordinates (fun _ => j) w
  have hf : Continuous f :=
    (continuous_cointegratingSelectedPath _).mul (continuous_cointegratingSelectedPath _)
  have hc (l : Fin 1) : Continuous (fun t : UnitTime => f p (t,l)) := (hp i).mul (hp j)
  have hm := cointegrating_grid_mean_tendsto hN (hf.continuousAt.tendsto.comp hq)
    hc (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto.comp hm
  have he : (unitPathIntegral (fun _ => 1) 0 1 (f p)).ofLp 0 = unitPathCrossMoment p p i j := by
    change (∫ t in (0:ℝ)..1, 1 * unitPathCoordinate (f p) 0 t) = _
    simp only [one_mul,unitPathCrossMoment]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [unitPathCoordinate,dite_eq_left ht]
    rfl
  rw [← he]
  change Tendsto (fun k => (weightedLevelGridReadout (fun _ => 1) (N k) 0 (N k) (N k)
    (f (q k))).ofLp 0) atTop (𝓝 ((unitPathIntegral (fun _ => 1) 0 1 (f p)).ofLp 0)) at h
  convert h using 1
  funext k
  simp only [weightedLevelGridReadout, Nat.zero_add, one_mul, WithLp.ofLp_toLp, gridCross, cointegratingGridTime]
  rfl

private def gridSlope {m : ℕ} (n : ℕ) (p : UnitPath (m+1)) : Fin m → ℝ :=
  let w := gridDemean n p
  let G : Matrix (Fin m) (Fin m) ℝ := fun i j => gridCross n w i.succ j.succ
  G⁻¹ *ᵥ fun i => gridCross n w i.succ 0

private def fittedPath {m : ℕ} (z : UnitPath (m+1) × (Fin m → ℝ)) : UnitPath 1 :=
  selectPathCoordinates (fun _ : Fin 1 => 0) z.1 -
    ∑ j : Fin m, z.2 j • selectPathCoordinates (fun _ : Fin 1 => j.succ) z.1

private theorem continuous_fittedPath {m : ℕ} : Continuous (fittedPath (m := m)) := by
  unfold fittedPath
  apply ((continuous_cointegratingSelectedPath _).comp continuous_fst).sub
  apply continuous_finsetSum _ (fun j _ => ?_)
  exact ((continuous_apply j).comp continuous_snd).smul
    ((continuous_cointegratingSelectedPath _).comp continuous_fst)

private theorem fittedPath_apply {m : ℕ} (p : UnitPath (m+1)) (b : Fin m → ℝ) (t : UnitTime) :
    fittedPath (p,b) (t,0) = p (t,0) - ∑ j : Fin m, b j * p (t,j.succ) := by
  rw [fittedPath, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

private theorem demeaned_coordinate_continuous {m : ℕ} {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin m) :
    Continuous (fun t : UnitTime => demeanedBrownianPath p (t,j)) := by
  change Continuous (fun t : UnitTime => p (t,j) - (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j -
    (t:ℝ)*0)
  simp only [mul_zero, sub_zero]
  exact (hp j).sub continuous_const

private theorem fittedPath_cross {m : ℕ} (p : UnitPath (m+1)) :
    fittedPath (demeanedBrownianPath p, (brownianCointegratingResidual false p).1) =
      (brownianCointegratingResidual false p).2 := by
  apply lp.ext
  funext t
  have h : t.2 = 0 := Subsingleton.elim _ _
  obtain ⟨t,j⟩ := t
  change j = 0 at h
  subst j
  rw [fittedPath_apply]
  rfl

private theorem engleGranger_grid_slope_residual_tendsto {m : ℕ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {p : UnitPath (m+1)} {q : ℕ → UnitPath (m+1)} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hG : IsUnit (unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
      (selectPathCoordinates Fin.succ (demeanedBrownianPath p)))) :
    Tendsto (fun k => (gridSlope (N k) (q k),
      fittedPath (gridDemean (N k) (q k), gridSlope (N k) (q k)))) atTop
      (𝓝 (brownianCointegratingResidual false p)) := by
  have hA := cointegrating_grid_affine_tendsto hN hq hp false
  have hZ := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hA
  have hD : Tendsto (fun k => gridDemean (N k) (q k)) atTop (𝓝 (demeanedBrownianPath p)) :=
    continuous_cointegrating_removeAffine.continuousAt.tendsto.comp (hq.prodMk_nhds
      (hZ.prodMk_nhds (tendsto_const_nhds (x := (0 : Fin (m+1) → ℝ)))))
  let G := unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
    (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
  have hM : Tendsto (fun k => (fun i j : Fin m =>
      gridCross (N k) (gridDemean (N k) (q k)) i.succ j.succ : Matrix (Fin m) (Fin m) ℝ))
      atTop (𝓝 G) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      gridCross_tendsto hN hD (demeaned_coordinate_continuous hp) i.succ j.succ
  have hC : Tendsto (fun (k : ℕ) (i : Fin m) => gridCross (N k) (gridDemean (N k) (q k)) i.succ 0)
      atTop (𝓝 (fun i => unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
        (selectPathCoordinates (fun _ : Fin 1 => 0) (demeanedBrownianPath p)) i 0)) :=
    tendsto_pi_nhds.2 fun i => gridCross_tendsto hN hD (demeaned_coordinate_continuous hp) i.succ 0
  have hI := (continuousAt_matrix_inv G (by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)))).tendsto.comp hM
  have hβ : Tendsto (fun k => gridSlope (N k) (q k)) atTop
      (𝓝 (brownianCointegratingResidual false p).1) := by
    apply tendsto_pi_nhds.2
    intro i
    unfold gridSlope
    change Tendsto (fun k => ∑ j : Fin m, _ * _) atTop (𝓝 (∑ j : Fin m, _ * _))
    apply tendsto_finsetSum _ (fun j _ => ?_)
    exact (((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hI i)) j)).mul (tendsto_pi_nhds.1 hC j)
  have h := hβ.prodMk_nhds (continuous_fittedPath.continuousAt.tendsto.comp (hD.prodMk_nhds hβ))
  rwa [fittedPath_cross] at h

set_option maxHeartbeats 1000000 in
private theorem normalized_fit_eq {m n : ℕ} {s : ℝ} (hs : s ≠ 0) (hn : 0 < n)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) (p : UnitPath (m+1))
    (hY : ∀ (t : ℕ), t ≤ n → ∀ j, (Y t).ofLp j = s * p (levelGridTime n t,j))
    (hG : IsUnit (Matrix.of fun i j : Fin m => gridCross n (gridDemean n p) i.succ j.succ)) :
    (fun j => cointegratingCoefficient n false Y (Sum.inr j)) = gridSlope n p ∧
      ∀ t : ℕ, t ≤ n → cointegratingResidual n false Y t =
        s * fittedPath (gridDemean n p, gridSlope n p) (levelGridTime n t,0) := by
  let U := gridDemean n p
  let μ := (cointegratingGridAffine n false p) 0
  let G : Matrix (Fin m) (Fin m) ℝ := fun i j => gridCross n U i.succ j.succ
  let v : Fin m → ℝ := fun i => gridCross n U i.succ 0
  let β := gridSlope n p
  let A : Matrix (Fin n) (Fin 1 ⊕ Fin m) ℝ := fun i =>
    cointegratingDesign false Y ((i.val : ℤ)+1)
  let y : Fin n → ℝ := fun i => (Y ((i.val : ℤ)+1)).ofLp 0
  let b : Fin 1 ⊕ Fin m → ℝ := Sum.elim (fun _ => s * (μ 0 - ∑ j : Fin m, β j * μ j.succ)) β
  let e : Fin n → ℝ := fun i => fittedPath (U,β) (cointegratingGridTime n i,0)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hU (t j) : U (t,j) = p (t,j) - μ j := by
    change p (t,j) - μ j - (t:ℝ)*0 = _
    ring
  have hMean (j) : μ j = (n:ℝ)⁻¹ * ∑ i : Fin n, p (cointegratingGridTime n i,j) := by
    simp [μ,cointegratingGridAffine,cointegratingCoefRows,weightedLevelGridReadout,cointegratingGridTime]
  have hCenter (j) : (∑ i : Fin n, U (cointegratingGridTime n i,j)) = 0 := by
    simp_rw [hU, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hMean, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul, sub_self]
  have hA (i : Fin n) (j : Fin m) : A i (Sum.inr j) = s * p (cointegratingGridTime n i,j.succ) := by
    change (Y ((i.val : ℤ)+1)).ofLp j.succ = _
    rw [← Nat.cast_succ, hY _ (Nat.succ_le_of_lt i.isLt)]
    rfl
  have hy (i : Fin n) : y i = s * p (cointegratingGridTime n i,0) := by
    change (Y ((i.val : ℤ)+1)).ofLp 0 = _
    rw [← Nat.cast_succ, hY _ (Nat.succ_le_of_lt i.isLt)]
    rfl
  have hConst (i : Fin n) (a : Fin 1) : A i (Sum.inl a) = 1 := by
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    simp [A,cointegratingDesign]
  have e_apply (i : Fin n) : e i = U (cointegratingGridTime n i,0) -
      ∑ j : Fin m, β j * U (cointegratingGridTime n i,j.succ) := fittedPath_apply _ _ _
  have hSum_e : ∑ i : Fin n, e i = 0 := by
    simp_rw [e_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hCenter, mul_zero, Finset.sum_const_zero, sub_self]
  have hG' : IsUnit G := hG
  have hNorm : G *ᵥ β = v := by
    change G *ᵥ (G⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG'),
      Matrix.one_mulVec]
  have hCross (j : Fin m) : ∑ i : Fin n, U (cointegratingGridTime n i,j.succ) * e i = 0 := by
    have hj := congrFun hNorm j
    change (∑ a : Fin m, ((n:ℝ)⁻¹ * ∑ i : Fin n,
      U (cointegratingGridTime n i,j.succ) * U (cointegratingGridTime n i,a.succ)) * β a) =
      (n:ℝ)⁻¹ * ∑ i : Fin n, U (cointegratingGridTime n i,j.succ) * U (cointegratingGridTime n i,0) at hj
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum] at hj
    rw [Finset.sum_comm] at hj
    have hj' := mul_left_cancel₀ (inv_ne_zero hnR) hj
    simp_rw [e_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← hj']
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hRank : IsUnit (Aᵀ * A).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.PosDef.isUnit
    apply (Ch03.posDef_transpose_mul_self_iff A).2
    intro x z hxz
    suffices hker : ∀ w : Fin 1 ⊕ Fin m → ℝ, A *ᵥ w = 0 → w = 0 by
      apply sub_eq_zero.mp
      apply hker
      rw [Matrix.mulVec_sub, hxz, sub_self]
    intro w hw
    let w₁ : Fin m → ℝ := w ∘ Sum.inr
    have hW (i : Fin n) :
        w (Sum.inl 0) + s * ∑ j : Fin m, p (cointegratingGridTime n i,j.succ)*w₁ j = 0 := by
      have hi := congrFun hw i
      simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hA,hConst,w₁,Finset.mul_sum,mul_assoc] using hi
    have hAvg : w (Sum.inl 0) + s * ∑ j : Fin m, μ j.succ * w₁ j = 0 := by
      have hAvgSum : ∑ i : Fin n, (w (Sum.inl 0) + s * ∑ j : Fin m,
          p (cointegratingGridTime n i,j.succ)*w₁ j) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact hW i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hAvgSum
      rw [Finset.sum_comm] at hAvgSum
      simp_rw [← Finset.sum_mul] at hAvgSum
      have hMeans : (n:ℝ) * (∑ j : Fin m, μ j.succ * w₁ j) =
          ∑ j : Fin m, (∑ i : Fin n, p (cointegratingGridTime n i,j.succ))*w₁ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hMean, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul]
      have he : (n:ℝ) * (w (Sum.inl 0) + s * ∑ j : Fin m, μ j.succ * w₁ j) = 0 := by
        rw [mul_add, mul_left_comm _ s, hMeans]
        exact hAvgSum
      exact (mul_eq_zero.mp he).resolve_left hnR
    have hCU (i : Fin n) : ∑ j : Fin m, U (cointegratingGridTime n i,j.succ) * w₁ j = 0 := by
      simp only [hU, sub_mul, Finset.sum_sub_distrib]
      apply sub_eq_zero.mpr
      apply mul_left_cancel₀ hs
      linarith [hW i, hAvg]
    have hGW : G *ᵥ w₁ = 0 := by
      funext j
      change (∑ a : Fin m, ((n:ℝ)⁻¹ * ∑ i : Fin n, U (cointegratingGridTime n i,j.succ) *
        U (cointegratingGridTime n i,a.succ)) * w₁ a) = 0
      simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, hCU, mul_zero, Finset.sum_const_zero]
      exact mul_zero _
    have hw₁ : w₁ = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hG)
      (hGW.trans (Matrix.mulVec_zero G).symm)
    have hw₀ : w (Sum.inl 0) = 0 := by simpa [hw₁] using hAvg
    funext j
    cases j with
    | inl a =>
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      exact hw₀
    | inr a => exact congrFun hw₁ a
  have hResid (t : ℕ) (ht : t ≤ n) :
      (Y t).ofLp 0 - cointegratingDesign false Y t ⬝ᵥ b =
        s * fittedPath (U,β) (levelGridTime n t,0) := by
    have hDet (a : Fin 1) : cointegratingDesign false Y t (Sum.inl a) = 1 := by
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      rfl
    have hStoch (a : Fin m) : cointegratingDesign false Y t (Sum.inr a) =
        s * p (levelGridTime n t,a.succ) := hY t ht a.succ
    simp only [fittedPath_apply,hU,hY t ht,dotProduct,Fintype.sum_sum_type,hDet,hStoch,
      Sum.elim_inl,Sum.elim_inr,one_mul,b]
    have hSumDet : (∑ _ : Fin (if (false : Bool) then 2 else 1), s * (μ 0 - ∑ j, β j * μ j.succ)) =
        s * (μ 0 - ∑ j, β j * μ j.succ) := by
      change (∑ _ : Fin 1, _) = _
      rw [Fin.sum_univ_one]
    rw [hSumDet]
    simp only [mul_sub,Finset.sum_sub_distrib]
    have he : (∑ j : Fin m, s * p (levelGridTime n t,j.succ) * β j) =
        s * ∑ j : Fin m, β j * p (levelGridTime n t,j.succ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    ring
  have hYeq : y - A *ᵥ b = s • e := by
    funext i
    change (Y ((i.val:ℤ)+1)).ofLp 0 - cointegratingDesign false Y ((i.val:ℤ)+1) ⬝ᵥ b = _
    rw [← Nat.cast_succ, hResid _ (Nat.succ_le_of_lt i.isLt)]
    rfl
  have hOrth : Aᵀ *ᵥ e = 0 := by
    funext j
    cases j with
    | inl a =>
      simp [Matrix.mulVec,dotProduct,hConst,hSum_e]
    | inr a =>
      simp only [Matrix.mulVec,dotProduct,transpose_apply,hA,mul_assoc,← Finset.mul_sum,Pi.zero_apply]
      have hP (i : Fin n) : p (cointegratingGridTime n i,a.succ) =
          U (cointegratingGridTime n i,a.succ) + μ a.succ := by rw [hU]; ring
      simp_rw [hP,add_mul,Finset.sum_add_distrib,hCross,← Finset.mul_sum,hSum_e,mul_zero,add_zero]
      exact mul_zero _
  have hCoef : cointegratingCoefficient n false Y = b := by
    have hNorm : Aᵀ *ᵥ y = (Aᵀ * A) *ᵥ b := by
      have hh := congrArg (fun x => Aᵀ *ᵥ x) hYeq
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_smul,hOrth,smul_zero] at hh
      exact sub_eq_zero.mp hh
    change (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) = b
    rw [hNorm,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hRank,Matrix.one_mulVec]
  refine ⟨?_,?_⟩
  · rw [hCoef]
    rfl
  · intro t ht
    unfold cointegratingResidual
    rw [hCoef]
    exact hResid t ht

private theorem gridLeftSquare_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {v : UnitPath 1} {w : ℕ → UnitPath 1} (hw : Tendsto w atTop (𝓝 v))
    (hc : ∀ j, Continuous (fun t : UnitTime => v (t,j))) :
    Tendsto (fun k => (N k : ℝ)⁻¹ * ∑ i : Fin (N k), (w k (levelGridTime (N k) i.val,0))^2)
      atTop (𝓝 (scalarPathSquareIntegral v)) := by
  have hR := gridCross_tendsto hN hw hc 0 0
  have h : scalarPathSquareIntegral v = unitPathCrossMoment v v 0 0 := by
    simp only [scalarPathSquareIntegral,unitPathCrossMoment,pow_two]
  let e (k : ℕ) := (w k (levelGridTime (N k) 0,0))^2 - (w k (levelGridTime (N k) (N k),0))^2
  have hZ : ∀ n, levelGridTime n 0 = atZero := by
    intro n
    apply Subtype.ext
    simp [levelGridTime,atZero]
  have hOne {n : ℕ} (hn : 0 < n) : levelGridTime n n = atOne := by
    apply Subtype.ext
    simp [levelGridTime,atOne,Nat.cast_ne_zero.mpr hn.ne']
  have hLimZ := (continuous_cointegrating_path_value atZero (0 : Fin 1)).continuousAt.tendsto.comp hw
  have hLimO := (continuous_cointegrating_path_value atOne (0 : Fin 1)).continuousAt.tendsto.comp hw
  have hD : Tendsto e atTop (𝓝 ((v (atZero,0))^2 - (v (atOne,0))^2)) := by
    refine ((hLimZ.pow 2).sub (hLimO.pow 2)).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    simp [e,hZ,hOne hk]
  have hE : Tendsto (fun k => (N k : ℝ)⁻¹ * e k) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).mul hD
  rw [h]
  refine (by simpa only [add_zero] using hR.add hE :
    Tendsto (fun k => gridCross (N k) (w k) 0 0 + (N k : ℝ)⁻¹ * e k)
      atTop (𝓝 (unitPathCrossMoment v v 0 0))).congr fun k => ?_
  let f (i : ℕ) := (w k (levelGridTime (N k) i,0))^2
  have hAll := (Fin.sum_univ_castSucc (fun j : Fin (N k+1) => f j.val)).symm.trans
    (Fin.sum_univ_succ (fun j : Fin (N k+1) => f j.val))
  change (∑ i : Fin (N k), f i.val) + f (N k) = f 0 + ∑ i : Fin (N k), f (i.val+1) at hAll
  change (N k : ℝ)⁻¹ * (∑ i : Fin (N k),
    w k (cointegratingGridTime (N k) i,0) * w k (cointegratingGridTime (N k) i,0)) +
    (N k : ℝ)⁻¹ * (f 0 - f (N k)) = (N k : ℝ)⁻¹ * ∑ i : Fin (N k), f i.val
  simp only [cointegratingGridTime, ← pow_two]
  rw [← mul_add]
  congr 1
  change (∑ i : Fin (N k), f (i.val+1)) + (f 0 - f (N k)) = ∑ i : Fin (N k), f i.val
  linarith

private def reconstructedLevels {m : ℕ} (n : ℕ) (p : UnitPath (m+1)) (t : ℤ) :
    EuclideanSpace ℝ (Fin (m+1)) :=
  WithLp.toLp 2 (fun j => Real.sqrt n * p (levelGridTime n t.toNat,j))

private def reconstructedMoments {m : ℕ} (n : ℕ) (p : UnitPath (m+1)) : ResidualMoments m :=
  engleGrangerSamplePathMoments n (reconstructedLevels n p)

private theorem reconstructedMoments_tendsto {m : ℕ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {p : UnitPath (m+1)} {q : ℕ → UnitPath (m+1)} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hG : IsUnit (unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
      (selectPathCoordinates Fin.succ (demeanedBrownianPath p)))) :
    Tendsto (fun k => reconstructedMoments (N k) (q k)) atTop (𝓝 (engleGrangerBrownianPathMoments p)) := by
  let v := (brownianCointegratingResidual false p).2
  let w (k : ℕ) := fittedPath (gridDemean (N k) (q k), gridSlope (N k) (q k))
  have hS := engleGranger_grid_slope_residual_tendsto hN hq hp hG
  have hB : Tendsto (fun k => gridSlope (N k) (q k)) atTop
      (𝓝 (brownianCointegratingResidual false p).1) := continuous_fst.continuousAt.tendsto.comp hS
  have hW : Tendsto w atTop (𝓝 v) := continuous_snd.continuousAt.tendsto.comp hS
  have hVc (i : Fin 1) : Continuous (fun t : UnitTime => v (t,i)) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have he (t : UnitTime) : v (t,0) = demeanedBrownianPath p (t,0) -
        ∑ j : Fin m, (brownianCointegratingResidual false p).1 j * demeanedBrownianPath p (t,j.succ) := rfl
    simp_rw [he]
    exact (demeaned_coordinate_continuous hp 0).sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul (demeaned_coordinate_continuous hp j.succ))
  have hZ := (continuous_cointegrating_path_value atZero (0 : Fin 1)).continuousAt.tendsto.comp hW
  have hO := (continuous_cointegrating_path_value atOne (0 : Fin 1)).continuousAt.tendsto.comp hW
  have hR := gridLeftSquare_tendsto hN hW hVc
  have hL : Tendsto (fun k => (gridSlope (N k) (q k),w k (atZero,0),w k (atOne,0),
       (N k : ℝ)⁻¹ * ∑ i : Fin (N k), (w k (levelGridTime (N k) i.val,0))^2))
      atTop (𝓝 (engleGrangerBrownianPathMoments p)) := by
    have h0 : unitPathCoordinate v 0 0 = v (atZero,0) := by simp [unitPathCoordinate,atZero,UnitTime]
    have h1 : unitPathCoordinate v 0 1 = v (atOne,0) := by simp [unitPathCoordinate,atOne,UnitTime]
    change Tendsto _ atTop (𝓝 ((brownianCointegratingResidual false p).1,
      unitPathCoordinate v 0 0,unitPathCoordinate v 0 1,scalarPathSquareIntegral v))
    simpa only [h0,h1,Function.comp_apply] using
      hB.prodMk_nhds (hZ.prodMk_nhds (hO.prodMk_nhds hR))
  have hAff := cointegrating_grid_affine_tendsto hN hq hp false
  have hD : Tendsto (fun k => gridDemean (N k) (q k)) atTop (𝓝 (demeanedBrownianPath p)) :=
    continuous_cointegrating_removeAffine.continuousAt.tendsto.comp (hq.prodMk_nhds
      (((continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hAff).prodMk_nhds
        (tendsto_const_nhds (x := (0 : Fin (m+1) → ℝ)))))
  let G := unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
    (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
  have hM : Tendsto (fun k => (Matrix.of fun i j : Fin m =>
      gridCross (N k) (gridDemean (N k) (q k)) i.succ j.succ)) atTop (𝓝 G) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      gridCross_tendsto hN hD (demeaned_coordinate_continuous hp) i.succ j.succ
  have hDet := (continuous_id.matrix_det.continuousAt.tendsto.comp hM).eventually
    (isOpen_ne.mem_nhds (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)))
  refine hL.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0,hDet] with k hk hd
  have hG' : IsUnit (Matrix.of fun i j : Fin m => gridCross (N k) (gridDemean (N k) (q k)) i.succ j.succ) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hd)
  have hc := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  let Y := reconstructedLevels (N k) (q k)
  have hFit := normalized_fit_eq hc.ne' hk Y (q k) (fun _ _ _ => by simp [Y,reconstructedLevels]) hG'
  have h0 : levelGridTime (N k) 0 = atZero := by
    apply Subtype.ext
    simp [levelGridTime,atZero]
  have h1 : levelGridTime (N k) (N k) = atOne := by
    apply Subtype.ext
    simp [levelGridTime,atOne,Nat.cast_ne_zero.mpr hk.ne']
  have hGram : ((N k : ℝ)^2)⁻¹ * ∑ i : Fin (N k), (cointegratingResidual (N k) false Y i.val)^2 =
      (N k : ℝ)⁻¹ * ∑ i : Fin (N k), (w k (levelGridTime (N k) i.val,0))^2 := by
    have he (i : Fin (N k)) : (cointegratingResidual (N k) false Y i.val)^2 =
       (N k:ℝ) * (w k (levelGridTime (N k) i.val,0))^2 := by
      rw [hFit.2 _ i.isLt.le, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [he, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr hk.ne']
  change (_,w k (atZero,0),w k (atOne,0),_) = engleGrangerSamplePathMoments (N k) Y
  have hFit₀ : cointegratingResidual (N k) false Y 0 =
      Real.sqrt (N k) * w k (levelGridTime (N k) 0,0) := hFit.2 0 (Nat.zero_le _)
  simp only [engleGrangerSamplePathMoments,hFit.1,hFit₀,hFit.2 _ le_rfl,
    h0,h1, ← mul_assoc, inv_mul_cancel₀ hc.ne',one_mul,hGram,w]

private theorem measurable_sampleMoments {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (fun ω => engleGrangerSamplePathMoments n (fun t => Y t ω)) := by
  have hC := measurable_cointegratingCoefficient_intercept Y hY n
  have hR t := measurable_cointegratingResidual_intercept Y hY n t
  exact (measurable_pi_iff.2 fun j => (measurable_pi_apply (Sum.inr j)).comp hC).prodMk
    (((hR 0).const_mul _).prodMk (((hR n).const_mul _).prodMk
      ((Finset.measurable_fun_sum _ (fun (i : Fin n) _ => (hR i.val).pow_const 2)).const_mul _)))

private theorem measurable_reconstructedMoments {m : ℕ} (n : ℕ) :
    Measurable (reconstructedMoments (m := m) n) := by
  apply measurable_sampleMoments (fun t p => reconstructedLevels n p t)
  intro t
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.continuous.measurable).comp
  exact measurable_pi_iff.2 fun j =>
    (continuous_cointegrating_path_value (levelGridTime n t.toNat) j).measurable.const_mul _

private theorem reconstructedMoments_eq {m n : ℕ} (hn : 0 < n)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) :
    reconstructedMoments n (normalizedLevelPath (fun t (_ : Unit) => Y t) n ()) =
      engleGrangerSamplePathMoments n Y := by
  let p := normalizedLevelPath (fun t (_ : Unit) => Y t) n ()
  let Z := reconstructedLevels n p
  have hObs (t : ℕ) (ht : t ≤ n) : Z t = Y t := by
    ext j
    simp only [Z,reconstructedLevels,WithLp.ofLp_toLp,Int.toNat_natCast]
    change Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
      (Y ((seriesGridIndex n (levelGridTime n t)).val : ℤ)).ofLp j) = (Y t).ofLp j
    rw [seriesGridIndex_levelGridTime,min_eq_right ht,← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne',one_mul]
  have hFit : cointegratingCoefficient n false Z = cointegratingCoefficient n false Y := by
    let A (X : ℤ → EuclideanSpace ℝ (Fin (m+1))) : Matrix (Fin n) (Fin 1 ⊕ Fin m) ℝ :=
      fun i => cointegratingDesign false X ((i.val:ℤ)+1)
    have hA : A Z = A Y := by
      funext i j
      unfold A cointegratingDesign
      rw [← Nat.cast_succ,hObs _ (Nat.succ_le_of_lt i.isLt)]
    have hY : (fun i : Fin n => (Z ((i.val:ℤ)+1)).ofLp 0) =
        fun i => (Y ((i.val:ℤ)+1)).ofLp 0 := by
      funext i
      rw [← Nat.cast_succ,hObs _ (Nat.succ_le_of_lt i.isLt)]
    change ((A Z)ᵀ * A Z)⁻¹ *ᵥ ((A Z)ᵀ *ᵥ _) = ((A Y)ᵀ * A Y)⁻¹ *ᵥ ((A Y)ᵀ *ᵥ _)
    rw [hA,hY]
  have hR (t : ℕ) (ht : t ≤ n) : cointegratingResidual n false Z t =
      cointegratingResidual n false Y t := by
    simp only [cointegratingResidual,cointegratingDesign,hObs t ht,hFit]
  have hR₀ : cointegratingResidual n false Z 0 = cointegratingResidual n false Y 0 :=
    hR 0 (Nat.zero_le _)
  have hSum : (∑ i : Fin n, (cointegratingResidual n false Z i.val)^2) =
      ∑ i : Fin n, (cointegratingResidual n false Y i.val)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hR _ i.isLt.le]
  change engleGrangerSamplePathMoments n Z = engleGrangerSamplePathMoments n Y
  simp only [engleGrangerSamplePathMoments,hFit,hR₀,hR n le_rfl,hSum]

private theorem standard_brownian_demeaned_regressor_rank {m : ℕ}
    {ν : Measure (UnitPath (m+1))} (hB : IsVectorBrownianPathLaw 1 ν) :
    ∀ᵐ p ∂ν, IsUnit (unitPathCrossMoment (selectPathCoordinates Fin.succ (demeanedBrownianPath p))
      (selectPathCoordinates Fin.succ (demeanedBrownianPath p))) := by
  have hS : (Matrix.of (fun i j : Fin m => (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) i.succ j.succ)).PosDef := by
    have he : Matrix.of (fun i j : Fin m => (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) i.succ j.succ) = 1 := by
      ext i j
      simp [Matrix.one_apply,Fin.succ_inj]
    rw [he]
    exact Matrix.PosDef.one
  simpa using cointegratingBrownian_gram_isUnit_ae Matrix.PosSemidef.one hB hS false

/-- ECON Theorem 16.20. The intercept-only Brownian residual moments are measurable under the standard path law. -/
theorem engleGranger_brownian_path_moments_aemeasurable {m : ℕ}
    {ν : Measure (UnitPath (m+1))} (hB : IsVectorBrownianPathLaw 1 ν) :
    AEMeasurable engleGrangerBrownianPathMoments ν := by
  apply aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (measurable_reconstructedMoments (m := m) n).aemeasurable)
  filter_upwards [hB.continuous_paths,standard_brownian_demeaned_regressor_rank hB] with p hp hG
  exact reconstructedMoments_tendsto tendsto_id tendsto_const_nhds hp hG

/-- ECON Theorem 16.20. Joint weak limit for the first-stage intercept-only fitted residual moments. -/
theorem engleGranger_sample_path_moments_weak {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (UnitPath (m+1))}
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t))
    (hB : IsVectorBrownianPathLaw 1 ν)
    (hPath : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => engleGrangerSamplePathMoments n (fun t => Y t ω))
      (ν.map engleGrangerBrownianPathMoments) := by
  let _ : IsProbabilityMeasure ν := hB.probability
  refine outer_weakConverges_varying_readout hPath
    (engleGranger_brownian_path_moments_aemeasurable hB) (G := reconstructedMoments)
    (measurable_sampleMoments Y hY) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall fun ω => (reconstructedMoments_eq hn (fun t => Y t ω)).symm
  · filter_upwards [hB.continuous_paths,standard_brownian_demeaned_regressor_rank hB] with p hp hG
    exact fun N w hN hw => reconstructedMoments_tendsto hN hw hp hG

end Hansen_METRICS.Ch16
