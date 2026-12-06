import Hansen_METRICS.Ch16.VARLevelTransfer
import Hansen_METRICS.Ch16.VARInnovationLinear
import Hansen_METRICS.Ch16.ForwardSumExtensions

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.16. The mixed-rate Gram of lagged levels and stationary lags. -/
def vectorVARSampleMixedGram {Ω : Type*} {m : ℕ} (p n : ℕ) (Y : VectorSeries Ω m) (ω : Ω) :
    Matrix (Fin m) (Fin p × Fin m) ℝ :=
  fun i j => (n:ℝ)⁻¹ * ((Real.sqrt n)⁻¹ *
    ∑ t : Fin n, (Y ((t.val:ℤ)+p) ω).ofLp i * vectorDifferenceLag Y ((t.val:ℤ)+p+1) ω j)

/-- ECON Theorem 16.16. The normalized score of the level columns. -/
def vectorVARSampleLevelScore {Ω : Type*} {m : ℕ} (p n : ℕ) (Y e : VectorSeries Ω m) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n, (Y ((t.val:ℤ)+p) ω).ofLp i * (e ((t.val:ℤ)+p+1) ω).ofLp j

/-- ECON Theorem 16.16. The initial level after undoing the VAR difference polynomial. -/
def vectorVARInitialLevel {Ω : Type*} {m p : ℕ} (Y : VectorSeries Ω m)
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  Y (p:ℤ) ω + Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, D j)⁻¹ (vectorVARLevelCorrection Y D (p:ℤ) ω)

/-- ECON Theorem 16.16. The level correction score is a fixed linear
function of the stacked short-run innovation-lag score. -/
def vectorVARLagCorrectionScore {m p : ℕ} (D : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (R : EuclideanSpace ℝ (VectorVARShortIndex m p)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ k, D k)⁻¹
    (vectorVARCorrectionCLM D (WithLp.toLp 2 (fun z => R.ofLp (j,z))))).ofLp i

/-- ECON Theorem 16.16. Continuity of the lag correction score. -/
theorem continuous_vectorVARLagCorrectionScore {m p : ℕ} (D : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    Continuous (vectorVARLagCorrectionScore D) := by
  apply continuous_matrix
  intro i j
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ k, D k)⁻¹).continuous.comp
      ((vectorVARCorrectionCLM D).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun z => (EuclideanSpace.proj (𝕜 := ℝ) (j,z)).continuous))))

/-- ECON Theorem 16.16. Applying two spatial transformations transports
the forward product by the corresponding left and right matrices. -/
theorem vectorVAR_forward_sum_spatial {a b c d : ℕ} (n : ℕ)
    (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin b) (Fin d) ℝ)
    (x : UnitPath c) (y : UnitPath d) :
    unitForwardSum n (brownianSpatialMap A x) (brownianSpatialMap B y) =
      A * unitForwardSum n x y * Bᵀ := by
  have he {k l : ℕ} (P : UnitPath k) (Q : UnitPath l) :
      unitForwardSum n P Q = ∑ t : Fin n, Matrix.vecMulVec
        (fun i => P (unitTimeGrid n t.castSucc,i))
        (fun i => Q (unitTimeGrid n t.succ,i)-Q (unitTimeGrid n t.castSucc,i)) := by
    ext i j
    simp only [unitForwardSum,Matrix.sum_apply,Matrix.vecMulVec_apply]
  rw [he,he,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  let u (i : Fin c) := x (unitTimeGrid n t.castSucc,i)
  let v (i : Fin d) := y (unitTimeGrid n t.succ,i)-y (unitTimeGrid n t.castSucc,i)
  let v1 (i : Fin d) := y (unitTimeGrid n t.succ,i)
  let v0 (i : Fin d) := y (unitTimeGrid n t.castSucc,i)
  change Matrix.vecMulVec (A*ᵥu) ((B*ᵥv1)-(B*ᵥv0)) = A*Matrix.vecMulVec u v*Bᵀ
  rw [← Matrix.mulVec_sub,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  rfl

/-- ECON Theorem 16.16. Two fixed linear transformations compose as matrix multiplication on paths. -/
theorem vectorVAR_spatial_comp {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (q : UnitPath c) :
    brownianSpatialMap A (brownianSpatialMap B q) = brownianSpatialMap (A*B) q := by
  apply lp.ext
  funext t
  change (A *ᵥ (B *ᵥ fun j => q (t.1,j))) t.2 = ((A*B) *ᵥ fun j => q (t.1,j)) t.2
  rw [Matrix.mulVec_mulVec]

/-- ECON Theorem 16.16. The standardized innovation path recovers the original innovations through the square root. -/
theorem vectorVAR_raw_innovation_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {e : VectorSeries Ω m} (p n : ℕ) (ω : Ω)
    (hS : (seriesLagCovariance P e 0).PosDef) :
    normalizedPartialSumPath (fun t => e (t+(p:ℤ))) n ω =
      brownianSpatialMap (CFC.sqrt (seriesLagCovariance P e 0))
        (normalizedPartialSumPath (vectorVARStandardInnovation P p e) n ω) := by
  let S := CFC.sqrt (seriesLagCovariance P e 0)
  have hU : IsUnit S := (vectorVAR_covariance_whiten hS).1
  rw [← vectorVAR_normalized_path_map]
  have he : (fun t ω => (Matrix.toEuclideanLin S).toContinuousLinearMap
      (vectorVARStandardInnovation P p e t ω)) = (fun t => e (t+(p:ℤ))) := by
    funext t u
    apply PiLp.ext
    intro i
    change (S *ᵥ (S⁻¹ *ᵥ (e (t+(p:ℤ)) u).ofLp)) i = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),Matrix.one_mulVec]
  rw [he]

private theorem score_cross_forward {Ω : Type*} {m n : ℕ} (_hn : 0 < n)
    (e : VectorSeries Ω m) (ω : Ω) (A : Matrix (Fin m) (Fin m) ℝ) :
    (fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A (vectorPartialSum e t.val ω)).ofLp i *
        (e ((t.val:ℤ)+1) ω).ofLp j : Matrix (Fin m) (Fin m) ℝ) =
          A * unitForwardSum n (normalizedPartialSumPath e n ω) (normalizedPartialSumPath e n ω) := by
  let E (t : ℤ) (w : Ω) := (Real.sqrt n)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) A
    (vectorPartialSum e t.toNat w)
  have he := unitForwardSum_sample E e n ω
  have hA (p : UnitPath m) : brownianSpatialMap (1 : Matrix (Fin m) (Fin m) ℝ) p = p := by
    exact lp.ext (funext fun z => by
      change ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun j => p (z.1,j)) z.2 = _
      rw [Matrix.one_mulVec])
  have hEq : seriesStepPath n (fun t => E t ω) =
      brownianSpatialMap A (normalizedPartialSumPath e n ω) := by
    apply lp.ext
    funext z
    change ((Real.sqrt n)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) A
      (vectorPartialSum e (seriesGridIndex n z.1).val ω)).ofLp z.2 =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A ((Real.sqrt n)⁻¹ •
        vectorPartialSum e (seriesGridIndex n z.1).val ω)).ofLp z.2
    rw [map_smul]
  rw [hEq, ← hA (normalizedPartialSumPath e n ω),vectorVAR_forward_sum_spatial,hA,
    Matrix.transpose_one,Matrix.mul_one] at he
  rw [he]
  ext i j
  change (n:ℝ)⁻¹ * (∑ t : Fin n, (Matrix.toEuclideanCLM (𝕜 := ℝ) A
    (vectorPartialSum e t.val ω)).ofLp i * (e ((t.val:ℤ)+1) ω).ofLp j) =
    (Real.sqrt n)⁻¹ * ∑ t : Fin n, ((Real.sqrt n)⁻¹ *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A (vectorPartialSum e t.val ω)).ofLp i) *
      (e ((t.val:ℤ)+1) ω).ofLp j
  let a (t : Fin n) : ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ) A (vectorPartialSum e t.val ω)).ofLp i
  let b (t : Fin n) : ℝ := (e ((t.val:ℤ)+1) ω).ofLp j
  have hFact : (∑ t : Fin n, ((Real.sqrt n)⁻¹ * a t) * b t) =
      (Real.sqrt n)⁻¹ * (∑ t : Fin n,a t*b t) := by
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  change (n:ℝ)⁻¹ * (∑ t : Fin n, a t*b t) = (Real.sqrt n)⁻¹ * (∑ t : Fin n, ((Real.sqrt n)⁻¹*a t)*b t)
  rw [hFact,← mul_assoc,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]
private theorem score_corr_readout {Ω : Type*} {m p n : ℕ} (_hn : 0 < n)
    (Y e : VectorSeries Ω m) (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (ω : Ω) (i j : Fin m) :
    (n:ℝ)⁻¹ * (∑ t : Fin n,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ k, D k)⁻¹ (vectorVARLevelCorrection Y D ((t.val:ℤ)+p) ω)).ofLp i *
        (e ((t.val:ℤ)+p+1) ω).ofLp j) =
      (Real.sqrt n)⁻¹ * vectorVARLagCorrectionScore D (vectorVARLagScore p Y e n ω) i j := by
  let T : EuclideanSpace ℝ (Fin p × Fin m) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ k, D k)⁻¹).comp (vectorVARCorrectionCLM D))
  let Z (t : Fin n) := vectorVARLag p Y ((t.val:ℤ)+p+1) ω
  let v (t : Fin n) := (e ((t.val:ℤ)+p+1) ω).ofLp j
  have hVec : WithLp.toLp 2 (fun α => (vectorVARLagScore p Y e n ω).ofLp (j,α)) =
      (Real.sqrt n)⁻¹ • ∑ t : Fin n, v t • Z t := by
    apply PiLp.ext
    intro α
    change (Real.sqrt n)⁻¹ * (∑ t : Fin n, (Z t).ofLp α * v t) =
      (Real.sqrt n)⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) α) (∑ t : Fin n, v t • Z t)
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm _ _
  simp_rw [vectorVAR_level_correction_eq_lag]
  change (n:ℝ)⁻¹ * (∑ t : Fin n, T (Z t) * v t) =
    (Real.sqrt n)⁻¹ * T (WithLp.toLp 2 (fun α => (vectorVARLagScore p Y e n ω).ofLp (j,α)))
  rw [hVec,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul,← mul_assoc,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

/-- ECON Theorem 16.16. The sample level score is the Brownian forward
readout plus the initial-level and stationary lag corrections. -/
theorem vectorVAR_level_sample_score_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {Y e : VectorSeries Ω m} {D : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hAR : stableVectorDifferenceAR P Y e D) (hS : (seriesLagCovariance P e 0).PosDef) :
    ∀ᵐ ω ∂P, ∀ n > 0,
      let S := CFC.sqrt (seriesLagCovariance P e 0)
      let A := (1-∑ k, D k)⁻¹ * S
      let w := normalizedPartialSumPath (vectorVARStandardInnovation P p e) n ω
      let r := vectorVARLagScore p Y e n ω
      let c := (Real.sqrt n)⁻¹ • vectorVARInitialLevel Y D ω
      vectorVARSampleLevelScore p n Y e ω =
        A * unitForwardSum n w w * Sᵀ +
          Matrix.vecMulVec c.ofLp (S *ᵥ fun j => brownianTerminal j w) -
          (Real.sqrt n)⁻¹ • vectorVARLagCorrectionScore D r := by
  filter_upwards [vectorVAR_level_identity_ae hAR (p:ℤ)] with ω hw
  intro n hn S A w r c
  let T := (1-∑ k, D k)⁻¹
  let u : VectorSeries Ω m := fun t => e (t+(p:ℤ))
  let w' := normalizedPartialSumPath u n ω
  let CL := Matrix.toEuclideanCLM (𝕜 := ℝ) T
  have hW : w' = brownianSpatialMap S w := vectorVAR_raw_innovation_path p n ω hS
  have hF : unitForwardSum n w' w' = S * unitForwardSum n w w * Sᵀ := by
    rw [hW,vectorVAR_forward_sum_spatial]
  have hI (j : Fin m) : (vectorPartialSum u n ω).ofLp j =
      Real.sqrt n * (S *ᵥ fun k => brownianTerminal k w) j := by
    have hn' : (seriesGridIndex n brownianEnd).val = n := by simp [seriesGridIndex,brownianEnd]
    have he : (Real.sqrt n)⁻¹ * (vectorPartialSum u n ω).ofLp j =
        (S *ᵥ fun k => brownianTerminal k w) j := by
      have h := congrFun (congrArg Subtype.val hW) (brownianEnd,j)
      change (Real.sqrt n)⁻¹ * (vectorPartialSum u (seriesGridIndex n brownianEnd).val ω).ofLp j = _ at h
      change (Real.sqrt n)⁻¹ * (vectorPartialSum u (seriesGridIndex n brownianEnd).val ω).ofLp j =
        (S *ᵥ fun k => brownianTerminal k w) j at h
      simpa only [hn'] using h
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))
    rw [← he,← mul_assoc,mul_inv_cancel₀ hsn,one_mul]
  ext i j
  have hY (t : Fin n) : Y ((t.val:ℤ)+p) ω = CL (vectorPartialSum u t.val ω) -
      CL (vectorVARLevelCorrection Y D ((t.val:ℤ)+p) ω) + vectorVARInitialLevel Y D ω := hw t.val
  let v (t : Fin n) := (e ((t.val:ℤ)+p+1) ω).ofLp j
  let a (t : Fin n) := (CL (vectorPartialSum u t.val ω)).ofLp i
  let b (t : Fin n) := (CL (vectorVARLevelCorrection Y D ((t.val:ℤ)+p) ω)).ofLp i
  let K := (vectorVARInitialLevel Y D ω).ofLp i
  have hs (t : Fin n) : (Y ((t.val:ℤ)+p) ω).ofLp i*v t = a t*v t-b t*v t+K*v t := by
    rw [hY]
    change (a t-b t+K)*v t = _
    ring
  have hScore : (T * unitForwardSum n w' w') i j = (A * unitForwardSum n w w * Sᵀ) i j := by
    rw [hF]
    simp only [A,T,Matrix.mul_assoc]
  calc
    vectorVARSampleLevelScore p n Y e ω i j = (n:ℝ)⁻¹ * ∑ t : Fin n, (a t*v t-b t*v t+K*v t) := by
      simp only [vectorVARSampleLevelScore,← hs,v]
    _ = (A * unitForwardSum n w w * Sᵀ) i j +
          Matrix.vecMulVec c.ofLp (S *ᵥ fun k => brownianTerminal k w) i j -
            ((Real.sqrt n)⁻¹ • vectorVARLagCorrectionScore D r) i j := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add,mul_sub,← Finset.mul_sum]
      rw [← hScore,← score_cross_forward hn u ω T]
      have hCor := score_corr_readout hn Y e D ω i j
      change (n:ℝ)⁻¹ * (∑ t : Fin n, b t*v t) =
        ((Real.sqrt n)⁻¹ • vectorVARLagCorrectionScore D r) i j at hCor
      rw [← hCor]
      have hV : (∑ t : Fin n, v t) = (vectorPartialSum u n ω).ofLp j := by
        change _ = (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ t : Fin n, u ((t.val:ℤ)+1) ω)
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp [v,u,show (t.val:ℤ)+1+p = (t.val:ℤ)+p+1 by omega]
      have ha (t : Fin n) : (u ((t.val:ℤ)+1) ω).ofLp j = v t := by
        simp [u,v,show (t.val:ℤ)+1+p = (t.val:ℤ)+p+1 by omega]
      simp only [a,v,CL,ha,Matrix.vecMulVec_apply,c,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
      rw [hV,hI]
      have hN : (n:ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
        have hs : (Real.sqrt (n:ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))
        calc
          _ = ((Real.sqrt n)^2)⁻¹*Real.sqrt n := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ = _ := by field_simp
      change _ = _
      linear_combination K * (S *ᵥ (fun k => brownianTerminal k w)) j * hN

end Hansen_METRICS.Ch16
