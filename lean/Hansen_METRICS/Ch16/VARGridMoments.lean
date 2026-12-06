import Hansen_METRICS.Ch16.CointegratingGridMoments
import Hansen_METRICS.Ch16.ForwardSumExtensions

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

private def endpointZero : UnitTime := ⟨0,by norm_num [UnitTime]⟩
private def endpointOne : UnitTime := ⟨1,by norm_num [UnitTime]⟩

private theorem gridTime_eq_levelGrid {n : ℕ} (i : Fin (n+1)) :
    unitTimeGrid n i = levelGridTime n i.val := by
  apply Subtype.ext
  simp only [unitTimeGrid,levelGridTime,min_eq_right (Nat.le_of_lt_succ i.isLt)]

private theorem continuous_fixedPathValue {m : ℕ} (t : UnitTime) (i : Fin m) :
    Continuous (fun p : UnitPath m => p (t,i)) :=
  (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (t,i)).continuous

private theorem scalar_grid_mean_shift {m n : ℕ} (hn : 0 < n) (p : UnitPath m) (i : Fin m) :
    (n:ℝ)⁻¹ * ∑ t : Fin n, p (unitTimeGrid n t.castSucc,i) =
      (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp i +
        (n:ℝ)⁻¹*(p (endpointZero,i)-p (endpointOne,i)) := by
  let x (t : ℕ) : ℝ := p (levelGridTime n t,i)
  have h0 : levelGridTime n 0 = endpointZero := by apply Subtype.ext; simp [levelGridTime,endpointZero]
  have h1 : levelGridTime n n = endpointOne := by
    apply Subtype.ext
    simpa [levelGridTime,endpointOne] using div_self (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)
  simp_rw [gridTime_eq_levelGrid]
  change (n:ℝ)⁻¹ * (∑ t : Fin n, x t.val) =
      (n:ℝ)⁻¹ * (∑ t : Fin n, 1*x (0+t.val+1)) + (n:ℝ)⁻¹*(p (endpointZero,i)-p (endpointOne,i))
  have hstep (t : Fin n) : 0+t.val+1 = t.val+1 := by omega
  simp only [one_mul,hstep]
  rw [Fin.sum_univ_eq_sum_range x,Fin.sum_univ_eq_sum_range (fun t : ℕ => x (t+1))]
  have ht := Finset.sum_range_sub x n
  rw [Finset.sum_sub_distrib] at ht
  have he0 : p (endpointZero,i) = x 0 := by simp only [x,h0]
  have he1 : p (endpointOne,i) = x n := by simp only [x,h1]
  rw [he0,he1]
  linear_combination -(n:ℝ)⁻¹ * ht

/-- ECON Theorem 16.16. The Gram of the normalized lagged levels, evaluated at left endpoints. -/
def vectorVARLeftGridGram {m : ℕ} (n : ℕ) (q : UnitPath m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n,
    q (unitTimeGrid n t.castSucc,i)*q (unitTimeGrid n t.castSucc,j)

/-- ECON Theorem 16.16. Left-grid Gram readouts converge uniformly along
converging trajectory inputs at a continuous limit path. -/
theorem vectorVAR_left_grid_gram_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {q : ℕ → UnitPath m} {p : UnitPath m} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ i, Continuous (fun t : UnitTime => p (t,i))) :
    Tendsto (fun n => vectorVARLeftGridGram (k n) (q n)) atTop (𝓝 (unitPathCrossMoment p p)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let f (x : UnitPath m) : UnitPath 1 :=
    selectPathCoordinates (fun _ => i) x * selectPathCoordinates (fun _ => j) x
  have hf : Continuous f := (continuous_cointegratingSelectedPath _).mul (continuous_cointegratingSelectedPath _)
  have ht := hf.continuousAt.tendsto.comp hq
  have hc (l : Fin 1) : Continuous (fun t : UnitTime => f p (t,l)) := (hp i).mul (hp j)
  have hR := cointegrating_grid_mean_tendsto hk ht hc (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have hZ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto.comp hR
  have he : (unitPathIntegral (fun _ => 1) 0 1 (f p)).ofLp 0 = unitPathCrossMoment p p i j := by
    change (∫ t in (0:ℝ)..1, 1 * unitPathCoordinate (f p) 0 t) = _
    simp only [one_mul,unitPathCrossMoment]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [unitPathCoordinate,dite_eq_left ht]
    rfl
  change Tendsto (fun n => (weightedLevelGridReadout (fun _ => 1) (k n) 0 (k n) (k n)
    (f (q n))).ofLp 0) atTop (𝓝 ((unitPathIntegral (fun _ => 1) 0 1 (f p)).ofLp 0)) at hZ
  rw [he] at hZ
  have h0 : Continuous (fun z : UnitPath m => f z (endpointZero,0)) := (continuous_fixedPathValue endpointZero 0).comp hf
  have h1 : Continuous (fun z : UnitPath m => f z (endpointOne,0)) := (continuous_fixedPathValue endpointOne 0).comp hf
  have hEdges : Tendsto (fun n => f (q n) (endpointZero,0)-f (q n) (endpointOne,0))
      atTop (𝓝 (f p (endpointZero,0)-f p (endpointOne,0))) :=
    (h0.continuousAt.tendsto.comp hq).sub (h1.continuousAt.tendsto.comp hq)
  have hN : Tendsto (fun n => (k n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  have h := hZ.add (hN.mul hEdges)
  simp only [zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  exact (scalar_grid_mean_shift hn (f (q n)) 0).symm



private theorem vectorVAR_left_grid_gram_spatial {a b : ℕ} (n : ℕ)
    (A : Matrix (Fin a) (Fin b) ℝ) (p : UnitPath b) :
    vectorVARLeftGridGram n (brownianSpatialMap A p) =
      A * vectorVARLeftGridGram n p * Aᵀ := by
  let x (t : Fin n) (i : Fin b) := p (unitTimeGrid n t.castSucc,i)
  have he (d : ℕ) (q : UnitPath d) :
      vectorVARLeftGridGram n q = (n:ℝ)⁻¹ • ∑ t : Fin n,
        Matrix.vecMulVec (fun i => q (unitTimeGrid n t.castSucc,i))
          (fun i => q (unitTimeGrid n t.castSucc,i)) := by
    ext i j
    simp only [vectorVARLeftGridGram,Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  simp_rw [he]
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  change Matrix.vecMulVec (A *ᵥ x t) (A *ᵥ x t) = A * Matrix.vecMulVec (x t) (x t) * Aᵀ
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,Matrix.transpose_transpose]

/-- ECON Theorem 16.16. A fixed spatial transformation acts on the
continuous Gram by congruence. -/
theorem vectorVAR_path_gram_spatial {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) {p : UnitPath b}
    (hp : ∀ i, Continuous (fun t : UnitTime => p (t,i))) :
    unitPathCrossMoment (brownianSpatialMap A p) (brownianSpatialMap A p) =
      A * unitPathCrossMoment p p * Aᵀ := by
  have hC (i : Fin a) : Continuous (fun t : UnitTime => brownianSpatialMap A p (t,i)) := by
    change Continuous (fun t : UnitTime => ∑ j : Fin b, A i j * p (t,j))
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hp j)
  have hL := vectorVAR_left_grid_gram_tendsto (k := id) tendsto_id tendsto_const_nhds hC
  have hR := vectorVAR_left_grid_gram_tendsto (k := id) tendsto_id tendsto_const_nhds hp
  have hc : Continuous (fun Q : Matrix (Fin b) (Fin b) ℝ => A*Q*Aᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have ht := hc.continuousAt.tendsto.comp hR
  simp only [id_eq] at hL ht
  apply tendsto_nhds_unique hL
  exact ht.congr fun n => (vectorVAR_left_grid_gram_spatial n A p).symm

end Hansen_METRICS.Ch16
