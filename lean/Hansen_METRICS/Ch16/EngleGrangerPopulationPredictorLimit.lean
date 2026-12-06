import Hansen_METRICS.Ch16.EngleGrangerWeightedPredictor
import Hansen_METRICS.Ch16.EngleGrangerFinitePredictor
import Hansen_METRICS.Ch16.EngleGrangerToeplitzNorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Hansen_METRICS.Ch16.EngleGrangerToeplitzInverseL1
import Hansen_METRICS.Ch16.EngleGrangerYuleWalkerSampleL1

noncomputable section

open Matrix WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem egEuclideanNorm_le_l1 {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    ‖x‖ ≤ ∑ i, |x.ofLp i| := by
  have he : x = ∑ i, EuclideanSpace.single i (x.ofLp i) := by
    apply WithLp.ofLp_injective
    funext j
    simp
  calc
    ‖x‖ = ‖∑ i, EuclideanSpace.single i (x.ofLp i)‖ := congrArg norm he
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x.ofLp i)‖ := norm_sum_le _ _
    _ = _ := by simp only [PiLp.norm_single,Real.norm_eq_abs]

/-- ECON Theorem 16.20. A first weighted covariance moment and a uniform
Euclidean inverse bound give a dimension-free weighted Euclidean predictor
bound. This is the input needed for absolute coefficient tail control. -/
theorem engleGranger_population_predictor_weighted_bound_explicit (γ : ℤ → ℝ)
    (hγ : Summable fun h : ℤ => |γ h|) (hWγ : Summable fun h : ℤ => |(h:ℝ)*γ h|)
    {B : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ q, IsUnit (engleGrangerPopulationLagGram γ q).det ∧
      ‖(engleGrangerPopulationLagGram γ q)⁻¹‖ ≤ B) :
    let C := ∑' h : ℤ, |γ h|
    let W := ∑' h : ℤ, |(h:ℝ)*γ h|
    let M := B*(W+W*(B*C))
    0 ≤ M ∧ ∀ q, ∑ i : Fin q, (((i.val:ℝ)+1)*engleGrangerFinitePredictor γ q i)^2 ≤ M^2 := by
  let C := ∑' h : ℤ, |γ h|
  let W := ∑' h : ℤ, |(h:ℝ)*γ h|
  let M := B*(W+W*(B*C))
  have hC0 : 0 ≤ C := tsum_nonneg fun _ => abs_nonneg _
  have hW0 : 0 ≤ W := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨by positivity,?_⟩
  intro q
  let G := engleGrangerPopulationLagGram γ q
  let D := engleGrangerLagWeight q
  let A₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) G
  let D₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  let v : EuclideanSpace ℝ (Fin q) := toLp 2 (fun j => γ ((j.val:ℤ)+1))
  let x : EuclideanSpace ℝ (Fin q) := toLp 2 (engleGrangerFinitePredictor γ q)
  have hAx : A₀ x = v := by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM]
    change G *ᵥ (G⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hInv q).1,Matrix.one_mulVec]
  have hCom : ‖D*G-G*D‖ ≤ W := by
    have he : D*G-G*D = (fun i j => (((i.val:ℤ)-j.val:ℤ):ℝ)*γ ((i.val:ℤ)-j.val)) :=
      engleGranger_lagWeight_commutator (q := q) γ
    rw [he]
    exact engleGranger_toeplitz_operatorNorm_le (fun h => (h:ℝ)*γ h) hWγ q
  have hD (z : EuclideanSpace ℝ (Fin q)) (i : Fin q) : (D₀ z).ofLp i = ((i.val:ℝ)+1)*z.ofLp i := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) D) z).ofLp i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    dsimp only [D,engleGrangerLagWeight]
    rw [Matrix.mulVec_diagonal]
  let e (j : Fin q) : ℤ := (j.val:ℤ)+1
  have he : Function.Injective e := by
    intro j k heq
    apply Fin.ext
    dsimp [e] at heq
    omega
  have hv : ‖v‖ ≤ C := (egEuclideanNorm_le_l1 v).trans (by
    simpa only [C,v,e,WithLp.ofLp_toLp,Function.comp_def,tsum_fintype] using
      tsum_comp_le_tsum_of_inj hγ (fun _ => abs_nonneg _) he)
  have hDv : ‖D₀ v‖ ≤ W := (egEuclideanNorm_le_l1 (D₀ v)).trans (by
    simp only [hD,v]
    simpa only [W,e,Int.cast_add,Int.cast_natCast,Int.cast_one,Function.comp_def,tsum_fintype] using
      tsum_comp_le_tsum_of_inj hWγ (fun _ => abs_nonneg _) he)
  have hW := engleGranger_weighted_finite_predictor_bounds G D (hInv q).1 hB (hInv q).2 hCom
    (le_rfl : ‖D*(D*G-G*D)-(D*G-G*D)*D‖ ≤ _) x
  change ‖x‖ ≤ B*‖A₀ x‖ ∧ ‖D₀ x‖ ≤ B*(‖D₀ (A₀ x)‖+W*‖x‖) ∧ _ at hW
  rw [hAx] at hW
  have hx : ‖x‖ ≤ B*C := hW.1.trans (mul_le_mul_of_nonneg_left hv hB)
  have hxD : ‖D₀ x‖ ≤ M := hW.2.1.trans (mul_le_mul_of_nonneg_left
    (add_le_add hDv (mul_le_mul_of_nonneg_left hx hW0)) hB)
  have hPow := pow_le_pow_left₀ (norm_nonneg _) hxD 2
  rw [EuclideanSpace.norm_sq_eq] at hPow
  simpa only [hD,x,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs] using hPow

theorem engleGranger_population_predictor_weighted_bound (γ : ℤ → ℝ)
    (hγ : Summable fun h : ℤ => |γ h|) (hWγ : Summable fun h : ℤ => |(h:ℝ)*γ h|)
    {B : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ q, IsUnit (engleGrangerPopulationLagGram γ q).det ∧
      ‖(engleGrangerPopulationLagGram γ q)⁻¹‖ ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, ∑ i : Fin q,
      (((i.val:ℝ)+1)*engleGrangerFinitePredictor γ q i)^2 ≤ M^2 := by
  have h := engleGranger_population_predictor_weighted_bound_explicit γ hγ hWγ hB hInv
  exact ⟨_, h.1, h.2⟩

end Hansen_METRICS.Ch16



noncomputable section

set_option maxHeartbeats 600000

open Filter
open scoped Topology

namespace Hansen_METRICS.Ch16

private def egPredictorInverseWeight (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

private theorem egPredictorInverseWeight_sq_summable :
    Summable (fun j : ℕ => (egPredictorInverseWeight j)^2) := by
  simpa only [egPredictorInverseWeight,inv_pow,← Nat.cast_succ,Function.comp_def] using
    ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)).comp_injective Nat.succ_injective

private def egPredictorTailWeight (k : ℕ) : ℝ :=
  ∑' j : ℕ, if k ≤ j then (egPredictorInverseWeight j)^2 else 0

private theorem egPredictorTailWeight_nonneg (k : ℕ) : 0 ≤ egPredictorTailWeight k :=
  tsum_nonneg fun j => by split <;> positivity

private theorem egPredictorTailWeight_tendsto : Tendsto egPredictorTailWeight atTop (𝓝 0) := by
  let a (j : ℕ) := (egPredictorInverseWeight j)^2
  have ha : Summable a := egPredictorInverseWeight_sq_summable
  have h := (tendsto_const_nhds (x := ∑' j, a j)).sub ha.hasSum.tendsto_sum_nat
  rw [sub_self] at h
  refine h.congr fun k => ?_
  have hPart (j : ℕ) : a j = (if j < k then a j else 0)+(if k ≤ j then a j else 0) := by
    by_cases h : j < k
    · simp [h,not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have hFront : Summable (fun j => if j < k then a j else 0) := by
    exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
      (fun _ => by split; exact le_rfl; exact sq_nonneg _) ha
  have hBack : Summable (fun j => if k ≤ j then a j else 0) := by
    exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
      (fun _ => by split; exact le_rfl; exact sq_nonneg _) ha
  have hFin : (∑' j : ℕ, if j < k then a j else 0) = ∑ j ∈ Finset.range k, a j := calc
    _ = ∑ j ∈ Finset.range k, (if j < k then a j else 0) := tsum_eq_sum (fun j hj =>
      ite_eq_right (fun h => hj (Finset.mem_range.mpr h)))
    _ = _ := Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
  have hTotal : (∑' j, a j) = ((∑' j, if j < k then a j else 0)+(∑' j, if k ≤ j then a j else 0)) :=
    (tsum_congr hPart).trans (hFront.tsum_add hBack)
  rw [hTotal,hFin,add_sub_cancel_left]
  rfl
/-- A fixed absolute-tail weight independent of the autoregressive dimension. -/
def engleGrangerPredictorTailDecay (k : ℕ) : ℝ := √(egPredictorTailWeight k)

theorem engleGranger_predictor_tail_decay_tendsto :
    Tendsto engleGrangerPredictorTailDecay atTop (𝓝 0) := by
  unfold engleGrangerPredictorTailDecay
  rw [← Real.sqrt_zero]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp egPredictorTailWeight_tendsto

theorem engleGranger_predictor_tail_decay_nonneg (k : ℕ) : 0 ≤ engleGrangerPredictorTailDecay k :=
  Real.sqrt_nonneg _

/-- ECON Theorem 16.20. A uniform weighted Euclidean bound on finite
predictors gives uniformly vanishing absolute coefficient tails. -/
theorem engleGranger_weighted_predictor_l1_tails_explicit {M : ℝ} (hM : 0 ≤ M) :
    ∀ q k (a : Fin q → ℝ),
      (∑ i, (((i.val:ℝ)+1)*a i)^2) ≤ M^2 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin q => k ≤ i.val), |a i| ≤ M*engleGrangerPredictorTailDecay k := by
  intro q k a ha
  let s := Finset.univ.filter (fun i : Fin q => k ≤ i.val)
  let w (i : Fin q) := egPredictorInverseWeight i.val
  let v (i : Fin q) := ((i.val:ℝ)+1)*|a i|
  have hWV (i : Fin q) : w i*v i = |a i| := by
    dsimp [w,v,egPredictorInverseWeight]
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hV (i : Fin q) : v i^2 = (((i.val:ℝ)+1)*a i)^2 := by simp only [v,mul_pow,sq_abs]
  have hv : ∑ i ∈ s, (v i)^2 ≤ M^2 := by
    simp only [hV]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ha
  have hw : ∑ i ∈ s, (w i)^2 ≤ egPredictorTailWeight k := by
    let e : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    calc
      _ = ∑ j ∈ s.map e, if k ≤ j then (egPredictorInverseWeight j)^2 else 0 := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i hi
        have h : k ≤ i.val := (Finset.mem_filter.mp hi).2
        simp [e,w,h]
      _ ≤ _ := by
        have hF : Summable (fun j : ℕ => if k ≤ j then (egPredictorInverseWeight j)^2 else 0) := by
          exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
            (fun _ => by split; exact le_rfl; exact sq_nonneg _) egPredictorInverseWeight_sq_summable
        exact hF.sum_le_tsum _ (fun j _ => by split <;> positivity)
  have h := Finset.sum_mul_sq_le_sq_mul_sq s w v
  simp only [hWV] at h
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))).mp
  calc
    _ ≤ (∑ i ∈ s, w i ^ 2) * ∑ i ∈ s, v i ^ 2 := h
    _ ≤ egPredictorTailWeight k*M^2 := mul_le_mul hw hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (egPredictorTailWeight_nonneg k)
    _ = _ := by rw [mul_pow,Real.sq_sqrt (egPredictorTailWeight_nonneg k),mul_comm]

end Hansen_METRICS.Ch16



noncomputable section

open Filter
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A finite vector extended by zero, in the
absolutely summable lag sequence space. -/
def engleGrangerFinitePredictorL1 {q : ℕ} (x : Fin q → ℝ) : lp (fun _ : ℕ => ℝ) 1 := by
  let y (j : ℕ) : ℝ := if h : j < q then x ⟨j,h⟩ else 0
  have hs : Function.support y ⊆ (Finset.range q : Set ℕ) := by
    intro j hj
    by_contra h
    exact hj (dite_eq_right (fun H => h (Finset.mem_range.mpr H)))
  exact ⟨y,(memℓp_zero ((Finset.range q).finite_toSet.subset hs)).of_exponent_ge (by norm_num)⟩

theorem engleGranger_weighted_predictor_l1_tails {M : ℝ} (hM : 0 ≤ M) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ q k (a : Fin q → ℝ),
      (∑ i, (((i.val:ℝ)+1)*a i)^2) ≤ M^2 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin q => k ≤ i.val), |a i| ≤ M*b k :=
  ⟨engleGrangerPredictorTailDecay,engleGranger_predictor_tail_decay_tendsto,
    engleGranger_weighted_predictor_l1_tails_explicit hM⟩

private theorem egPredictorL1_apply {q : ℕ} (x : Fin q → ℝ) (i : ℕ) (hi : i < q) :
    engleGrangerFinitePredictorL1 x i = x ⟨i,hi⟩ := dite_eq_left hi

private theorem egPredictorL1_outside {q : ℕ} (x : Fin q → ℝ) (i : ℕ) (hi : q ≤ i) :
    engleGrangerFinitePredictorL1 x i = 0 := dite_eq_right (not_lt_of_ge hi)

private theorem egLpOneNorm {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] (x : lp E 1) :
    ‖x‖ = ∑' j, ‖x j‖ := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (1:ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_one,Real.rpow_one] using h

/-- ECON Theorem 16.20. The finite-to-infinite inclusion preserves the sum of absolute entries. -/
theorem engleGranger_finite_predictor_l1_norm {q : ℕ} (x : Fin q → ℝ) :
    ‖engleGrangerFinitePredictorL1 x‖ = ∑ i, |x i| := by
  rw [egLpOneNorm,tsum_eq_sum (s := Finset.range q)]
  · rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖engleGrangerFinitePredictorL1 x j‖)]
    simp only [Real.norm_eq_abs,egPredictorL1_apply _ _ (Fin.isLt _)]
  · intro j hj
    rw [egPredictorL1_outside _ _ (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))),norm_zero]

/-- ECON Theorem 16.20. A nested family of finite coefficient vectors
converges in ℓ¹ if the restricted differences and the omitted tails both
have a common bound tending to zero. -/
theorem engleGranger_nested_predictors_l1_limit (x : (q : ℕ) → Fin q → ℝ) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) {C : ℝ}
    (hHead : ∀ k q (h : k ≤ q), ∑ i : Fin k, |x k i-x q (Fin.castLE h i)| ≤ C*b k)
    (hTail : ∀ k q, ∑ i ∈ Finset.univ.filter (fun i : Fin q => k ≤ i.val), |x q i| ≤ b k) :
    ∃ a : lp (fun _ : ℕ => ℝ) 1, Tendsto (fun k => engleGrangerFinitePredictorL1 (x k)) atTop (𝓝 a) ∧
      Tendsto (fun k => ∑ i : Fin k, |x k i-a i.val|) atTop (𝓝 0) := by
  let X (q : ℕ) := engleGrangerFinitePredictorL1 (x q)
  have hPair (k q : ℕ) (h : k ≤ q) : dist (X k) (X q) ≤ (C+1)*b k := by
    let u (i : Fin k) := x k i-x q (Fin.castLE h i)
    let v (i : Fin q) := if k ≤ i.val then x q i else 0
    have he : X k-X q = engleGrangerFinitePredictorL1 u-engleGrangerFinitePredictorL1 v := by
      apply lp.ext
      funext j
      simp only [lp.coeFn_sub,Pi.sub_apply]
      by_cases hj : j < k
      · have hq := hj.trans_le h
        simp only [X,egPredictorL1_apply _ _ hj,egPredictorL1_apply _ _ hq,u,v,
          ite_eq_right (not_le_of_gt hj),sub_zero]
        rfl
      · have hk := Nat.le_of_not_gt hj
        rw [show X k j = 0 from egPredictorL1_outside _ _ hk,egPredictorL1_outside u j hk]
        by_cases hjq : j < q
        · simp only [X,egPredictorL1_apply _ _ hjq,v,ite_eq_left hk]
        · have hq := Nat.le_of_not_gt hjq
          rw [show X q j = 0 from egPredictorL1_outside _ _ hq,egPredictorL1_outside v j hq]
    rw [dist_eq_norm,he]
    calc
      _ ≤ ‖engleGrangerFinitePredictorL1 u‖+‖engleGrangerFinitePredictorL1 v‖ := norm_sub_le _ _
      _ ≤ C*b k+b k := by
        rw [engleGranger_finite_predictor_l1_norm,engleGranger_finite_predictor_l1_norm]
        apply add_le_add (hHead k q h)
        have hv (i : Fin q) : |v i| = if k ≤ i.val then |x q i| else 0 := by
          by_cases hi : k ≤ i.val <;> simp [v,hi]
        simp only [hv]
        rw [← Finset.sum_filter]
        exact hTail k q
      _ = _ := by ring
  have hSeq : CauchySeq X := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    have hB := hb.const_mul (C+1)
    rw [mul_zero] at hB
    obtain ⟨N,hN⟩ := (eventually_atTop.1 (hB.eventually (Iio_mem_nhds hε)))
    refine ⟨N,fun k hk q hq => ?_⟩
    by_cases hkq : k ≤ q
    · exact (hPair k q hkq).trans_lt (hN k hk)
    · rw [dist_comm]
      exact (hPair q k (Nat.le_of_not_ge hkq)).trans_lt (hN q hq)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hSeq
  refine ⟨a,ha,?_⟩
  have hNorm := (tendsto_iff_norm_sub_tendsto_zero).mp ha
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ hNorm
  intro k
  have hI : Summable (fun j => ‖(X k-a) j‖) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (1:ℝ≥0∞).toReal)).mp (X k-a).2
    simpa only [ENNReal.toReal_one,Real.rpow_one] using h
  rw [egLpOneNorm]
  refine le_trans ?_ (hI.sum_le_tsum (Finset.range k) fun _ _ => norm_nonneg _)
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖(X k-a) j‖)]
  simp only [X,lp.coeFn_sub,Pi.sub_apply,Real.norm_eq_abs,egPredictorL1_apply _ _ (Fin.isLt _),le_rfl]

end Hansen_METRICS.Ch16



noncomputable section

open Filter Function Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

private theorem egGammaColumnBounds (γ : ℤ → ℝ) (hγ : Summable (fun j => |γ j|))
    (q : ℕ) (j : Fin q) : ∑ i, |engleGrangerPopulationLagGram γ q i j| ≤ ∑' h, |γ h| := by
  let e (i : Fin q) : ℤ := (i.val:ℤ)-j.val
  have he : Injective e := by intro i j h; apply Fin.ext; dsimp [e] at h; omega
  simpa only [e,engleGrangerPopulationLagGram,Function.comp_def,tsum_fintype] using
    tsum_comp_le_tsum_of_inj hγ (fun _ => abs_nonneg _) he

private theorem egPastCoefficientDot_summable (g : ℕ → ℝ) {M : ℝ} (hg : ∀ j, |g j| ≤ M)
    (a : lp (fun _ : ℕ => ℝ) 1) : Summable (fun j => ‖g j*a j‖) ∧
    (∑' j, ‖g j*a j‖) ≤ M*‖a‖ := by
  have ha : Summable (fun j => ‖a j‖) := by
    have H := (memℓp_gen_iff (by norm_num : 0 < (1:ℝ≥0∞).toReal)).mp a.2
    simpa only [ENNReal.toReal_one,Real.rpow_one] using H
  have h (j : ℕ) : ‖g j*a j‖ ≤ M*‖a j‖ := by
    rw [norm_mul,Real.norm_eq_abs (g j)]
    exact mul_le_mul_of_nonneg_right (hg j) (norm_nonneg _)
  have hN := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (ha.mul_left M)
  exact ⟨hN,(hN.tsum_le_tsum h (ha.mul_left M)).trans_eq (by rw [tsum_mul_left,egLpOneNorm])⟩

private def egPastCoefficientDot (g : ℕ → ℝ) {M : ℝ} (hg : ∀ j, |g j| ≤ M) :
    lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' j, g j*a j
      map_add' := fun a b => by
        simp only [lp.coeFn_add,Pi.add_apply,mul_add]
        exact (egPastCoefficientDot_summable g hg a).1.of_norm.tsum_add (egPastCoefficientDot_summable g hg b).1.of_norm
      map_smul' := fun c a => by
        change (∑' j, g j*(c • a) j) = c*(∑' j, g j*a j)
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,tsum_mul_left] }
    M (fun a => (norm_tsum_le_tsum_norm (egPastCoefficientDot_summable g hg a).1).trans
      (egPastCoefficientDot_summable g hg a).2)
/-- ECON Theorem 16.20. The finite population predictors converge in ℓ¹
and their limit solves every infinite Yule-Walker normal equation. -/
theorem engleGranger_population_predictors_l1_limit (γ : ℤ → ℝ)
    (hγ : Summable fun j => |γ j|) (hWγ : Summable fun j : ℤ => |(j:ℝ)*γ j|)
    {B : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ q, IsUnit (engleGrangerPopulationLagGram γ q).det ∧
      ‖(engleGrangerPopulationLagGram γ q)⁻¹‖ ≤ B) :
    ∃ a : lp (fun _ : ℕ => ℝ) 1,
      Tendsto (fun q => engleGrangerFinitePredictorL1 (engleGrangerFinitePredictor γ q)) atTop (𝓝 a) ∧
      Tendsto (fun q => ∑ i : Fin q, |engleGrangerFinitePredictor γ q i-a i.val|) atTop (𝓝 0) ∧
      ∀ i : ℕ, γ ((i:ℤ)+1) = ∑' j : ℕ, a j*γ ((i:ℤ)-j) := by
  let x (q : ℕ) := engleGrangerFinitePredictor γ q
  let C := ∑' h : ℤ, |γ h|
  let L := (√(2*(∑' h : ℤ, engleGrangerLagColumnWeight h ^ 2))) * (B+B^2*(∑' h : ℤ, |(h:ℝ)*γ h|))
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hB (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)))
  have hInv' (q : ℕ) (j : Fin q) : ∑ i, |(engleGrangerPopulationLagGram γ q)⁻¹ i j| ≤ L := by
    obtain ⟨C',_,hC',h⟩ := engleGranger_toeplitz_inverse_l1_column_bound γ hWγ hB
      (engleGrangerPopulationLagGram γ q) (fun _ _ => rfl) (hInv q).1 (hInv q).2
    rw [hC'] at h
    exact h j
  obtain ⟨M,hM,hWeighted⟩ := engleGranger_population_predictor_weighted_bound γ hγ hWγ hB hInv
  obtain ⟨b,hb,hTail⟩ := engleGranger_weighted_predictor_l1_tails hM
  have hTail' (k q : ℕ) : ∑ i ∈ Finset.univ.filter (fun i : Fin q => k ≤ i.val), |x q i| ≤ M*b k :=
    hTail q k (x q) (hWeighted q)
  have hHead (k q : ℕ) (h : k ≤ q) : ∑ i : Fin k, |x k i-x q (Fin.castLE h i)| ≤ (L*C)*(M*b k) := by
    let e : Fin k ↪ Fin q := ⟨Fin.castLE h,Fin.castLE_injective _⟩
    let A := engleGrangerPopulationLagGram γ q
    let G := engleGrangerPopulationLagGram γ k
    let d (j : Fin q) := γ ((j.val:ℤ)+1)
    have hAx : A *ᵥ x q = d := by
      change A *ᵥ (A⁻¹ *ᵥ d) = d
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hInv q).1,Matrix.one_mulVec]
    have hSub : G = A.submatrix e e := by
      ext i j
      rfl
    have heq : (Finset.univ : Finset (Fin q)) \ (Finset.univ.map e) =
        Finset.univ.filter (fun j : Fin q => k ≤ j.val) := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_filter,Finset.mem_map]
      constructor
      · intro H
        by_contra hi
        exact H ⟨⟨i.val,by omega⟩,Fin.ext rfl⟩
      · intro hi
        rintro ⟨j,rfl⟩
        exact (not_le_of_gt j.isLt) hi
    have hh := engleGranger_yuleWalker_restrict_l1_error e A (x q) d hAx hL
      (egGammaColumnBounds γ hγ q) G hSub (hInv k).1 (hInv' k)
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hTail' k q) (mul_nonneg hL (tsum_nonneg fun _ => abs_nonneg _)))
  have hb' : Tendsto (fun k => M*b k) atTop (𝓝 0) := by simpa only [mul_zero] using hb.const_mul M
  obtain ⟨a,ha,haFin⟩ := engleGranger_nested_predictors_l1_limit x (fun k => M*b k) hb' hHead hTail'
  refine ⟨a,ha,haFin,fun i => ?_⟩
  let g (j : ℕ) := γ ((i:ℤ)-j)
  have hg (j : ℕ) : |g j| ≤ C := hγ.le_tsum _ (fun _ _ => abs_nonneg _)
  let L₀ := egPastCoefficientDot g hg
  have hCon := L₀.continuous.continuousAt.tendsto.comp ha
  have hEq : ∀ᶠ q in atTop, L₀ (engleGrangerFinitePredictorL1 (x q)) = γ ((i:ℤ)+1) := by
    filter_upwards [eventually_gt_atTop i] with q hq
    let A := engleGrangerPopulationLagGram γ q
    let v (j : Fin q) := γ ((j.val:ℤ)+1)
    have hAx : A *ᵥ x q = v := by
      change A *ᵥ (A⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hInv q).1,Matrix.one_mulVec]
    change (∑' j : ℕ, g j*engleGrangerFinitePredictorL1 (x q) j) = _
    rw [tsum_eq_sum (s := Finset.range q)]
    · rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => g j*engleGrangerFinitePredictorL1 (x q) j)]
      simp only [egPredictorL1_apply _ _ (Fin.isLt _)]
      exact congrFun hAx ⟨i,hq⟩
    · intro j hj
      rw [egPredictorL1_outside _ _ (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))),mul_zero]
  have hc : Tendsto (fun _ : ℕ => γ ((i:ℤ)+1)) atTop (𝓝 (L₀ a)) := hCon.congr' hEq
  have h := tendsto_nhds_unique tendsto_const_nhds hc
  change γ ((i:ℤ)+1) = ∑' j : ℕ, g j*a j at h
  simpa only [g,mul_comm] using h

end Hansen_METRICS.Ch16
