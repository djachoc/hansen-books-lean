import Hansen_METRICS.Ch16.EngleGrangerVectorLagGram
import Hansen_METRICS.Ch15.VectorWoldInverse
import Hansen_METRICS.AppA.FactorizationsExtremaAndNorms
import Hansen_METRICS.Ch16.ARMALongRunCovariance
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A positive definite long-run covariance of the
actual Wold differences forces their innovation Gram to be positive definite. -/
theorem engleGranger_wold_innovation_posDef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (U E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖))
    (hΩ : (seriesLongRunCovariance P u).PosDef) :
    (innovationCrossMoment (E 0) (E 0)).PosDef := by
  have hθ : Summable (fun j => ‖θ j‖) := by
    apply hAbs.of_nonneg_of_le (fun j => norm_nonneg (θ j))
    intro j
    apply le_mul_of_one_le_left (norm_nonneg _)
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith only [hj,sq_nonneg (j:ℝ)]
  let T := ∑' j, θ j
  let S := innovationCrossMoment (E 0) (E 0)
  have hLong : seriesLongRunCovariance P u = T*S*Tᵀ :=
    (movingAverage_longRunCovariance u U E θ hU hW.white_noise hθ hW.wold_representation).2
  rw [hLong,← Matrix.conjTranspose_eq_transpose_of_trivial] at hΩ
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit
  rw [Matrix.det_mul,Matrix.det_mul] at hDet
  have hT : IsUnit T := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hDet))
  exact hT.posDef_star_right_conjugate_iff.mp hΩ

end Hansen_METRICS.Ch16


noncomputable section

open Filter
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

private def egBilateralLag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (j : ℕ) (f : lp (fun _ : ℤ => E) 2) : lp (fun _ : ℤ => E) 2 := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  refine ⟨fun t => L (f (t-j)),memℓp_gen ?_⟩
  have hS := ((lp.memℓp f).summable hp).comp_injective
    (i := fun t : ℤ => t-(j:ℤ)) sub_left_injective
  apply (hS.mul_left (‖L‖^((2:ℝ≥0∞).toReal))).of_nonneg_of_le
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  intro t
  change ‖L (f (t-(j:ℤ)))‖ ^ (2:ℝ≥0∞).toReal ≤
    ‖L‖ ^ (2:ℝ≥0∞).toReal * ‖f (t-(j:ℤ))‖ ^ (2:ℝ≥0∞).toReal
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hp.le

private theorem egBilateralLag_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (j : ℕ) (f : lp (fun _ : ℤ => E) 2) (t : ℤ) :
    egBilateralLag L j f t = L (f (t-(j:ℤ))) := rfl

private theorem egBilateralLag_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (j : ℕ) (f : lp (fun _ : ℤ => E) 2) :
    ‖egBilateralLag L j f‖ ≤ ‖L‖ * ‖f‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (by positivity)
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),lp.norm_rpow_eq_tsum hp,← tsum_mul_left]
  have h := ((Equiv.subRight (j:ℤ)).tsum_eq (fun t : ℤ => ‖f t‖ ^ (2:ℝ≥0∞).toReal))
  have hS := ((lp.memℓp f).summable hp).comp_injective
    (i := fun t : ℤ => t-(j:ℤ)) sub_left_injective
  have hEq : (∑' t : ℤ, ‖L‖ ^ (2:ℝ≥0∞).toReal * ‖f (t-j)‖ ^ (2:ℝ≥0∞).toReal) =
      (∑' t : ℤ, ‖L‖ ^ (2:ℝ≥0∞).toReal * ‖f t‖ ^ (2:ℝ≥0∞).toReal) := by
    simp only [tsum_mul_left]
    exact congrArg (fun x => ‖L‖ ^ (2:ℝ≥0∞).toReal * x) h
  rw [← hEq]
  apply (((lp.memℓp (egBilateralLag L j f)).summable hp).tsum_le_tsum _ (hS.mul_left _))
  intro t
  rw [egBilateralLag_apply]
  change ‖L (f (t-(j:ℤ)))‖ ^ (2:ℝ≥0∞).toReal ≤
    ‖L‖ ^ (2:ℝ≥0∞).toReal * ‖f (t-(j:ℤ))‖ ^ (2:ℝ≥0∞).toReal
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hp.le

/-- ECON Theorem 16.20. A summable lag filter acts boundedly on bilateral
square-summable coefficients. The bound has no dependence on the lag order. -/
theorem engleGranger_bilateral_young_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : ℕ → E →L[ℝ] E) (hL : Summable (fun j => ‖L j‖))
    (x : lp (fun _ : ℤ => E) 2) :
    ∃ y : lp (fun _ : ℤ => E) 2,
      (∀ t : ℤ, HasSum (fun j : ℕ => L j (x (t-j))) (y t)) ∧
      ‖y‖ ≤ (∑' j : ℕ, ‖L j‖)*‖x‖ := by
  let f (j : ℕ) := egBilateralLag (L j) j x
  have hf : Summable (fun j => ‖f j‖) :=
    (hL.mul_right ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => egBilateralLag_norm (L j) j x)
  refine ⟨∑' j, f j,fun t => ?_, ?_⟩
  · let _ : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have he (u : lp (fun _ : ℤ => E) 2) : lp.evalCLM ℝ (fun _ : ℤ => E) 2 t u = u t := rfl
    have h := hf.of_norm.hasSum.mapL (lp.evalCLM ℝ (fun _ : ℤ => E) 2 t)
    simpa only [he,f,egBilateralLag_apply] using h
  · refine (norm_tsum_le_tsum_norm hf).trans ?_
    rw [← tsum_mul_right]
    exact hf.tsum_le_tsum (fun j => egBilateralLag_norm (L j) j x) (hL.mul_right _)

end Hansen_METRICS.Ch16

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A stable, summable causal matrix transfer has
a uniform lower bound as an operator on bilateral square-summable coefficient
vectors, obtained by applying the causal inverse. -/
theorem engleGranger_stable_bilateral_filter_bounded_below {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (hA : Summable (fun j => ‖A j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (A j).map Complex.ofReal)) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ x y : lp (fun _ : ℤ => EuclideanSpace ℝ (Fin m)) 2,
        (∀ t : ℤ, HasSum (fun j : ℕ => Matrix.toEuclideanCLM (𝕜:=ℝ) (A j) (x (t-j))) (y t)) →
        ‖x‖ ≤ C*‖y‖ := by
  let frob (M : Matrix (Fin m) (Fin m) ℝ) :=
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm M
  have hfrob (M : Matrix (Fin m) (Fin m) ℝ) :
      ‖M‖ ≤ frob M ∧ frob M ≤ Real.sqrt m * ‖M‖ := by
    have h := (Hansen_METRICS.AppA.result_A_23_equivalence_spectral_frobenius_norms 0 0 M).2
    refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))⟩
    have hR := M.rank_le_card_width
    rw [Fintype.card_fin] at hR
    exact_mod_cast hR
  have hAF : Summable (fun j => frob (A j)) :=
    (hA.mul_left (Real.sqrt m)).of_nonneg_of_le (fun j => (norm_nonneg _).trans (hfrob (A j)).1) (fun j => (hfrob _).2)
  obtain ⟨B,hBF,_,hInv⟩ := Ch15.stable_filter_causal_solution (H := ℝ) A hAF
    (fun z hz => (Matrix.isUnit_iff_isUnit_det _).mp (hStable z hz))
  have hB : Summable (fun j => ‖B j‖) :=
    hBF.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hfrob _).1)
  let C := ∑' j : ℕ, ‖B j‖
  refine ⟨max 1 C,le_max_left _ _,fun x y hy => ?_⟩
  obtain ⟨z,hz,hzNorm⟩ := engleGranger_bilateral_young_bound
    (fun j => Matrix.toEuclideanCLM (𝕜:=ℝ) (B j)) hB y
  have hX (t : ℤ) (i : Fin m) : ‖(x t).ofLp i‖ ≤ ‖x‖ :=
    (PiLp.norm_apply_le (x t) i).trans (lp.norm_apply_le_norm (by norm_num) x t)
  have hF (t : ℤ) (i : Fin m) :
      HasSum (fun j : ℕ => ∑ k, A j i k • (x (t-j)).ofLp k) ((y t).ofLp i) := by
    have h := (hy t).mapL (EuclideanSpace.proj (𝕜:=ℝ) i)
    change HasSum (fun j : ℕ => ((Matrix.toEuclideanCLM (𝕜:=ℝ) (A j)) (x (t-j))).ofLp i)
      ((y t).ofLp i) at h
    simpa only [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,smul_eq_mul] using h
  have hEq (t : ℤ) (i : Fin m) :
      HasSum (fun j : ℕ => ∑ k, B j i k • (y (t-j)).ofLp k) ((x t).ofLp i) :=
    hInv (fun t => (x t).ofLp) (fun t => (y t).ofLp) ⟨‖x‖,hX⟩ hF t i
  have hZ (t : ℤ) (i : Fin m) :
      HasSum (fun j : ℕ => ∑ k, B j i k • (y (t-j)).ofLp k) ((z t).ofLp i) := by
    have h := (hz t).mapL (EuclideanSpace.proj (𝕜:=ℝ) i)
    change HasSum (fun j : ℕ => ((Matrix.toEuclideanCLM (𝕜:=ℝ) (B j)) (y (t-j))).ofLp i)
      ((z t).ofLp i) at h
    simpa only [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,smul_eq_mul] using h
  have hzx : z = x := lp.ext (funext fun t => by ext i; exact (hZ t i).unique (hEq t i))
  rw [hzx] at hzNorm
  exact hzNorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Hansen_METRICS.Ch16


noncomputable section

open Filter
open scoped Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. An unconditionally convergent family of orthogonal
innovation projections has total energy equal to the sum of component energies. -/
theorem engleGranger_orthogonal_hasSum_energy {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ι → H} {x : H}
    (hOrth : Pairwise (fun i j => ⟪v i,v j⟫ = 0)) (h : HasSum v x) :
    HasSum (fun i => ‖v i‖^2) (‖x‖^2) := by
  classical
  have he (s : Finset ι) : ‖∑ i ∈ s, v i‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
    · exact real_inner_self_eq_norm_sq _
    · exact fun j _ hij => hOrth hij.symm
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖v i‖^2) atTop (𝓝 (‖x‖^2))
  simp_rw [← he]
  exact h.norm.pow 2

end Hansen_METRICS.Ch16


noncomputable section

open scoped ENNReal

namespace Hansen_METRICS.Ch16

private def egFiniteLagEmbedding (q : ℕ) : Fin q ↪ ℤ :=
  ⟨fun i => i.val,fun i j h => Fin.ext (by change (i.val:ℤ) = (j.val:ℤ) at h; exact_mod_cast h)⟩

/-- A finite coefficient vector extended by zero to the bilateral lag domain. -/
def engleGrangerFiniteLagLp {H : Type*} [NormedAddCommGroup H]
    {q : ℕ} (X : Fin q → H) : lp (fun _ : ℤ => H) 2 := by
  classical
  let ext (t : ℤ) : H := if h : 0 ≤ t ∧ t < (q:ℤ) then X ⟨t.toNat,by omega⟩ else 0
  have hSupp : Function.support ext ⊆ (Finset.univ.map (egFiniteLagEmbedding q) : Set ℤ) := by
    intro t ht
    have ht' : 0 ≤ t ∧ t < (q:ℤ) := by
      by_contra h
      exact ht (dite_eq_right h)
    refine Finset.mem_map.mpr ⟨⟨t.toNat,by omega⟩,Finset.mem_univ _,?_⟩
    exact Int.toNat_of_nonneg ht'.1
  exact ⟨ext,(memℓp_zero ((Finset.univ.map (egFiniteLagEmbedding q)).finite_toSet.subset hSupp)).of_exponent_ge
    (by norm_num : (0:ℝ≥0∞) ≤ 2)⟩

theorem engleGranger_finite_lag_lp_apply {H : Type*} [NormedAddCommGroup H]
    {q : ℕ} (X : Fin q → H) (i : Fin q) :
    engleGrangerFiniteLagLp X (i.val:ℤ) = X i := by
  change (if h : 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ) < (q:ℤ) then X ⟨(i.val:ℤ).toNat,_⟩ else 0) = _
  rw [dite_eq_left (by exact ⟨by positivity, by exact_mod_cast i.isLt⟩)]
  congr 1

theorem engleGranger_finite_lag_lp_outside {H : Type*} [NormedAddCommGroup H]
    {q : ℕ} (X : Fin q → H) (t : ℤ) (ht : t < 0 ∨ (q:ℤ) ≤ t) :
    engleGrangerFiniteLagLp X t = 0 := by
  change (if h : 0 ≤ t ∧ t < (q:ℤ) then X ⟨t.toNat,_⟩ else 0) = _
  rw [dite_eq_right (by omega)]

/-- The zero padding exactly preserves Euclidean energy. -/
theorem engleGranger_finite_lag_lp_norm_sq {H : Type*} [NormedAddCommGroup H]
    {q : ℕ} (X : Fin q → H) :
    ‖engleGrangerFiniteLagLp X‖^2 = ∑ i, ‖X i‖^2 := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp (engleGrangerFiniteLagLp X)
  have he : (2:ℝ≥0∞).toReal = 2 := by norm_num
  rw [he] at h
  simp only [Real.rpow_two] at h
  rw [h]
  rw [tsum_eq_sum (s := Finset.univ.map (egFiniteLagEmbedding q)),Finset.sum_map]
  · exact Finset.sum_congr rfl (fun i _ => by
      change ‖engleGrangerFiniteLagLp X (i.val:ℤ)‖^2 = _
      rw [engleGranger_finite_lag_lp_apply])
  · intro t ht
    have hOut : t < 0 ∨ (q:ℤ) ≤ t := by
      by_contra! hin
      exact ht (Finset.mem_map.mpr ⟨⟨t.toNat,by omega⟩,Finset.mem_univ _,Int.toNat_of_nonneg hin.1⟩)
    rw [engleGranger_finite_lag_lp_outside X t hOut,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]

end Hansen_METRICS.Ch16


noncomputable section

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A finite sum of causal filters may be regrouped
by the innovation date, leaving a finite inner sum for each date. -/
theorem engleGranger_finite_causal_expansion {H : Type*} [NormedAddCommGroup H]
    {q : ℕ} (X : Fin q → ℕ → H) (v : Fin q → H)
    (hX : ∀ i, HasSum (X i) (v i)) :
    HasSum (fun t : ℕ => ∑ i : Fin q, if (i.val ≤ t) then X i (t-i.val) else 0)
      (∑ i, v i) := by
  apply hasSum_sum
  intro i _
  let f (t : ℕ) := if i.val ≤ t then X i (t-i.val) else 0
  have h0 : (∑ t ∈ Finset.range i.val, f t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    simp only [f,ite_eq_right (not_le_of_gt (Finset.mem_range.mp ht))]
  have hTail (t : ℕ) : f (t+i.val) = X i t := by
    simp [f]
  apply (hasSum_nat_add_iff' i.val).mp
  change HasSum (fun t => f (t+i.val)) (v i-∑ t ∈ Finset.range i.val, f t)
  simpa only [h0,sub_zero,hTail] using hX i

end Hansen_METRICS.Ch16

noncomputable section

open scoped ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A bilateral causal convolution of zero-padded
finite lag coefficients has the finite triangular readout at nonnegative dates. -/
theorem engleGranger_finite_lag_filter_readout {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {q : ℕ} (X : Fin q → H) (L : ℕ → H →L[ℝ] H)
    (Y : lp (fun _ : ℤ => H) 2)
    (hY : ∀ t : ℤ, HasSum (fun j : ℕ => L j (engleGrangerFiniteLagLp X (t-j))) (Y t)) :
    (∀ t : ℕ, Y t = ∑ i : Fin q, if i.val ≤ t then L (t-i.val) (X i) else 0) ∧
      ∀ t : ℤ, t < 0 → Y t = 0 := by
  let x := engleGrangerFiniteLagLp X
  have hNeg (t : ℤ) (ht : t < 0) : Y t = 0 := by
    have hz (j : ℕ) : L j (x (t-j)) = 0 := by
      rw [engleGranger_finite_lag_lp_outside X (t-j) (Or.inl (by omega)),map_zero]
    have h := hY t
    change HasSum (fun j : ℕ => L j (x (t-j))) (Y t) at h
    simp only [hz] at h
    exact h.unique hasSum_zero
  refine ⟨fun t => ?_,hNeg⟩
  let k (i : ℕ) := if i ≤ t then L (t-i) (x i) else 0
  have hSum : (∑' j : ℕ, L j (x ((t:ℤ)-j))) =
      ∑ j ∈ Finset.range (t+1), L j (x ((t:ℤ)-j)) := by
    apply tsum_eq_sum
    intro j hj
    have h : t < j := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj
    rw [engleGranger_finite_lag_lp_outside X ((t:ℤ)-j) (Or.inl (by omega)),map_zero]
  have hSum₁ : (∑' i : ℕ, k i) = ∑ i ∈ Finset.range (t+1), k i := by
    apply tsum_eq_sum
    intro i hi
    have hi' : ¬i ≤ t := by simp only [Finset.mem_range] at hi; omega
    simp only [k,ite_eq_right hi']
  have hSum₂ : (∑' i : ℕ, k i) = ∑ i ∈ Finset.range q, k i := by
    apply tsum_eq_sum
    intro i hi
    have hh : q ≤ i := by simpa only [Finset.mem_range,not_lt] using hi
    have hz : x (i:ℤ) = 0 := engleGranger_finite_lag_lp_outside X i (Or.inr (by exact_mod_cast hh))
    simp only [k,hz,map_zero,ite_self]
  calc
    _ = ∑' j : ℕ, L j (x ((t:ℤ)-j)) := (hY t).tsum_eq.symm
    _ = _ := hSum
    _ = ∑ i ∈ Finset.range (t+1), k i := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      change L (t+1-1-i) (x ((t:ℤ)-(t+1-1-i:ℕ))) = k i
      rw [Nat.add_sub_cancel,show (t:ℤ)-(t-i:ℕ) = i by omega]
      simp only [k,ite_eq_left hi']
    _ = ∑ i ∈ Finset.range q, k i := hSum₁.symm.trans hSum₂
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range k]
      apply Finset.sum_congr rfl
      intro i _
      simp only [k,x,engleGranger_finite_lag_lp_apply]

end Hansen_METRICS.Ch16


noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- Scalar L² projection of a vector innovation onto a deterministic coefficient. -/
def engleGrangerInnovationProjection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : TimeSeriesL2 P m →L[ℝ] Lp ℝ 2 P :=
  (innerSL ℝ z).compLpL 2 P

theorem engleGranger_innovation_projection_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (U V : TimeSeriesL2 P m) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪engleGrangerInnovationProjection x U, engleGrangerInnovationProjection y V⟫ =
      x.ofLp ⬝ᵥ (innovationCrossMoment U V *ᵥ y.ofLp) := by
  rw [MeasureTheory.L2.inner_def]
  have hU (i : Fin m) : MemLp (fun ω => (U ω).ofLp i) 2 P :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).comp_memLp' (Lp.memLp U)
  have hV (i : Fin m) : MemLp (fun ω => (V ω).ofLp i) 2 P :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).comp_memLp' (Lp.memLp V)
  let F (i j : Fin m) (ω : Ω) := (x.ofLp i*y.ofLp j)*((U ω).ofLp i*(V ω).ofLp j)
  have hF (i j : Fin m) : Integrable (F i j) P := by
    have hProd : Integrable (fun ω => (U ω).ofLp i*(V ω).ofLp j) P :=
      (hU i).integrable_mul (hV j)
    exact hProd.const_mul _
  calc
    _ = ∫ ω, ∑ i, ∑ j, F i j ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ x) U,
        ContinuousLinearMap.coeFn_compLpL (innerSL ℝ y) V] with ω hUw hVw
      change ⟪(engleGrangerInnovationProjection x U) ω, (engleGrangerInnovationProjection y V) ω⟫ = _
      rw [engleGrangerInnovationProjection,engleGrangerInnovationProjection,hUw,hVw]
      rw [Real.inner_apply]
      change ⟪x,U ω⟫ * ⟪y,V ω⟫ = _
      simp only [PiLp.inner_apply,Real.inner_apply]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      unfold F
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, ∫ ω, F i j ω ∂P := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hF i j)
    _ = _ := by
      simp only [F,integral_const_mul,dotProduct,Matrix.mulVec,innovationCrossMoment,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem engleGranger_innovation_projection_woldApply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (U : TimeSeriesL2 P m) (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    engleGrangerInnovationProjection x (woldApply A U) =
      engleGrangerInnovationProjection (Matrix.toEuclideanCLM (𝕜:=ℝ) Aᵀ x) U := by
  apply Lp.ext
  let L := Matrix.toEuclideanCLM (𝕜:=ℝ) A
  have hA : Matrix.toEuclideanCLM (𝕜:=ℝ) Aᵀ = L.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact map_star (Matrix.toEuclideanCLM (𝕜:=ℝ)) A
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ x) (woldApply A U),
    L.coeFn_compLp U,ContinuousLinearMap.coeFn_compLpL (innerSL ℝ (Matrix.toEuclideanCLM (𝕜:=ℝ) Aᵀ x)) U]
    with ω h₁ h₂ h₃
  change woldApply A U ω = L (U ω) at h₂
  rw [engleGrangerInnovationProjection,engleGrangerInnovationProjection,h₁,h₂,h₃,hA]
  exact (L.adjoint_inner_left (U ω) x).symm

/-- ECON Theorem 16.20. Orthogonality and the common innovation Gram
transfer to projected innovations with arbitrary deterministic directions. -/
theorem engleGranger_wold_projection_energy_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {U E : ℤ → TimeSeriesL2 P m} {θ : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hW : Assumption16_1 U E θ) (b : ℤ → EuclideanSpace ℝ (Fin m)) :
    (Pairwise (fun s t : ℤ => ⟪engleGrangerInnovationProjection (b s) (E s),
      engleGrangerInnovationProjection (b t) (E t)⟫ = 0)) ∧
    (∀ t : ℤ, ‖engleGrangerInnovationProjection (b t) (E t)‖^2 =
      (b t).ofLp ⬝ᵥ (innovationCrossMoment (E 0) (E 0) *ᵥ (b t).ofLp)) := by
  constructor
  · intro s t hst
    rw [engleGranger_innovation_projection_inner,hW.white_noise,ite_eq_right hst,Matrix.zero_mulVec,dotProduct_zero]
  · intro t
    rw [← real_inner_self_eq_norm_sq,engleGranger_innovation_projection_inner,hW.white_noise,ite_eq_left rfl]

end Hansen_METRICS.Ch16

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch16

private theorem egRealInner_direction {m : ℕ} (c : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 c,x⟫ = engleGrangerDirection c x := by
  simp only [PiLp.inner_apply,Real.inner_apply,engleGrangerDirection]

private theorem egDirection_lag_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : VectorSeries Ω m} {U : ℤ → TimeSeriesL2 P m}
    (hU : ∀ t, U t =ᵐ[P] u t) (c : Fin m → ℝ) (di dj : ℝ) (s t : ℤ) :
    ⟪engleGrangerInnovationProjection (di • WithLp.toLp 2 c) (U s),
      engleGrangerInnovationProjection (dj • WithLp.toLp 2 c) (U t)⟫ =
      (di*dj)*(∫ ω, engleGrangerDirection c (u s ω)*engleGrangerDirection c (u t ω) ∂P) := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  let L₁ := innerSL ℝ (di • WithLp.toLp 2 c)
  let L₂ := innerSL ℝ (dj • WithLp.toLp 2 c)
  filter_upwards [hU s,hU t,ContinuousLinearMap.coeFn_compLpL L₁ (U s),
    ContinuousLinearMap.coeFn_compLpL L₂ (U t)] with ω h₁ h₂ h₃ h₄
  change ⟪L₁.compLpL 2 P (U s) ω,L₂.compLpL 2 P (U t) ω⟫ = _
  rw [h₃,h₄,h₁,h₂,Real.inner_apply]
  change ⟪di • WithLp.toLp 2 c,u s ω⟫*⟪dj • WithLp.toLp 2 c,u t ω⟫ = _
  rw [real_inner_smul_left,real_inner_smul_left,egRealInner_direction,egRealInner_direction]
  ring

private theorem egDirection_autocov_readout {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : VectorSeries Ω m} (hu : ∀ t, Measurable (u t)) (hS : Ch14.StrictlyStationary P u)
    (c : Fin m → ℝ) (s t : ℤ) :
    (∫ ω, engleGrangerDirection c (u s ω)*engleGrangerDirection c (u t ω) ∂P) =
      ∫ ω, engleGrangerDirection c (u 0 ω)*engleGrangerDirection c (u ((t-s).natAbs:ℤ) ω) ∂P := by
  have hm : Measurable (engleGrangerDirection c) := by
    rw [← funext (egRealInner_direction c)]
    exact (innerSL ℝ (WithLp.toLp 2 c)).continuous.measurable
  let F := fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
    engleGrangerDirection c z.1 * engleGrangerDirection c z.2
  have hF : Measurable F := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  by_cases h : s ≤ t
  · have hShift := Ch14.NeweyWestAux.integral_pair_shift hu hS hF s t (-s)
    have ht : ((t-s).natAbs:ℤ) = t-s := by omega
    simpa only [F,add_neg_cancel,← sub_eq_add_neg,ht] using hShift.symm
  · have hShift := Ch14.NeweyWestAux.integral_pair_shift hu hS hF t s (-t)
    have ht : ((t-s).natAbs:ℤ) = s-t := by omega
    simpa only [F,add_neg_cancel,← sub_eq_add_neg,ht,mul_comm (engleGrangerDirection c (u t _))] using hShift.symm

/-- ECON Theorem 16.20. The population scalar lag Gram quadratic form
equals the L² energy of the finite linear combination of Wold differences. -/
theorem engleGranger_population_lag_gram_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {u : VectorSeries Ω m} {U : ℤ → TimeSeriesL2 P m}
    (hu : ∀ t, Measurable (u t)) (hS : Ch14.StrictlyStationary P u)
    (hU : ∀ t, U t =ᵐ[P] u t) (c : Fin m → ℝ) (d : Fin q → ℝ) :
    let X := fun i : Fin q => engleGrangerInnovationProjection (d i • WithLp.toLp 2 c) (U (-(i.val:ℤ)))
    d ⬝ᵥ (engleGrangerDirectionPopulationGram P u q c *ᵥ d) = ‖∑ i, X i‖^2 := by
  intro X
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold X
  rw [egDirection_lag_inner hU c,egDirection_autocov_readout hu hS c]
  have ht : (-(j.val:ℤ) - -(i.val:ℤ)).natAbs = ((i.val:ℤ)-j.val).natAbs := by
    congr 1
    ring
  rw [ht]
  change d i * ((∫ ω, engleGrangerDirection c (u 0 ω)*engleGrangerDirection c (u _ ω) ∂P)*d j) = _
  ring

end Hansen_METRICS.Ch16


noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- A real positive definite matrix has a positive lower quadratic bound. -/
theorem engleGranger_posDef_quadratic_lower {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) :
    ∃ a > 0, ∀ z : EuclideanSpace ℝ (Fin m), a*‖z‖^2 ≤ z.ofLp ⬝ᵥ (S*ᵥ z.ofLp) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1,zero_lt_one,fun z => ?_⟩
    have hz : z = 0 := Subsingleton.elim _ _
    simp [hz]
  · let A := Matrix.toEuclideanCLM (𝕜:=ℝ) S
    let f (z : EuclideanSpace ℝ (Fin m)) := ⟪z,A z⟫
    let sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
    have hcont : Continuous f := continuous_id.inner A.continuous
    have hne : sphere.Nonempty := ⟨EuclideanSpace.single ⟨0,hm⟩ 1,by simp [sphere]⟩
    obtain ⟨w,hw,hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont.continuousOn
    have hwNorm : ‖w‖ = 1 := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using hw
    have hwNZ : w.ofLp ≠ 0 := by
      intro h
      have hz : w = 0 := WithLp.ofLp_injective 2 h
      rw [hz,norm_zero] at hwNorm
      norm_num at hwNorm
    have hPos : 0 < f w := by
      simpa only [f,A,Matrix.inner_toEuclideanCLM,star_trivial] using hS.dotProduct_mulVec_pos hwNZ
    refine ⟨f w,hPos,fun z => ?_⟩
    rw [← Matrix.inner_toEuclideanCLM]
    change f w * ‖z‖^2 ≤ f z
    by_cases hz : z = 0
    · simp [hz,f]
    have hn := norm_pos_iff.2 hz
    let v := ‖z‖⁻¹ • z
    have hv : v ∈ sphere := by simp [sphere,v,norm_smul,inv_mul_cancel₀ hn.ne']
    have hm := (isMinOn_iff.1 hmin) _ hv
    have hscale : f v = (‖z‖^2)⁻¹*f z := by
      dsimp [f,v]
      rw [map_smul,real_inner_smul_left,real_inner_smul_right,← inv_pow]
      ring
    rw [hscale] at hm
    calc
      _ ≤ (‖z‖^2)⁻¹*f z*‖z‖^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = _ := by field_simp

/-- The inverse operator norm of a symmetric coercive matrix is bounded
by the reciprocal of its lower quadratic bound, uniformly in dimension. -/
theorem engleGranger_gram_inverse_bound_of_coercive {q : ℕ} {G : Matrix (Fin q) (Fin q) ℝ}
    (hG : G.IsHermitian) {a : ℝ} (ha : 0 < a)
    (hQ : ∀ z : EuclideanSpace ℝ (Fin q), a*‖z‖^2 ≤ z.ofLp ⬝ᵥ (G*ᵥ z.ofLp)) :
    IsUnit G.det ∧ ‖G⁻¹‖ ≤ a⁻¹ := by
  have hP : G.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hG
    intro d hd
    let z := WithLp.toLp 2 d
    have hz : z ≠ 0 := fun h => hd (WithLp.toLp_injective 2 h)
    have h := (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hz))).trans_le (hQ z)
    simpa only [z,WithLp.ofLp_toLp,star_trivial] using h
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  refine ⟨hdet,?_⟩
  let A := Matrix.toEuclideanCLM (𝕜:=ℝ) G
  let B := Matrix.toEuclideanCLM (𝕜:=ℝ) G⁻¹
  have hLo (z : EuclideanSpace ℝ (Fin q)) : a*‖z‖ ≤ ‖A z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    have hNorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    apply (mul_le_mul_iff_of_pos_left hNorm).mp
    calc
      ‖z‖*(a*‖z‖) = a*‖z‖^2 := by ring
      _ ≤ z.ofLp ⬝ᵥ (G*ᵥ z.ofLp) := hQ z
      _ = ⟪z,A z⟫ := (Matrix.inner_toEuclideanCLM G z z).symm
      _ ≤ ‖z‖*‖A z‖ := real_inner_le_norm _ _
  have hAB : A*B = 1 := by
    change Matrix.toEuclideanCLM (𝕜:=ℝ) G * Matrix.toEuclideanCLM (𝕜:=ℝ) G⁻¹ = _
    rw [← map_mul,Matrix.mul_nonsing_inv _ hdet,map_one]
  change ‖B‖ ≤ a⁻¹
  apply B.opNorm_le_bound (inv_nonneg.mpr ha.le)
  intro z
  have hb := hLo (B z)
  have hz : A (B z) = z := DFunLike.congr_fun hAB z
  rw [hz] at hb
  exact (le_inv_mul_iff₀ ha).2 hb

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

private theorem egNormLp_sq {H : Type*} [NormedAddCommGroup H] (f : lp (fun _ : ℤ => H) 2) :
    ‖f‖^2 = ∑' t : ℤ, ‖f t‖^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

private theorem egNormLp_sq_of_causal {H : Type*} [NormedAddCommGroup H]
    (f : lp (fun _ : ℤ => H) 2) (hC : ∀ t : ℤ, t < 0 → f t = 0) :
    ‖f‖^2 = ∑' t : ℕ, ‖f t‖^2 := by
  rw [egNormLp_sq]
  let ff (t : ℤ) := ‖f t‖^2
  let e := Equiv.ofInjective (fun n : ℕ => (n:ℤ)) Int.ofNat_injective
  have hk : Function.support ff ⊆ Set.range (fun n : ℕ => (n:ℤ)) := by
    intro t ht
    have h : 0 ≤ t := by
      by_contra! h
      exact ht (by simp [ff,hC _ h])
    exact ⟨t.toNat,Int.toNat_of_nonneg h⟩
  calc
    _ = ∑' t : Set.range (fun n : ℕ => (n:ℤ)), ff t :=
      (tsum_subtype_eq_of_support_subset hk).symm
    _ = _ := (e.tsum_eq (fun t => ff t)).symm

private def egProjectDirection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (U : TimeSeriesL2 P m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] Lp ℝ 2 P :=
  ((innerSL ℝ).compLpL₂ 2 P).flip U

private theorem egProjectDirection_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (U : TimeSeriesL2 P m) (v : EuclideanSpace ℝ (Fin m)) :
    egProjectDirection U v = engleGrangerInnovationProjection v U := rfl

private theorem egSummable_norm_unweighted {m : ℕ}
    (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖)) : Summable (fun j => ‖θ j‖) :=
  hAbs.of_nonneg_of_le (fun j => norm_nonneg (θ j)) (fun _ =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.20. Stable Wold dynamics give a common finite
projected covariance lower bound over all lag orders and residual directions. -/
theorem engleGranger_wold_lag_gram_coercive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω (m+1))
    (U E : ℤ → TimeSeriesL2 P (m+1)) (θ : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hu : ∀ t, Measurable (u t)) (hS : Ch14.StrictlyStationary P u)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (θ j).map Complex.ofReal))
    (hΩ : (seriesLongRunCovariance P u).PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ q (c : Fin (m+1) → ℝ), c 0 = 1 →
      let G := engleGrangerDirectionPopulationGram P u q c
      G.IsHermitian ∧ ∀ v : EuclideanSpace ℝ (Fin q), a*‖v‖^2 ≤ v.ofLp ⬝ᵥ (G*ᵥ v.ofLp) := by
  have hθ := egSummable_norm_unweighted θ hAbs
  let S := innovationCrossMoment (E 0) (E 0)
  have hSpd : S.PosDef := engleGranger_wold_innovation_posDef u U E θ hW hU hAbs hΩ
  obtain ⟨ell,hell,hSlo⟩ := engleGranger_posDef_quadratic_lower hSpd
  let L (j : ℕ) := Matrix.toEuclideanCLM (𝕜:=ℝ) (θ j)ᵀ
  have hθT : Summable (fun j => ‖(θ j)ᵀ‖) := by
    refine hθ.congr fun j => ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]
  have hStableT (z : ℂ) (hz : ‖z‖ ≤ 1) :
      IsUnit (∑' j : ℕ, z^j • ((θ j)ᵀ).map Complex.ofReal) := by
    have hT := hStable z hz
    have he : (∑' j : ℕ, z^j • ((θ j)ᵀ).map Complex.ofReal) =
        (∑' j : ℕ, z^j • (θ j).map Complex.ofReal)ᵀ := by
      rw [Matrix.transpose_tsum]
      apply tsum_congr
      intro j
      ext i k
      rfl
    rw [he,Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hT
  obtain ⟨D,hD,hInv⟩ := engleGranger_stable_bilateral_filter_bounded_below
    (fun j => (θ j)ᵀ) hθT hStableT
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let a := ell/D^2
  have ha : 0 < a := div_pos hell (sq_pos_of_pos hD0)
  refine ⟨a,ha,fun q c hc => ?_⟩
  let G := engleGrangerDirectionPopulationGram P u q c
  have hSym : G.IsHermitian := by
    change Gᴴ = G
    ext i j
    have he : ((j.val:ℤ)-i.val).natAbs = ((i.val:ℤ)-j.val).natAbs := by
      rw [show (j.val:ℤ)-i.val = -((i.val:ℤ)-j.val) by ring,Int.natAbs_neg]
    simp only [Matrix.conjTranspose_apply,star_trivial,G,engleGrangerDirectionPopulationGram,he]
  refine ⟨hSym,?_⟩
  intro d
  let v := WithLp.toLp 2 c
  have hv : 1 ≤ ‖v‖ := by
    have h := PiLp.norm_apply_le v (0:Fin (m+1))
    simpa only [v,WithLp.ofLp_toLp,hc,norm_one] using h
  let x := engleGrangerFiniteLagLp (fun i : Fin q => d.ofLp i • v)
  obtain ⟨y,hy,_⟩ := engleGranger_bilateral_young_bound L hθT x
  have hxy : ‖x‖ ≤ D*‖y‖ := hInv x y hy
  obtain ⟨hyNat,hyNeg⟩ := engleGranger_finite_lag_filter_readout (fun i : Fin q => d.ofLp i • v) L y hy
  let R (i : Fin q) := engleGrangerInnovationProjection (d.ofLp i • v) (U (-(i.val:ℤ)))
  let F (i : Fin q) (j : ℕ) :=
    engleGrangerInnovationProjection (L j (d.ofLp i • v)) (E (-(i.val:ℤ)-j))
  have hF (i : Fin q) : HasSum (F i) (R i) := by
    have h := (hW.wold_representation (-(i.val:ℤ))).mapL (engleGrangerInnovationProjection (d.ofLp i • v))
    simpa only [engleGranger_innovation_projection_woldApply,F,L,R] using h
  let Z (t : ℕ) := engleGrangerInnovationProjection (y t) (E (-(t:ℤ)))
  have hz (t : ℕ) :
      (∑ i : Fin q, if i.val ≤ t then F i (t-i.val) else 0) = Z t := by
    unfold Z
    rw [hyNat t]
    change _ = egProjectDirection (E (-(t:ℤ))) (∑ i : Fin q, if i.val ≤ t then L (t-i.val) (d.ofLp i • v) else 0)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ t
    · rw [ite_eq_left hi,ite_eq_left hi,egProjectDirection_apply]
      change engleGrangerInnovationProjection (L (t-i.val) (d.ofLp i • v))
        (E (-(i.val:ℤ)-(t-i.val:ℕ))) = _
      rw [show -(i.val:ℤ)-(t-i.val:ℕ) = -(t:ℤ) by omega]
    · rw [ite_eq_right hi,ite_eq_right hi,map_zero]
  have hZ : HasSum Z (∑ i, R i) := by
    have h := engleGranger_finite_causal_expansion F R hF
    simpa only [hz] using h
  have haZ : Pairwise (fun t s : ℕ => ⟪Z t,Z s⟫ = 0) := by
    intro t s hts
    have hi : -(t:ℤ) ≠ -(s:ℤ) := by
      intro he
      apply hts
      omega
    have he := engleGranger_innovation_projection_inner (E (-(t:ℤ))) (E (-(s:ℤ))) (y t) (y s)
    rw [hW.white_noise,ite_eq_right hi,Matrix.zero_mulVec,dotProduct_zero] at he
    exact he
  have hEnergy := engleGranger_orthogonal_hasSum_energy haZ hZ
  have hZlo (t : ℕ) : ell*‖y t‖^2 ≤ ‖Z t‖^2 := by
    have he := engleGranger_innovation_projection_inner (E (-(t:ℤ))) (E (-(t:ℤ))) (y t) (y t)
    rw [hW.white_noise,ite_eq_left rfl] at he
    calc
      _ ≤ (y t).ofLp ⬝ᵥ (S*ᵥ (y t).ofLp) := hSlo _
      _ = ⟪Z t,Z t⟫ := he.symm
      _ = _ := real_inner_self_eq_norm_sq _
  have hYlo : ell*‖y‖^2 ≤ ‖∑ i, R i‖^2 := by
    rw [egNormLp_sq_of_causal y hyNeg,← tsum_mul_left,← hEnergy.tsum_eq]
    have hly := ((lp.memℓp y).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)).comp_injective Int.ofNat_injective
    have hy2 : Summable (fun t : ℕ => ‖y t‖^2) := by
      simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hly
      exact hly
    exact (hy2.mul_left ell).tsum_le_tsum hZlo hEnergy.summable
  have hXd : ‖d‖^2 ≤ ‖x‖^2 := by
    rw [engleGranger_finite_lag_lp_norm_sq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hv,sq_nonneg (‖v‖-1)])
  have hSq : ‖x‖^2 ≤ D^2*‖y‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hxy 2
  have hRes := engleGranger_population_lag_gram_energy hu hS hU c d.ofLp
  change _ ≤ d.ofLp ⬝ᵥ (G*ᵥ d.ofLp)
  rw [hRes]
  calc
    a*‖d‖^2 ≤ a * (D^2*‖y‖^2) := mul_le_mul_of_nonneg_left (hXd.trans hSq) ha.le
    _ = ell*‖y‖^2 := by dsimp [a]; field_simp [hD0.ne']
    _ ≤ _ := hYlo

/-- ECON Theorem 16.20. The scalar population lag Gram in any direction
with normalized outcome coefficient has a dimension-free inverse bound
under the original stable Wold assumptions. -/
theorem engleGranger_wold_lag_gram_inverse_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω (m+1))
    (U E : ℤ → TimeSeriesL2 P (m+1)) (θ : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hu : ∀ t, Measurable (u t)) (hS : Ch14.StrictlyStationary P u)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (θ j).map Complex.ofReal))
    (hΩ : (seriesLongRunCovariance P u).PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ q (c : Fin (m+1) → ℝ), c 0 = 1 →
      let G := engleGrangerDirectionPopulationGram P u q c
      IsUnit G.det ∧ ‖G⁻¹‖ ≤ C := by
  obtain ⟨a,ha,hq⟩ := engleGranger_wold_lag_gram_coercive u U E θ hW hU hu hS hAbs hStable hΩ
  refine ⟨a⁻¹,inv_pos.mpr ha,fun q c hc => ?_⟩
  exact engleGranger_gram_inverse_bound_of_coercive (hq q c hc).1 ha (hq q c hc).2

end Hansen_METRICS.Ch16
