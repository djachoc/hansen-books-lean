import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch02.LinearProjectionAndCIA
import Hansen_METRICS.Ch16.GrangerVECMRecurrence
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Identification of the stationary VECM Gram from the newest innovation. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private def johansenStateDot {m : ℕ} (a : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  ∑ i, a i • EuclideanSpace.proj (𝕜 := ℝ) i

private theorem johansenStateDot_apply {m : ℕ} (a : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    johansenStateDot a v = v.ofLp ⬝ᵥ a := by
  simp only [johansenStateDot,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

private theorem johansenStateDot_add {m : ℕ} (a b : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    johansenStateDot (a+b) v = johansenStateDot a v + johansenStateDot b v := by
  simp only [johansenStateDot_apply,dotProduct,Pi.add_apply,mul_add,sum_add_distrib]

private theorem johansenStateDot_neg {m : ℕ} (a : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    johansenStateDot (-a) v = -johansenStateDot a v := by
  simp only [johansenStateDot_apply,dotProduct,Pi.neg_apply,mul_neg,sum_neg_distrib]

private theorem johansen_current_shock_coefficient_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e W R : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef) (a : Fin m → ℝ) (t : ℤ)
    (hW : W t =ᵐ[P] fun ω => e t ω + R t ω)
    (hR : AEStronglyMeasurable[F (t-1)] (R t) P)
    (H : Ω → ℝ) (hH : AEStronglyMeasurable[F (t-1)] H P)
    (hLin : ∀ᵐ ω ∂P, johansenStateDot a (W t ω) + H ω = 0) : a = 0 := by
  let L := johansenStateDot a
  let u (ω : Ω) := L (e t ω)
  have he : u =ᵐ[P] fun ω => -(L (R t ω) + H ω) := by
    filter_upwards [hW,hLin] with ω hw hh
    change W t ω = e t ω + R t ω at hw
    rw [hw,map_add] at hh
    change L (e t ω) = _
    linarith only [hh]
  have huA := ((L.continuous.comp_aestronglyMeasurable hR).add hH).neg.congr he.symm
  have huI := (L.comp_memLp' (hM.square_integrable t)).integrable (by norm_num)
  have huCE : P[u | F (t-1)] =ᵐ[P] 0 := by
    refine ((L.comp_condExp_comm (m := F (t-1))
      ((hM.square_integrable t).integrable (by norm_num))).symm).trans ?_
    filter_upwards [hM.zero_conditional_mean t] with ω hw
    change L (P[e t | F (t-1)] ω) = 0
    rw [hw,Pi.zero_apply,map_zero]
  have hz := (condExp_of_aestronglyMeasurable' (F.le (t-1)) huA huI).symm.trans huCE
  by_contra hne
  have hQuad := (Ch02.gramMatrix_posSemidef
    (μ := P) (X := fun ω => (e t ω).ofLp)
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hM.square_integrable t))).2.1 a
  have hC : Ch02.gramMatrix P (fun ω => (e t ω).ofLp) = seriesLagCovariance P e 0 := by
    unfold Ch02.gramMatrix
    rw [← adf_lagZeroCovariance_shift hM t]
    ext i j
    change (∫ ω, (e t ω).ofLp i * (e t ω).ofLp j ∂P) =
      ∫ ω, (e (0+t) ω).ofLp i * (e (-0+t) ω).ofLp j ∂P
    simp only [zero_add,neg_zero]
  rw [hC] at hQuad
  have hZero : (∫ ω, ((e t ω).ofLp ⬝ᵥ a)^2 ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with ω hw
    change johansenStateDot a (e t ω) = 0 at hw
    simp only [← johansenStateDot_apply,hw,zero_pow (by norm_num : (2 : ℕ) ≠ 0),Pi.zero_apply]
  have hp := hCov.dotProduct_mulVec_pos hne
  rw [star_trivial,hQuad,hZero] at hp
  exact (lt_irrefl (0:ℝ)) hp

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. A stationary cointegrating level, its lagged differences, and an
intercept have no nonzero linear relation when the current innovation
has positive definite covariance. -/
theorem johansen_stationary_lags_linear_independent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e W R : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (hW : ∀ t, StronglyMeasurable[F t] (W t))
    (hRec : ∀ t, W t =ᵐ[P] fun ω => e t ω + R t ω)
    (hR : ∀ t, AEStronglyMeasurable[F (t-1)] (R t) P)
    (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hB : ∀ v : EuclideanSpace ℝ (Fin m),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M v).ofLp ⬝ᵥ b = v.ofLp ⬝ᵥ b)
    (c : ℝ) (p : ℕ) (t : ℤ) (a : Fin p → Fin m → ℝ)
    (hLin : ∀ᵐ ω ∂P, (W t ω).ofLp ⬝ᵥ b +
      (∑ j : Fin p, (W (t-j.val) ω - Matrix.toEuclideanCLM (𝕜 := ℝ) M
          (W (t-j.val-1) ω)).ofLp ⬝ᵥ a j) + c = 0) :
    b = 0 ∧ a = 0 ∧ c = 0 := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let D (s : ℤ) (ω : Ω) := W s ω - L (W (s-1) ω)
  change ∀ᵐ ω ∂P, (W t ω).ofLp ⬝ᵥ b + (∑ j : Fin p, (D (t-j.val) ω).ofLp ⬝ᵥ a j) + c = 0 at hLin
  have hD (s : ℤ) : StronglyMeasurable[F s] (D s) :=
    (hW s).sub (L.continuous.comp_stronglyMeasurable
      ((hW (s-1)).mono (F.mono (by omega))))
  induction p generalizing t with
  | zero =>
    have h := johansen_current_shock_coefficient_zero hM hCov b t (hRec t) (hR t)
      (fun _ => c) aestronglyMeasurable_const (hLin.mono fun ω hw => by
        simpa only [johansenStateDot_apply,Fin.sum_univ_zero,add_zero] using hw)
    refine ⟨h,Subsingleton.elim _ _,?_⟩
    obtain ⟨ω,hw⟩ := hLin.exists
    simpa only [h, dotProduct_zero,Fin.sum_univ_zero,add_zero,zero_add] using hw
  | succ p ih =>
    let old (ω : Ω) :=
      -(johansenStateDot (a 0) (L (W (t-1) ω))) +
        (∑ j : Fin p, johansenStateDot (a j.succ) (D (t-j.succ.val) ω)) + c
    have hOld : StronglyMeasurable[F (t-1)] old := by
      have hBase : StronglyMeasurable[F (t-1)]
          (fun ω => -(johansenStateDot (a 0) (L (W (t-1) ω)))) :=
        ((johansenStateDot (a 0)).continuous.comp_stronglyMeasurable
          (L.continuous.comp_stronglyMeasurable (hW (t-1)))).neg
      have hTail : StronglyMeasurable[F (t-1)]
          (fun ω => ∑ j : Fin p, johansenStateDot (a j.succ) (D (t-j.succ.val) ω)) :=
        Finset.stronglyMeasurable_fun_sum _ fun j _ =>
          (johansenStateDot (a j.succ)).continuous.comp_stronglyMeasurable
            ((hD (t-j.succ.val)).mono (F.mono (by simp only [Fin.val_succ,Nat.cast_succ]; omega)))
      exact (hBase.add hTail).add stronglyMeasurable_const
    have hLin' : ∀ᵐ ω ∂P, johansenStateDot (b+a 0) (W t ω) + old ω = 0 := by
      filter_upwards [hLin] with ω hw
      simp only [Fin.sum_univ_succ,Fin.val_zero,Nat.cast_zero,sub_zero,
        ← johansenStateDot_apply] at hw
      change johansenStateDot b (W t ω) +
        (johansenStateDot (a 0) (W t ω-L (W (t-1) ω)) +
          ∑ j : Fin p, johansenStateDot (a j.succ) (D (t-j.succ.val) ω)) + c = 0 at hw
      rw [map_sub] at hw
      simp only [johansenStateDot_add,old]
      linarith only [hw]
    have h0 := johansen_current_shock_coefficient_zero hM hCov (b+a 0) t (hRec t) (hR t)
      old hOld.aestronglyMeasurable hLin'
    have ha₀ : a 0 = -b := eq_neg_of_add_eq_zero_right h0
    have hOld' : ∀ᵐ ω ∂P, (W (t-1) ω).ofLp ⬝ᵥ b +
      (∑ j : Fin p, (D (t-1-j.val) ω).ofLp ⬝ᵥ a j.succ) + c = 0 := by
      filter_upwards [hLin'] with ω hw
      have hAge (j : Fin p) : t-(j.succ.val:ℤ) = t-1-j.val := by simp only [Fin.val_succ,Nat.cast_succ]; omega
      rw [h0] at hw
      simp only [old,ha₀,hAge,johansenStateDot_neg,neg_neg] at hw
      simpa only [johansenStateDot_apply,dotProduct_zero,zero_add,L,hB] using hw
    obtain ⟨hb,ha,hc⟩ := ih (t-1) (fun j => a j.succ) hOld'
    refine ⟨hb,?_,hc⟩
    funext j
    refine Fin.cases ?_ (fun j => congrFun ha j) j
    change a 0 = (0 : Fin m → ℝ)
    simpa only [hb,neg_zero] using ha₀

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. The Gram of the stationary cointegrating coordinates, finitely many lagged
differences, and an intercept is positive definite. -/
theorem johansen_stationary_augmented_gram_posDef {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} {e W R : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (hW : ∀ t, StronglyMeasurable[F t] (W t))
    (hW₂ : ∀ t, MemLp (W t) 2 P)
    (hRec : ∀ t, W t =ᵐ[P] fun ω => e t ω + R t ω)
    (hR : ∀ t, AEStronglyMeasurable[F (t-1)] (R t) P)
    (B : Matrix (Fin m) (Fin r) ℝ) (hB : B.rank = r) (t : ℤ) :
    let M := grangerProjection B
    let D (s : ℤ) (ω : Ω) := W s ω - Matrix.toEuclideanCLM (𝕜 := ℝ) M (W (s-1) ω)
    let X (ω : Ω) : Fin r ⊕ (Fin p × Fin m) ⊕ Unit → ℝ :=
      Sum.elim (fun i => (Bᵀ *ᵥ (W t ω).ofLp) i)
        (Sum.elim (fun j => (D (t-j.1.val) ω).ofLp j.2) (fun _ => 1))
    (Ch02.gramMatrix P X).PosDef := by
  intro M D X
  have hD (s : ℤ) : MemLp (D s) 2 P :=
    (hW₂ s).sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp_memLp' (hW₂ (s-1)))
  have hX₂ (i : Fin r ⊕ (Fin p × Fin m) ⊕ Unit) : MemLp (fun ω => X ω i) 2 P := by
    rcases i with i | (j|k)
    · simp only [X,Sum.elim_inl,Matrix.mulVec,dotProduct]
      exact memLp_finsetSum _ fun l _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' (hW₂ t)).const_mul _
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j.2).comp_memLp' (hD (t-j.1.val))
    · exact memLp_const _
  obtain ⟨_,hQuad,hPSD⟩ := Ch02.gramMatrix_posSemidef hX₂
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian
  intro e₀ he₀
  rw [star_trivial,hQuad]
  by_contra! hNeg
  have hZero : ∫ ω, (X ω ⬝ᵥ e₀)^2 ∂P = 0 :=
    le_antisymm hNeg (integral_nonneg fun _ => sq_nonneg _)
  have hE₂ : MemLp (fun ω => X ω ⬝ᵥ e₀) 2 P :=
    memLp_finsetSum _ fun i _ => (hX₂ i).mul_const _
  let b (j : Fin r) := e₀ (Sum.inl j)
  let a (j : Fin p) (l : Fin m) := e₀ (Sum.inr (Sum.inl (j,l)))
  let c := e₀ (Sum.inr (Sum.inr ()))
  have hDot (x : Fin m → ℝ) : (Bᵀ *ᵥ x) ⬝ᵥ b = x ⬝ᵥ (B*ᵥ b) := by
    rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec]
  have hInv (v : EuclideanSpace ℝ (Fin m)) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M v).ofLp ⬝ᵥ (B*ᵥ b) =
        v.ofLp ⬝ᵥ (B*ᵥ b) := by
    rw [← hDot,← hDot,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_mulVec,granger_read_proj_self B hB]
  have hLin : ∀ᵐ ω ∂P, (W t ω).ofLp ⬝ᵥ (B*ᵥ b) +
    (∑ j : Fin p, (D (t-j.val) ω).ofLp ⬝ᵥ a j) + c = 0 := by
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω =>
      sq_nonneg (X ω ⬝ᵥ e₀)) hE₂.integrable_sq).mp hZero
    filter_upwards [hz] with ω hω
    have he : X ω ⬝ᵥ e₀ = 0 := sq_eq_zero_iff.mp hω
    have hComp : X ω ⬝ᵥ e₀ =
        (Bᵀ *ᵥ (W t ω).ofLp) ⬝ᵥ b + (∑ j : Fin p, (D (t-j.val) ω).ofLp ⬝ᵥ a j) + c := by
      simp only [X,a,b,c,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
        Sum.elim_inl,Sum.elim_inr,one_mul,Fintype.sum_unique]
      abel_nf
    rwa [hComp,hDot] at he
  obtain ⟨hb,ha,hc⟩ :=
    johansen_stationary_lags_linear_independent hM hCov hW hRec hR M (B*ᵥ b) hInv c p t a hLin
  have hb₀ : b = 0 := ((Ch07.matrix_rank_eq_iff_injective_mulVec B).mp hB)
    (by simpa only [Matrix.mulVec_zero] using hb)
  apply he₀
  funext j
  rcases j with j | (⟨k,l⟩|⟨⟩)
  · exact congrFun hb₀ j
  · exact congrFun (congrFun ha k) l
  · exact hc

/-- ECON Theorem 16.22. The constant coefficient of the inverse of the rotated finite VECM
filter is the identity, so the newest innovation enters the causal state
with its full covariance. -/
theorem johansen_rotated_inverse_current {m : ℕ}
    (M K : Matrix (Fin m) (Fin m) ℝ)
    (G C : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 →
      grangerEval C z = (grangerEval (grangerRotatedCoefficients M K G) z)⁻¹) :
    C 0 = 1 := by
  have hEval (D : ℕ → Matrix (Fin m) (Fin m) ℝ) :
      grangerEval D 0 = (D 0).map Complex.ofReal := by
    unfold grangerEval
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [zero_pow hj]
  have h₀ := h 0 (by simp)
  rw [hEval,hEval] at h₀
  have hOne : grangerRotatedCoefficients M K G 0 = 1 := by
    simp [grangerRotatedCoefficients,grangerDifferenceFactor,grangerCurrent,grangerDelay]
  rw [hOne,granger_complex_one,inv_one] at h₀
  exact Matrix.map_injective Complex.ofReal_injective (h₀.trans granger_complex_one.symm)

set_option maxHeartbeats 700000 in
/-- ECON Theorem 16.22. A causal filter with identity current coefficient has an adapted
version equal to the current innovation plus a predictable remainder. -/
theorem johansen_stationary_state_current_innovation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (C : ℕ → Matrix (Fin m) (Fin m) ℝ) (hC : Summable (fun j => ‖C j‖)) (hC₀ : C 0 = 1)
    (W V : ℤ → TimeSeriesL2 P m) (hW : ∀ t, W t =ᵐ[P] e t)
    (hV : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (C j) (W (t-j))) (V t))
    {D : ℝ} (hB : ∀ t, ‖W t‖ ≤ D) :
    ∃ S R : VectorSeries Ω m,
      (∀ t, V t =ᵐ[P] S t) ∧
      (∀ t, StronglyMeasurable[F t] (S t)) ∧
      (∀ t, S t =ᵐ[P] fun ω => e t ω + R t ω) ∧
      (∀ t, AEStronglyMeasurable[F (t-1)] (R t) P) := by
  let L (j : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (C j)
  let S (t : ℤ) (ω : Ω) := ∑' j : ℕ, L j (e (t-j) ω)
  let R (t : ℤ) (ω : Ω) := ∑' j : ℕ, L (j+1) (e (t-(j+1:ℕ)) ω)
  have hSum (t : ℤ) : ∀ᵐ ω ∂P, HasSum (fun j : ℕ => L j (e (t-j) ω)) (V t ω) := by
    have ha := tsum_enorm_ne_top_iff_summable_norm.mpr (granger_filter_norm_summable hC hB t)
    have hr := Lp.hasSum_coeFn_tsum ha
    rw [(hV t).tsum_eq] at hr
    have ht (j : ℕ) : woldApply (C j) (W (t-j)) =ᵐ[P] fun ω => L j (e (t-j) ω) := by
      filter_upwards [(L j).coeFn_compLp (W (t-j)),hW (t-j)] with ω h₁ h₂
      exact h₁.trans (congrArg (L j) h₂)
    filter_upwards [hr,ae_all_iff.mpr ht] with ω hw he
    exact hw.congr_fun fun j => (he j).symm
  refine ⟨S,R,fun t => (hSum t).mono fun ω hw => hw.tsum_eq.symm,?_,?_,?_⟩
  · intro t
    have hTerm (j : ℕ) : Measurable[F t] (fun ω => L j (e (t-j) ω)) :=
      (L j).continuous.measurable.comp
        ((hM.adapted (t-j)).mono (F.mono (show t-(j:ℤ) ≤ t by omega)) le_rfl)
    let _ : MeasurableSpace Ω := F t
    exact (Measurable.tsum hTerm).stronglyMeasurable
  · intro t
    filter_upwards [hSum t] with ω hw
    have hf := hw.summable.tsum_eq_zero_add
    change (∑' j : ℕ, L j (e (t-j) ω)) = e t ω + R t ω
    rw [hf]
    simp only [L,hC₀,map_one,one_apply_eq_self,Nat.cast_zero,sub_zero,R]
  · intro t
    have hTerm (j : ℕ) : Measurable[F (t-1)] (fun ω => L (j+1) (e (t-(j+1:ℕ)) ω)) :=
      (L (j+1)).continuous.measurable.comp
        ((hM.adapted (t-(j+1:ℕ))).mono (F.mono (show t-((j+1:ℕ):ℤ) ≤ t-1 by omega)) le_rfl)
    have hr : StronglyMeasurable[F (t-1)] (R t) := by
      let _ : MeasurableSpace Ω := F (t-1)
      exact (Measurable.tsum hTerm).stronglyMeasurable
    exact hr.aestronglyMeasurable

end Hansen_METRICS.Ch16
