import Hansen_METRICS.Ch15.VARCompanionStability
import Hansen_METRICS.Ch15.VARScoreLimit
import Hansen_METRICS.Ch15.VARScoreProcess
import Hansen_METRICS.Ch14.StationaryMDS

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open Hansen_METRICS.Ch14 Hansen_PSE.Common
open scoped Topology ENNReal Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch15

private theorem var_mds_condExp_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {F : ℤ → MeasurableSpace Ω} {e : ℤ → Ω → Fin m → ℝ}
    (hM : MartingaleDifferenceSequence P F e) (t : ℤ) (j : Fin m)
    {G : Ω → ℝ} (hG : StronglyMeasurable[F (t-1)] G)
    (hInt : Integrable (G * fun ω => e t ω j) P) :
    P[G * (fun ω => e t ω j) | F (t-1)] =ᵐ[P] 0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j
  have hc := (L.comp_condExp_comm (m := F (t-1)) (hM.integrable t)).symm
  have hz : P[(fun ω => e t ω j) | F (t-1)] =ᵐ[P] 0 := by
    refine hc.trans ?_
    filter_upwards [hM.conditional_mean t] with ω hω
    change L ((P[e t | F (t-1)]) ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  refine (condExp_mul_of_stronglyMeasurable_left hG hInt
    (L.integrable_comp (hM.integrable t))).trans ?_
  filter_upwards [hz] with ω hω
  exact show G ω * P[(fun w => e t w j) | F (t-1)] ω = 0 by rw [hω, Pi.zero_apply, mul_zero]

set_option maxHeartbeats 2600000 in
/-- ECON Theorem 15.10.
A stable correctly specified VAR with fourth-integrable martingale
innovations has the vectorized Gaussian least-squares limit. -/
theorem theorem_15_10 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m p : ℕ} (Y e : ℤ → Ω → Fin m → ℝ)
    (hMeas : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P e)
    {F : ℤ → MeasurableSpace Ω} (hM : MartingaleDifferenceSequence P F e)
    (hAdapt : ∀ t, StronglyMeasurable[F t] (Y t))
    (h4 : MemLp (e 0) 4 P) (hCov : (Ch02.gramMatrix P (e 0)).PosDef)
    (a : Fin m → ℝ) (A : Fin (p + 1) → Matrix (Fin m) (Fin m) ℝ)
    (hRoot : ∀ z : ℂ, ‖z‖ ≤ 1 → (varLagPencil A z).det ≠ 0)
    (hAR : ∀ t : ℤ, Y (t + 1) =ᵐ[P] fun ω =>
      a + (∑ i : Fin (p + 1), A i *ᵥ Y (t - (i : ℤ)) ω) + e (t + 1) ω)
    (hBound : ∃ C : ℝ, ∀ t, Integrable (Y t) P ∧ (∫ ω, ‖Y t ω‖ ∂P) ≤ C) :
    let I := Option (Fin (p + 1) × Fin m)
    let X : ℤ → Ω → I → ℝ := varLagRegressor Y (p + 1)
    let popA : Matrix I (Fin m) ℝ := Matrix.of fun i j =>
      match i with
      | none => a j
      | some (l,k) => A l j k
    let Q := Ch02.gramMatrix P (X 0)
    let D : Matrix (Fin m × I) (Fin m × I) ℝ := Matrix.of fun i j =>
      if i.1 = j.1 then Q⁻¹ i.2 j.2 else 0
    let S : Matrix (Fin m × I) (Fin m × I) ℝ := Matrix.of fun i j =>
      ∫ ω, (X 0 ω i.2 * e 0 ω i.1) * (X 0 ω j.2 * e 0 ω j.1) ∂P
    let fit := fun (n : ℕ) ω =>
      (varSampleMoment X X n ω)⁻¹ * varSampleMoment X Y n ω
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (WithLp.toLp 2 (fun i : Fin m × I => (fit n ω - popA) i.2 i.1) :
          EuclideanSpace ℝ (Fin m × I)))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (D * S * D)) := by
  intro I X B Q D S fit
  have hem (t : ℤ) : Measurable (e t) := ((hM.adapted t).mono (hM.le t)).measurable
  obtain ⟨⟨φ,hφ,hCausal⟩, hY4⟩ := var_bounded_solution_causal Y e hem hErg
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) h4 a A hRoot hAR hBound
  have hErgY : ErgodicProcess P Y := by
    unfold ErgodicProcess
    have hLaw : processLaw P Y = processLaw P (fun t ω => φ (fun j : ℕ => e (t-j) ω)) :=
      Measure.map_congr (hCausal.mono fun ω hω => funext fun t => hω t)
    rw [hLaw]
    exact theorem_14_5 hem hErg hφ
  have hE4 (t : ℤ) : MemLp (e t) 4 P :=
    (strictlyStationary_identDistrib hem hErg.toMeasurePreserving t).memLp_iff.mpr h4
  have hY₂ (t : ℤ) (i : Fin m) : MemLp (fun ω => Y t ω i) 2 P :=
    ((hY4 t).eval i).mono_exponent (by norm_num)
  have hE₂ (t : ℤ) (i : Fin m) : MemLp (fun ω => e t ω i) 2 P :=
    ((hE4 t).eval i).mono_exponent (by norm_num)
  let Xread (v : ℕ → Fin m → ℝ) : I → ℝ
    | none => 1
    | some (i,j) => v (i.val+1) j
  have hRead : ∀ t ω, Xread (fun s : ℕ => Y (t-s) ω) = X t ω := by
    intro t ω
    funext i
    cases i with
    | none => rfl
    | some i => simp [Xread, X, varLagRegressor]
  have hReadM : Measurable Xread := by
    apply Measurable.of_eval
    intro i
    cases i with
    | none => exact measurable_const
    | some i =>
      change Measurable (fun v : ℕ → Fin m → ℝ => v (i.1.val+1) i.2)
      exact (measurable_pi_apply i.2).comp (measurable_pi_apply (i.1.val+1))
  have hXm (t : ℤ) : Measurable (X t) := by
    rw [← funext (hRead t)]
    exact hReadM.comp (Measurable.of_eval fun j => hMeas (t-j))
  have hXLp (t : ℤ) (i : I) : MemLp (fun ω => X t ω i) 4 P := by
    cases i with
    | none => exact memLp_const 1
    | some i => exact (hY4 _).eval i.2
  have hXpast (t : ℤ) (i : I) : StronglyMeasurable[F (t-1)] (fun ω => X t ω i) := by
    cases i with
    | none => exact stronglyMeasurable_const
    | some i =>
      have ht : t - ((i.1 : ℤ) + 1) ≤ t-1 := by have := i.1.isLt; omega
      have hm : Measurable[F (t-1)] (Y (t - ((i.1 : ℤ) + 1))) :=
        ((hAdapt _).mono (hM.monotone ht)).measurable
      exact ((measurable_pi_apply i.2).comp hm).stronglyMeasurable
  have hLin (t : ℤ) (ω : Ω) (j : Fin m) : (Bᵀ *ᵥ X t ω) j =
      (a + ∑ i : Fin (p+1), A i *ᵥ Y (t-1-(i : ℤ)) ω) j := by
    simp only [I, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_option,
      Fintype.sum_prod_type, B, Matrix.of_apply, X, varLagRegressor, mul_one, Pi.add_apply,
      Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : t - ((i.val : ℤ)+1) = t-1-(i.val : ℤ) := by omega
    rw [hh]
  have hRec (t : ℤ) : Y t =ᵐ[P] fun ω => (Bᵀ *ᵥ X t ω) + e t ω := by
    have h := hAR (t-1)
    rw [show t-1+1 = t by omega] at h
    filter_upwards [h] with ω hω
    funext j
    simpa only [Pi.add_apply, hLin] using congrFun hω j
  let E (t : ℤ) (ω : Ω) := Y t ω - Bᵀ *ᵥ X t ω
  have hResidual (t : ℤ) : E t =ᵐ[P] e t := by
    filter_upwards [hRec t] with ω hω
    change Y t ω - Bᵀ *ᵥ X t ω = e t ω
    rw [hω, add_sub_cancel_left]
  have hOrth {t : ℤ} (j : Fin m) {G : Ω → ℝ}
      (hG : StronglyMeasurable[F (t-1)] G) (hG₂ : MemLp G 2 P) :
      (∫ ω, G ω * e t ω j ∂P) = 0 := by
    have hInt : Integrable (G * fun ω => e t ω j) P := hG₂.integrable_mul (hE₂ t j)
    change (∫ ω, (G * fun w => e t w j) ω ∂P) = 0
    rw [← integral_condExp (hM.le (t-1)), integral_congr_ae (var_mds_condExp_mul hM t j hG hInt)]
    exact integral_zero _ _
  have hInnov : PositiveVectorInnovations P Y e := by
    refine ⟨hE₂, ?_, ?_, ?_, ?_⟩
    · intro t i
      let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i
      change (∫ ω, L (e t ω) ∂P) = 0
      rw [L.integral_comp_comm (hM.integrable t), hM.mean_zero, map_zero]
    · intro s t hst i j
      apply hOrth j _ (hY₂ s i)
      have hm : Measurable[F (t-1)] (Y s) :=
        ((hAdapt s).mono (hM.monotone (by omega))).measurable
      exact ((measurable_pi_apply i).comp hm).stronglyMeasurable
    · intro t i j
      let G := fun ω => (Bᵀ *ᵥ X t ω) i
      have hG : StronglyMeasurable[F (t-1)] G := by
        change StronglyMeasurable[F (t-1)] (fun ω => ∑ s, B s i * X t ω s)
        have hg (s : I) : StronglyMeasurable[F (t-1)] (fun ω => B s i * X t ω s) :=
          stronglyMeasurable_const.mul (hXpast t s)
        convert Finset.stronglyMeasurable_sum Finset.univ (fun s _ => hg s) using 1
        ext ω
        exact Eq.symm (Finset.sum_apply ω Finset.univ _)
      have hG₂ : MemLp G 2 P := by
        change MemLp (fun ω => ∑ s, B s i * X t ω s) 2 P
        exact memLp_finsetSum _ fun s _ => ((hXLp t s).mono_exponent (by norm_num)).const_mul _
      have hEq : (fun ω => Y t ω i * e t ω j) =ᵐ[P]
          (fun ω => G ω * e t ω j + e t ω i * e t ω j) := by
        filter_upwards [hRec t] with ω hω
        exact show Y t ω i * e t ω j = _ by rw [hω, Pi.add_apply, add_mul]
      have hi₁ : Integrable (fun ω => G ω * e t ω j) P := hG₂.integrable_mul (hE₂ t j)
      have hi₂ : Integrable (fun ω => e t ω i * e t ω j) P := (hE₂ t i).integrable_mul (hE₂ t j)
      rw [integral_congr_ae hEq, integral_add hi₁ hi₂, hOrth j hG hG₂, zero_add]
    · intro t
      have h : Ch02.gramMatrix P (e t) = Ch02.gramMatrix P (e 0) := by
        ext i j
        change (∫ ω, e t ω i * e t ω j ∂P) = ∫ ω, e 0 ω i * e 0 ω j ∂P
        exact ((strictlyStationary_identDistrib hem hErg.toMeasurePreserving t).comp
          ((measurable_pi_apply i).mul (measurable_pi_apply j))).integral_eq
      rw [h]
      exact hCov
  have hQ : Q.PosDef := (theorem_15_8 hY₂ hInnov (p+1) 0).1
  have hGram : ∀ᵐ ω ∂P, Tendsto (fun n => varSampleMoment X X n ω) atTop (𝓝 Q) := by
    have h := sampleMoment_tendsto_ae hMeas hErgY hReadM hReadM (fun i j => by
      simp_rw [hRead]
      exact ((hXLp 0 i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
        ((hXLp 0 j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
    simpa only [hRead, Q, Ch02.gramMatrix] using h
  let idx := (Fintype.equivFin (Fin m × I)).symm
  let K := Fin (Fintype.card (Fin m × I))
  let g (v : ℕ → Fin m → ℝ) : EuclideanSpace ℝ K :=
    WithLp.toLp 2 fun i => Xread v (idx i).2 * (v 0 - Bᵀ *ᵥ Xread v) (idx i).1
  let Uf (t : ℤ) (ω : Ω) : EuclideanSpace ℝ K :=
    WithLp.toLp 2 fun k => X t ω (idx k).2 * E t ω (idx k).1
  let U (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin m × I) :=
    WithLp.toLp 2 fun k => X t ω k.2 * E t ω k.1
  have hUfLin (t : ℤ) (ω : Ω) : g (fun r : ℕ => Y (t-r) ω) = Uf t ω := by
    simp only [g, Uf, E, Nat.cast_zero, sub_zero, hRead]
  have hg : Measurable g := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    change Measurable (fun v => Xread v (idx i).2 *
      (v 0 (idx i).1 - ∑ j, B j (idx i).1 * Xread v j))
    have hFirst : Measurable (fun v : ℕ → Fin m → ℝ => v 0 (idx i).1) :=
      (measurable_pi_apply (idx i).1).comp (measurable_pi_apply (0 : ℕ))
    have hSum : Measurable (fun v => ∑ j, B j (idx i).1 * Xread v j) :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (hReadM.eval (a := j))
    exact (hReadM.eval (a := (idx i).2)).mul (hFirst.sub hSum)
  have hErgUf : ErgodicProcess P Uf := by
    have h := theorem_14_5 hMeas hErgY hg
    convert h using 1
    exact funext fun t => funext fun ω => (hUfLin t ω).symm
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hScore₂ (t : ℤ) (k : K) :
      MemLp ((fun ω => X t ω (idx k).2) * fun ω => e t ω (idx k).1) 2 P :=
    (hXLp t (idx k).2).mul ((hE4 t).eval (idx k).1)
  have hScoreAE (t : ℤ) (k : K) : (fun ω => Uf t ω k) =ᵐ[P]
      ((fun ω => X t ω (idx k).2) * fun ω => e t ω (idx k).1) := by
    filter_upwards [hResidual t] with ω hω
    change X t ω (idx k).2 * E t ω (idx k).1 = X t ω (idx k).2 * e t ω (idx k).1
    rw [hω]
  have hUf₂ (t : ℤ) : MemLp (Uf t) 2 P :=
    memLp_piLp_iff.mpr fun k => (hScore₂ t k).ae_eq (hScoreAE t k).symm
  have hInt (t : ℤ) : Integrable (Uf t) P := (hUf₂ t).integrable one_le_two
  have hUfM : MartingaleDifferenceSequence P F Uf := by
    refine ⟨hM.le,hM.monotone, ?_,hInt,?_⟩
    · intro t
      have hmX (j : I) : Measurable[F t] (fun ω => X t ω j) :=
        ((hXpast t j).mono (hM.monotone (show t-1 ≤ t by omega))).measurable
      have hmY (j : Fin m) : Measurable[F t] (fun ω => Y t ω j) :=
        (measurable_pi_apply j).comp (hAdapt t).measurable
      let _ : MeasurableSpace Ω := F t
      apply Measurable.stronglyMeasurable
      apply (PiLp.continuous_toLp 2 _).measurable.comp
      apply Measurable.of_eval
      intro i
      change Measurable (fun ω => X t ω (idx i).2 *
        (Y t ω (idx i).1 - ∑ j, B j (idx i).1 * X t ω j))
      exact (hmX (idx i).2).mul ((hmY (idx i).1).sub
        (Finset.measurable_sum _ fun j _ => measurable_const.mul (hmX j)))
    · intro t
      have hCoord (k : K) : ∀ᵐ ω ∂P, (P[Uf t | F (t-1)]) ω k = 0 := by
        let L : EuclideanSpace ℝ K →L[ℝ] ℝ := EuclideanSpace.proj k
        have h := L.comp_condExp_comm (m := F (t-1)) (hInt t)
        have he := var_mds_condExp_mul hM t (idx k).1 (hXpast t (idx k).2)
          ((hScore₂ t k).integrable one_le_two)
        exact h.trans ((condExp_congr_ae (hScoreAE t k)).trans he)
      filter_upwards [ae_all_iff.mpr hCoord] with ω hω
      ext k
      exact hω k
  let Vf : Matrix K K ℝ := Matrix.of fun i j => ∫ ω, Uf 0 ω i * Uf 0 ω j ∂P
  have hVf : Vf.PosSemidef := by
    have hCovf : Vf = covMatrix (Uf 0) P := by
      rw [covMatrix_eq_integral_outer]
      ext i j
      have hMu (k : K) : (∫ ω, Uf 0 ω k ∂P) = 0 := by
        let L : EuclideanSpace ℝ K →L[ℝ] ℝ := EuclideanSpace.proj k
        change (∫ ω, L (Uf 0 ω) ∂P) = 0
        rw [L.integral_comp_comm (hInt 0), hUfM.mean_zero, map_zero]
      simp [Vf,hMu]
    rw [hCovf]
    exact covMatrix_posSemidef (hUf₂ 0)
  have hVeq : Vf.submatrix idx.symm idx.symm = S := by
    ext i j
    change (∫ ω, Uf 0 ω (idx.symm i) * Uf 0 ω (idx.symm j) ∂P) = S i j
    apply integral_congr_ae
    filter_upwards [hResidual 0] with ω hω
    change (X 0 ω (idx (idx.symm i)).2 * E 0 ω (idx (idx.symm i)).1) *
      (X 0 ω (idx (idx.symm j)).2 * E 0 ω (idx (idx.symm j)).1) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hω]
  have hScore := var_reindex_score_limit idx U hVf (theorem_14_11 hUfM hErgUf (hUf₂ 0))
  rw [hVeq] at hScore
  exact var_limit_of_score_limit hXm hMeas B hQ (hVeq ▸ hVf.submatrix idx.symm) hGram hScore

end Hansen_METRICS.Ch15
