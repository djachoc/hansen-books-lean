import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open Matrix Finset Function Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Hansen_METRICS.Ch12

private theorem bekker_gram_isUnit_of_rank {n ℓ : ℕ} (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (hZ : Z.rank = ℓ) : IsUnit (Zᵀ * Z).det := by
  have hfd := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
  change Z.rank + Module.finrank ℝ (LinearMap.ker Z.mulVecLin) = Module.finrank ℝ (Fin ℓ → ℝ) at hfd
  rw [hZ, Module.finrank_fin_fun] at hfd
  have hKer : LinearMap.ker Z.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hInj : Function.Injective Z.mulVec := LinearMap.ker_eq_bot.mp hKer
  exact isUnit_iff_ne_zero.mpr
    ((by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Z hInj : (Zᵀ * Z).PosDef).det_pos.ne')

/-- The instrument projection is symmetric and idempotent, including at
singular samples where the totalized inverse sets it to zero. -/
theorem bekker_proj_transpose_idempotent {n ℓ : ℕ} (Z : Matrix (Fin n) (Fin ℓ) ℝ) :
    (projMat Z)ᵀ = projMat Z ∧ projMat Z * projMat Z = projMat Z := by
  let G := Zᵀ * Z
  have hGt : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  constructor
  · unfold projMat
    change (Z * G⁻¹ * Zᵀ)ᵀ = Z * G⁻¹ * Zᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hGt, ← Matrix.mul_assoc]
  · by_cases h : IsUnit G.det
    · unfold projMat
      change (Z * G⁻¹ * Zᵀ) * (Z * G⁻¹ * Zᵀ) = Z * G⁻¹ * Zᵀ
      calc
        _ = Z * (G⁻¹ * G) * G⁻¹ * Zᵀ := by simp only [G, Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
    · have hInv : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ h
      change (Z * G⁻¹ * Zᵀ) * (Z * G⁻¹ * Zᵀ) = Z * G⁻¹ * Zᵀ
      simp [hInv]

/-- Total projection energy never exceeds the sample size. -/
theorem bekker_proj_sumsq_le {n ℓ : ℕ} (Z : Matrix (Fin n) (Fin ℓ) ℝ) :
    (∑ i, ∑ j, (projMat Z i j)^2) ≤ (n : ℝ) := by
  let P := projMat Z
  obtain ⟨hT, hIdem⟩ := bekker_proj_transpose_idempotent Z
  have hD (i : Fin n) : ∑ j, (P i j)^2 = P i i := by
    have hEq (j : Fin n) : P j i = P i j := congrFun (congrFun hT i) j
    calc
      _ = (P * P) i i := by simp [Matrix.mul_apply, hEq, pow_two]
      _ = _ := congrFun (congrFun hIdem i) i
  have hLe (i : Fin n) : P i i ≤ 1 := by
    have hSq : (P i i)^2 ≤ P i i := by
      exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (P i j))
        (Finset.mem_univ i)).trans_eq (hD i)
    by_contra! h
    nlinarith [sq_nonneg (P i i - 1)]
  simp only [← show P = projMat Z from rfl, hD]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hLe i)

/-- On full-rank samples the instrument projection has trace ℓ and fixes the signal. -/
theorem bekker_proj_trace_fix_signal {n ℓ k : ℕ} (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (hZ : Z.rank = ℓ) (Γ : Matrix (Fin ℓ) (Fin k) ℝ) :
    (projMat Z).trace = (ℓ : ℝ) ∧ projMat Z * (Z * Γ) = Z * Γ := by
  have h := bekker_gram_isUnit_of_rank Z hZ
  constructor
  · unfold projMat
    rw [Matrix.trace_mul_comm (Z * (Zᵀ * Z)⁻¹) Zᵀ,
      ← Matrix.mul_assoc Zᵀ Z (Zᵀ * Z)⁻¹, Matrix.mul_nonsing_inv _ h,
      Matrix.trace_one, Fintype.card_fin]
  · unfold projMat
    calc
      _ = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) * Γ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- ECON Theorem 12.19. The probability of a rank-deficient instrument sample
vanishes under the sample full-rank condition. -/
theorem bekker_proj_bad_rank_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : ℕ → ℕ}
    (Z : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZ : ∀ n, Measurable (Z n))
    (hRank : Tendsto (fun n => P {ω | (Z n ω).rank = ℓ n}) atTop (𝓝 1)) :
    Tendsto (fun n => P {ω | (Z n ω).rank ≠ ℓ n}) atTop (𝓝 0) := by
  let A (n : ℕ) := {ω : Ω | (Z n ω).rank = ℓ n}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have hRankEq (ω : Ω) : (Z n ω).rank = ℓ n ↔ ((Z n ω)ᵀ * Z n ω).det ≠ 0 := by
      constructor
      · exact fun h => isUnit_iff_ne_zero.mp (bekker_gram_isUnit_of_rank _ h)
      · intro h
        have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr h)
        have hR := Matrix.rank_of_isUnit _ hu
        have hLe := Matrix.rank_mul_le_right ((Z n ω)ᵀ) (Z n ω)
        rw [hR, Fintype.card_fin] at hLe
        exact le_antisymm (by simpa using Matrix.rank_le_width (Z n ω)) hLe
    rw [show A n = {ω | ((Z n ω)ᵀ * Z n ω).det ≠ 0} by
      ext ω
      exact hRankEq ω]
    have hU (i : Fin n) (j : Fin (ℓ n)) : Measurable (fun ω => Z n ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hZ n))
    have hG (i j : Fin (ℓ n)) : Measurable (fun ω => ((Z n ω)ᵀ * Z n ω) i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_fun_sum Finset.univ (fun r _ => (hU r i).mul (hU r j))
    have hm : Measurable (fun ω => ((Z n ω)ᵀ * Z n ω).det) := by
      rw [show (fun ω => ((Z n ω)ᵀ * Z n ω).det) =
        (fun ω => ∑ σ : Equiv.Perm (Fin (ℓ n)),
          Equiv.Perm.sign σ • ∏ i, ((Z n ω)ᵀ * Z n ω) (σ i) i) from by
            funext ω
            rw [Matrix.det_apply]]
      exact Finset.measurable_fun_sum Finset.univ (fun s _ =>
        (Finset.measurable_fun_prod Finset.univ (fun i _ => hG (s i) i)).const_smul (Equiv.Perm.sign s))
    exact (measurableSet_eq_fun hm measurable_const).compl
  have hc (n : ℕ) : P (A n)ᶜ = 1 - P (A n) := by
    rw [measure_compl (hA n) (measure_ne_top P _), measure_univ]
  have hPc : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => P (A n)) atTop (𝓝 1) := hRank
    rw [show (fun n => P (A n)ᶜ) = fun n => 1 - P (A n) from funext hc]
    exact (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun n => by simpa using (measure_mono (Set.subset_univ (A n)) : P (A n) ≤ P Set.univ))).2 hr
  exact hPc

/-- Trace normalization under the Bekker instrument-count and full-rank limits. -/
theorem bekker_proj_trace_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : ℕ → ℕ} {α : ℝ}
    (Z : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (ℓ n)) ℝ) (hZ : ∀ n, Measurable (Z n))
    (hℓ : Tendsto (fun n : ℕ => (ℓ n : ℝ) / n) atTop (𝓝 α))
    (hRank : Tendsto (fun n => P {ω | (Z n ω).rank = ℓ n}) atTop (𝓝 1)) :
    TendstoInMeasure P (fun n ω => (projMat (Z n ω)).trace / n) atTop (fun _ => α) := by
  let A (n : ℕ) := {ω | (Z n ω).rank = ℓ n}
  have hPc : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0) :=
    bekker_proj_bad_rank_tendsto Z hZ hRank
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hNear : ∀ᶠ n : ℕ in atTop, ‖(ℓ n : ℝ) / n - α‖ < ε :=
    hℓ.eventually (Metric.ball_mem_nhds α hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPc
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hNear] with n hn
  apply measure_mono
  intro ω hω
  by_contra h''
  have hR : (Z n ω).rank = ℓ n := by simpa [A] using h''
  have hc := (bekker_proj_trace_fix_signal (Z n ω) hR (0 : Matrix (Fin (ℓ n)) (Fin 0) ℝ)).1
  change ε ≤ ‖(projMat (Z n ω)).trace / n - α‖ at hω
  rw [hc] at hω
  exact hn.not_ge hω

/-- The totalized instrument projector is measurable in the instrument matrix. -/
theorem bekker_measurable_projMat {n ℓ : ℕ} : Measurable (@projMat n ℓ) := by
  let G (A : Matrix (Fin n) (Fin ℓ) ℝ) := Aᵀ * A
  have hG : Continuous G := continuous_id.matrix_transpose.matrix_mul continuous_id
  have hDet : Measurable (fun A => (G A).det) := hG.matrix_det.measurable
  have hInv (i j : Fin ℓ) : Measurable (fun A => (G A)⁻¹ i j) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact hDet.inv.mul (hG.matrix_adjugate.matrix_elem i j).measurable
  have hEntry (i : Fin n) (j : Fin ℓ) :
      Measurable (fun A : Matrix (Fin n) (Fin ℓ) ℝ => A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  change Measurable (fun A : Matrix (Fin n) (Fin ℓ) ℝ => (A * (G A)⁻¹ * Aᵀ) i j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_fun_sum Finset.univ (fun r _ =>
    (Finset.measurable_fun_sum Finset.univ (fun s _ => (hEntry i s).mul (hInv s r))).mul (hEntry j r))

end Hansen_METRICS.Ch12

