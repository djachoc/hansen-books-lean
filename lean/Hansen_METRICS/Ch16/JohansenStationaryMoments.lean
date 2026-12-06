import Hansen_METRICS.Ch14.ErgodicAverages
import Hansen_METRICS.Ch16.GrangerVECMRecurrence
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Causal versions and sample limits for stationary VECM moments. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A summable L² moving-average series agrees almost surely with a
measurable function of the present and past innovations. -/
theorem granger_wold_causal_history_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (C : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hC : Summable (fun j => ‖C j‖)) (W V : ℤ → TimeSeriesL2 P m) (e : VectorSeries Ω m)
    (hW : ∀ t, W t =ᵐ[P] e t)
    (hV : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (C j) (W (t-j))) (V t))
    {D : ℝ} (hB : ∀ t, ‖W t‖ ≤ D) :
    ∃ phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
      Measurable phi ∧ ∀ t : ℤ, V t =ᵐ[P] fun ω => phi (fun j : ℕ => e (t-j) ω) := by
  let L (j : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (C j)
  let phi (x : ℕ → EuclideanSpace ℝ (Fin m)) := ∑' j, L j (x j)
  refine ⟨phi,Measurable.tsum fun j => (L j).continuous.measurable.comp (measurable_pi_apply j),?_⟩
  intro t
  have ht : ∑' j : ℕ, ‖woldApply (C j) (W (t-j))‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (granger_filter_norm_summable hC hB t)
  have hT := Lp.coeFn_tsum ht
  rw [(hV t).tsum_eq] at hT
  have hTerm (j : ℕ) : woldApply (C j) (W (t-j)) =ᵐ[P] fun ω => L j (e (t-j) ω) := by
    filter_upwards [(L j).coeFn_compLp (W (t-j)),hW (t-j)] with ω h₁ h₂
    exact h₁.trans (congrArg (L j) h₂)
  filter_upwards [hT,ae_all_iff.mpr hTerm] with ω hω h
  exact hω.trans (tsum_congr h)

/-- ECON Theorem 16.22. Sample cross moments of two measurable finite-dimensional functions
of the same stationary ergodic history converge to their expectations. -/
theorem johansen_history_product_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m a b : ℕ} (e : VectorSeries Ω m)
    (he : ∀ t, Measurable (e t)) (hErg : Ergodic seriesTimeShift (timeSeriesLaw P e))
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin a))
    (psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin b))
    (hphi : Measurable phi) (hpsi : Measurable psi)
    (hS₂ : MemLp (fun ω => phi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P)
    (hT₂ : MemLp (fun ω => psi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P) :
    let S (t : ℤ) (ω : Ω) := phi (fun j : ℕ => e (t-j) ω)
    let T (t : ℤ) (ω : Ω) := psi (fun j : ℕ => e (t-j) ω)
    TendstoInMeasure P (fun (n : ℕ) (ω : Ω) i j =>
      (n:ℝ)⁻¹ * ∑ k ∈ range n, (S (k:ℤ) ω).ofLp i * (T (k:ℤ) ω).ofLp j :
        ℕ → Ω → Matrix (Fin a) (Fin b) ℝ) atTop
      (fun _ i j => ∫ ω, (S 0 ω).ofLp i * (T 0 ω).ofLp j ∂P) := by
  intro S T
  let U (i : Fin a) (j : Fin b) (t : ℤ) (ω : Ω) := (S t ω).ofLp i * (T t ω).ofLp j
  have hS (t : ℤ) : Measurable (S t) :=
    hphi.comp (measurable_pi_iff.mpr fun j => he (t-j))
  have hT (t : ℤ) : Measurable (T t) :=
    hpsi.comp (measurable_pi_iff.mpr fun j => he (t-j))
  have hUm (i : Fin a) (j : Fin b) (t : ℤ) : Measurable (U i j t) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hS t)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hT t))
  have hSq : MemLp (S 0) 2 P := by simpa only [S,zero_sub] using hS₂
  have hTq : MemLp (T 0) 2 P := by simpa only [T,zero_sub] using hT₂
  have hUer (i : Fin a) (j : Fin b) : Hansen_METRICS.Ch14.ErgodicProcess P (U i j) := by
    let x (t : ℤ) (ω : Ω) := (e t ω).ofLp
    have hx (t : ℤ) : Measurable (x t) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp (he t)
    have hEx : Hansen_METRICS.Ch14.ErgodicProcess P x := hErg
    let F (z : ℕ → Fin m → ℝ) := fun j => WithLp.toLp 2 (z j)
    have hF : Measurable F := measurable_pi_iff.mpr fun j =>
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply j)
    let G (z : ℕ → Fin m → ℝ) := (phi (F z)).ofLp i * (psi (F z)).ofLp j
    have hG : Measurable G :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hphi.comp hF)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hpsi.comp hF))
    have h := Hansen_METRICS.Ch14.theorem_14_5 hx hEx hG
    simpa only [G,F,x,WithLp.toLp_ofLp,U,S,T] using h
  have hEach (i : Fin a) (j : Fin b) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ range n, U i j (k:ℤ) ω) atTop
        (𝓝 (∫ ω, U i j 0 ω ∂P)) :=
    Hansen_METRICS.Ch14.ergodicSampleMean_ae (hUm i j) (hUer i j)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hSq).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hTq))
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    change Measurable (fun ω => (n:ℝ)⁻¹ * ∑ k ∈ range n, U i j (k:ℤ) ω)
    exact (Finset.measurable_fun_sum (range n) fun k _ => hUm i j (k:ℤ)).const_mul _
  · filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hEach i j] with ω hω
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j

end Hansen_METRICS.Ch16
