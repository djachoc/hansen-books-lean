import Hansen_METRICS.Ch12.WeakIVLIMLMoments
import Hansen_METRICS.Ch10.BootstrapTestsAndRegression

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Topology Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

local instance {a b : ℕ} : BorelSpace (Matrix (Fin a) (Fin b) ℝ) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → ℝ))

local instance {a b : ℕ} : SecondCountableTopology (Matrix (Fin a) (Fin b) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → ℝ))

/-- ECON Theorem 12.18. The score and the two normalized sample Gram matrices,
together with the inverse sample size. -/
abbrev WeakIVInput (d ℓ : ℕ) := EuclideanSpace ℝ (Fin d × Fin ℓ) ×
  (Matrix (Fin ℓ) (Fin ℓ) ℝ × (Matrix (Fin d) (Fin d) ℝ × ℝ))

/-- ECON Theorem 12.18. The normalized inputs from the finite sample. -/
def weakIVSampleInput {Ω : Type*} {d ℓ : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (n : ℕ) (ω : Ω) : WeakIVInput d ℓ :=
  ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, weakIVScore (u i ω,Z i ω),
    sampleCrossMat Z Z n ω, sampleCrossMat u u n ω, (n : ℝ)⁻¹)

private theorem weakIV_cross_self_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {v : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, AEMeasurable (v i) P) (n : ℕ) : AEMeasurable (sampleCrossMat v v n) P := by
  change AEMeasurable (fun ω (a b : Fin d) => sampleCrossMat v v n ω a b) P
  apply AEMeasurable.of_eval
  intro a
  apply AEMeasurable.of_eval
  intro b
  simp only [sampleCrossMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact (Finset.aemeasurable_fun_sum _ (fun i _ =>
    ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hv i)).mul
    ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hv i)))).const_mul _

/-- ECON Theorem 12.18. The score CLT holds jointly with the laws of large
numbers for the sample instrument and reduced-form Gram matrices. -/
theorem weakIVInput_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d ℓ : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (u i ω, Z i ω)) (fun ω => (u 0 ω, Z 0 ω)) P P)
    (hu2 : MemLp (u 0) 2 P) (hZ2 : MemLp (Z 0) 2 P)
    (hZu : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖u 0 ω‖ ^ 2) P)
    (hexog : popCrossMat P (Z 0) (u 0) = 0)
    (hS : (weakIVScoreCovariance P (u 0) (Z 0)).PosSemidef)
    {ξ : Ω' → EuclideanSpace ℝ (Fin d × Fin ℓ)}
    (hξ : HasLaw ξ (multivariateGaussian 0 (weakIVScoreCovariance P (u 0) (Z 0))) P') :
    TendstoInDistribution (weakIVSampleInput u Z) atTop
      (fun ω' => (ξ ω', popCrossMat P (Z 0) (Z 0), popCrossMat P (u 0) (u 0), 0)) (fun _ => P) P' := by
  have hStatsBorel : BorelSpace (Matrix (Fin ℓ) (Fin ℓ) ℝ × (Matrix (Fin d) (Fin d) ℝ × ℝ)) :=
    inferInstanceAs (BorelSpace ((Fin ℓ → Fin ℓ → ℝ) × ((Fin d → Fin d → ℝ) × ℝ)))
  have hStatsCountable : SecondCountableTopology (Matrix (Fin ℓ) (Fin ℓ) ℝ × (Matrix (Fin d) (Fin d) ℝ × ℝ)) :=
    inferInstanceAs (SecondCountableTopology ((Fin ℓ → Fin ℓ → ℝ) × ((Fin d → Fin d → ℝ) × ℝ)))
  let W (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, weakIVScore (u i ω,Z i ω)
  let stats (n : ℕ) (ω : Ω) : Matrix (Fin ℓ) (Fin ℓ) ℝ × (Matrix (Fin d) (Fin d) ℝ × ℝ) :=
    (sampleCrossMat Z Z n ω, sampleCrossMat u u n ω, (n : ℝ)⁻¹)
  have hW : TendstoInDistribution W atTop ξ (fun _ => P) P' :=
    weakIVScore_clt hindep hident hZu hexog hS hξ
  have hQ := iid_sampleCrossMat_wlln hindep hident Prod.snd Prod.snd measurable_snd measurable_snd hZ2 hZ2
  have hT := iid_sampleCrossMat_wlln hindep hident Prod.fst Prod.fst measurable_fst measurable_fst hu2 hu2
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop (fun _ => 0) :=
    Ch10.ch10b2_tendstoInMeasure_const_seq P (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hProb : TendstoInMeasure P stats atTop
      (fun _ => (popCrossMat P (Z 0) (Z 0), popCrossMat P (u 0) (u 0), 0)) :=
    tendstoInMeasure_prodMk_const hQ (tendstoInMeasure_prodMk_const hT hc)
  have hStats (n : ℕ) : AEMeasurable (stats n) P :=
    (weakIV_cross_self_aemeasurable (fun i => (hident i).aemeasurable_fst.snd) n).prodMk
      ((weakIV_cross_self_aemeasurable (fun i => (hident i).aemeasurable_fst.fst) n).prodMk aemeasurable_const)
  exact @TendstoInDistribution.prodMk_of_tendstoInMeasure_const
    ℕ _ Ω' Ω _ P' _ _ P _ _ atTop _ _ _ _ _ _ hStatsCountable hStatsBorel _ W stats ξ _ hW hProb hStats

private def crossShift {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (p : WeakIVInput (1+k) ℓ) := p.2.1 * L + weakIVXi p.1

private def projected {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (p : WeakIVInput (1+k) ℓ) := (crossShift L p)ᵀ * (p.2.1)⁻¹ * crossShift L p

private def residualCorrection {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (p : WeakIVInput (1+k) ℓ) := Lᵀ * p.2.1 * L + Lᵀ * weakIVXi p.1 + (weakIVXi p.1)ᵀ * L

private def residual {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (p : WeakIVInput (1+k) ℓ) := p.2.2.1 + p.2.2.2 • (residualCorrection L p - projected L p)

/-- ECON Theorem 12.18. The projected reduced-form moment adjusted by
the generalized Rayleigh minimum of the projected and residual moments. -/
def weakIVAdjusted {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (p : WeakIVInput (1+k) ℓ) :=
  projected L p - positiveIVRayleigh (projected L p) (residual L p) • residual L p

/-- ECON Theorem 12.18. The LIML coefficient deviation from the adjusted
moment of the joint reduced-form input. -/
def weakIVLIMLDeviation {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (p : WeakIVInput (1+k) ℓ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (ivCoefficientFromMoments (weakIVAdjusted L p)) - β

private theorem continuous_crossShift {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ) :
    Continuous (crossShift L) :=
  ((continuous_fst.comp continuous_snd).matrix_mul continuous_const).add
    (continuous_weakIVXi.comp continuous_fst)

private theorem continuous_residualCorrection {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ) :
    Continuous (residualCorrection L) := by
  have hQ : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.1) := continuous_fst.comp continuous_snd
  have hΞ : Continuous (fun p : WeakIVInput (1+k) ℓ => weakIVXi p.1) :=
    continuous_weakIVXi.comp continuous_fst
  exact (((continuous_const.matrix_mul hQ).matrix_mul continuous_const).add
    (continuous_const.matrix_mul hΞ)).add (hΞ.matrix_transpose.matrix_mul continuous_const)

private theorem matrixMeasurable_quad {k : ℕ} {E : Type*} [MeasurableSpace E]
    {A B : E → Matrix (Fin (1+k)) (Fin (1+k)) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p => A p - positiveIVRayleigh (A p) (B p) • B p) := by
  have hμ := measurable_positiveIVRayleigh.comp (hA.prodMk hB)
  have hEval (i j : Fin (1+k)) : Measurable (fun M : Matrix (Fin (1+k)) (Fin (1+k)) ℝ => M i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  change Measurable (fun p (i j : Fin (1+k)) => (A p - positiveIVRayleigh (A p) (B p) • B p) i j)
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    ((hEval i j).comp hA).sub (hμ.mul ((hEval i j).comp hB))

/-- ECON Theorem 12.18. The adjusted LIML moment is globally measurable. -/
theorem measurable_weakIVAdjusted {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ) :
    Measurable (weakIVAdjusted L) := by
  have hq : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hX := continuous_crossShift L
  have hA : Measurable (projected L) := matrixMeasurable_mul
    (matrixMeasurable_mul hX.matrix_transpose.measurable (measurable_nonsingInv.comp hq.measurable))
    hX.measurable
  have hEval (i j : Fin (1+k)) : Measurable (fun M : Matrix (Fin (1+k)) (Fin (1+k)) ℝ => M i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hB : Measurable (residual L) := by
    change Measurable (fun p (i j : Fin (1+k)) => residual L p i j)
    exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      ((hEval i j).comp ht.measurable).add (hc.measurable.mul
        (((hEval i j).comp (continuous_residualCorrection L).measurable).sub ((hEval i j).comp hA)))
  exact matrixMeasurable_quad hA hB

/-- ECON Theorem 12.18. The LIML coefficient deviation is a Borel map. -/
theorem measurable_weakIVLIMLDeviation {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) : Measurable (weakIVLIMLDeviation L β) :=
  ((PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_ivCoefficientFromMoments.comp (measurable_weakIVAdjusted L))).sub measurable_const

/-- ECON Theorem 12.18. The population residual denominator is the
reduced-form covariance because the inverse sample size vanishes. -/
theorem weakIVAdjusted_at_limit {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ) (Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ)
    (hSig : Sig.PosDef) (x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)) :
    let V := Q * L + weakIVXi x
    let A := Vᵀ * Q⁻¹ * V
    weakIVAdjusted L (x,Q,Sig,0) = A - minimumIVRayleigh A Sig • Sig := by
  intro V A
  have hB : residual L (x,Q,Sig,0) = Sig := by simp [residual]
  have hμ : positiveIVRayleigh A Sig = minimumIVRayleigh A Sig :=
    (minimumIVRayleigh_eq_positive_denominator A Sig hSig).symm
  unfold weakIVAdjusted
  rw [hB]
  change A - positiveIVRayleigh A Sig • Sig = _
  rw [hμ]

/-- ECON Theorem 12.18. At limiting inputs the coefficient is continuous
when the population covariance matrices and adjusted trailing block are nonsingular. -/
theorem continuousAt_weakIVLIMLDeviation {k ℓ : ℕ} (L : Matrix (Fin ℓ) (Fin (1+k)) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) (hQ : Q.PosDef) (hSig : Sig.PosDef)
    (x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ))
    (hG : IsUnit ((weakIVAdjusted L (x,Q,Sig,0)).submatrix
      (Fin.natAdd 1 : Fin k → _) (Fin.natAdd 1 : Fin k → _))) :
    ContinuousAt (weakIVLIMLDeviation L β) (x,Q,Sig,0) := by
  let p : WeakIVInput (1+k) ℓ := (x,Q,Sig,0)
  have hq : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous (fun p : WeakIVInput (1+k) ℓ => p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hX := continuous_crossShift L
  have hMul {a b e : ℕ} : Continuous (fun r : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin e) ℝ =>
      r.1 * r.2) := continuous_fst.matrix_mul continuous_snd
  have hA : ContinuousAt (projected L) p := hMul.continuousAt.comp
    ((hMul.continuousAt.comp (hX.matrix_transpose.continuousAt.prodMk
      ((continuousAt_nonsingInv Q hQ.isUnit).comp hq.continuousAt))).prodMk hX.continuousAt)
  have hB : ContinuousAt (residual L) p := ht.continuousAt.add
    (hc.continuousAt.smul ((continuous_residualCorrection L).continuousAt.sub hA))
  have hBVal : residual L p = Sig := by simp [p, residual]
  have hμ : ContinuousAt (fun q => positiveIVRayleigh (projected L q) (residual L q)) p :=
    (continuousAt_positiveIVRayleigh (by omega) (projected L p) (residual L p)
      (hBVal ▸ hSig)).comp₂ hA hB
  have hg : ContinuousAt (weakIVAdjusted L) p := hA.sub (hμ.smul hB)
  exact ((PiLp.continuous_toLp 2 _).continuousAt.comp
    ((continuousAt_ivCoefficientFromMoments hG).comp hg)).sub continuousAt_const

end Hansen_METRICS.Ch12
