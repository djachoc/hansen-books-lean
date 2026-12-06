import Hansen_METRICS.Ch12.WeakIVMoments

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius
open Hansen_PSE.Common

namespace Hansen_METRICS.Ch12

/-- Local perturbations of two sample readouts with a vanishing deterministic
coefficient leave their cross-moment probability limit unchanged. -/
theorem local_sampleCrossMat_wlln {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsFiniteMeasure P] {V : ℕ → Ω → T} {m p : ℕ}
    (hind : iIndepFun V P) (hid : ∀ i, IdentDistrib (V i) (V 0) P P)
    (a b : T → EuclideanSpace ℝ (Fin m)) (c d : T → EuclideanSpace ℝ (Fin p))
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (ha2 : MemLp (a ∘ V 0) 2 P) (hb2 : MemLp (b ∘ V 0) 2 P)
    (hc2 : MemLp (c ∘ V 0) 2 P) (hd2 : MemLp (d ∘ V 0) 2 P)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n => sampleCrossMat (fun i ω => a (V i ω) + t n • b (V i ω))
        (fun i ω => c (V i ω) + t n • d (V i ω)) n)
      atTop (fun _ => popCrossMat P (a ∘ V 0) (c ∘ V 0)) := by
  let ac := sampleCrossMat (fun i => a ∘ V i) (fun i => c ∘ V i)
  let bc := sampleCrossMat (fun i => b ∘ V i) (fun i => c ∘ V i)
  let ad := sampleCrossMat (fun i => a ∘ V i) (fun i => d ∘ V i)
  let bd := sampleCrossMat (fun i => b ∘ V i) (fun i => d ∘ V i)
  have hac := iid_sampleCrossMat_wlln hind hid a c ha hc ha2 hc2
  have hbc := iid_sampleCrossMat_wlln hind hid b c hb hc hb2 hc2
  have had := iid_sampleCrossMat_wlln hind hid a d ha hd ha2 hd2
  have hbd := iid_sampleCrossMat_wlln hind hid b d hb hd hb2 hd2
  have htP : TendstoInMeasure P (fun n (_ : Ω) => t n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => ht)
  let M := Matrix (Fin m) (Fin p) ℝ
  let F (x : M × M × M × M × ℝ) : M :=
    x.1 + x.2.2.2.2 • x.2.1 + x.2.2.2.2 • x.2.2.1 + x.2.2.2.2^2 • x.2.2.2.1
  have hf : Continuous F := by unfold F; fun_prop
  have h := tendstoInMeasure_comp_continuousAt_const (h := F) hf.continuousAt
    (tendstoInMeasure_prodMk_const hac (tendstoInMeasure_prodMk_const hbc
      (tendstoInMeasure_prodMk_const had (tendstoInMeasure_prodMk_const hbd htP))))
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · change ac n ω + t n • bc n ω + t n • ad n ω + t n^2 • bd n ω =
      sampleCrossMat (fun i ω => a (V i ω) + t n • b (V i ω))
        (fun i ω => c (V i ω) + t n • d (V i ω)) n ω
    ext i j
    simp only [ac,bc,ad,bd,sampleCrossMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hPoly (q : ℕ) :
        (a (V q ω) i + t n * b (V q ω) i) * (c (V q ω) j + t n * d (V q ω) j) =
          a (V q ω) i * c (V q ω) j + t n * (b (V q ω) i * c (V q ω) j) +
            t n * (a (V q ω) i * d (V q ω) j) + t n^2 * (b (V q ω) i * d (V q ω) j) := by ring
    simp_rw [hPoly, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp [F]

private theorem continuous_matrixVectorIV {k p : ℕ} :
    Continuous (fun q : Matrix (Fin k) (Fin p) ℝ × (Fin p → ℝ) =>
      (WithLp.toLp 2 (q.1 *ᵥ q.2) : EuclideanSpace ℝ (Fin k))) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_fst.matrix_mulVec continuous_snd

private theorem weakIV_sampleCross_column {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (Ch07.sampleCross X Y n ω).ofLp =
      fun j => sampleCrossMat X (fun i x => (WithLp.toLp 2 (fun _ : Fin 1 => Y i x))) n ω j 0 := by
  ext j
  simp [Ch07.sampleCross, sampleCrossMat, WithLp.ofLp_sum, Matrix.sum_apply, mul_comm]

/-- ECON Theorem 12.18. The OLS coefficient under the local-to-zero design
has the population reduced-form projection as its probability limit. -/
theorem weakIV_ols_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin (1+k))} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (u i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (u i ω, Z i ω)) (fun ω => (u 0 ω, Z 0 ω)) P P)
    (hu2 : MemLp (u 0) 2 P) (hZ2 : MemLp (Z 0) 2 P)
    (hSig : (popCrossMat P (u 0) (u 0)).PosDef)
    (C : Matrix (Fin ℓ) (Fin k) ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    let u₁ : ℕ → Ω → ℝ := fun i ω => u i ω (Fin.castAdd k (0 : Fin 1))
    let u₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
      fun i ω => WithLp.toLp 2 fun j => u i ω (Fin.natAdd 1 j)
    let e : ℕ → Ω → ℝ := fun i ω => u₁ i ω - ⟪u₂ i ω, β⟫
    let X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n i ω =>
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (Cᵀ *ᵥ (Z i ω).ofLp) + u₂ i ω
    let Y : ℕ → ℕ → Ω → ℝ := fun n i ω => ⟪X n i ω, β⟫ + e i ω
    let Sig := popCrossMat P (u 0) (u 0)
    let Sig22 : Matrix (Fin k) (Fin k) ℝ := Sig.submatrix (Fin.natAdd 1) (Fin.natAdd 1)
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => (1 : ℝ)) (fun j => -β j)
    let Sig2e : Fin k → ℝ := fun j => ∑ q, Sig (Fin.natAdd 1 j) q * γ q
    let β_ols : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
      WithLp.toLp 2 ((sampleCrossMat (X n) (X n) n ω)⁻¹ *ᵥ (Ch07.sampleCross (X n) (Y n) n ω).ofLp)
    TendstoInMeasure P (fun n ω => β_ols n ω - β) atTop
      (fun _ => WithLp.toLp 2 (Sig22⁻¹ *ᵥ Sig2e)) := by
  intro u₁ u₂ e X Y Sig Sig22 γ Sig2e β_ols
  let V (i : ℕ) (ω : Ω) := (u i ω, Z i ω)
  let U := EuclideanSpace ℝ (Fin (1+k))
  let I := EuclideanSpace ℝ (Fin ℓ)
  let a (q : U × I) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j => q.1 (Fin.natAdd 1 j))
  let b (q : U × I) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Cᵀ *ᵥ q.2.ofLp)
  let c (q : U × I) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 (fun _ => q.1 (Fin.castAdd k (0 : Fin 1)))
  let d (q : U × I) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ⟪b q, β⟫)
  have ha : Continuous a := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_apply 2 _ (Fin.natAdd 1 i)).comp continuous_fst)
  have hb : Continuous b := continuous_matrixVectorIV.comp
    (continuous_const.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (PiLp.continuous_apply 2 _ (Fin.castAdd k (0 : Fin 1))).comp continuous_fst)
  have hd : Continuous d := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => hb.inner continuous_const)
  have ha2 : MemLp (a ∘ V 0) 2 P :=
    memLp_piLp_iff.mpr fun j => hu2.eval_piLp (Fin.natAdd 1 j)
  have hb2 : MemLp (b ∘ V 0) 2 P :=
    (Matrix.toEuclideanLin Cᵀ).toContinuousLinearMap.comp_memLp' hZ2
  have hc2 : MemLp (c ∘ V 0) 2 P :=
    memLp_piLp_iff.mpr fun _ => hu2.eval_piLp (Fin.castAdd k (0 : Fin 1))
  have hd2 : MemLp (d ∘ V 0) 2 P :=
    memLp_piLp_iff.mpr fun _ => (innerSLFlip ℝ β).comp_memLp' hb2
  let t (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hX (n i : ℕ) (ω : Ω) : X n i ω = a (V i ω) + t n • b (V i ω) := by
    change t n • b (V i ω) + a (V i ω) = _
    exact add_comm _ _
  have hY (n i : ℕ) (ω : Ω) :
      (WithLp.toLp 2 (fun _ : Fin 1 => Y n i ω)) = c (V i ω) + t n • d (V i ω) := by
    apply PiLp.ext
    intro j
    change ⟪X n i ω,β⟫ + (u₁ i ω - ⟪u₂ i ω,β⟫) = u₁ i ω + t n * ⟪b (V i ω),β⟫
    rw [hX, inner_add_left, real_inner_smul_left]
    change ⟪u₂ i ω,β⟫ + t n * ⟪b (V i ω),β⟫ + (u₁ i ω - ⟪u₂ i ω,β⟫) = _
    ring
  have hXFun (n : ℕ) : X n = fun i ω => a (V i ω) + t n • b (V i ω) := by
    funext i ω
    exact hX n i ω
  have hYFun (n : ℕ) :
      (fun i ω => WithLp.toLp 2 (fun _ : Fin 1 => Y n i ω)) =
        fun i ω => c (V i ω) + t n • d (V i ω) := by
    funext i ω
    exact hY n i ω
  have hXX := local_sampleCrossMat_wlln hindep hident a b a b
    ha.measurable hb.measurable ha.measurable hb.measurable ha2 hb2 ha2 hb2 t ht
  have hXY := local_sampleCrossMat_wlln hindep hident a b c d
    ha.measurable hb.measurable hc.measurable hd.measurable ha2 hb2 hc2 hd2 t ht
  let K := popCrossMat P (a ∘ V 0) (c ∘ V 0)
  have hG : TendstoInMeasure P (fun n => sampleCrossMat (X n) (X n) n)
      atTop (fun _ => Sig22) := by
    refine hXX.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    exact congrArg (fun A => sampleCrossMat A A n ω) (hXFun n).symm
  have hH : TendstoInMeasure P (fun n =>
      sampleCrossMat (X n) (fun i ω => WithLp.toLp 2 (fun _ : Fin 1 => Y n i ω)) n)
      atTop (fun _ => K) := by
    refine hXY.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    exact congrArg₂ (fun A B => sampleCrossMat A B n ω) (hXFun n).symm (hYFun n).symm
  have hInj : Function.Injective (Fin.natAdd 1 : Fin k → Fin (1+k)) := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  have h22 : Sig22.PosDef := hSig.submatrix hInj
  have hd22 : IsUnit Sig22.det := (Matrix.isUnit_iff_isUnit_det _).1 h22.isUnit
  have hcInv : ContinuousAt (fun A : Matrix (Fin k) (Fin k) ℝ => A⁻¹) Sig22 := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hd22)
  have hGinv := tendstoInMeasure_comp_continuousAt_const hcInv hG
  let F (q : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin 1) ℝ) :=
    (WithLp.toLp 2 (q.1 *ᵥ fun j => q.2 j 0) : EuclideanSpace ℝ (Fin k)) - β
  have hF : Continuous F :=
    (continuous_matrixVectorIV.comp (continuous_fst.prodMk (continuous_pi fun j =>
      continuous_snd.matrix_elem j 0))).sub continuous_const
  have hZ := tendstoInMeasure_comp_continuousAt_const (h := F) hF.continuousAt
    (tendstoInMeasure_prodMk_const hGinv hH)
  refine hZ.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => ?_)
  · change (WithLp.toLp 2 ((sampleCrossMat (X n) (X n) n ω)⁻¹ *ᵥ
      (fun j => sampleCrossMat (X n)
        (fun i ω => WithLp.toLp 2 (fun _ : Fin 1 => Y n i ω)) n ω j 0))) - β = _
    rw [← weakIV_sampleCross_column]
  · let s₁ (j : Fin k) := K j 0
    have hSplit : Sig2e = s₁ - Sig22 *ᵥ β.ofLp := by
      ext j
      simp [Sig2e,s₁,γ,Sig22,K,Sig,popCrossMat,a,c,V, Matrix.mulVec,dotProduct,
        Fin.sum_univ_add, Finset.sum_neg_distrib, mul_neg, sub_eq_add_neg]
    apply PiLp.ext
    intro j
    change (Sig22⁻¹ *ᵥ s₁) j - β j = (Sig22⁻¹ *ᵥ Sig2e) j
    rw [hSplit, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd22,
      Matrix.one_mulVec]
    rfl

end Hansen_METRICS.Ch12

