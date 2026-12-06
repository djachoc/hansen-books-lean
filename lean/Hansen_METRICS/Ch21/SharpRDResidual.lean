import Hansen_METRICS.Ch21.SharpRDDesign
import Hansen_METRICS.Ch19.ResidualCLT

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch21

private theorem rd_integrable_mul_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a e : Ω → ℝ} (ha : Measurable a) {B : ℝ} (hb : ∀ ω, ‖a ω‖ ≤ B)
    (he : Integrable e P) : Integrable (fun ω => a ω * e ω) P :=
  (he.norm.const_mul B).mono' (ha.aestronglyMeasurable.mul he.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _))

private theorem rd_weighted_condExp_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} (hX : Measurable X)
    {A : ℝ → ℝ} (hA : Measurable A) {N : Set ℝ} (hs : ∀ x, x ∉ N → A x = 0)
    (hW : Integrable W P) (hprod : Integrable (fun ω => A (X ω) * W ω) P)
    {g : ℝ → ℝ}
    (hG : ∀ᵐ ω ∂P, X ω ∈ N → P[W | MeasurableSpace.comap X inferInstance] ω = g (X ω)) :
    Integrable (fun ω => A (X ω) * g (X ω)) P ∧
      (∫ ω, A (X ω) * W ω ∂P) = ∫ ω, A (X ω) * g (X ω) ∂P := by
  have hXm : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (hA.comp hXm).stronglyMeasurable hprod hW
  have hEq : P[(A ∘ X) * W | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      (fun ω => A (X ω) * g (X ω)) := by
    filter_upwards [hpull, hG] with ω hω hg
    rw [hω]
    change A (X ω) * (P[W | MeasurableSpace.comap X inferInstance]) ω = A (X ω) * g (X ω)
    by_cases h : X ω ∈ N
    · rw [hg h]
    · simp [hs _ h]
  refine ⟨integrable_condExp.congr hEq, ?_⟩
  change (∫ ω, ((A ∘ X) * W) ω ∂P) = _
  rw [← integral_condExp hX.comap_le, integral_congr_ae hEq]

private theorem rd_weighted_bound_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} (hX : Measurable X)
    {A : ℝ → ℝ} (hA : Measurable A) (hA₀ : ∀ x, 0 ≤ A x)
    {N : Set ℝ} (hs : ∀ x, x ∉ N → A x = 0)
    (hW : Integrable W P) (hprod : Integrable (fun ω => A (X ω) * W ω) P)
    (hai : Integrable (A ∘ X) P) {C : ℝ}
    (hB : ∀ᵐ ω ∂P, X ω ∈ N → (P[W | MeasurableSpace.comap X inferInstance]) ω ≤ C) :
    (∫ ω, A (X ω) * W ω ∂P) ≤ C * ∫ ω, A (X ω) ∂P := by
  have hXm : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (hA.comp hXm).stronglyMeasurable hprod hW
  have hi := integrable_condExp.congr hpull
  change (∫ ω, ((A ∘ X) * W) ω ∂P) ≤ _
  rw [← integral_condExp hX.comap_le (f := (A ∘ X) * W), integral_congr_ae hpull,
    ← integral_const_mul]
  apply integral_mono_ae hi (hai.const_mul C)
  filter_upwards [hB] with ω hω
  change A (X ω) * (P[W | MeasurableSpace.comap X inferInstance]) ω ≤ C * A (X ω)
  by_cases hh : X ω ∈ N
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hω hh) (hA₀ _)
  · simp [hs _ hh]

private theorem rd_tail_power_bound {e T p : ℝ} (hT : 0 < T) (hTe : T ≤ |e|) (hp : 2 < p) :
    e ^ 2 ≤ T ^ (2 - p) * |e| ^ p := by
  have hpos : 0 < |e| := hT.trans_le hTe
  have hPow : T ^ (p - 2) ≤ |e| ^ (p - 2) := Real.rpow_le_rpow hT.le hTe (by linarith)
  rw [show (2 : ℝ) - p = -(p - 2) by ring, Real.rpow_neg hT.le,
    inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
  have hE : e ^ 2 = |e| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
  rw [hE]
  calc
    _ ≤ |e| ^ (2 : ℝ) * |e| ^ (p - 2) := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos, show (2 : ℝ) + (p - 2) = p by ring]

private theorem rd_local_square_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → ℝ} {S : Set Ω} (he : Measurable e)
    (hs : MeasurableSet S) {r : ℝ} (hr : 2 < r)
    (h : Integrable (S.indicator (fun ω => |e ω| ^ r)) P) :
    Integrable (S.indicator (fun ω => e ω ^ 2)) P := by
  refine ((integrable_const (1 : ℝ)).add h).mono'
    ((he.pow_const 2).indicator hs).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  change ‖S.indicator (fun ω => e ω ^ 2) ω‖ ≤
    1 + S.indicator (fun ω => |e ω| ^ r) ω
  by_cases hw : ω ∈ S
  · simp only [indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e ω))]
    by_cases hle : |e ω| ≤ 1
    · have hsq : e ω ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith [Real.rpow_nonneg (abs_nonneg (e ω)) r]
    · have hsq := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hle)) hr.le
      rw [Real.rpow_two, sq_abs] at hsq
      linarith
  · simp [indicator_of_notMem hw]

private theorem rd_closedSide_inside (right : Bool) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    rdClosedSide right c δ ⊆ Icc (c-δ) (c+δ) := by
  cases right <;> intro v hv <;> simp [rdClosedSide] at hv <;>
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

private theorem rd_signed_zero {K : ℝ → ℝ} {c h v : ℝ} (hh : 0 < h) (right : Bool)
    (hw : if right then v < c else c ≤ v) :
    signedKernel K right (Ch19.kernelOffset c h v) = 0 := by
  cases right
  · have hq : 0 ≤ Ch19.kernelOffset c h v := div_nonneg (sub_nonneg.mpr hw) hh.le
    simp [signedKernel, rdReflected, rdKernel, not_lt_of_ge (neg_nonpos.mpr hq)]
  · have hq : Ch19.kernelOffset c h v < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hw) hh
    simp [signedKernel, rdReflected, rdKernel, not_le_of_gt hq]

set_option maxHeartbeats 3500000 in
/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator). The signed sum of the two one-sided weighted residuals has one joint
Gaussian limit, using only residual moments on the cutoff neighborhood. -/
theorem rd_weighted_residual_clt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z P)
    (hID : ∀ i, IdentDistrib (Z i) (Z 0) P P) {c δ : ℝ} (hδ : 0 < δ)
    {m f variance : Bool → ℝ → ℝ} (hmm : ∀ right, Measurable (m right))
    (hfm : ∀ right, Measurable (f right)) (hfc : ∀ right, ContinuousOn (f right) (rdClosedSide right c δ))
    (hf₀ : ∀ right, 0 < f right c) (hvM : ∀ right, Measurable (variance right))
    (hvc : ∀ right, ContinuousOn (variance right) (rdClosedSide right c δ))
    (hdensity : ∀ right, (P.map (Prod.fst ∘ Z 0)).restrict (rdSide right c δ) =
      (volume.withDensity (fun x => ENNReal.ofReal (f right x))).restrict (rdSide right c δ))
    (hYint : Integrable (Prod.snd ∘ Z 0) P)
    (hMean : P[Prod.snd ∘ Z 0 | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] =ᵐ[P]
      fun ω => rdBySide m c (Z 0 ω).1)
    {p C : ℝ} (hp : 2 < p)
    (hLocalMoment : let e := fun ω => (Z 0 ω).2 - rdBySide m c (Z 0 ω).1
      Integrable (((Prod.fst ∘ Z 0) ⁻¹' Icc (c-δ) (c+δ)).indicator (fun ω => |e ω| ^ p)) P)
    (hMomentBound : let e := fun ω => (Z 0 ω).2 - rdBySide m c (Z 0 ω).1
      let R := ((Prod.fst ∘ Z 0) ⁻¹' Icc (c-δ) (c+δ)).indicator (fun ω => |e ω| ^ p)
      ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ Icc (c-δ) (c+δ) →
        P[R | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] ω ≤ C)
    (hVar : let e := fun ω => (Z 0 ω).2 - rdBySide m c (Z 0 ω).1
      let S := ((Prod.fst ∘ Z 0) ⁻¹' Icc (c-δ) (c+δ)).indicator (fun ω => e ω ^ 2)
      ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ Icc (c-δ) (c+δ) →
        P[S | MeasurableSpace.comap (Prod.fst ∘ Z 0) inferInstance] ω =
          rdBySide variance c (Z 0 ω).1)
    {K : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hKs : ∀ u, a < |u| → K u = 0)
    {G : Bool → ℝ → ℝ} (hGm : ∀ right, Measurable (G right))
    (hGzero : ∀ right u, signedKernel K right u = 0 → G right u = 0)
    {B : ℝ} (hB : 0 < B) (hGb : ∀ right u, ‖G right u‖ ≤ B)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h₀ : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun (n : ℕ) => (n : ℝ) * h n) atTop atTop) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
      Ch19.normalizedKernelSum Z h (fun n z =>
        (G true (Ch19.kernelOffset c (h n) z.1) + G false (Ch19.kernelOffset c (h n) z.1)) *
          (z.2 - rdBySide m c z.1)) n ω)
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (((∫ u, G true u ^ 2) * (f true c * variance true c)) +
        (∫ u, G false u ^ 2) * (f false c * variance false c)).toNNReal) := by
  let D := P.map (Z 0)
  have hD : IsProbabilityMeasure D := inferInstanceAs (IsProbabilityMeasure (P.map (Z 0)))
  let X := Prod.fst ∘ Z 0
  let N := Icc (c-δ) (c+δ)
  let e := fun z : ℝ × ℝ => z.2 - rdBySide m c z.1
  let K₀ := fun n right v => G right (Ch19.kernelOffset c (h n) v)
  let L := fun n (v : ℝ) => N.indicator (fun v => K₀ n true v + K₀ n false v) v
  let A₀ := fun n right (v : ℝ) => N.indicator (fun v => K₀ n right v ^ 2) v
  let U := fun n (z : ℝ × ℝ) => L n z.1 * e z / Real.sqrt (h n)
  let A := fun n v => L n v ^ 2
  let S := (X ⁻¹' N).indicator (fun ω => e (Z 0 ω) ^ 2)
  let R := (X ⁻¹' N).indicator (fun ω => |e (Z 0 ω)| ^ p)
  have hN : MeasurableSet N := measurableSet_Icc
  have hX : Measurable X := measurable_fst.comp (hZm 0)
  have he : Measurable e := measurable_snd.sub ((rd_measurable_bySide hmm c).comp measurable_fst)
  have hEm : Measurable (e ∘ Z 0) := he.comp (hZm 0)
  have hEi : Integrable (e ∘ Z 0) P := hYint.sub (integrable_condExp.congr hMean)
  have hEzero : P[e ∘ Z 0 | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
    have hX' : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X :=
      measurable_iff_comap_le.mpr le_rfl
    let g := rdBySide m c ∘ X
    have hg := (integrable_condExp.congr hMean : Integrable g P)
    have hgm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g :=
      ((rd_measurable_bySide hmm c).comp hX').stronglyMeasurable
    change P[(Prod.snd ∘ Z 0) - g | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0
    have hgm' := condExp_of_stronglyMeasurable hX.comap_le hgm hg
    filter_upwards [condExp_sub hYint hg (MeasurableSpace.comap X inferInstance), hMean] with ω h₁ h₂
    rw [h₁, hgm', Pi.sub_apply, Pi.zero_apply]
    exact sub_eq_zero.mpr h₂
  have hSi : Integrable S P := rd_local_square_integrable hEm (hX hN) hp hLocalMoment
  have hK₀ n right : Measurable (K₀ n right) := by
    unfold K₀ Ch19.kernelOffset
    exact (hGm _).comp (by fun_prop)
  have hA₀ n right : Measurable (A₀ n right) := ((hK₀ n right).pow_const 2).indicator hN
  have hL n : Measurable (L n) := ((hK₀ n true).add (hK₀ n false)).indicator hN
  have hAm n : Measurable (A n) := (hL n).pow_const 2
  have hUm n : Measurable (U n) := ((hL n).comp measurable_fst).mul he |>.div_const _
  have hLzero (n : ℕ) (v : ℝ) (hv : v ∉ N) : L n v = 0 := indicator_of_notMem hv _
  have hAzero (n : ℕ) (v : ℝ) (hv : v ∉ N) : A n v = 0 := by simp [A, hLzero n v hv]
  have hA₀zero (n : ℕ) (right : Bool) (v : ℝ) (hv : v ∉ N) : A₀ n right v = 0 :=
    indicator_of_notMem hv _
  have hLb n v : ‖L n v‖ ≤ 2 * B := by
    by_cases hv : v ∈ N
    · rw [show L n v = K₀ n true v + K₀ n false v from indicator_of_mem hv _]
      have ht : ‖K₀ n true v‖ ≤ B := hGb true _
      have hf : ‖K₀ n false v‖ ≤ B := hGb false _
      exact (norm_add_le _ _).trans ((add_le_add ht hf).trans_eq (by ring))
    · rw [hLzero n v hv, norm_zero]
      linarith
  have hAb n v : ‖A n v‖ ≤ (2 * B) ^ 2 := by
    simpa only [A, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hLb n v) 2
  have hA₀b n right v : ‖A₀ n right v‖ ≤ B ^ 2 := by
    by_cases hv : v ∈ N
    · rw [show A₀ n right v = K₀ n right v ^ 2 from indicator_of_mem hv _]
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGb right _) 2
    · simp [hA₀zero n right v hv, sq_nonneg]
  have hUp n : MemLp (U n ∘ Z 0) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hUm n).comp (hZm 0)).aestronglyMeasurable]
    have hProd := rd_integrable_mul_bounded ((hAm n).comp hX) (fun ω => hAb n (X ω)) hSi
    have hEq : (fun ω => (U n (Z 0 ω)) ^ 2) = fun ω => (h n)⁻¹ * (A n (X ω) * S ω) := by
      funext ω
      dsimp only [U, Function.comp_apply, A]
      rw [div_pow, mul_pow, Real.sq_sqrt (hh n).le]
      by_cases hw : X ω ∈ N
      · rw [show S ω = e (Z 0 ω)^2 from
          indicator_of_mem (show ω ∈ X ⁻¹' N from hw) _]
        change _ = (h n)⁻¹ * (L n (Z 0 ω).1 ^ 2 * e (Z 0 ω) ^ 2)
        ring
      · have hz : L n (Z 0 ω).1 = 0 := hLzero n _ hw
        change L n (Z 0 ω).1 ^ 2 * e (Z 0 ω) ^ 2 / h n =
          (h n)⁻¹ * (L n (Z 0 ω).1 ^ 2 * S ω)
        simp [hz]
    change Integrable (fun ω => U n (Z 0 ω) ^ 2) P
    rw [hEq]
    exact hProd.const_mul _
  have hUD n : MemLp (U n) 2 D :=
    (memLp_map_measure_iff (hUm n).aestronglyMeasurable (hZm 0).aemeasurable).2 (hUp n)
  have hU0 n : (∫ z, U n z ∂D) = 0 := by
    rw [integral_map (hZm 0).aemeasurable (hUm n).aestronglyMeasurable]
    let b := fun v => L n v / Real.sqrt (h n)
    have hEq : (fun ω => U n (Z 0 ω)) = fun ω => b (X ω) * (e ∘ Z 0) ω := by
      funext ω
      dsimp [U, b, X]
      ring
    rw [hEq, Ch19.local_weighted_integral hX ((hL n).div_const _) hEi
      (hEq ▸ (hUp n).integrable one_le_two) (g := fun _ => 0) hEzero]
    simp
  have hsupp : ∀ᶠ n in atTop, ∀ right v, K₀ n right v ≠ 0 →
      v ∈ rdSide right c δ ∩ rdClosedSide right c δ := by
    filter_upwards [rd_offset_side (K := K) ha hδ hh h₀ hKs true,
      rd_offset_side (K := K) ha hδ hh h₀ hKs false] with n ht hf
    intro right v hv
    have heq : c + Ch19.kernelOffset c (h n) v * h n = v := by
      dsimp [Ch19.kernelOffset]
      rw [div_mul_cancel₀ _ (hh n).ne']
      ring
    have ht' : signedKernel K right (Ch19.kernelOffset c (h n) v) ≠ 0 :=
      fun hz => hv (hGzero _ _ hz)
    rw [← heq]
    cases right
    · exact hf _ ht'
    · exact ht _ ht'
  have hsplit n v : A n v = A₀ n true v + A₀ n false v := by
    by_cases hv : v ∈ N
    · change L n v ^ 2 = _
      rw [show L n v = K₀ n true v + K₀ n false v from indicator_of_mem hv _,
        show A₀ n true v = K₀ n true v ^ 2 from indicator_of_mem hv _,
        show A₀ n false v = K₀ n false v ^ 2 from indicator_of_mem hv _]
      rcases lt_or_ge v c with h | h
      · simp [K₀, hGzero _ _ (rd_signed_zero (K := K) (hh n) true h)]
      · simp [K₀, hGzero _ _ (rd_signed_zero (K := K) (hh n) false h)]
    · simp [hAzero n v hv, hA₀zero n _ v hv]
  have hPull n right := rd_weighted_condExp_local hX (hA₀ n right) (hA₀zero n right)
    hSi (rd_integrable_mul_bounded ((hA₀ n right).comp hX) (fun ω => hA₀b n right (X ω)) hSi) hVar
  have hVarRep : ∀ᶠ n in atTop, (∫ z, U n z ^ 2 ∂D) =
      (h n)⁻¹ * (∫ ω, K₀ n true (X ω)^2 * variance true (X ω) ∂P) +
      (h n)⁻¹ * (∫ ω, K₀ n false (X ω)^2 * variance false (X ω) ∂P) := by
    filter_upwards [hsupp] with n hs
    have ht (right : Bool) : (fun ω => A₀ n right (X ω) * rdBySide variance c (X ω)) =
        (fun ω => K₀ n right (X ω)^2 * variance right (X ω)) := by
      funext ω
      by_cases hne : K₀ n right (X ω) = 0
      · by_cases hmem : X ω ∈ N
        · simp [A₀, hmem, hne]
        · simp [A₀, hmem, hne]
      · have hside := (hs right _ hne).1
        have hmem := rd_closedSide_inside right c hδ.le (hs right _ hne).2
        rw [show A₀ n right (X ω) = K₀ n right (X ω)^2 from indicator_of_mem hmem _]
        cases right
        · have hx : X ω < c := (show X ω ∈ Ico (c-δ) c from hside).2
          simp [rdBySide, hx]
        · have hx : c ≤ X ω := (show X ω ∈ Icc c (c+δ) from hside).1
          simp [rdBySide, not_lt.mpr hx]
    rw [integral_map (hZm 0).aemeasurable ((hUm n).pow_const 2).aestronglyMeasurable]
    have heq : (fun ω => U n (Z 0 ω) ^ 2) = fun ω => (h n)⁻¹ *
        (A₀ n true (X ω) * S ω + A₀ n false (X ω) * S ω) := by
      funext ω
      change (L n (X ω) * e (Z 0 ω) / Real.sqrt (h n)) ^ 2 = _
      rw [div_pow, mul_pow, Real.sq_sqrt (hh n).le, ← add_mul, ← hsplit]
      by_cases hw : X ω ∈ N
      · rw [show S ω = e (Z 0 ω)^2 from
          indicator_of_mem (show ω ∈ X ⁻¹' N from hw) _]
        dsimp only [A]
        ring
      · simp [hLzero n _ hw, hAzero n _ hw]
    have hInt (side : Bool) : Integrable (fun ω => A₀ n side (X ω) * S ω) P :=
      rd_integrable_mul_bounded ((hA₀ n side).comp hX) (fun ω => hA₀b n side (X ω)) hSi
    rw [heq, integral_const_mul, integral_add (hInt true) (hInt false),
      (hPull n true).2, (hPull n false).2, ht true, ht false, mul_add]
  have hPop {g : Bool → ℝ → ℝ} (hgm : ∀ right, Measurable (g right))
      (hgc : ∀ right, ContinuousOn (g right) (rdClosedSide right c δ)) (right : Bool) :
      Tendsto (fun n => (h n)⁻¹ * ∫ ω, K₀ n right (X ω)^2 * g right (X ω) ∂P) atTop
        (𝓝 ((∫ u, G right u ^ 2) * (f right c * g right c))) := by
    have hGs (u : ℝ) (hu : a < |u|) : G right u ^ 2 = 0 := by
      have hzero : signedKernel K right u = 0 := by
        have hz : K (rdReflected right u) = 0 := by
          apply hKs
          cases right <;> simpa [rdReflected] using hu
        simp only [signedKernel, rdKernel, hz, ite_self]
      simp [hGzero _ _ hzero]
    have hLocal : ∀ᶠ n in atTop, ∀ u, G right u ^ 2 ≠ 0 →
        c + u * h n ∈ rdSide right c δ ∩ rdClosedSide right c δ :=
      (rd_offset_side (K := K) ha hδ hh h₀ hKs right).mono
        fun n hn u hu => hn u (fun hz => hu (by simp [hGzero _ _ hz]))
    have hb u : ‖G right u ^ 2‖ ≤ B ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGb _ _) 2
    simpa only [K₀, Ch19.kernelOffset, max_eq_left (hf₀ right).le] using
      rd_population_kernel_limit hX (rd_measurable_side right c δ) (hfm right) (hgm right)
        ((hGm right).pow_const 2) (hdensity right) ha hb hGs
        (hfc right c (rd_mem_closedSide right hδ.le)) (hgc right c (rd_mem_closedSide right hδ.le))
        hh h₀ hLocal
  have hvar : Tendsto (fun n => ∫ z, (centeredScalarRow D U n z) ^ 2 ∂D) atTop
      (𝓝 (((∫ u, G true u ^ 2) * (f true c * variance true c)) +
        (∫ u, G false u ^ 2) * (f false c * variance false c))) := by
    simp_rw [centeredScalarRow, hU0, sub_zero]
    exact ((hPop hvM hvc true).add (hPop hvM hvc false)).congr' (hVarRep.mono fun _ eq => eq.symm)
  have hAint n : Integrable (A n ∘ X) P :=
    rd_integrable_mul_bounded ((hAm n).comp hX) (fun ω => hAb n (X ω)) (integrable_const 1) |>.congr
      (Eventually.of_forall fun _ => mul_one _)
  have hAmean : Tendsto (fun n => (h n)⁻¹ * ∫ ω, A n (X ω) ∂P) atTop
      (𝓝 ((∫ u, G true u ^ 2) * f true c + (∫ u, G false u ^ 2) * f false c)) := by
    have ht := hPop (g := fun _ _ => 1) (fun _ => measurable_const)
      (fun _ => continuousOn_const) true
    have hf := hPop (g := fun _ _ => 1) (fun _ => measurable_const)
      (fun _ => continuousOn_const) false
    simp only [mul_one] at ht hf
    refine (ht.add hf).congr' ?_
    filter_upwards [hsupp] with n hn
    have heq (right : Bool) : (fun ω => A₀ n right (X ω)) =
        fun ω => K₀ n right (X ω) ^ 2 := by
      funext ω
      by_cases hw : X ω ∈ N
      · exact indicator_of_mem hw _
      · have hz : K₀ n right (X ω) = 0 :=
          not_not.mp (fun hne => hw (rd_closedSide_inside right c hδ.le (hn right _ hne).2))
        simp [hA₀zero _ _ _ hw, hz]
    have hInt right : Integrable (fun ω => A₀ n right (X ω)) P :=
      rd_integrable_mul_bounded ((hA₀ n right).comp hX) (fun ω => hA₀b n right (X ω))
        (integrable_const 1) |>.congr (Eventually.of_forall fun _ => mul_one _)
    simp_rw [hsplit]
    rw [integral_add (hInt true) (hInt false), heq true, heq false, mul_add]
  have hR₀ (ω : Ω) : 0 ≤ R ω := by
    by_cases hw : X ω ∈ N <;> simp [R, hw, Real.rpow_nonneg]
  have hprod n : Integrable (fun ω => A n (X ω) * R ω) P :=
    rd_integrable_mul_bounded ((hAm n).comp hX) (fun ω => hAb n (X ω)) hLocalMoment
  have hRbound n : (∫ ω, A n (X ω) * R ω ∂P) ≤ C * ∫ ω, A n (X ω) ∂P :=
    rd_weighted_bound_local hX (hAm n) (fun _ => sq_nonneg _) (hAzero n)
      hLocalMoment (hprod n) (hAint n) hMomentBound
  have hLin (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ => ∫⁻ z in
        {z | ε * Real.sqrt n < |centeredScalarRow D U n z|},
        ENNReal.ofReal ((centeredScalarRow D U n z) ^ 2) ∂D) atTop (𝓝 0) := by
    simp_rw [centeredScalarRow, hU0, sub_zero]
    let cap := 2 * B
    have hcap : 0 < cap := by dsimp [cap]; positivity
    let s := fun n : ℕ => ε * Real.sqrt ((n : ℝ) * h n) / cap
    have hs : Tendsto s atTop atTop := by
      have hroot : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * h n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hnh
      refine (hroot.const_mul_atTop (div_pos hε hcap)).congr' (Eventually.of_forall fun n => ?_)
      dsimp only [s]
      ring
    have hpow : Tendsto (fun n => s n ^ (2 - p)) atTop (𝓝 0) := by
      change Tendsto ((fun v : ℝ => v ^ (2 - p)) ∘ s) atTop (𝓝 0)
      rw [show (2 : ℝ) - p = -(p - 2) by ring]
      exact (tendsto_rpow_neg_atTop (show 0 < p - 2 by linarith)).comp hs
    let W := fun n => ENNReal.ofReal (s n ^ (2 - p) * (C * ((h n)⁻¹ * ∫ ω, A n (X ω) ∂P)))
    have hW : Tendsto W atTop (𝓝 0) := by
      have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
      have hLim := hpow.mul (hC.mul hAmean)
      change Tendsto (ENNReal.ofReal ∘ _) atTop (𝓝 0)
      simpa only [zero_mul, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hLim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs₀ : 0 < s n := div_pos (mul_pos hε (Real.sqrt_pos.2 (mul_pos hn' (hh n)))) hcap
    let J := {z : ℝ × ℝ | ε * Real.sqrt n < |U n z|}
    have hJ : MeasurableSet J := measurableSet_lt measurable_const (hUm n).abs
    let V := fun ω => (h n)⁻¹ * s n ^ (2 - p) * (A n (X ω) * R ω)
    have hV : Integrable V P := (hprod n).const_mul _
    have hv₀ (ω : Ω) : 0 ≤ V ω :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hh n).le) (Real.rpow_nonneg hs₀.le _))
        (mul_nonneg (sq_nonneg _) (hR₀ ω))
    change (∫⁻ z in J, ENNReal.ofReal (U n z ^ 2) ∂D) ≤ W n
    rw [← lintegral_indicator hJ,
      lintegral_map (((hUm n).pow_const 2).ennreal_ofReal.indicator hJ) (hZm 0)]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂P := by
        apply lintegral_mono
        intro ω
        change J.indicator (fun z => ENNReal.ofReal (U n z ^ 2)) (Z 0 ω) ≤ ENNReal.ofReal (V ω)
        by_cases hω : Z 0 ω ∈ J
        · rw [indicator_of_mem hω]
          apply ENNReal.ofReal_le_ofReal
          have hTa : ε * Real.sqrt n < |U n (Z 0 ω)| := hω
          have hroot : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
          have hGne : L n (X ω) ≠ 0 := by
            intro hz
            have heq : U n (Z 0 ω) = 0 := by
              change L n (X ω) * e (Z 0 ω) / _ = 0
              simp [hz]
            rw [heq, abs_zero] at hTa
            exact (not_lt_of_ge (mul_nonneg hε.le (Real.sqrt_nonneg _))) hTa
          have hωN : X ω ∈ N := by
            by_contra hz
            exact hGne (hLzero _ _ hz)
          have hTh : s n ≤ |e (Z 0 ω)| := by
            change ε * Real.sqrt n < |L n (X ω) * e (Z 0 ω) / Real.sqrt (h n)| at hTa
            rw [abs_div, abs_mul, abs_of_pos hroot, lt_div_iff₀ hroot] at hTa
            have hKbound : |L n (X ω)| ≤ cap := by simpa only [Real.norm_eq_abs] using hLb n (X ω)
            have hh' := hTa.le.trans (mul_le_mul_of_nonneg_right hKbound (abs_nonneg _))
            dsimp only [s]
            rw [Real.sqrt_mul hn'.le, div_le_iff₀ hcap]
            simpa only [mul_assoc, mul_comm cap] using hh'
          have hPow := rd_tail_power_bound hs₀ hTh hp
          change (L n (X ω) * e (Z 0 ω) / Real.sqrt (h n)) ^ 2 ≤ V ω
          rw [div_pow, mul_pow, Real.sq_sqrt (hh n).le]
          dsimp only [V, A, R]
          rw [indicator_of_mem (show ω ∈ X ⁻¹' N from hωN)]
          have hb := mul_le_mul_of_nonneg_left hPow
            (mul_nonneg ((hh n).le |> inv_nonneg.mpr) (sq_nonneg (L n (X ω))))
          exact le_of_eq_of_le (by ring) (hb.trans_eq (by ring))
        · rw [indicator_of_notMem hω]
          exact zero_le
      _ = ENNReal.ofReal ((h n)⁻¹ * s n ^ (2 - p) * ∫ ω, A n (X ω) * R ω ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hV (Eventually.of_forall hv₀)]
        exact congrArg ENNReal.ofReal (integral_const_mul _ _)
      _ ≤ W n := by
        apply ENNReal.ofReal_le_ofReal
        have hsf : 0 ≤ (h n)⁻¹ * s n ^ (2 - p) :=
          mul_nonneg (inv_nonneg.mpr (hh n).le) (Real.rpow_nonneg hs₀.le _)
        have hmul := mul_le_mul_of_nonneg_left (hRbound n) hsf
        exact hmul.trans_eq (by ring)
  have hCLT := tendstoInDistribution_triangular_iid_lindeberg_real D P Z hZm
    hInd hID rfl U hUm hUD hvar hLin
  have hEq : (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i : Fin n, (U n (Z i ω) - ∫ z, U n z ∂D)) =
      fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        Ch19.normalizedKernelSum Z h (fun n z => L n z.1 * e z) n ω := by
    funext n ω
    simp only [hU0, sub_zero, U, Ch19.normalizedKernelSum, smul_eq_mul, ← Finset.sum_div]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
    have hhr : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh n)
    rw [Real.sqrt_mul hn'.le (h n)]
    field_simp [hn'.ne', (hh n).ne', hnr.ne', hhr.ne']
    rw [Real.sq_sqrt hn'.le, Real.sq_sqrt (hh n).le]
    ring
  rw [hEq] at hCLT
  refine ⟨fun n => ?_, hCLT.aemeasurable_limit, hCLT.tendsto.congr' ?_⟩
  · apply Measurable.aemeasurable
    unfold Ch19.normalizedKernelSum
    apply measurable_const.mul
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun i _ =>
      (((hK₀ n true).add (hK₀ n false)).comp (measurable_fst.comp (hZm i))).mul
        (he.comp (hZm i)))
  · filter_upwards [hsupp] with n hn
    have hLv (v : ℝ) : L n v = K₀ n true v + K₀ n false v := by
      by_cases hv : v ∈ N
      · exact indicator_of_mem hv _
      · have hz (right : Bool) : K₀ n right v = 0 := by
          by_contra hne
          exact hv (rd_closedSide_inside right c hδ.le (hn right v hne).2)
        simp [hLzero n v hv, hz]
    apply Subtype.ext
    apply Measure.map_congr
    refine Eventually.of_forall fun ω => ?_
    simp only [Ch19.normalizedKernelSum, hLv, K₀, e]

end Hansen_METRICS.Ch21
