import Hansen_METRICS.Ch12.WeakIVLimitAlgebra
import Hansen_METRICS.Ch12.WeakIVGaussianRank

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Matrix Topology Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12

private def weakIVJoinColumn {k ℓ : ℕ} (x : Fin ℓ → ℝ)
    (A : Matrix (Fin ℓ) (Fin k) ℝ) : Matrix (Fin ℓ) (Fin (1+k)) ℝ :=
  Matrix.of fun i => Fin.addCases (fun _ => x i) (fun j => A i j)

private def weakIVEmbedTrailing {k : ℕ} (v : Fin k → ℝ) : Fin (1+k) → ℝ :=
  Fin.addCases (fun _ => 0) v

private theorem weakIVEmbedTrailing_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) :
    weakIVEmbedTrailing v ≠ 0 := by
  intro h
  apply hv
  funext i
  simpa only [weakIVEmbedTrailing, Fin.addCases_right, Pi.zero_apply] using
    congrFun h (Fin.natAdd 1 i)

private theorem weakIVMulVec_embed {k ℓ : ℕ} (x : Fin ℓ → ℝ)
    (A : Matrix (Fin ℓ) (Fin k) ℝ) (v : Fin k → ℝ) :
    weakIVJoinColumn x A *ᵥ weakIVEmbedTrailing v = A *ᵥ v := by
  funext i
  simp [weakIVJoinColumn, weakIVEmbedTrailing, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private theorem weakIVQuad_embed {k : ℕ} (G : Matrix (Fin (1+k)) (Fin (1+k)) ℝ)
    (v : Fin k → ℝ) :
    weakIVEmbedTrailing v ⬝ᵥ (G *ᵥ weakIVEmbedTrailing v) =
      v ⬝ᵥ (G.submatrix (Fin.natAdd 1) (Fin.natAdd 1) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_add, weakIVEmbedTrailing,
    Fin.addCases_left, Fin.addCases_right, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, Matrix.submatrix_apply]

private theorem weakIVJoinedGram_trailing {k ℓ : ℕ} (x : Fin ℓ → ℝ)
    (A : Matrix (Fin ℓ) (Fin k) ℝ) (M : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    ((weakIVJoinColumn x A)ᵀ * M * weakIVJoinColumn x A).submatrix
      (Fin.natAdd 1) (Fin.natAdd 1) = Aᵀ * M * A := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    weakIVJoinColumn, Matrix.of_apply, Fin.addCases_right]

set_option maxHeartbeats 800000 in
private theorem weakIV_equal_minimum_affine {k ℓ : ℕ} (hk : 0 < k)
    {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosDef)
    {Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ} (hSig : Sig.PosDef)
    (A : Matrix (Fin ℓ) (Fin k) ℝ) (hA : Function.Injective A.mulVec) :
    let J : Fin k → Fin (1+k) := Fin.natAdd 1
    let μ₂ := minimumIVRayleigh (Aᵀ * M * A) (Sig.submatrix J J)
    ∃ w : Fin ℓ → ℝ, w ≠ 0 ∧ ∃ b : ℝ, ∀ x : Fin ℓ → ℝ,
      x ⬝ᵥ w ≠ b →
      minimumIVRayleigh ((weakIVJoinColumn x A)ᵀ * M * weakIVJoinColumn x A) Sig < μ₂ := by
  intro J μ₂
  let Sig₂ := Sig.submatrix J J
  have hJ : Function.Injective J := fun i j h => Fin.ext (by
    exact Nat.add_left_cancel (congrArg Fin.val h))
  have hSig₂ : Sig₂.PosDef := hSig.submatrix hJ
  obtain ⟨z, hz, hμ⟩ := (minimumIVRayleigh_spec hk (Aᵀ * M * A) Sig₂ hSig₂).2
  let g := weakIVEmbedTrailing z
  let j₀ := Fin.castAdd k (0 : Fin 1)
  let w := M *ᵥ (A *ᵥ z)
  have hw : w ≠ 0 := by
    intro hw
    have hMM : Function.Injective M.mulVec := by
      intro u v huv
      have h := congrArg (fun x => M⁻¹ *ᵥ x) huv
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.one_mulVec] using h
    have h₀ : M *ᵥ (A *ᵥ z) = M *ᵥ 0 := by rw [Matrix.mulVec_zero]; exact hw
    apply hz
    exact hA (by rw [Matrix.mulVec_zero]; exact hMM h₀)
  refine ⟨w, hw, μ₂ * (Sig *ᵥ g) j₀, fun x hn => ?_⟩
  let B := weakIVJoinColumn x A
  let G := Bᵀ * M * B
  let μ := minimumIVRayleigh G Sig
  have hd : 0 < 1+k := by omega
  have hg : g ≠ 0 := weakIVEmbedTrailing_ne_zero hz
  have hμle : μ ≤ μ₂ := by
    have h := (minimumIVRayleigh_spec hd G Sig hSig).1 g hg
    change μ ≤ (weakIVEmbedTrailing z ⬝ᵥ (G *ᵥ weakIVEmbedTrailing z)) /
      (weakIVEmbedTrailing z ⬝ᵥ (Sig *ᵥ weakIVEmbedTrailing z)) at h
    rw [weakIVQuad_embed, weakIVQuad_embed, weakIVJoinedGram_trailing, ← hμ] at h
    exact h
  refine lt_of_le_of_ne hμle fun heq => hn ?_
  change μ = μ₂ at heq
  have hG : G.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hM.posSemidef.conjTranspose_mul_mul_same B).isHermitian
  have hAdj := minimumIVRayleigh_adjusted_posSemidef hd hG hSig
  have hzero : g ⬝ᵥ ((G - μ • Sig) *ᵥ g) = 0 := by
    have hpos : 0 < z ⬝ᵥ (Sig₂ *ᵥ z) := by
      simpa only [star_trivial] using hSig₂.dotProduct_mulVec_pos hz
    have hh := (eq_div_iff hpos.ne').mp hμ
    change μ₂ * (z ⬝ᵥ (Sig₂ *ᵥ z)) = _ at hh
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change (weakIVEmbedTrailing z ⬝ᵥ (G *ᵥ weakIVEmbedTrailing z)) -
      μ * (weakIVEmbedTrailing z ⬝ᵥ (Sig *ᵥ weakIVEmbedTrailing z)) = 0
    rw [weakIVQuad_embed, weakIVQuad_embed, weakIVJoinedGram_trailing, heq, hh, sub_self]
  have hker : (G - μ • Sig) *ᵥ g = 0 :=
    hAdj.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hzero)
  have hFirst := congrFun hker j₀
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at hFirst
  have hRead : (G *ᵥ g) j₀ = x ⬝ᵥ w := by
    change ((Bᵀ * M * B) *ᵥ g) j₀ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, weakIVMulVec_embed]
    simp only [Matrix.mulVec, Matrix.transpose_apply, B, weakIVJoinColumn, Matrix.of_apply,
      Fin.addCases_left, j₀, dotProduct, w]
  rw [hRead, heq] at hFirst
  exact sub_eq_zero.mp hFirst

set_option maxHeartbeats 600000 in
private theorem weakIV_bread_of_strict_minimum {k ℓ : ℕ} (hk : 0 < k)
    {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosDef)
    {Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ} (hSig : Sig.PosDef)
    (x : Fin ℓ → ℝ) (A : Matrix (Fin ℓ) (Fin k) ℝ)
    (hGap : minimumIVRayleigh ((weakIVJoinColumn x A)ᵀ * M * weakIVJoinColumn x A) Sig <
      minimumIVRayleigh (Aᵀ * M * A) (Sig.submatrix (Fin.natAdd 1) (Fin.natAdd 1))) :
    let μ := minimumIVRayleigh ((weakIVJoinColumn x A)ᵀ * M * weakIVJoinColumn x A) Sig
    (Aᵀ * M * A - μ • Sig.submatrix (Fin.natAdd 1) (Fin.natAdd 1)).PosDef := by
  intro μ
  let J : Fin k → Fin (1+k) := Fin.natAdd 1
  let D := Aᵀ * M * A
  let B := Sig.submatrix J J
  have hJ : Function.Injective J := fun i j h => Fin.ext (by
    exact Nat.add_left_cancel (congrArg Fin.val h))
  have hB : B.PosDef := hSig.submatrix hJ
  have hD : D.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hM.posSemidef.conjTranspose_mul_mul_same A).isHermitian
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hD.sub (hB.isHermitian.smul (by rfl)), fun v hv => ?_⟩
  have h := hGap.trans_le ((minimumIVRayleigh_spec hk D B hB).1 v hv)
  have hpos : 0 < v ⬝ᵥ (B *ᵥ v) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_pos] using (lt_div_iff₀ hpos).mp h

private theorem ae_volume_dotProduct_ne {ℓ : ℕ} (w : Fin ℓ → ℝ) (hw : w ≠ 0) (b : ℝ) :
    ∀ᵐ x ∂(volume : Measure (Fin ℓ → ℝ)), x ⬝ᵥ w ≠ b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  change w j ≠ 0 at hj
  let L : (Fin ℓ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x ⬝ᵥ w
      map_add' := fun x y => add_dotProduct x y w
      map_smul' := fun c x => smul_dotProduct c x w }
  let x₀ : Fin ℓ → ℝ := Pi.single j (b / w j)
  have hx₀ : L x₀ = b := by
    change Pi.single j (b / w j) ⬝ᵥ w = b
    rw [single_dotProduct, div_mul_cancel₀ _ hj]
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hzero := LinearMap.ker_eq_top.mp h
    have hh := congrArg (fun f : (Fin ℓ → ℝ) →ₗ[ℝ] ℝ => f (Pi.single j 1)) hzero
    change Pi.single j 1 ⬝ᵥ w = 0 at hh
    rw [single_dotProduct, one_mul] at hh
    exact hj hh
  let shift : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) := fun x => -x₀ + x
  have hpres : MeasurePreserving shift (volume : Measure (Fin ℓ → ℝ)) volume :=
    measurePreserving_add_left _ _
  have hSet : {x : Fin ℓ → ℝ | x ⬝ᵥ w = b} = shift ⁻¹' (LinearMap.ker L : Set (Fin ℓ → ℝ)) := by
    ext x
    change L x = b ↔ L (-x₀ + x) = 0
    rw [map_add, map_neg, hx₀, neg_add_eq_sub, sub_eq_zero]
  apply ae_iff.mpr
  simp only [not_not]
  rw [hSet, hpres.measure_preimage (LinearMap.ker L).closed_of_finiteDimensional.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_submodule _ _ hker

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 12.18. Almost surely the adjusted weak-instrument
LIML denominator is positive definite on the regressor block. -/
theorem ae_weakIV_adjusted_bread_posDef {k ℓ : ℕ} (hk : 0 < k) (horder : k ≤ ℓ)
    {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosDef)
    {Sig : Matrix (Fin (1+k)) (Fin (1+k)) ℝ} (hSig : Sig.PosDef)
    {S : Matrix (Fin (1+k) × Fin ℓ) (Fin (1+k) × Fin ℓ) ℝ} (hS : S.PosDef)
    (D : Matrix (Fin ℓ) (Fin (1+k)) ℝ) :
    ∀ᵐ x ∂multivariateGaussian 0 S,
      let B := D + (Matrix.of fun i j => x (j,i))
      let G := Bᵀ * M * B
      let μ := minimumIVRayleigh G Sig
      ((G - μ • Sig).submatrix (Fin.natAdd 1 : Fin k → Fin (1+k)) (Fin.natAdd 1)).PosDef := by
  let J : Fin k → Fin (1+k) := Fin.natAdd 1
  let Sig₂ := Sig.submatrix J J
  have hJ : Function.Injective J := fun i j h => Fin.ext (by
    exact Nat.add_left_cancel (congrArg Fin.val h))
  have hSig₂ : Sig₂.PosDef := hSig.submatrix hJ
  let E := (Fin ℓ → ℝ) × (Fin k → Fin ℓ → ℝ)
  let A (v : Fin k → Fin ℓ → ℝ) : Matrix (Fin ℓ) (Fin k) ℝ := Matrix.of fun i j => v j i
  let L (p : E) := weakIVJoinColumn p.1 (A p.2)
  let full (p : E) := minimumIVRayleigh ((L p)ᵀ * M * L p) Sig
  let trail (p : E) := minimumIVRayleigh ((A p.2)ᵀ * M * A p.2) Sig₂
  have hAC : Continuous A := continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
  have hLC : Continuous L := by
    apply continuous_matrix
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simpa only [L, weakIVJoinColumn, Matrix.of_apply, Fin.addCases_left, Function.comp_def] using
        (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : E → _))
    · simpa only [L, weakIVJoinColumn, Matrix.of_apply, Fin.addCases_right, Function.comp_def] using
        ((hAC.comp (continuous_snd : Continuous (Prod.snd : E → _))).matrix_elem i a)
  have hd : 0 < 1+k := by omega
  have hFC : Continuous full := by
    rw [continuous_iff_continuousAt]
    intro p
    let ψ (q : E) := ((L q)ᵀ * M * L q, Sig)
    have hψ : Continuous ψ := ((hLC.matrix_transpose.matrix_mul continuous_const).matrix_mul hLC).prodMk
      continuous_const
    have hφ : ContinuousAt (fun q : Matrix (Fin (1+k)) (Fin (1+k)) ℝ ×
        Matrix (Fin (1+k)) (Fin (1+k)) ℝ => minimumIVRayleigh q.1 q.2) (ψ p) :=
      continuousAt_minimumIVRayleigh hd _ _ hSig
    exact hφ.comp hψ.continuousAt
  have hTC : Continuous trail := by
    rw [continuous_iff_continuousAt]
    intro p
    let ψ (q : E) := ((A q.2)ᵀ * M * A q.2, Sig₂)
    have h : Continuous (fun p : E => A p.2) := hAC.comp continuous_snd
    have hψ : Continuous ψ := ((h.matrix_transpose.matrix_mul continuous_const).matrix_mul h).prodMk
      continuous_const
    have hφ : ContinuousAt (fun q : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
        minimumIVRayleigh q.1 q.2) (ψ p) := continuousAt_minimumIVRayleigh hk _ _ hSig₂
    exact hφ.comp hψ.continuousAt
  have hm : MeasurableSet {p : E | full p < trail p} := measurableSet_lt hFC.measurable hTC.measurable
  have hAlmost : ∀ᵐ p ∂((volume : Measure (Fin ℓ → ℝ)).prod
      (volume : Measure (Fin k → Fin ℓ → ℝ))), full p < trail p := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    apply (Measure.ae_ae_comm hm).2
    filter_upwards [ae_linearIndependent_volume_fin horder] with v hv
    have hInj : Function.Injective (A v).mulVec := Matrix.mulVec_injective_iff.mpr hv
    obtain ⟨w, hw, b, hF⟩ := weakIV_equal_minimum_affine hk hM hSig (A v) hInj
    exact (ae_volume_dotProduct_ne w hw b).mono fun z hz => hF z hz
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Fin ℓ → ℝ) (0 : Fin (k+1))
  have hsplit : MeasurePreserving split (volume : Measure (Fin (k+1) → Fin ℓ → ℝ))
      ((volume : Measure (Fin ℓ → ℝ)).prod (volume : Measure (Fin k → Fin ℓ → ℝ))) :=
    volume_preserving_piFinSuccAbove _ _
  let e : Fin (k+1) ≃ Fin (1+k) := finCongr (Nat.add_comm k 1)
  let shift : Fin (k+1) → Fin ℓ → ℝ := fun j i => D i (e j)
  let sample (x : EuclideanSpace ℝ (Fin (1+k) × Fin ℓ)) := shift + weakIVColumnsEquiv k ℓ x
  have hSample : Measurable sample :=
    measurable_const.add (weakIVColumnsEquiv k ℓ).continuous.measurable
  have hFamily : ∀ᵐ v ∂(volume : Measure (Fin (k+1) → Fin ℓ → ℝ)),
      full (split v) < trail (split v) := by
    exact hsplit.quasiMeasurePreserving.ae hAlmost
  have hX : ∀ᵐ x ∂multivariateGaussian 0 S,
      full (split (sample x)) < trail (split (sample x)) := by
    exact (ae_map_iff hSample.aemeasurable (split.measurable hm)).1
      ((weakIVGaussianColumns_absolutelyContinuous hS shift).ae_le hFamily)
  filter_upwards [hX] with x hx
  let B := D + (Matrix.of fun i j => x (j,i))
  have hB : L (split (sample x)) = B := by
    ext i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      change D i (e 0) + x (e 0,i) = D i (Fin.castAdd k (0 : Fin 1)) +
        x (Fin.castAdd k (0 : Fin 1),i)
      have he : e 0 = Fin.castAdd k (0 : Fin 1) := Fin.ext (by simp [e])
      rw [he]
    · simp only [L, weakIVJoinColumn, A, Matrix.of_apply, Fin.addCases_right]
      change (split (sample x)).2 a i = D i (J a) + x (J a,i)
      have hSplit : (split (sample x)).2 a = sample x ((0 : Fin (k+1)).succAbove a) := rfl
      rw [hSplit, Fin.succAbove_zero]
      change D i (e a.succ) + x (e a.succ,i) = D i (J a) + x (J a,i)
      have he : e a.succ = J a := Fin.ext (by simp [e, J, Fin.natAdd, Nat.add_comm])
      rw [he]
  have h := weakIV_bread_of_strict_minimum hk hM hSig (split (sample x)).1 (A (split (sample x)).2) hx
  change ((Bᵀ * M * B - minimumIVRayleigh (Bᵀ * M * B) Sig • Sig).submatrix J J).PosDef
  rw [← hB]
  let G := (L (split (sample x)))ᵀ * M * L (split (sample x))
  let μ := minimumIVRayleigh G Sig
  have hBlock : (G - μ • Sig).submatrix J J = G.submatrix J J - μ • Sig₂ := by
    ext i j
    rfl
  have hGram : G.submatrix J J = (A (split (sample x)).2)ᵀ * M * A (split (sample x)).2 :=
    weakIVJoinedGram_trailing _ _ _
  change ((G - μ • Sig).submatrix J J).PosDef
  rw [hBlock, hGram]
  exact h

end Hansen_METRICS.Ch12
