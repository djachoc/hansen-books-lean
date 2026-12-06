import Hansen_METRICS.Ch16.JohansenFitInProbability
import Hansen_METRICS.Ch16.JohansenOrderedSpectrum
import Hansen_METRICS.Ch16.JohansenReciprocal
import Hansen_METRICS.Ch16.OuterContinuousReadout
import Hansen_METRICS.AppA.FactorizationsExtremaAndNorms
import Mathlib.Data.Fin.Tuple.Sort

/-! Trace and characteristic polynomial of the limiting Johansen pencil. -/

noncomputable section

open Matrix Finset
open scoped Matrix
namespace Hansen_METRICS.Ch16

private theorem johansen_psd_pencil_eigenvectors {q : ℕ}
    {K G : Matrix (Fin q) (Fin q) ℝ} (hK : K.PosSemidef) (hG : G.PosDef) :
    ∃ (V : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ),
      IsUnit V ∧ Vᵀ * G * V = 1 ∧ K * V = G * V * diagonal lam ∧ ∀ j, 0 ≤ lam j := by
  have hSymm : K.IsSymm := by
    simpa only [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hK.isHermitian
  have hNonneg (V : Matrix (Fin q) (Fin q) ℝ) (lam : Fin q → ℝ)
      (hNorm : Vᵀ*G*V = 1) (hEig : K*V = G*V*diagonal lam) :
      ∀ j, 0 ≤ lam j := by
    apply Matrix.posSemidef_diagonal_iff.mp
    have hdiag : Vᵀ * K * V = diagonal lam := calc
      _ = Vᵀ*(K*V) := Matrix.mul_assoc _ _ _
      _ = (Vᵀ*G*V)*diagonal lam := by rw [hEig]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hNorm, Matrix.one_mul]
    rw [← hdiag]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same V
  obtain ⟨_,_,_,_,_,hV,hNorm,hEig,_⟩ :=
    Hansen_METRICS.AppA.result_A_14_properties_generalized_eigenvalues_eigenvectors hSymm hG
  exact ⟨_,_,hV,hNorm,hEig,hNonneg _ _ hNorm hEig⟩

private theorem johansen_charpoly_of_eigenvectors {q : ℕ}
    (E V : Matrix (Fin q) (Fin q) ℝ) (hV : IsUnit V)
    (u : Fin q → ℝ) (hEig : E * V = V * diagonal u) :
    E.charpoly = (diagonal u).charpoly := by
  let U := hV.unit
  have hUV : (U : Matrix (Fin q) (Fin q) ℝ) = V := hV.unit_spec
  have he : E = (U : Matrix (Fin q) (Fin q) ℝ) * diagonal u *
      (↑U⁻¹ : Matrix (Fin q) (Fin q) ℝ) := calc
    _ = (E * (U : Matrix (Fin q) (Fin q) ℝ)) * (↑U⁻¹ : Matrix (Fin q) (Fin q) ℝ) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [hUV,hEig]
  conv_lhs => rw [he]
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- ECON Theorem 16.22. The ordered reciprocal roots of the limiting Johansen block pencil consist
of its stationary zeros followed by positive Schur roots. The inverse
positive roots minus one sum to the Schur trace. -/
theorem johansen_reciprocal_limit_readout {r q : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin r) ℝ) (D G : Matrix (Fin q) (Fin q) ℝ)
    (hA : IsUnit A) (hG : G.PosDef) (hK : (D-C*A⁻¹*B).PosSemidef) :
    let M := Matrix.fromBlocks A B C (D+G)
    let N := Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 G
    IsUnit M ∧ ∃ u ∈ orderedUnitRoots (r+q),
      matrixDetSamples (r+q) (M⁻¹*N) = rootDetSamples u ∧
      (∀ j : Fin q, 0 < u (Fin.natAdd r j)) ∧
      (∑ j : Fin q, ((u (Fin.natAdd r j))⁻¹ - 1)) = Matrix.trace (G⁻¹*(D-C*A⁻¹*B)) := by
  intro M N
  let K := D-C*A⁻¹*B
  have hKG : K+G = D+G-C*A⁻¹*B := by dsimp only [K]; abel_nf
  have hK' : K.PosSemidef := hK
  have hKGpd : (K+G).PosDef := hG.posSemidef_add hK'
  obtain ⟨hM,hMN⟩ := johansen_reciprocal_limit_blocks A B C D G hA
    (hKG ▸ hKGpd.isUnit)
  let E := (K+G)⁻¹ * G
  have hMN' : M⁻¹*N = Matrix.fromBlocks 0 (-(A⁻¹*B*E)) 0 E := by
    simpa only [M,N,E,← hKG] using hMN
  obtain ⟨V,lam,hV,hNorm,hEig,hLam⟩ := johansen_psd_pencil_eigenvectors hK' hG
  let w (j : Fin q) := (1+lam j)⁻¹
  have hw (j : Fin q) : 0 < w j ∧ w j ≤ 1 := by
    have h := hLam j
    dsimp only [w]
    exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hE : E*V = V*diagonal w := by
    have hh := (johansen_reciprocal_diagonalization K G 1 V lam zero_le_one isUnit_one
      hNorm hEig hLam).2.2
    simpa only [E, w, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, inv_one, one_smul, one_mul]
      using hh
  let v := w ∘ Tuple.sort w
  let u : Fin (r+q) → ℝ := Fin.addCases (fun _ => 0) v
  have hVord : Monotone v := Tuple.monotone_sort w
  have hUord : Monotone u := by
    intro i j hij
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j => simp [u]
      | right j =>
        simpa only [u, Fin.addCases_left, Fin.addCases_right, v, Function.comp_apply]
          using (hw (Tuple.sort w j)).1.le
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        rw [Fin.le_iff_val_le_val, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        simp only [u, Fin.addCases_right]
        apply hVord
        simpa only [Fin.le_iff_val_le_val, Fin.val_natAdd, Nat.add_le_add_iff_left] using hij
  refine ⟨hM,u,⟨hUord,?_⟩,?_,?_,?_⟩
  · intro j
    cases j using Fin.addCases with
    | left j => simp [u]
    | right j =>
      simpa only [u, Fin.addCases_right, v, Function.comp_apply]
        using (show w (Tuple.sort w j) ∈ Set.Icc (0:ℝ) 1 from
          ⟨(hw (Tuple.sort w j)).1.le,(hw (Tuple.sort w j)).2⟩)
  · funext s
    rw [matrixDetSamples, ← Matrix.eval_charpoly, hMN', Matrix.charpoly_fromBlocks_zero₂₁,
      Matrix.charpoly_zero, johansen_charpoly_of_eigenvectors E V hV w hE, Matrix.charpoly_diagonal]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Fintype.card_fin,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, rootDetSamples, Fin.prod_univ_add,
      u, Fin.addCases_left, Fin.addCases_right, sub_zero, Finset.prod_const, Finset.card_univ]
    congr 1
    exact (Fintype.prod_equiv (Tuple.sort w) _ _ (fun j => rfl)).symm
  · intro j
    simpa only [u, Fin.addCases_right, v, Function.comp_apply] using (hw (Tuple.sort w j)).1
  · have hGdet := (Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit
    have hVdet := (Matrix.isUnit_iff_isUnit_det _).1 hV
    have hEq : G⁻¹*K = V*diagonal lam*V⁻¹ := calc
      _ = (G⁻¹*K)*(V*V⁻¹) := by rw [Matrix.mul_nonsing_inv _ hVdet, Matrix.mul_one]
      _ = G⁻¹*(K*V)*V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((G⁻¹*G)*V*diagonal lam)*V⁻¹ := by rw [hEig]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hGdet, Matrix.one_mul]
    simp only [u, Fin.addCases_right, v, Function.comp_apply]
    change (∑ j : Fin q, ((w (Tuple.sort w j))⁻¹-1)) = Matrix.trace (G⁻¹*K)
    simp only [w, inv_inv, add_sub_cancel_left]
    rw [hEq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVdet,
      Matrix.one_mul, Matrix.trace_diagonal]
    exact Fintype.sum_equiv (Tuple.sort w) _ _ (fun j => rfl)

end Hansen_METRICS.Ch16


/-! Weak convergence of the selected Johansen roots from the reciprocal pencil. -/

noncomputable section

open Matrix Finset Set Filter MeasureTheory AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal
namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 750000 in
/-- ECON Theorem 16.22. A weak limit for the normalized reciprocal pencil yields weak convergence
of the Johansen log trace along the selected positive reciprocal roots. -/
theorem johansen_log_trace_of_reciprocal_limit {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (Matrix ι ι ℝ)} [IsProbabilityMeasure ν] {k : ℕ}
    (s : Finset (Fin k)) (lam : ℕ → Ω → Fin k → ℝ) (R : ℕ → Ω → Matrix ι ι ℝ)
    (hRmeas : ∀ n, Measurable (R n))
    (hR : WeakConvergesOuter (fun _ => P) R ν)
    (hRoots : JohansenFitInProbability P (fun n ω =>
      Antitone (lam n ω) ∧ (∀ j, 0 ≤ lam n ω j) ∧
      matrixDetSamples k (R n ω) = rootDetSamples (fun j => (1+(n:ℝ)*lam n ω j)⁻¹)))
    (hSupport : ∀ᵐ A ∂ν, ∃ u ∈ orderedUnitRoots k,
      matrixDetSamples k A = rootDetSamples u ∧ ∀ j ∈ s, 0 < u j) :
    ∃ g : Matrix ι ι ℝ → ℝ, Measurable g ∧
      (∀ (A : Matrix ι ι ℝ) (u : Fin k → ℝ), u ∈ orderedUnitRoots k →
        matrixDetSamples k A = rootDetSamples u →
        g A = ∑ j ∈ s, ((u j)⁻¹-1)) ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => -(n : ℝ) * ∑ j ∈ s, Real.log (1 - lam n ω j)) (ν.map g) := by
  obtain ⟨read,hRead⟩ := exists_continuous_orderedRootReadout k
  let f (A : Matrix ι ι ℝ) := read (matrixDetSamples k A)
  let g (A : Matrix ι ι ℝ) := ∑ j ∈ s, ((f A j)⁻¹-1)
  have hf : Continuous f := read.continuous.comp (continuous_matrixDetSamples k)
  have hSelect (A : Matrix ι ι ℝ) (u : Fin k → ℝ) (hu : u ∈ orderedUnitRoots k)
      (he : matrixDetSamples k A = rootDetSamples u) : f A = u := by
    change read (matrixDetSamples k A) = u
    rw [he, hRead u hu]
  have hg : Measurable g := Finset.measurable_sum _ fun j _ =>
    (((measurable_pi_apply j).comp hf.measurable).inv).sub measurable_const
  refine ⟨g,hg,fun A u hu he => by simp only [g, hSelect A u hu he],?_⟩
  have hgc : ∀ᵐ A ∂ν, ContinuousAt g A := by
    filter_upwards [hSupport] with A hA
    obtain ⟨u,hu,he,hpos⟩ := hA
    change Tendsto g (𝓝 A) (𝓝 (g A))
    apply tendsto_finsetSum
    intro j hj
    have hfj : ContinuousAt (fun B => f B j) A :=
      ((continuous_apply j).comp hf).continuousAt
    have hne : f A j ≠ 0 := by rw [hSelect A u hu he]; exact (hpos j hj).ne'
    exact (hfj.inv₀ hne).sub continuousAt_const
  have hWeak : WeakConvergesOuter (fun _ => P) (fun n => g ∘ R n) (ν.map g) :=
    outer_weakConverges_ae_continuous_readout hR hg (fun n => hg.comp (hRmeas n)) hgc
  have hAgree : JohansenFitInProbability P (fun n ω =>
      g (R n ω) = (n : ℝ) * ∑ j ∈ s, lam n ω j) := by
    apply hRoots.mono
    exact Eventually.of_forall fun n => ae_of_all _ fun ω hω => by
      have hu : (fun j => (1+(n:ℝ)*lam n ω j)⁻¹) ∈ orderedUnitRoots k :=
        johansen_reciprocal_root_order hω.1 hω.2.1 (Nat.cast_nonneg n)
      change (∑ j ∈ s, ((f (R n ω) j)⁻¹-1)) = _
      rw [hSelect _ _ hu hω.2.2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [inv_inv, add_sub_cancel_left]
  have hScaled : WeakConvergesOuter (fun _ => P)
      (fun n ω => (n : ℝ) * ∑ j ∈ s, lam n ω j) (ν.map g) :=
    hAgree.transfer hWeak
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let fixed (n : ℕ) (ω : Ω) : Fin k → ℝ :=
    if _h : ∀ j, 0 ≤ lam n ω j then lam n ω else 0
  have hSame : JohansenFitInProbability P (fun n ω => lam n ω = fixed n ω) := by
    apply hRoots.mono
    exact Eventually.of_forall fun n => ae_of_all _ fun ω hω => by
      simp [fixed, hω.2.1]
  have hFixedScaled : WeakConvergesOuter (fun _ => P)
      (fun n ω => (n : ℝ) * ∑ j ∈ s, fixed n ω j) (ν.map g) := by
    refine JohansenFitInProbability.transfer ?_ hScaled
    apply hSame.mono
    exact Eventually.of_forall fun n => ae_of_all _ fun ω hω => by rw [hω]
  have hNonneg : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ i ∈ s, 0 ≤ fixed n ω i := by
    exact Eventually.of_forall fun n => ae_of_all _ fun ω i _ => by
      by_cases h : ∀ j, 0 ≤ lam n ω j
      · simpa only [fixed, dite_eq_left h] using h i
      · simp [fixed, h]
  have hFixedLog := johansen_log_trace_outer_limit s fixed hNonneg hFixedScaled
  refine JohansenFitInProbability.transfer ?_ hFixedLog
  apply hSame.mono
  exact Eventually.of_forall fun n => ae_of_all _ fun ω hω => by rw [hω]

end Hansen_METRICS.Ch16


/-! Exact rate-balancing congruence for the Johansen sample blocks. -/

noncomputable section

open Matrix
open scoped Matrix
namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Shrink the stationary coordinates and leave the integrated coordinates fixed. -/
def johansenStationaryScale {i j : Type*}
    [DecidableEq i] [DecidableEq j] (ε : ℝ) : Matrix (i ⊕ j) (i ⊕ j) ℝ :=
  Matrix.fromBlocks (ε • (1 : Matrix i i ℝ)) 0 0 (1 : Matrix j j ℝ)

theorem johansenStationaryScale_isUnit {i j : Type*}
    [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j] {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (johansenStationaryScale (i := i) (j := j) ε) := by
  unfold johansenStationaryScale
  apply Matrix.isUnit_fromBlocks_zero₂₁.mpr
  refine ⟨?_, isUnit_one⟩
  exact isUnit_of_mul_isUnit_left (show IsUnit
    ((ε • (1 : Matrix i i ℝ)) * (ε⁻¹ • (1 : Matrix i i ℝ))) by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hε,
        one_smul]
      exact isUnit_one)

/-- ECON Theorem 16.22. A second congruence removes the unequal rates from the numerator while
retaining exactly the same scaled generalized roots. -/
theorem johansen_rate_balanced_pencil {i j : Type*}
    [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (A : Matrix i i ℝ) (B : Matrix i j ℝ) (C : Matrix j i ℝ)
    (D : Matrix j j ℝ) (G : Matrix (i ⊕ j) (i ⊕ j) ℝ)
    {c ε : ℝ} (hScale : c * ε ^ 2 = 1) :
    let Q := Matrix.fromBlocks A (ε • B) (ε • C) (ε^2 • D)
    let T := johansenStationaryScale (i := i) (j := j) ε
    Tᵀ * (c • Q + G) * T = Matrix.fromBlocks A B C D + Tᵀ * G * T := by
  intro Q T
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  have hScale'' : (ε * c) * ε = 1 := by
    calc
      _ = c * ε ^ 2 := by ring
      _ = _ := hScale
  have hScaleD : c * ε * ε = 1 := by rwa [mul_assoc, ← pow_two]
  rw [show c • Q = Matrix.fromBlocks (c • A) (c • (ε • B)) (c • (ε • C))
    (c • (ε^2 • D)) by exact Matrix.fromBlocks_smul c A (ε • B) (ε • C) (ε^2 • D)]
  dsimp only [T,johansenStationaryScale]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    smul_zero, smul_smul, ← mul_assoc, hScale'', hScaleD, one_smul, pow_two]

/-- ECON Theorem 16.22. At zero stationary scale only the integrated Gram block survives. -/
theorem johansen_stationary_scale_zero {i j : Type*}
    [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (A : Matrix i i ℝ) (B : Matrix i j ℝ) (C : Matrix j i ℝ) (G : Matrix j j ℝ) :
    let T := johansenStationaryScale (i := i) (j := j) 0
    Tᵀ * (Matrix.fromBlocks A B C G) * T = Matrix.fromBlocks 0 0 0 G := by
  intro T
  simp only [T,johansenStationaryScale, zero_smul, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]

end Hansen_METRICS.Ch16
