import Hansen_METRICS.Ch10.BootstrapRegressionMoments

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch10

private theorem pairs_real_moment {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → T}
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {f : T → ℝ} (hf : Measurable f) (hI : Integrable (fun ω => f (Y 0 ω)) P) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => ch10_bootstrapMean (fun j : Fin n => f (Y j ω)) ι)
      (fun _ => ∫ ω, f (Y 0 ω) ∂P) := by
  let e := fun t : T => (WithLp.toLp 2 (fun _ : Fin 1 => f t) : EuclideanSpace ℝ (Fin 1))
  let W := fun i ω => e (Y i ω)
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ∫ ω, f (Y 0 ω) ∂P)
  have he : Measurable e :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ => hf)
  have hMem : MemLp (W 0) 1 P := memLp_piLp_iff.mpr fun _ => memLp_one_iff_integrable.mpr hI
  have hWd (i : ℕ) : IdentDistrib (W i) (W 0) P P := (hident i).comp he
  have hWi : iIndepFun W P := hindep.comp (fun _ => e) (fun _ => he)
  have hUI : UniformIntegrable W 1 P := MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top hMem hWd
  have hμ : μ = ∫ ω, W 0 ω ∂P := by
    ext j
    exact (eval_integral_piLp (f := W 0) (μ := P) (fun _ => hI) j).symm
  have hMean (i : ℕ) : (∫ ω, W i ω ∂P) = μ := (hWd i).integral_eq.trans hμ.symm
  have hConv := (theorem_10_2 (fun i j hij => hWi.indepFun hij) hUI hMean).2
  let pr := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hCoord := theorem_10_3 hConv pr.continuous.continuousAt
  have hEq (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) :
      pr (ch10_bootstrapMean (fun j : Fin n => W j ω) ι) =
      ch10_bootstrapMean (fun j : Fin n => f (Y j ω)) ι := by
    simp only [ch10_bootstrapMean, ch10_sampleMean, ch10_resample, map_smul, map_sum]
    rfl
  have hμEval : pr μ = ∫ ω, f (Y 0 ω) ∂P := rfl
  simp only [hEq, hμEval] at hCoord
  exact hCoord

private theorem expanded_residual_square {k : ℕ} (x : Fin k → ℝ) (y : ℝ) (β b : Fin k → ℝ)
    (i j : Fin k) :
    x i * x j * (y - x ⬝ᵥ b) ^ 2 =
      ∑ p : Option (Fin k), ∑ q : Option (Fin k), (p.elim 1 (fun c => β c - b c)) *
        (q.elim 1 (fun c => β c - b c)) *
        (x i * x j * (p.elim (y - x ⬝ᵥ β) x) * (q.elim (y - x ⬝ᵥ β) x)) := by
  let u := fun p : Option (Fin k) => p.elim (y - x ⬝ᵥ β) x
  let c := fun p : Option (Fin k) => p.elim 1 (fun a => β a - b a)
  change x i * x j * (y - x ⬝ᵥ b) ^ 2 = ∑ p, ∑ q, c p * c q * (x i * x j * u p * u q)
  have hres : y - x ⬝ᵥ b = ∑ p, c p * u p := by
    rw [Fintype.sum_option]
    simp only [u, c, Option.elim_none, Option.elim_some, one_mul, sub_mul, Finset.sum_sub_distrib,
      dotProduct]
    simp_rw [mul_comm _ (x _)]
    ring
  rw [hres, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private theorem expanded_boot_meat {k n : ℕ} (x : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (β : Fin k → ℝ) (a b : Fin k) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, (Ch03.olsResid x y i) ^ 2 • Matrix.vecMulVec (x i) (x i)) a b =
      ∑ p : Option (Fin k), ∑ q : Option (Fin k), (p.elim 1 (fun c => β c - Ch03.olsCoef x y c)) *
        (q.elim 1 (fun c => β c - Ch03.olsCoef x y c)) *
        ch10_sampleMean (fun i : Fin n => x i a * x i b *
          (p.elim (y i - x i ⬝ᵥ β) (x i)) * (q.elim (y i - x i ⬝ᵥ β) (x i))) := by
  let c := fun p : Option (Fin k) => p.elim 1 (fun r => β r - Ch03.olsCoef x y r)
  let u := fun (p : Option (Fin k)) (i : Fin n) => p.elim (y i - x i ⬝ᵥ β) (x i)
  let f := fun (p q : Option (Fin k)) (i : Fin n) => x i a * x i b * u p i * u q i
  have he (i : Fin n) : Ch03.olsResid x y i ^ 2 * (x i a * x i b) =
      ∑ p, ∑ q, c p * c q * f p q i := by
    rw [mul_comm]
    exact expanded_residual_square (x i) (y i) β (Ch03.olsCoef x y) a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, he,
    ch10_sampleMean]
  change (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ p, ∑ q, c p * c q * f p q i =
    ∑ p, ∑ q, c p * c q * ((n : ℝ)⁻¹ * ∑ i : Fin n, f p q i)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  ring

set_option maxHeartbeats 500000 in
/-- ECON Theorem 10.18. Conditional HC0 consistency for Efron pairs
resampling under the fourth-moment OLS hypotheses. -/
theorem pairs_boot_hc0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → Fin k → ℝ} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable fun ω => (X i ω, Y i ω))
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)
    (hY4 : MemLp (Y 0) 4 P) (hX4 : MemLp (X 0) 4 P)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : ∀ a b, Q a b = ∫ ω, X 0 ω a * X 0 ω b ∂P)
    (hQpd : Q.PosDef)
    {β : Fin k → ℝ} (hβ : β = Q⁻¹ *ᵥ fun a => ∫ ω, X 0 ω a * Y 0 ω ∂P)
    {Ωm : Matrix (Fin k) (Fin k) ℝ}
    (hΩm : ∀ a b, Ωm a b = ∫ ω, X 0 ω a * X 0 ω b * (Y 0 ω - X 0 ω ⬝ᵥ β) ^ 2 ∂P)
    (a b : Fin k) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => (n : ℝ) * Ch04.ch04b_hc0 (ch10b2_bootXmat X n ω ι) (fun i => Y (ι i) ω) a b)
      (fun _ => (Q⁻¹ * Ωm * Q⁻¹) a b) := by
  let Xb := ch10b2_bootXmat X
  let Yb := fun n ω (ι : Fin n → Fin n) (i : Fin n) => Y (ι i) ω
  let G := fun (n : ℕ) ω ι => ((n : ℝ)⁻¹ • ((Xb n ω ι)ᵀ * Xb n ω ι))⁻¹
  let M := fun (n : ℕ) ω ι => (n : ℝ)⁻¹ • ∑ i : Fin n,
    (Ch03.olsResid (Xb n ω ι) (Yb n ω ι) i) ^ 2 • Matrix.vecMulVec (Xb n ω ι i) (Xb n ω ι i)
  let βb := fun n ω ι => Ch03.olsCoef (Xb n ω ι) (Yb n ω ι)
  let c := fun n ω ι (p : Option (Fin k)) => p.elim 1 (fun a => β a - βb n ω ι a)
  let c₀ := fun p : Option (Fin k) => p.elim 1 (fun _ => (0 : ℝ))
  let u := fun (p : Option (Fin k)) (z : (Fin k → ℝ) × ℝ) =>
    p.elim (z.2 - z.1 ⬝ᵥ β) z.1
  let f := fun (a b : Fin k) p q (z : (Fin k → ℝ) × ℝ) => z.1 a * z.1 b * u p z * u q z
  have hβc : TendstoInProbStar P (ch10c_efronKernel Ω) (fun n ω ι => WithLp.toLp 2 (βb n ω ι))
      (fun _ => (WithLp.toLp 2 β : EuclideanSpace ℝ (Fin k))) :=
    (pairs_boot_ols_delta hmeas hindep hident hY4 hX4 hQ hQpd hβ hΩm measurable_id contDiffAt_id).2.1
  have hc (p : Option (Fin k)) : TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => c n ω ι p) (fun _ => c₀ p) := by
    cases p with
    | none => exact ch10c_tendstoInProbStar_const 1
    | some j =>
      have hF : Continuous (fun β' : EuclideanSpace ℝ (Fin k) => β j - β' j) :=
        continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      simpa only [c, c₀, Option.elim_some, WithLp.ofLp_toLp, sub_self] using
        theorem_10_3 hβc hF.continuousAt
  have hX (a : Fin k) : MemLp (fun ω => X 0 ω a) 4 P := (memLp_pi_iff.mp hX4) a
  have hE : MemLp (fun ω => Y 0 ω - X 0 ω ⬝ᵥ β) 4 P := by
    exact hY4.sub (memLp_finsetSum _ fun a _ => (hX a).mul_const (β a))
  have hu (p : Option (Fin k)) : MemLp (fun ω => u p (X 0 ω, Y 0 ω)) 4 P := by
    cases p
    · exact hE
    · exact hX _
  have huMeas (p : Option (Fin k)) : Measurable (u p) := by
    cases p <;> dsimp [u, dotProduct] <;> fun_prop
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hf (a b : Fin k) (p q : Option (Fin k)) :
      TendstoInProbStar P (ch10c_efronKernel Ω)
        (fun n ω ι => ch10_bootstrapMean (fun i : Fin n => f a b p q (X i ω, Y i ω)) ι)
        (fun _ => ∫ ω, f a b p q (X 0 ω, Y 0 ω) ∂P) := by
    refine pairs_real_moment hindep hident ?_ ?_
    · exact (((measurable_pi_apply a).comp measurable_fst).mul
        ((measurable_pi_apply b).comp measurable_fst)).mul (huMeas p) |>.mul (huMeas q)
    · have hI := ((hX a).mul (hX b) (r := 2)).integrable_mul ((hu p).mul (hu q) (r := 2))
      refine hI.congr (Eventually.of_forall fun ω => ?_)
      change (X 0 ω a * X 0 ω b) * (u p (X 0 ω, Y 0 ω) * u q (X 0 ω, Y 0 ω)) = _
      exact (mul_assoc _ _ _).symm
  have hM (a b : Fin k) : TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => M n ω ι a b) (fun _ => Ωm a b) := by
    have hP := ch10c_tendstoInProbStar_sum Finset.univ fun p _ =>
      ch10c_tendstoInProbStar_sum Finset.univ fun q _ =>
        ch10c_tendstoInProbStar_mul (ch10c_tendstoInProbStar_mul (hc p) (hc q)) (hf a b p q)
    have hL : (fun _ : Ω => ∑ p, ∑ q, c₀ p * c₀ q * ∫ ω, f a b p q (X 0 ω, Y 0 ω) ∂P) =
        fun _ => Ωm a b := by
      funext ω
      simp_rw [Fintype.sum_option]
      simp only [c₀, Option.elim_none, Option.elim_some, one_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, hΩm]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by simp only [f, u, Option.elim_none]; ring
    rw [hL] at hP
    refine fun ε hε => (hP ε hε).congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    congr 1
    ext ι
    apply Iff.of_eq
    have hg := expanded_boot_meat (Xb n ω ι) (Yb n ω ι) β a b
    exact congrArg (fun x => ε < dist x (Ωm a b)) hg.symm
  have hG (a b : Fin k) : TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => G n ω ι a b) (fun _ => Q⁻¹ a b) :=
    pairs_boot_gram_inverse hindep hident hY4 hX4 hQ hQpd hβ a b
  have hC : TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => (G n ω ι * M n ω ι * G n ω ι) a b)
      (fun _ => (Q⁻¹ * Ωm * Q⁻¹) a b) := by
    simp only [Matrix.mul_apply]
    exact ch10c_tendstoInProbStar_sum Finset.univ fun j _ => ch10c_tendstoInProbStar_mul
      (ch10c_tendstoInProbStar_sum Finset.univ fun i _ => ch10c_tendstoInProbStar_mul (hG a i) (hM i j))
      (hG j b)
  intro ε hε
  refine (hC ε hε).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine Eventually.of_forall fun ω => ?_
  apply congrArg ((ch10c_efronKernel Ω n ω).real)
  ext ι
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hScale : G n ω ι * M n ω ι * G n ω ι =
      (n : ℝ) • Ch04.ch04b_hc0 (Xb n ω ι) (Yb n ω ι) := by
    simp only [G, M, inverse_smul_regression _ (inv_ne_zero hN), inv_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN, mul_one, Ch04.ch04b_hc0]
  simp only [Set.mem_ofPred_eq, hScale, Matrix.smul_apply, smul_eq_mul]
  rfl

end Hansen_METRICS.Ch10

