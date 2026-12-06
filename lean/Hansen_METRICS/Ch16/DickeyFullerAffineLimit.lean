import Hansen_METRICS.Ch16.DickeyFullerAffineSample
import Hansen_METRICS.Ch16.ScalarUnitRootTransfer
import Hansen_METRICS.Ch16.MartingaleFunctionalLimit
import Hansen_METRICS.Ch16.OuterContinuousReadout
import Hansen_METRICS.Ch14.OLSScoreLimit

/-! Weak limit of the Dickey-Fuller coefficient and t ratio with deterministic regressors. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

private abbrev DfAffineInput := UnitPath 1 × (ℝ × ℝ)

private theorem df_affinePath_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℤ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (v : ℝ) (n : ℕ) :
    Measurable (fun ω => dickeyFullerAffineSamplePath v n (fun t => Y t ω)) := by
  let a := (Real.sqrt v)⁻¹ * (Real.sqrt n)⁻¹
  let L (x : Fin (n+1) → ℝ) := seriesStepPath n (fun i =>
    WithLp.toLp 2 (fun _ : Fin 1 => x ⟨min n i, Nat.lt_succ_of_le (min_le_left _ _)⟩))
  have hl : LipschitzWith 1 L := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro j
    let i := seriesGridIndex n j.1
    have hi : min n (i : ℕ) = i := min_eq_right (Nat.le_of_lt_succ i.isLt)
    change ‖x ⟨min n (i : ℕ), _⟩ - y ⟨min n (i : ℕ), _⟩‖ ≤ ‖x-y‖
    have hidx : (⟨min n (i : ℕ), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)) = i :=
      Fin.ext hi
    rw [hidx]
    exact norm_le_pi_norm (x-y) i
  let F (ω : Ω) (i : Fin (n+1)) := Y i.val ω
  have hF : Measurable F := Measurable.of_eval fun i => hY _
  have hX : (fun ω => dickeyFullerAffineSamplePath v n (fun t => Y t ω)) =
      fun ω => a • L (F ω) := by
    funext ω
    apply lp.ext
    funext j
    let i := seriesGridIndex n j.1
    have hi : min n (i : ℕ) = i := min_eq_right (Nat.le_of_lt_succ i.isLt)
    change (Real.sqrt v)⁻¹ * ((Real.sqrt n)⁻¹ * Y (i.val : ℤ) ω)
      = a * Y ((min n (i : ℕ) : ℕ) : ℤ) ω
    rw [hi, ← mul_assoc]
  rw [hX]
  exact (hl.continuous.measurable.comp hF).const_smul a

private theorem df_affinePath_timeMeasurable (Y : ℤ → ℝ) (v : ℝ) (n : ℕ) :
    dickeyFullerAffineSamplePath v n Y ∈ measurableUnitPaths 1 := by
  let a := (Real.sqrt v)⁻¹ * (Real.sqrt n)⁻¹
  have hp : dickeyFullerAffineSamplePath v n Y =
      seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => a * Y i)) := by
    apply lp.ext
    funext j
    change (Real.sqrt v)⁻¹ * ((Real.sqrt n)⁻¹ * Y (seriesGridIndex n j.1).val)
      = a * Y (seriesGridIndex n j.1).val
    rw [← mul_assoc]
  rw [hp]
  exact seriesStepPath_mem_measurableUnitPaths _ _

private theorem df_affineGram_continuous {T : Type*} [TopologicalSpace T]
    (d : DFDeterministic) {q m h r : T → ℝ}
    (hq : Continuous q) (hm : Continuous m) (hh : Continuous h) (hr : Continuous r) :
    Continuous (fun x => dickeyFullerAffineGram d (q x) (m x) (h x) (r x)) := by
  have h₁ : Continuous (fun x => (1 + r x)/2) := (continuous_const.add hr).div_const 2
  have h₂ : Continuous (fun x => (2 + 3*r x + (r x)^2)/6) :=
    ((continuous_const.add (hr.const_mul 3)).add (hr.pow 2)).div_const 6
  have h₃ := hh.add ((hr.mul hm).div_const 2)
  apply continuous_matrix
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;>
    first | exact hq | exact hm | exact h₁ | exact h₂ | exact h₃ | exact continuous_const

private theorem df_affineScore_continuous {T : Type*} [TopologicalSpace T]
    (d : DFDeterministic) {l u m D : T → ℝ}
    (hl : Continuous l) (hu : Continuous u) (hm : Continuous m) (hD : Continuous D) :
    Continuous (fun x => dickeyFullerAffineScore d (l x) (u x) (m x) (D x)) := by
  have h₁ := (((hu.pow 2).sub (hl.pow 2)).sub hD).div_const 2
  have h₂ := hu.sub hl
  have h₃ := hu.sub hm
  apply continuous_pi
  intro j
  cases d <;> fin_cases j <;>
    first | exact h₁ | exact h₂ | exact h₃

private theorem df_readout_regular {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {j : ℕ} {G : T → Matrix (Fin j) (Fin j) ℝ}
    {s : T → Fin j → ℝ} {D r : T → ℝ}
    (hG : Continuous G) (hs : Continuous s) (hD : Continuous D) (hr : Continuous r) (k : Fin j) :
    let f x := dickeyFullerFitReadout (G x) (s x) (D x) (r x) k
    let b x := (G x)⁻¹ *ᵥ s x
    let R x := (D x - r x * (s x ⬝ᵥ b x)) * (G x)⁻¹ k k
    Measurable f ∧ Measurable R ∧ ∀ x, (G x).det ≠ 0 → 0 < R x → ContinuousAt f x := by
  intro f b R
  let A x := (G x)⁻¹
  have hA : Measurable A := Hansen_METRICS.Ch14.measurable_matrix_total_inverse.comp hG.measurable
  have hb (k : Fin j) : Measurable (fun x => b x k) := by
    simp only [b, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp
      ((measurable_pi_apply k).comp hA)).mul ((measurable_pi_apply i).comp hs.measurable))
  have hd : Measurable (fun x => s x ⬝ᵥ b x) :=
    Finset.measurable_sum _ (fun j _ => ((measurable_pi_apply j).comp hs.measurable).mul (hb j))
  have hR : Measurable R := (hD.measurable.sub (hr.measurable.mul hd)).mul
    ((measurable_pi_apply k).comp ((measurable_pi_apply k).comp hA))
  refine ⟨(hb k).prodMk ((hb k).div (Real.continuous_sqrt.measurable.comp hR)), hR, ?_⟩
  intro x hx hRx
  have hgi : ContinuousAt A x := (continuousAt_matrix_inv (G x) (by
    rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hx)).comp hG.continuousAt
  have hge (i j : Fin j) : ContinuousAt (fun y => A y i j) x :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hgi)
  have hse (i : Fin j) : ContinuousAt (fun y => s y i) x :=
    (continuous_apply i).continuousAt.comp hs.continuousAt
  have hbe (i : Fin j) : ContinuousAt (fun y => b y i) x := by
    simp only [b, Matrix.mulVec, dotProduct, ContinuousAt]
    exact tendsto_finsetSum _ (fun l _ => (hge i l).mul (hse l))
  have hdc : ContinuousAt (fun y => s y ⬝ᵥ b y) x := by
    simp only [dotProduct, ContinuousAt]
    exact tendsto_finsetSum _ (fun l _ => (hse l).mul (hbe l))
  have hRc : ContinuousAt R x := (hD.continuousAt.sub (hr.continuousAt.mul hdc)).mul (hge k k)
  exact (hbe k).prodMk ((hbe k).div (Real.continuous_sqrt.continuousAt.comp hRc)
    (Real.sqrt_pos.2 hRx).ne')

set_option maxHeartbeats 1050000 in
/-- ECON Theorem 16.11. Dickey-Fuller coefficients and t statistics with
an intercept or a fitted linear trend use the corresponding Brownian residual. -/
theorem theorem_16_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      ∀ d : DFDeterministic, d = .intercept ∨ d = .trend →
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => ((n : ℝ) * adfCoefficient 0 n d (fun t => Y t ω) 0,
            adfStatistic 0 n d (fun t => Y t ω)))
          (ν.map (fun p =>
            (dfLimitNumerator d p / scalarPathSquareIntegral (dfLimitPath d p),
             dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))))) := by
  let v := ∫ ω, (e 0 ω)^2 ∂P
  let X (n : ℕ) (ω : Ω) := dickeyFullerAffineSamplePath v n (fun t => Y t ω)
  let D (n : ℕ) (ω : Ω) := dickeyFullerAffineIncrementMean v n (fun t => Y t ω)
  obtain ⟨ν₀, hB₀, hConv₀⟩ := theorem_16_1 (scalarAsVector e) F hM
  obtain ⟨ν, hB, hConv⟩ :=
    scalarUnitRoot_standardBrownian_from_partialSums Y e F hM hVar hY hD hB₀ hConv₀
  have hX : WeakConvergesOuter (fun _ => P) X ν := hConv
  have hXm (n : ℕ) : Measurable (X n) := df_affinePath_measurable Y hY v n
  have hDm (n : ℕ) : Measurable (D n) :=
    ((Finset.measurable_sum _ (fun (i : Fin n) _ =>
      ((hY ((i.val : ℤ)+1)).sub (hY i.val)).pow_const 2)).const_mul ((n : ℝ)⁻¹)).div_const v
  have hMean : TendstoInMeasure P D atTop (fun _ => 1) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hDm n).aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr hD, dickeyFuller_squareMean_ae e F hM] with ω hω hAvg
    have hh := hAvg.div_const v
    rw [div_self hVar.ne'] at hh
    refine hh.congr fun n => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [D, dickeyFullerAffineIncrementMean]
    simp_rw [show ∀ i : ℕ, Y (↑i+1) ω - Y i ω = e (↑i+1) ω by
      intro i
      simpa only [add_sub_cancel_right] using hω (↑i+1)]
  let k (p : UnitPath 1) : DfAffineInput := (p,1,0)
  have hk : Continuous k := continuous_id.prodMk continuous_const
  have := hB.probability
  let _ : IsProbabilityMeasure (ν.map k) :=
    (Measure.isProbabilityMeasure_map_iff hk.measurable.aemeasurable).2 inferInstance
  let x (n : ℕ) (ω : Ω) : DfAffineInput := (X n ω,D n ω,(n : ℝ)⁻¹)
  have hxm (n : ℕ) : Measurable (x n) := (hXm n).prodMk ((hDm n).prodMk measurable_const)
  have hx : WeakConvergesOuter (fun _ => P) x (ν.map k) := by
    refine (hX.map k hk hk.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist ?_
    intro ε hε
    have hInv := (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
    have hE : ∀ᶠ n : ℕ in atTop, |(n : ℝ)⁻¹| < ε :=
      hInv.abs.eventually (Iio_mem_nhds (by simpa using hε))
    refine ((tendstoInMeasure_iff_measureReal_norm.mp hMean) ε hε).congr' ?_
    filter_upwards [hE] with n hn
    apply congrArg P.real
    ext ω
    change ε ≤ ‖D n ω - 1‖ ↔ ε ≤ dist (k (X n ω)) (x n ω)
    simp only [k, x, Prod.dist_eq, dist_self, Real.dist_eq, Real.norm_eq_abs,
      zero_sub, abs_neg, le_max_iff, hn.not_ge, or_false, not_le.mpr hε, false_or]
    rw [abs_sub_comm]
  refine ⟨ν,hB,?_⟩
  intro d hd
  obtain ⟨q,hqc,hqe⟩ := exists_scalarPathSquareIntegral_extension
  obtain ⟨m,⟨Lm,hmLip⟩,hme⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := fun _ => 1) (a := 0) (b := 1) (W := 1) measurable_const zero_le_one zero_le_one (by simp)
  obtain ⟨t,⟨Lt,htLip⟩,hte⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := id) (a := 0) (b := 1) (W := 1) measurable_id zero_le_one zero_le_one
    (fun y hy => by simpa only [id_eq, Real.norm_of_nonneg hy.1] using hy.2)
  let a (p : UnitPath 1) := (m p).ofLp 0
  let b (p : UnitPath 1) := (t p).ofLp 0
  let G (z : DfAffineInput) := dickeyFullerAffineGram d (q z.1) (a z.1) (b z.1) z.2.2
  let s (z : DfAffineInput) := dickeyFullerAffineScore d (z.1 (dickeyFullerAffineTime0,0))
    (z.1 (dickeyFullerAffineTime1,0)) (a z.1) z.2.1
  let B (z : DfAffineInput) := (G z)⁻¹ *ᵥ s z
  let r (z : DfAffineInput) := (z.2.1-z.2.2*(s z ⬝ᵥ B z)) * (G z)⁻¹ 0 0
  let f (z : DfAffineInput) := dickeyFullerFitReadout (G z) (s z) z.2.1 z.2.2 0
  have ha : Continuous a := (EuclideanSpace.proj 0).continuous.comp hmLip.continuous
  have hb : Continuous b := (EuclideanSpace.proj 0).continuous.comp htLip.continuous
  have hev (v : UnitTime) : Continuous (fun z : DfAffineInput => z.1 (v,0)) :=
    (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (v,0)).continuous.comp continuous_fst
  have hGc : Continuous G := df_affineGram_continuous d (hqc.comp continuous_fst)
    (ha.comp continuous_fst) (hb.comp continuous_fst) (continuous_snd.comp continuous_snd)
  have hsc : Continuous s := df_affineScore_continuous d (hev _) (hev _)
    (ha.comp continuous_fst) (continuous_fst.comp continuous_snd)
  obtain ⟨hfm, hrm, hfc⟩ : Measurable f ∧ Measurable r ∧
      ∀ z, (G z).det ≠ 0 → 0 < r z → ContinuousAt f z :=
    df_readout_regular hGc hsc (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) 0
  let lim (p : UnitPath 1) :=
    (dfLimitNumerator d p / scalarPathSquareIntegral (dfLimitPath d p),
      dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)))
  have hLim : ∀ᵐ p ∂ν, (G (k p)).det ≠ 0 ∧ 0 < r (k p) ∧ f (k p) = lim p := by
    filter_upwards [hB.continuous_paths, scalarBrownian_affineResidual_squareIntegral_pos_ae hB,
      scalarBrownian_start_eq_zero_ae hB dickeyFullerAffineTime0 rfl] with p hp hDen hp0
    have hpM : p ∈ measurableUnitPaths 1 := fun j => (hp j).measurable
    have hmEq : a p = (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0 := by
      dsimp [a]
      rw [hme hpM]
    have htEq : b p = (unitPathIntegral id 0 1 p).ofLp 0 := by
      dsimp [b]
      rw [hte hpM]
    have hSchur : dickeyFullerAffineSchur d (q p) (a p) (b p) =
        scalarPathSquareIntegral (dfLimitPath d p) := by
      rw [hqe hpM, hmEq, htEq]
      exact dickeyFuller_affineSchur_eq hd p (hp 0)
    have hDP : 0 < scalarPathSquareIntegral (dfLimitPath d p) := by
      rcases hd with rfl | rfl
      · exact hDen ((unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0) 0
      · exact hDen (brownianTrendCoefficient p 0 0) (brownianTrendCoefficient p 1 0)
    have hDpos : 0 < dickeyFullerAffineSchur d (q p) (a p) (b p) := hSchur.symm ▸ hDP
    let u := p (dickeyFullerAffineTime1,0)
    have hsEq : s (k p) = dickeyFullerAffineScore d 0 u (a p) 1 := by
      dsimp only [s, k, u]
      rw [hp0]
    have ⟨hUnit, hI, hCoef⟩ := dickeyFuller_affine_limit_inverse d hd (q p) (a p) (b p) u hDpos
    change IsUnit (G (k p)).det at hUnit
    change (G (k p))⁻¹ 0 0 = _ at hI
    have hNum : dickeyFullerAffineScoreLimit d (a p) (b p) u = dfLimitNumerator d p := by
      have hu : unitPathCoordinate p 0 1 = u := by
        unfold unitPathCoordinate
        rw [dite_eq_left (show (1 : ℝ) ∈ UnitTime from ⟨zero_le_one, le_rfl⟩)]
        rfl
      rcases hd with rfl | rfl <;>
        simp [dfLimitNumerator, dickeyFullerAffineScoreLimit, hmEq, htEq, hu, brownianTrendCoefficient]
    have hB0 : B (k p) 0 = dfLimitNumerator d p / scalarPathSquareIntegral (dfLimitPath d p) := by
      change ((G (k p))⁻¹ *ᵥ s (k p)) 0 = _
      rw [hsEq]
      change ((dickeyFullerAffineGram d (q p) (a p) (b p) 0)⁻¹ *ᵥ
        dickeyFullerAffineScore d 0 u (a p) 1) 0 = _
      rw [hCoef, hNum, hSchur]
    have hrEq : r (k p) = (scalarPathSquareIntegral (dfLimitPath d p))⁻¹ := by
      change (1 - 0 * (s (k p) ⬝ᵥ B (k p))) * (G (k p))⁻¹ 0 0 = _
      rw [zero_mul, sub_zero, one_mul, hI, hSchur]
    refine ⟨isUnit_iff_ne_zero.1 hUnit, hrEq.symm ▸ inv_pos.2 hDP, ?_⟩
    change (B (k p) 0, B (k p) 0 / Real.sqrt (r (k p))) = lim p
    rw [hB0, hrEq]
    simp only [lim, Real.sqrt_inv, div_inv_eq_mul]
    congr 1
    rw [div_mul_eq_mul_div]
    apply (div_eq_div_iff hDP.ne' (Real.sqrt_pos.2 hDP).ne').2
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hDP.le]
  have hLimGood : ∀ᵐ z ∂ν.map k, (G z).det ≠ 0 ∧ 0 < r z :=
    (ae_map_iff hk.measurable.aemeasurable
      ((hGc.matrix_det.measurable (measurableSet_singleton _)).compl.inter
        (measurableSet_lt measurable_const hrm))).2
      (hLim.mono (fun _ hp => ⟨hp.1, hp.2.1⟩))
  have hMapped := outer_weakConverges_ae_continuous_readout hx hfm
    (fun n => hfm.comp (hxm n)) (hLimGood.mono (fun z hz => hfc z hz.1 hz.2))
  have hLimitLaw : (ν.map k).map f = ν.map lim := by
    rw [Measure.map_map hfm hk.measurable]
    exact Measure.map_congr (hLim.mono fun _ hp => hp.2.2)
  rw [hLimitLaw] at hMapped
  let V := {z | (G z).det = 0}
  have hV : IsClosed V := isClosed_eq hGc.matrix_det continuous_const
  have hV0 : ν.map k V = 0 := by
    have ha : ∀ᵐ z ∂ν.map k, z ∉ V := hLimGood.mono (fun _ hz => hz.1)
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using ha
  have hL := limsup_outerMeasureStar_preimage_isClosed_le hx hV
  rw [hV0] at hL
  refine hMapped.slutsky_of_tendstoInOuterProbability_dist ?_
  intro ε hε
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have htail : ∀ᶠ n : ℕ in atTop, P.outerMeasureStar (x n ⁻¹' V) < ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (hL.trans_lt (ENNReal.ofReal_pos.2 hη))
  filter_upwards [htail, eventually_gt_atTop (0 : ℕ)] with n htailn hn
  let A := {ω | ε ≤ dist ((f ∘ x n) ω)
    ((n : ℝ)*adfCoefficient 0 n d (fun t => Y t ω) 0, adfStatistic 0 n d (fun t => Y t ω))}
  have hsub : A ⊆ x n ⁻¹' V := by
    intro ω hω
    by_contra hBad
    have hp : X n ω ∈ measurableUnitPaths 1 := df_affinePath_timeMeasurable (fun t => Y t ω) v n
    have hGx : G (x n ω) = dickeyFullerAffineGram d (scalarPathSquareIntegral (X n ω))
        ((unitPathIntegral (fun _ => 1) 0 1 (X n ω)).ofLp 0)
        ((unitPathIntegral id 0 1 (X n ω)).ofLp 0) (n : ℝ)⁻¹ := by
      dsimp only [G, x, a, b]
      rw [hqe hp, hme hp, hte hp]
    have hUnit : IsUnit (G (x n ω)).det := isUnit_iff_ne_zero.2 hBad
    have hExact := dickeyFuller_affine_sample_fit n hn v hVar d hd (fun t => Y t ω)
    have hf : (f ∘ x n) ω =
        ((n : ℝ)*adfCoefficient 0 n d (fun t => Y t ω) 0, adfStatistic 0 n d (fun t => Y t ω)) := by
      change dickeyFullerFitReadout (G (x n ω)) (s (x n ω)) (D n ω) (n : ℝ)⁻¹ 0 = _
      rw [hGx]
      dsimp only [s, x, a]
      rw [hme hp]
      exact hExact (hGx ▸ hUnit)
    change ε ≤ dist ((f ∘ x n) ω) _ at hω
    rw [hf, dist_self] at hω
    exact (not_le_of_gt hε) hω
  have hMass : P A < ENNReal.ofReal η :=
    ((measure_le_outerMeasureStar P A).trans (outerMeasureStar_mono P hsub)).trans_lt htailn
  rw [Real.dist_eq, sub_zero]
  change |(P A).toReal| < η
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hMass

end Hansen_METRICS.Ch16

