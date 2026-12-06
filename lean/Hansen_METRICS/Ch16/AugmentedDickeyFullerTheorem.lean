import Hansen_METRICS.Ch16.ADFPerturbation
import Hansen_METRICS.Ch16.DickeyFullerAffineLimit
import Hansen_METRICS.Ch16.AugmentedDickeyFullerLimit
import Hansen_METRICS.Ch16.ADFJointLimit

/-! # ECON Theorem 16.14: the augmented Dickey-Fuller statistic

The augmented Dickey-Fuller t-ratio is the Dickey-Fuller readout of the normalized moments of
the corrected level, perturbed by the lagged differences. The corrected level is a unit-root
process driven by the shifted innovations, so its normalized moments converge jointly to the
Brownian functionals, while the perturbations vanish in probability. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

private abbrev Adf14DF := UnitPath 1 × (ℝ × ℝ)

private abbrev Adf14Pert (c : ℕ) := (Fin c → Fin c → ℝ) × (Fin c → ℝ) × ℝ

private abbrev Adf14Full (c : ℕ) := Adf14DF × Adf14Pert c

private theorem adf14_affinePath_measurable {Ω : Type*} [MeasurableSpace Ω]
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

private theorem adf14_affinePath_timeMeasurable (Y : ℤ → ℝ) (v : ℝ) (n : ℕ) :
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

private theorem adf14_affineGram_continuous {T : Type*} [TopologicalSpace T]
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

private theorem adf14_affineScore_continuous {T : Type*} [TopologicalSpace T]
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

private theorem adf14_readout_regular {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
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

private theorem adf14_append_inMeasure {Ω A B : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure A} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → A} {Z : ℕ → Ω → B} {c : B}
    (hX : WeakConvergesOuter (fun _ => P) X ν) (hZ : TendstoInMeasure P Z atTop (fun _ => c)) :
    WeakConvergesOuter (fun _ => P) (fun n ω => (X n ω,Z n ω))
      (ν.map (fun a => (a,c))) := by
  let g (x : A) : A × B := (x,c)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  apply (hX.map g hg hg.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  have h := (tendstoInMeasure_iff_measureReal_norm.mp hZ) ε hε
  simpa only [g, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _),
    norm_sub_rev c] using h

private theorem adf14_readout_one (a c D r : ℝ) (ha : a ≠ 0) :
    dickeyFullerFitReadout (!![a] : Matrix (Fin 1) (Fin 1) ℝ) ![c] D r 0 =
      (c / a, (c / a) / Real.sqrt ((D - r * (c * (c / a))) * a⁻¹)) := by
  have hinv : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [ha]
  simp only [dickeyFullerFitReadout, hinv]
  simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]

private theorem adf14_dfLimitNumerator_none (p : UnitPath 1) :
    dfLimitNumerator .none p = (unitPathCoordinate p 0 1 ^ 2 - 1) / 2 := rfl

private theorem adf14_inv_one {a : ℝ} (ha : a ≠ 0) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [ha]

private theorem adf14_none_value {c a : ℝ} (ha : 0 < a) :
    c / a / (Real.sqrt a)⁻¹ = c / Real.sqrt a := by
  have hs := Real.sqrt_pos.2 ha
  have h2 := Real.mul_self_sqrt ha.le
  rw [div_inv_eq_mul, div_mul_eq_mul_div, div_eq_div_iff ha.ne' hs.ne', mul_assoc, h2]

set_option maxHeartbeats 4000000 in
/-- ECON Theorem 16.14. For every deterministic case the augmented Dickey-Fuller t-ratio of a
solution of the stable differenced autoregression converges weakly to the Dickey-Fuller
Brownian functional. -/
theorem adf_weak_limits {q : ℕ} (beta : Fin q → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P beta Y e) :
    ∀ d : DFDeterministic, ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω => adfStatistic q n d (fun t => Y t ω))
        (ν.map fun p => dfLimitNumerator d p /
          Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))) := by
  intro d
  have hpos : 0 < 1 - ∑ l, beta l := adf_long_run_denominator_pos hD
  let e' : ℤ → Ω → ℝ := fun t => e (t + q)
  let F' := adfShiftedFiltration F q
  have hM' : StationaryErgodicMDS P (scalarAsVector e') F' := adf_stationaryMDS_shift hM q
  have hVar' : 0 < ∫ ω, (e' 0 ω)^2 ∂P := by
    rw [show (∫ ω, (e' 0 ω)^2 ∂P) = ∫ ω, (e 0 ω)^2 ∂P from adf_innovation_sq_integral hM _]
    exact hVar
  let J : ℤ → Ω → ℝ := fun s ω => adfShiftedLevel beta (fun t => Y t ω) s
  have hJm : ∀ s, Measurable (J s) := fun s => by
    simp only [J, adfShiftedLevel, adfLevelCorrection]
    exact ((hY _).const_mul _).add (Finset.measurable_sum _ fun l _ =>
      (Finset.measurable_sum _ fun i _ => (hY _).sub (hY _)).const_mul _)
  have hDJ : ∀ t : ℤ, ∀ᵐ ω ∂P, J t ω - J (t-1) ω = e' t ω := by
    intro t
    filter_upwards [adfLevelCorrection_increment hD (t + q)] with ω hω
    have h1 : t - 1 + (q : ℤ) = t + q - 1 := by ring
    change (1 - ∑ l, beta l) * Y (t + q) ω + adfLevelCorrection beta Y (t + q) ω -
      ((1 - ∑ l, beta l) * Y (t - 1 + q) ω + adfLevelCorrection beta Y (t - 1 + q) ω) =
      e (t + q) ω
    rw [h1]
    exact hω
  let v := ∫ ω, (e' 0 ω)^2 ∂P
  let X (n : ℕ) (ω : Ω) := dickeyFullerAffineSamplePath v n (fun t => J t ω)
  let D (n : ℕ) (ω : Ω) := dickeyFullerAffineIncrementMean v n (fun t => J t ω)
  obtain ⟨ν₀, hB₀, hConv₀⟩ := theorem_16_1 (scalarAsVector e') F' hM'
  obtain ⟨ν, hB, hConv⟩ :=
    scalarUnitRoot_standardBrownian_from_partialSums J e' F' hM' hVar' hJm hDJ hB₀ hConv₀
  have hX : WeakConvergesOuter (fun _ => P) X ν := hConv
  have hXm (n : ℕ) : Measurable (X n) := adf14_affinePath_measurable J hJm v n
  have hDm (n : ℕ) : Measurable (D n) :=
    ((Finset.measurable_sum _ (fun (i : Fin n) _ =>
      ((hJm ((i.val : ℤ)+1)).sub (hJm i.val)).pow_const 2)).const_mul ((n : ℝ)⁻¹)).div_const v
  have hMean : TendstoInMeasure P D atTop (fun _ => 1) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hDm n).aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr hDJ, dickeyFuller_squareMean_ae e' F' hM'] with ω hω hAvg
    have hh := hAvg.div_const v
    rw [div_self hVar'.ne'] at hh
    refine hh.congr fun n => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [D, dickeyFullerAffineIncrementMean]
    simp_rw [show ∀ i : ℕ, J (↑i+1) ω - J i ω = e' (↑i+1) ω by
      intro i
      simpa only [add_sub_cancel_right] using hω (↑i+1)]
  let k (p : UnitPath 1) : Adf14DF := (p,1,0)
  have hk : Continuous k := continuous_id.prodMk continuous_const
  have := hB.probability
  let _ : IsProbabilityMeasure (ν.map k) :=
    (Measure.isProbabilityMeasure_map_iff hk.measurable.aemeasurable).2 inferInstance
  let xd (n : ℕ) (ω : Ω) : Adf14DF := (X n ω,D n ω,(n : ℝ)⁻¹)
  have hxdm (n : ℕ) : Measurable (xd n) := (hXm n).prodMk ((hDm n).prodMk measurable_const)
  have hxd : WeakConvergesOuter (fun _ => P) xd (ν.map k) := by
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
    change ε ≤ ‖D n ω - 1‖ ↔ ε ≤ dist (k (X n ω)) (xd n ω)
    simp only [k, xd, Prod.dist_eq, dist_self, Real.dist_eq, Real.norm_eq_abs,
      zero_sub, abs_neg, le_max_iff, hn.not_ge, or_false, not_le.mpr hε, false_or]
    rw [abs_sub_comm]
  -- the lag-block perturbations
  obtain ⟨hπ, hdet⟩ := adf_perturbation_limits hM hVar hY hD d v
  let πn (n : ℕ) (ω : Ω) : Adf14Pert (1+0+d.columns) :=
    adfPerturbation q n d v beta (fun t => Y t ω)
  have hπm (n : ℕ) : Measurable (πn n) := adfPerturbation_measurable beta hY n d v
  let x (n : ℕ) (ω : Ω) : Adf14Full (1+0+d.columns) := (xd n ω, πn n ω)
  have hxm (n : ℕ) : Measurable (x n) := (hxdm n).prodMk (hπm n)
  have hx0 := adf14_append_inMeasure hxd hπ
  let K (p : UnitPath 1) : Adf14Full (1+0+d.columns) := (k p, 0)
  have hK : Continuous K := hk.prodMk continuous_const
  have hKlaw : (ν.map k).map (fun a => (a, (0 : Adf14Pert (1+0+d.columns)))) = ν.map K :=
    Measure.map_map (continuous_id.prodMk continuous_const).measurable hk.measurable
  rw [hKlaw] at hx0
  have hx : WeakConvergesOuter (fun _ => P) x (ν.map K) := hx0
  -- the readout
  obtain ⟨qf,hqc,hqe⟩ := exists_scalarPathSquareIntegral_extension
  obtain ⟨m,⟨Lm,hmLip⟩,hme⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := fun _ => 1) (a := 0) (b := 1) (W := 1) measurable_const zero_le_one zero_le_one (by simp)
  obtain ⟨t,⟨Lt,htLip⟩,hte⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := id) (a := 0) (b := 1) (W := 1) measurable_id zero_le_one zero_le_one
    (fun y hy => by simpa only [id_eq, Real.norm_of_nonneg hy.1] using hy.2)
  let a (p : UnitPath 1) := (m p).ofLp 0
  let b (p : UnitPath 1) := (t p).ofLp 0
  let G (z : Adf14Full (1+0+d.columns)) : Matrix (Fin (1+0+d.columns)) (Fin (1+0+d.columns)) ℝ :=
    dickeyFullerAffineGram d (qf z.1.1) (a z.1.1) (b z.1.1) z.1.2.2 - Matrix.of z.2.1
  let s (z : Adf14Full (1+0+d.columns)) : Fin (1+0+d.columns) → ℝ :=
    dickeyFullerAffineScore d (z.1.1 (dickeyFullerAffineTime0,0))
      (z.1.1 (dickeyFullerAffineTime1,0)) (a z.1.1) z.1.2.1 - z.2.2.1
  let Dz (z : Adf14Full (1+0+d.columns)) : ℝ := z.1.2.1 - z.2.2.2
  let r (z : Adf14Full (1+0+d.columns)) : ℝ := z.1.2.2
  let Bz (z : Adf14Full (1+0+d.columns)) := (G z)⁻¹ *ᵥ s z
  let R (z : Adf14Full (1+0+d.columns)) := (Dz z - r z * (s z ⬝ᵥ Bz z)) * (G z)⁻¹ 0 0
  let f (z : Adf14Full (1+0+d.columns)) := dickeyFullerFitReadout (G z) (s z) (Dz z) (r z) 0
  have ha : Continuous a := (EuclideanSpace.proj 0).continuous.comp hmLip.continuous
  have hb : Continuous b := (EuclideanSpace.proj 0).continuous.comp htLip.continuous
  have hev (w : UnitTime) : Continuous (fun z : Adf14Full (1+0+d.columns) => z.1.1 (w,0)) :=
    (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (w,0)).continuous.comp continuous_fst.fst
  have hofc : Continuous (fun z : Adf14Full (1+0+d.columns) =>
      (Matrix.of z.2.1 : Matrix (Fin (1+0+d.columns)) (Fin (1+0+d.columns)) ℝ)) :=
    continuous_snd.fst
  have hGc : Continuous G := (adf14_affineGram_continuous d (hqc.comp continuous_fst.fst)
    (ha.comp continuous_fst.fst) (hb.comp continuous_fst.fst) continuous_fst.snd.snd).sub hofc
  have hsc : Continuous s := (adf14_affineScore_continuous d (hev _) (hev _)
    (ha.comp continuous_fst.fst) continuous_fst.snd.fst).sub continuous_snd.snd.fst
  have hDc : Continuous Dz := continuous_fst.snd.fst.sub continuous_snd.snd.snd
  have hrc : Continuous r := continuous_fst.snd.snd
  obtain ⟨hfm, hRm, hfc⟩ : Measurable f ∧ Measurable R ∧
      ∀ z, (G z).det ≠ 0 → 0 < R z → ContinuousAt f z :=
    adf14_readout_regular hGc hsc hDc hrc 0
  let g (z : Adf14Full (1+0+d.columns)) : ℝ := (f z).2
  have hgm : Measurable g := measurable_snd.comp hfm
  let lim (p : UnitPath 1) :=
    dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))
  have hLim : ∀ᵐ p ∂ν, (G (K p)).det ≠ 0 ∧ 0 < R (K p) ∧ g (K p) = lim p := by
    filter_upwards [hB.continuous_paths, scalarBrownian_affineResidual_squareIntegral_pos_ae hB,
      scalarBrownian_start_eq_zero_ae hB dickeyFullerAffineTime0 rfl,
      scalarBrownian_squareIntegral_pos_ae hB] with p hp hDen hp0 hpos2
    have hpM : p ∈ measurableUnitPaths 1 := fun j => (hp j).measurable
    have hmEq : a p = (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0 := by
      dsimp [a]
      rw [hme hpM]
    have htEq : b p = (unitPathIntegral id 0 1 p).ofLp 0 := by
      dsimp [b]
      rw [hte hpM]
    let u := p (dickeyFullerAffineTime1,0)
    have hu : unitPathCoordinate p 0 1 = u := by
      unfold unitPathCoordinate
      rw [dite_eq_left (show (1 : ℝ) ∈ UnitTime from ⟨zero_le_one, le_rfl⟩)]
      rfl
    have hGK : G (K p) = dickeyFullerAffineGram d (qf p) (a p) (b p) 0 := by
      simp only [G, K, k, Prod.fst_zero, Matrix.of_zero, sub_zero]
    have hsK : s (K p) = dickeyFullerAffineScore d 0 u (a p) 1 := by
      simp only [s, K, k, Prod.snd_zero, Prod.fst_zero, sub_zero]
      rw [hp0]
    have hDK : Dz (K p) = 1 := by
      simp only [Dz, K, k, Prod.snd_zero, sub_zero]
    have hrK : r (K p) = 0 := rfl
    by_cases hd : d = .intercept ∨ d = .trend
    · have hSchur : dickeyFullerAffineSchur d (qf p) (a p) (b p) =
          scalarPathSquareIntegral (dfLimitPath d p) := by
        rw [hqe hpM, hmEq, htEq]
        exact dickeyFuller_affineSchur_eq hd p (hp 0)
      have hDP : 0 < scalarPathSquareIntegral (dfLimitPath d p) := by
        rcases hd with rfl | rfl
        · exact hDen ((unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0) 0
        · exact hDen (brownianTrendCoefficient p 0 0) (brownianTrendCoefficient p 1 0)
      have hDpos : 0 < dickeyFullerAffineSchur d (qf p) (a p) (b p) := hSchur.symm ▸ hDP
      have ⟨hUnit, hI, hCoef⟩ :=
        dickeyFuller_affine_limit_inverse d hd (qf p) (a p) (b p) u hDpos
      change IsUnit (dickeyFullerAffineGram d (qf p) (a p) (b p) 0).det at hUnit
      change (dickeyFullerAffineGram d (qf p) (a p) (b p) 0)⁻¹ 0 0 =
        (dickeyFullerAffineSchur d (qf p) (a p) (b p))⁻¹ at hI
      change ((dickeyFullerAffineGram d (qf p) (a p) (b p) 0)⁻¹ *ᵥ
        dickeyFullerAffineScore d 0 u (a p) 1) 0 =
        dickeyFullerAffineScoreLimit d (a p) (b p) u /
          dickeyFullerAffineSchur d (qf p) (a p) (b p) at hCoef
      have hNum : dickeyFullerAffineScoreLimit d (a p) (b p) u = dfLimitNumerator d p := by
        rcases hd with rfl | rfl <;>
          simp [dfLimitNumerator, dickeyFullerAffineScoreLimit, hmEq, htEq, hu,
            brownianTrendCoefficient]
      have hB0 : Bz (K p) 0 =
          dfLimitNumerator d p / scalarPathSquareIntegral (dfLimitPath d p) := by
        change ((G (K p))⁻¹ *ᵥ s (K p)) 0 = _
        rw [hGK, hsK, hCoef, hNum, hSchur]
      have hrEq : R (K p) = (scalarPathSquareIntegral (dfLimitPath d p))⁻¹ := by
        change (Dz (K p) - r (K p) * (s (K p) ⬝ᵥ Bz (K p))) * (G (K p))⁻¹ 0 0 = _
        rw [hDK, hrK, zero_mul, sub_zero, one_mul, hGK, hI, hSchur]
      refine ⟨?_, hrEq.symm ▸ inv_pos.2 hDP, ?_⟩
      · rw [hGK]
        exact isUnit_iff_ne_zero.1 hUnit
      · change Bz (K p) 0 / Real.sqrt (R (K p)) = lim p
        rw [hB0, hrEq]
        simp only [lim, Real.sqrt_inv, div_inv_eq_mul]
        rw [div_mul_eq_mul_div]
        apply (div_eq_div_iff hDP.ne' (Real.sqrt_pos.2 hDP).ne').2
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hDP.le]
    · have hd0 : d = .none := by
        cases d
        · rfl
        · exact absurd (Or.inl rfl) hd
        · exact absurd (Or.inr rfl) hd
      subst hd0
      have hq : qf p = scalarPathSquareIntegral p := hqe hpM
      have hqpos : 0 < qf p := hq ▸ hpos2
      have hGK' : G (K p) = (!![qf p] : Matrix (Fin 1) (Fin 1) ℝ) := hGK
      have hsK' : s (K p) = ![(u^2 - 0^2 - 1)/2] := hsK
      have hGinv : (G (K p))⁻¹ 0 0 = (qf p)⁻¹ := by
        rw [hGK']
        exact congrFun (congrFun (adf14_inv_one hqpos.ne') 0) 0
      have hf1 : f (K p) = ((u^2 - 0^2 - 1)/2 / qf p, ((u^2 - 0^2 - 1)/2 / qf p) /
          Real.sqrt ((1 - 0 * ((u^2 - 0^2 - 1)/2 * ((u^2 - 0^2 - 1)/2 / qf p))) *
            (qf p)⁻¹)) := by
        change dickeyFullerFitReadout (G (K p)) (s (K p)) (Dz (K p)) (r (K p)) 0 = _
        rw [hGK', hsK', hDK, hrK]
        exact adf14_readout_one _ _ _ _ hqpos.ne'
      refine ⟨?_, ?_, ?_⟩
      · have hdet1 : (!![qf p] : Matrix (Fin 1) (Fin 1) ℝ).det = qf p := Matrix.det_fin_one_of _
        rw [hGK']
        intro h0
        apply hqpos.ne'
        rw [← hdet1]
        exact h0
      · change 0 < (Dz (K p) - r (K p) * (s (K p) ⬝ᵥ Bz (K p))) * (G (K p))⁻¹ 0 0
        rw [hDK, hrK, zero_mul, sub_zero, one_mul, hGinv]
        exact inv_pos.2 hqpos
      · change (f (K p)).2 = lim p
        rw [hf1]
        simp only [lim, adf14_dfLimitNumerator_none, dfLimitPath, hu, ← hq, zero_mul, sub_zero,
          one_mul, Real.sqrt_inv]
        rw [adf14_none_value hqpos]
        congr 2
        ring
  have hLimGood : ∀ᵐ z ∂ν.map K, (G z).det ≠ 0 ∧ 0 < R z :=
    (ae_map_iff hK.measurable.aemeasurable
      ((hGc.matrix_det.measurable (measurableSet_singleton _)).compl.inter
        (measurableSet_lt measurable_const hRm))).2
      (hLim.mono (fun _ hp => ⟨hp.1, hp.2.1⟩))
  let _ : IsProbabilityMeasure (ν.map K) :=
    (Measure.isProbabilityMeasure_map_iff hK.measurable.aemeasurable).2 inferInstance
  have hMapped := outer_weakConverges_ae_continuous_readout hx hgm
    (fun n => hgm.comp (hxm n))
    (hLimGood.mono (fun z hz => continuous_snd.continuousAt.comp (hfc z hz.1 hz.2)))
  have hLimitLaw : (ν.map K).map g = ν.map lim := by
    rw [Measure.map_map hgm hK.measurable]
    exact Measure.map_congr (hLim.mono fun _ hp => hp.2.2)
  rw [hLimitLaw] at hMapped
  refine ⟨ν, hB, ?_⟩
  refine hMapped.slutsky_of_tendstoInOuterProbability_dist ?_
  intro ε hε
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have htail := hdet.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))
  filter_upwards [htail, eventually_gt_atTop (0 : ℕ)] with n htailn hn
  let A := {ω | ε ≤ dist ((g ∘ x n) ω) (adfStatistic q n d (fun t => Y t ω))}
  have hsub : A ⊆ {ω | ¬ IsUnit ((adfLagMatrix q n (fun t => Y t ω))ᵀ *
      adfLagMatrix q n (fun t => Y t ω)).det} := by
    intro ω hω
    by_contra hBad
    simp only [mem_ofPred_eq, not_not] at hBad
    have hp : X n ω ∈ measurableUnitPaths 1 :=
      adf14_affinePath_timeMeasurable (fun t => J t ω) v n
    have hGx : G (x n ω) = dickeyFullerAffineGram d (scalarPathSquareIntegral (X n ω))
        ((unitPathIntegral (fun _ => 1) 0 1 (X n ω)).ofLp 0)
        ((unitPathIntegral id 0 1 (X n ω)).ofLp 0) (n : ℝ)⁻¹ - Matrix.of (πn n ω).1 := by
      dsimp only [G, x, xd, a, b]
      rw [hqe hp, hme hp, hte hp]
    have hsx : s (x n ω) = dickeyFullerAffineScore d (X n ω (dickeyFullerAffineTime0,0))
        (X n ω (dickeyFullerAffineTime1,0)) ((unitPathIntegral (fun _ => 1) 0 1 (X n ω)).ofLp 0)
        (D n ω) - (πn n ω).2.1 := by
      dsimp only [s, x, xd, a]
      rw [hme hp]
    have hf : (g ∘ x n) ω = adfStatistic q n d (fun t => Y t ω) := by
      rw [adfStatistic_perturbed_readout hn hVar' d beta (fun t => Y t ω) hpos hBad]
      change (dickeyFullerFitReadout (G (x n ω)) (s (x n ω)) (Dz (x n ω)) (r (x n ω)) 0).2 = _
      rw [hGx, hsx]
    change ε ≤ dist ((g ∘ x n) ω) _ at hω
    rw [hf, dist_self] at hω
    exact (not_le_of_gt hε) hω
  have hMass : P A < ENNReal.ofReal η := (measure_mono hsub).trans_lt htailn
  rw [Real.dist_eq, sub_zero]
  change |(P A).toReal| < η
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hMass

/-- ECON Theorem 16.14. Augmented Dickey-Fuller statistic: Brownian limits and asymptotic size. -/
theorem theorem_16_14 {q : ℕ} (beta : Fin q → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      ∀ d : DFDeterministic,
        let L := fun p => dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => adfStatistic q n d (fun t => Y t ω)) (ν.map L) ∧
        (∀ c : ℝ, ν {p | L p = c} = 0) ∧
        ∀ a c : ℝ, 0 < a → a < 1 → ν.real {p | L p ≤ c} = a →
          Tendsto (fun n => P.real {ω | adfStatistic q n d (fun t => Y t ω) < c}) atTop (𝓝 a) := by
  exact adf_conclusion_of_limits Y hY (adf_weak_limits beta Y e F hM hVar hY hD)

end Hansen_METRICS.Ch16
