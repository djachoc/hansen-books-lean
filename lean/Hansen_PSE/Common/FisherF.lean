import Hansen_PSE.Common.StudentT

/-!
Shared Piece: Fisher-Snedecor F Distribution (Real Degrees of Freedom).

Defines `fisherFPDFReal`, `fisherFPDF`, and `fisherF` for positive real degrees of freedom
`m > 0, r > 0` (equation (3.3)), and proves PSE Theorem 5.21 (`hasLaw_fisherF_of_chiSq`:
`(Qm / m) / (Qr / r) ~ fisherF m r` when `Qm ~ χ²_m` and `Qr ~ χ²_r` are independent), along with
probability-measure, integrability, and support properties. Reused by Chapters 3, 5, 13, and 14.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Common

/-- PSE Theorem 5.21.
Real-valued probability density function of the Fisher-Snedecor `F_{m, r}` distribution with
`(m, r)` degrees of freedom (equation (3.3)), set to `0` on `(-∞, 0]`:
`((m / r) ^ (m / 2) * x ^ (m / 2 - 1) * Γ((m + r) / 2)) /
  (Γ(m / 2) * Γ(r / 2) * (1 + (m / r) * x) ^ ((m + r) / 2))` for `0 < x`. -/
def fisherFPDFReal (m r x : ℝ) : ℝ :=
  if 0 < x then
    ((m / r) ^ (m / 2) * x ^ (m / 2 - 1) * Real.Gamma ((m + r) / 2)) /
      (Real.Gamma (m / 2) * Real.Gamma (r / 2) * (1 + m / r * x) ^ ((m + r) / 2))
  else 0

/-- PSE Theorem 5.21.
`ℝ≥0∞`-valued density of the Fisher-Snedecor `F_{m, r}` distribution. -/
def fisherFPDF (m r x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (fisherFPDFReal m r x)

/-- PSE Theorem 5.21.
The Fisher-Snedecor `F_{m, r}` probability measure on `ℝ` with `(m, r)` degrees of freedom. -/
def fisherF (m r : ℝ) : Measure ℝ :=
  volume.withDensity (fisherFPDF m r)

/-- PSE Theorem 5.21.
`fisherFPDFReal m r x = 0` for `x ≤ 0`. -/
theorem fisherFPDFReal_of_nonpos (m r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    fisherFPDFReal m r x = 0 := by
  simp [fisherFPDFReal, not_lt.mpr hx]

/-- PSE Theorem 5.21.
`fisherFPDF m r x = 0` for `x ≤ 0`. -/
theorem fisherFPDF_of_nonpos (m r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    fisherFPDF m r x = 0 := by
  simp [fisherFPDF, fisherFPDFReal_of_nonpos m r hx]

/-- PSE Theorem 5.21.
For `0 < m`, `0 < r`, and `0 < x`, `fisherFPDFReal m r x > 0`. -/
theorem fisherFPDFReal_pos {m r x : ℝ} (hm : 0 < m) (hr : 0 < r) (hx : 0 < x) :
    0 < fisherFPDFReal m r x := by
  rw [fisherFPDFReal, ite_eq_left hx]
  have hm2 : 0 < m / 2 := by linarith
  have hr2 : 0 < r / 2 := by linarith
  have hmr2 : 0 < (m + r) / 2 := by linarith
  have hmr : 0 < m / r := div_pos hm hr
  have hbase : 0 < 1 + m / r * x := by positivity
  positivity

/-- PSE Theorem 5.21.
For `0 < m` and `0 < r`, `fisherFPDFReal m r x ≥ 0` everywhere on `ℝ`. -/
theorem fisherFPDFReal_nonneg {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x : ℝ) :
    0 ≤ fisherFPDFReal m r x := by
  by_cases hx : 0 < x
  · exact (fisherFPDFReal_pos hm hr hx).le
  · rw [fisherFPDFReal_of_nonpos m r (not_lt.mp hx)]

/-- PSE Theorem 5.21.
Measurability of `fisherFPDFReal m r`. -/
@[fun_prop]
theorem measurable_fisherFPDFReal (m r : ℝ) :
    Measurable (fisherFPDFReal m r) := by
  unfold fisherFPDFReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine (((measurable_const.mul (measurable_id.pow_const _)).mul measurable_const)).div ?_
  exact measurable_const.mul ((measurable_const.add (measurable_id.const_mul _)).pow_const _)

/-- PSE Theorem 5.21.
Measurability of `fisherFPDF m r`. -/
@[fun_prop]
theorem measurable_fisherFPDF (m r : ℝ) :
    Measurable (fisherFPDF m r) :=
  (measurable_fisherFPDFReal m r).ennreal_ofReal

private lemma lintegral_comp_mul_pos {s : ℝ} (hs : 0 < s) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u = ∫⁻ x, ENNReal.ofReal s * F (s * x) := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left hs.ne']
  rw [lintegral_smul_measure, lintegral_map hF (measurable_const_mul s), abs_of_pos hs,
    smul_eq_mul]
  exact (lintegral_const_mul _ (hF.comp (measurable_const_mul s))).symm

private lemma fisherF_inner_integral {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (∫⁻ q in Ioi (0 : ℝ),
      ENNReal.ofReal
        (gammaPDFReal (r / 2) (1 / 2) q *
          ((m / r * q) * gammaPDFReal (m / 2) (1 / 2) (m / r * q * x)))) =
      fisherFPDF m r x := by
  have hm2 : 0 < m / 2 := by linarith
  have hr2 : 0 < r / 2 := by linarith
  have hmr2 : 0 < (m + r) / 2 := by linarith
  have hmr : 0 < m / r := div_pos hm hr
  have hmrx : 0 < m / r * x := mul_pos hmr hx
  have hb : 0 < (1 + m / r * x) / 2 := by positivity
  set C : ℝ :=
    ((1 / 2 : ℝ) ^ (r / 2) * (1 / 2 : ℝ) ^ (m / 2) * (m / r) ^ (m / 2) * x ^ (m / 2 - 1)) /
      (Real.Gamma (m / 2) * Real.Gamma (r / 2)) with hC
  have hpt : ∀ q : ℝ, 0 < q →
      gammaPDFReal (r / 2) (1 / 2) q *
        ((m / r * q) * gammaPDFReal (m / 2) (1 / 2) (m / r * q * x)) =
      C * (q ^ ((m + r) / 2 - 1) * Real.exp (-(((1 + m / r * x) / 2) * q))) := by
    intro q hq
    have hq_pos : 0 < m / r * q * x := by positivity
    rw [gammaPDFReal, ite_eq_left hq.le, gammaPDFReal, ite_eq_left hq_pos.le]
    have hsplit_pow :
        (m / r * q * x) ^ (m / 2 - 1) =
          (m / r) ^ (m / 2 - 1) * x ^ (m / 2 - 1) * q ^ (m / 2 - 1) := by
      have h1 : m / r * q * x = (m / r * x) * q := by ring
      rw [h1, Real.mul_rpow hmrx.le hq.le, Real.mul_rpow hmr.le hx.le]
    have hmr_pow : (m / r) * (m / r) ^ (m / 2 - 1) = (m / r) ^ (m / 2) := by
      calc
        (m / r) * (m / r) ^ (m / 2 - 1) = (m / r) ^ (1 : ℝ) * (m / r) ^ (m / 2 - 1) := by
          rw [Real.rpow_one]
        _ = (m / r) ^ (m / 2) := by
          rw [← Real.rpow_add hmr]; congr 1; ring
    have hq_pow : q ^ (r / 2 - 1) * (q * q ^ (m / 2 - 1)) = q ^ ((m + r) / 2 - 1) := by
      have hqq : q * q ^ (m / 2 - 1) = q ^ (m / 2) := by
        calc
          q * q ^ (m / 2 - 1) = q ^ (1 : ℝ) * q ^ (m / 2 - 1) := by rw [Real.rpow_one]
          _ = q ^ (m / 2) := by rw [← Real.rpow_add hq]; congr 1; ring
      rw [hqq, ← Real.rpow_add hq]
      congr 1; ring
    have hexp :
        Real.exp (-(1 / 2 * q)) * Real.exp (-(1 / 2 * (m / r * q * x))) =
          Real.exp (-(((1 + m / r * x) / 2) * q)) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [hsplit_pow, hC]
    calc
      (1 / 2) ^ (r / 2) / Real.Gamma (r / 2) * q ^ (r / 2 - 1) * Real.exp (-(1 / 2 * q)) *
          (m / r * q * ((1 / 2) ^ (m / 2) / Real.Gamma (m / 2) *
            ((m / r) ^ (m / 2 - 1) * x ^ (m / 2 - 1) * q ^ (m / 2 - 1)) *
            Real.exp (-(1 / 2 * (m / r * q * x)))))
        = ((1 / 2) ^ (r / 2) * (1 / 2) ^ (m / 2) * ((m / r) * (m / r) ^ (m / 2 - 1)) *
              x ^ (m / 2 - 1)) /
            (Real.Gamma (m / 2) * Real.Gamma (r / 2)) *
            ((q ^ (r / 2 - 1) * (q * q ^ (m / 2 - 1))) *
              (Real.exp (-(1 / 2 * q)) * Real.exp (-(1 / 2 * (m / r * q * x))))) := by
          field_simp [(Real.Gamma_pos_of_pos hm2).ne', (Real.Gamma_pos_of_pos hr2).ne']
      _ = C * (q ^ ((m + r) / 2 - 1) * Real.exp (-(((1 + m / r * x) / 2) * q))) := by
          rw [hmr_pow, hq_pow, hexp, ← hC]
  have hcongr :
      (∫⁻ q in Ioi (0 : ℝ),
        ENNReal.ofReal
          (gammaPDFReal (r / 2) (1 / 2) q *
            ((m / r * q) * gammaPDFReal (m / 2) (1 / 2) (m / r * q * x)))) =
      ∫⁻ q in Ioi (0 : ℝ),
        ENNReal.ofReal (C * (q ^ ((m + r) / 2 - 1) * Real.exp (-(((1 + m / r * x) / 2) * q)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    rw [hpt q hq]
  rw [hcongr]
  have hint : IntegrableOn
      (fun q : ℝ => C * (q ^ ((m + r) / 2 - 1) * Real.exp (-(((1 + m / r * x) / 2) * q))))
      (Ioi 0) volume := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m + r) / 2 - 1)
      (b := (1 + m / r * x) / 2) (by linarith) (by norm_num) hb
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun q _ => ?_) measurableSet_Ioi
    change C * (q ^ ((m + r) / 2 - 1) * Real.exp (-((1 + m / r * x) / 2) * q ^ (1 : ℝ))) = _
    rw [Real.rpow_one, neg_mul]
  have hnn : ∀ᵐ q ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ C * (q ^ ((m + r) / 2 - 1) * Real.exp (-(((1 + m / r * x) / 2) * q))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [mem_Ioi] at hq
    have hC_pos : 0 < C := by rw [hC]; positivity
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hmr2 hb, fisherFPDF, fisherFPDFReal, ite_eq_left hx]
  congr 1
  have hbase_pos : 0 < 1 + m / r * x := by positivity
  have hrpow_div :
      (1 / ((1 + m / r * x) / 2)) ^ ((m + r) / 2) =
        (2 : ℝ) ^ ((m + r) / 2) / (1 + m / r * x) ^ ((m + r) / 2) := by
    have hrew : 1 / ((1 + m / r * x) / 2) = 2 / (1 + m / r * x) := by
      field_simp [hbase_pos.ne']
    rw [hrew, Real.div_rpow zero_le_two hbase_pos.le]
  have htwo_cancel :
      (1 / 2 : ℝ) ^ (r / 2) * (1 / 2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ ((m + r) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
      show r / 2 + m / 2 = (m + r) / 2 from by ring, ← Real.mul_rpow (by norm_num) zero_le_two]
    norm_num
  rw [hrpow_div, hC]
  calc
    (1 / 2) ^ (r / 2) * (1 / 2) ^ (m / 2) * (m / r) ^ (m / 2) * x ^ (m / 2 - 1) /
        (Real.Gamma (m / 2) * Real.Gamma (r / 2)) *
        ((2 : ℝ) ^ ((m + r) / 2) / (1 + m / r * x) ^ ((m + r) / 2) * Real.Gamma ((m + r) / 2))
      = ((1 / 2 : ℝ) ^ (r / 2) * (1 / 2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ ((m + r) / 2)) *
          ((m / r) ^ (m / 2) * x ^ (m / 2 - 1) * Real.Gamma ((m + r) / 2)) /
          (Real.Gamma (m / 2) * Real.Gamma (r / 2) * (1 + m / r * x) ^ ((m + r) / 2)) := by
        ring
    _ = ((m / r) ^ (m / 2) * x ^ (m / 2 - 1) * Real.Gamma ((m + r) / 2)) /
          (Real.Gamma (m / 2) * Real.Gamma (r / 2) * (1 + m / r * x) ^ ((m + r) / 2)) := by
        rw [htwo_cancel, one_mul]

/-- PSE Theorem 5.21.
Fisher-Snedecor `F` ratio representation: if `0 < m`, `0 < r`, `Qm` and `Qr` are independent
under `P`, `Qm ~ χ²_m` (`chiSqReal m`), and `Qr ~ χ²_r` (`chiSqReal r`), then
`(Qm / m) / (Qr / r) ~ fisherF m r`. -/
theorem hasLaw_fisherF_of_chiSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Qm Qr : Ω → ℝ} {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hInd : IndepFun Qm Qr P)
    (hQm : HasLaw Qm (chiSqReal m) P)
    (hQr : HasLaw Qr (chiSqReal r) P) :
    HasLaw (fun ω => (Qm ω / m) / (Qr ω / r)) (fisherF m r) P := by
  have : IsProbabilityMeasure (chiSqReal m) := isProbabilityMeasure_chiSqReal hm
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  have : IsProbabilityMeasure (P.map Qm) := by rw [hQm.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hQm.aemeasurable
  let g : ℝ × ℝ → ℝ := fun p => (p.2 / m) / (p.1 / r)
  have hg : Measurable g := (measurable_snd.div_const m).div (measurable_fst.div_const r)
  have hcomp_aem : AEMeasurable (fun ω => (Qm ω / m) / (Qr ω / r)) P :=
    hg.comp_aemeasurable (hQr.aemeasurable.prodMk hQm.aemeasurable)
  refine ⟨hcomp_aem, ?_⟩
  have hprod : P.map (fun ω => (Qr ω, Qm ω)) = (chiSqReal r).prod (chiSqReal m) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hQr.aemeasurable hQm.aemeasurable).mp hInd.symm,
      hQr.map_eq, hQm.map_eq]
  have hmap :
      P.map (fun ω => (Qm ω / m) / (Qr ω / r)) =
        ((chiSqReal r).prod (chiSqReal m)).map g := by
    change P.map (g ∘ fun ω => (Qr ω, Qm ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (hQr.aemeasurable.prodMk hQm.aemeasurable), hprod]
  rw [hmap]
  ext B hB
  rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB), fisherF, withDensity_apply _ hB]
  have h_meas_slice : Measurable (fun q : ℝ => (chiSqReal m) (Prod.mk q ⁻¹' (g ⁻¹' B))) :=
    measurable_measure_prodMk_left (hg hB)
  have h_meas_gpdf_r : Measurable (gammaPDF (r / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (r / 2) (1 / 2)).ennreal_ofReal
  have h_meas_gpdf_m : Measurable (gammaPDF (m / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (m / 2) (1 / 2)).ennreal_ofReal
  rw [chiSqReal, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume h_meas_gpdf_r h_meas_slice]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))), compl_Ici]
  have hneg_zero :
      (∫⁻ q in Iio (0 : ℝ),
        gammaPDF (r / 2) (1 / 2) q * (chiSqReal m) (Prod.mk q ⁻¹' (g ⁻¹' B))) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro q hq
      dsimp only
      rw [gammaPDF_of_neg hq, zero_mul]
  rw [hneg_zero, add_zero, setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  have hslice : ∀ q : ℝ, 0 < q →
      gammaPDF (r / 2) (1 / 2) q * (chiSqReal m) (Prod.mk q ⁻¹' (g ⁻¹' B)) =
        ∫⁻ x in B, ENNReal.ofReal
          (gammaPDFReal (r / 2) (1 / 2) q *
            ((m / r * q) * gammaPDFReal (m / 2) (1 / 2) (m / r * q * x))) := by
    intro q hq
    set s : ℝ := m / r * q
    have hs : 0 < s := by positivity
    have hpre : Prod.mk q ⁻¹' (g ⁻¹' B) = (fun u : ℝ => s⁻¹ * u) ⁻¹' B := by
      ext u
      simp only [mem_preimage, g, s]
      have hrew : u / m / (q / r) = (m / r * q)⁻¹ * u := by
        field_simp [hm.ne', hr.ne', hq.ne']
      rw [hrew]
    rw [hpre, chiSqReal, gammaMeasure, withDensity_apply _ ((measurable_const_mul s⁻¹) hB),
      ← lintegral_indicator ((measurable_const_mul s⁻¹) hB),
      lintegral_comp_mul_pos hs (h_meas_gpdf_m.indicator ((measurable_const_mul s⁻¹) hB))]
    have hind_eq : (fun x : ℝ => ENNReal.ofReal s *
        ((fun u : ℝ => s⁻¹ * u) ⁻¹' B).indicator (gammaPDF (m / 2) (1 / 2)) (s * x)) =
        B.indicator (fun x => ENNReal.ofReal (s * gammaPDFReal (m / 2) (1 / 2) (s * x))) := by
      ext x
      have hmem : (s * x ∈ (fun u : ℝ => s⁻¹ * u) ⁻¹' B) ↔ x ∈ B := by
        simp [inv_mul_cancel_left₀ hs.ne']
      by_cases hxB : x ∈ B
      · have hsx : s * x ∈ (fun u : ℝ => s⁻¹ * u) ⁻¹' B := hmem.mpr hxB
        rw [indicator_of_mem hsx, indicator_of_mem hxB, gammaPDF,
          ← ENNReal.ofReal_mul hs.le]
      · have hsx : s * x ∉ (fun u : ℝ => s⁻¹ * u) ⁻¹' B := fun h => hxB (hmem.mp h)
        rw [indicator_of_notMem hsx, indicator_of_notMem hxB, mul_zero]
    rw [hind_eq, lintegral_indicator hB, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun hB fun x _ => ?_
    rw [gammaPDF, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by linarith) (by norm_num) q)]
  have hcongr :
      (∫⁻ q in Ioi (0 : ℝ),
        gammaPDF (r / 2) (1 / 2) q * (chiSqReal m) (Prod.mk q ⁻¹' (g ⁻¹' B))) =
      ∫⁻ q in Ioi (0 : ℝ), ∫⁻ x in B,
        ENNReal.ofReal
          (gammaPDFReal (r / 2) (1 / 2) q *
            ((m / r * q) * gammaPDFReal (m / 2) (1 / 2) (m / r * q * x))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun q hq => hslice q hq
  rw [hcongr, lintegral_lintegral_swap]
  · have hsplitB : B = (B ∩ Iic 0) ∪ (B ∩ Ioi 0) := by
      rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
    have hdisj : Disjoint (B ∩ Iic 0) (B ∩ Ioi 0) :=
      (Iic_disjoint_Ioi le_rfl).mono inter_subset_right inter_subset_right
    rw [hsplitB, lintegral_union (hB.inter measurableSet_Ioi) hdisj,
      lintegral_union (hB.inter measurableSet_Ioi) hdisj]
    congr 1
    · have hae_sub : (B ∩ Iio 0 : Set ℝ) =ᵐ[volume] (B ∩ Iic 0 : Set ℝ) := by
        have h1 : (Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
        exact Filter.EventuallyEqSet.inter EventuallyEq.rfl h1
      rw [← setLIntegral_congr hae_sub, ← setLIntegral_congr hae_sub]
      have hL0 :
          (∫⁻ x in B ∩ Iio 0, ∫⁻ q in Ioi (0 : ℝ),
            ENNReal.ofReal (gammaPDFReal (r / 2) (1 / 2) q *
              ((m / r * q) * gammaPDFReal (m / 2) (1 / 2) (m / r * q * x)))) = 0 := by
        rw [setLIntegral_congr_fun (hB.inter measurableSet_Iio) (g := fun _ => 0)]
        · simp
        · intro x hx
          dsimp only
          rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
          · simp
          · intro q hq
            dsimp only
            have hneg : m / r * q * x < 0 :=
              mul_neg_of_pos_of_neg (mul_pos (div_pos hm hr) hq) hx.2
            have hg0 : gammaPDFReal (m / 2) (1 / 2) (m / r * q * x) = 0 := by
              rw [gammaPDFReal, ite_eq_right (not_le.mpr hneg)]
            rw [hg0, mul_zero, mul_zero, ENNReal.ofReal_zero]
      have hR0 : (∫⁻ x in B ∩ Iio 0, fisherFPDF m r x) = 0 := by
        rw [setLIntegral_congr_fun (hB.inter measurableSet_Iio) (g := fun _ => 0)]
        · simp
        · intro x hx
          exact fisherFPDF_of_nonpos m r hx.2.le
      rw [hL0, hR0]
    · refine setLIntegral_congr_fun (hB.inter measurableSet_Ioi) fun x hx =>
        fisherF_inner_integral hm hr hx.2
  · refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    have hm1 : Measurable fun p : ℝ × ℝ => gammaPDFReal (r / 2) (1 / 2) p.1 :=
      (measurable_gammaPDFReal (r / 2) (1 / 2)).comp measurable_fst
    have hm2 : Measurable fun p : ℝ × ℝ => m / r * p.1 :=
      measurable_const.mul measurable_fst
    have hm3 : Measurable fun p : ℝ × ℝ => gammaPDFReal (m / 2) (1 / 2) (m / r * p.1 * p.2) :=
      (measurable_gammaPDFReal (m / 2) (1 / 2)).comp (hm2.mul measurable_snd)
    exact hm1.mul (hm2.mul hm3)

/-- PSE Theorem 5.21.
For `0 < m` and `0 < r`, `fisherF m r` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_fisherF {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    IsProbabilityMeasure (fisherF m r) := by
  have : IsProbabilityMeasure (chiSqReal m) := isProbabilityMeasure_chiSqReal hm
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  let P := (chiSqReal m).prod (chiSqReal r)
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hQm : HasLaw Prod.fst (chiSqReal m) P :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hQr : HasLaw Prod.snd (chiSqReal r) P :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hF := hasLaw_fisherF_of_chiSq hm hr hind hQm hQr
  rw [← hF.map_eq]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hF.aemeasurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- PSE Theorem 5.21.
For `0 < m` and `0 < r`, `∫⁻ x, fisherFPDF m r x = 1`. -/
@[simp]
theorem lintegral_fisherFPDF_eq_one {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∫⁻ x, fisherFPDF m r x = 1 := by
  have := isProbabilityMeasure_fisherF hm hr
  have h := measure_univ (μ := fisherF m r)
  simpa [fisherF, withDensity_apply _ MeasurableSet.univ] using h

/-- PSE Theorem 5.21.
For `0 < m` and `0 < r`, `fisherFPDFReal m r` is integrable on `ℝ`. -/
theorem integrable_fisherFPDFReal {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    Integrable (fisherFPDFReal m r) volume := by
  refine ⟨(measurable_fisherFPDFReal m r).aestronglyMeasurable, ?_⟩
  have h := lintegral_fisherFPDF_eq_one hm hr
  have hcongr : (∫⁻ x, ‖fisherFPDFReal m r x‖ₑ) = ∫⁻ x, fisherFPDF m r x := by
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (fisherFPDFReal_nonneg hm hr x), fisherFPDF]
  rw [HasFiniteIntegral, hcongr, h]
  exact ENNReal.one_lt_top

/-- PSE Theorem 5.21.
For `0 < m` and `0 < r`, `∫ x, fisherFPDFReal m r x = 1`. -/
@[simp]
theorem integral_fisherFPDFReal_eq_one {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∫ x, fisherFPDFReal m r x = 1 := by
  have h := lintegral_fisherFPDF_eq_one hm hr
  simp only [fisherFPDF] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fisherFPDFReal hm hr)
    (ae_of_all _ (fisherFPDFReal_nonneg hm hr)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fisherFPDFReal_nonneg hm hr))
    zero_le_one).mp h

/-- PSE Theorem 5.21.
`fisherF m r` puts zero mass on `(-∞, 0]`. -/
theorem fisherF_Iic_zero (m r : ℝ) :
    fisherF m r (Iic 0) = 0 := by
  rw [fisherF, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
  · simp
  · intro x hx
    exact fisherFPDF_of_nonpos m r hx

end Hansen_PSE.Common
