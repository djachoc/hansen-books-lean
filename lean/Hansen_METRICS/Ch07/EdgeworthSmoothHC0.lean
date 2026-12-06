import Hansen_METRICS.Ch07.EdgeworthRawMoments
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch07

open Hansen_PSE.Common

abbrev RawMomentSpace (k : ℕ) := EuclideanSpace ℝ (OLSRawMomentIdx k)

private def orderedTuple {k m : ℕ} (f : Fin m → Fin k) : Fin m → Fin k :=
  f ∘ Tuple.sort f

private theorem orderedTuple_monotone {k m : ℕ} (f : Fin m → Fin k) :
    Monotone (orderedTuple f) :=
  Tuple.monotone_sort _

private theorem orderedTuple_prod {k m : ℕ} (f : Fin m → Fin k) (x : Fin k → ℝ) :
    (∏ j, x (orderedTuple f j)) = ∏ j, x (f j) :=
  Equiv.prod_comp (Tuple.sort f) (x ∘ f)

private def pairIndex {k : ℕ} (a b : Fin k) : {p : Fin k × Fin k // p.1 ≤ p.2} :=
  let f : Fin 2 → Fin k := ![a,b]
  ⟨(orderedTuple f 0, orderedTuple f 1), orderedTuple_monotone f (by decide)⟩

private def tripleIndex {k : ℕ} (a b c : Fin k) :
    {t : Fin k × Fin k × Fin k // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} :=
  let f : Fin 3 → Fin k := ![a,b,c]
  ⟨(orderedTuple f 0, orderedTuple f 1, orderedTuple f 2),
    orderedTuple_monotone f (by decide), orderedTuple_monotone f (by decide)⟩

private def quadrupleIndex {k : ℕ} (a b c d : Fin k) :
    {q : Fin k × Fin k × Fin k × Fin k // q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2} :=
  let f : Fin 4 → Fin k := ![a,b,c,d]
  ⟨(orderedTuple f 0, orderedTuple f 1, orderedTuple f 2, orderedTuple f 3),
    orderedTuple_monotone f (by decide), orderedTuple_monotone f (by decide),
    orderedTuple_monotone f (by decide)⟩

private def rawGram {k : ℕ} (u : RawMomentSpace k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => u (Sum.inr (Sum.inl (pairIndex a b)))

private def rawScore {k : ℕ} (u : RawMomentSpace k) : Fin k → ℝ :=
  fun a => u (Sum.inl a)

private def rawScoreSquare {k : ℕ} (u : RawMomentSpace k) (a b : Fin k) : ℝ :=
  u (Sum.inr (Sum.inr (Sum.inl (pairIndex a b))))

private def rawMixedThird {k : ℕ} (u : RawMomentSpace k) (a b c : Fin k) : ℝ :=
  u (Sum.inr (Sum.inr (Sum.inr (Sum.inl (tripleIndex a b c)))))

private def rawFourth {k : ℕ} (u : RawMomentSpace k) (a b c d : Fin k) : ℝ :=
  u (Sum.inr (Sum.inr (Sum.inr (Sum.inr (quadrupleIndex a b c d)))))

private theorem rawGram_row {k : ℕ} (e : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (a b : Fin k) : rawGram (olsRawMoments e x) a b = x a * x b := by
  change x (orderedTuple ![a,b] 0) * x (orderedTuple ![a,b] 1) = _
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    orderedTuple_prod ![a,b] x.ofLp

private theorem rawScoreSquare_row {k : ℕ} (e : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (a b : Fin k) : rawScoreSquare (olsRawMoments e x) a b = x a * x b * e ^ 2 := by
  exact congrArg (fun t : ℝ => t * e ^ 2) (rawGram_row e x a b)

private theorem rawMixedThird_row {k : ℕ} (e : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (a b c : Fin k) : rawMixedThird (olsRawMoments e x) a b c = x a * x b * x c * e := by
  change x (orderedTuple ![a,b,c] 0) * x (orderedTuple ![a,b,c] 1) *
    x (orderedTuple ![a,b,c] 2) * e = _
  congr 1
  simpa [Fin.prod_univ_three] using orderedTuple_prod ![a,b,c] x.ofLp

private theorem rawFourth_row {k : ℕ} (e : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (a b c d : Fin k) : rawFourth (olsRawMoments e x) a b c d = x a * x b * x c * x d := by
  change x (orderedTuple ![a,b,c,d] 0) * x (orderedTuple ![a,b,c,d] 1) *
    x (orderedTuple ![a,b,c,d] 2) * x (orderedTuple ![a,b,c,d] 3) = _
  simpa [Fin.prod_univ_four] using orderedTuple_prod ![a,b,c,d] x.ofLp

/-- ECON Theorem 7.15.
The empirical mean of the raw monomials determining the HC0 statistic. -/
def hc0RawMomentMean {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    RawMomentSpace k :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, olsRawMoments (obsError P Y X i ω) (X i ω)

private theorem hc0RawMomentMean_apply {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω)
    (a : OLSRawMomentIdx k) :
    hc0RawMomentMean P Y X n ω a = (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, olsRawMoments (obsError P Y X i ω) (X i ω) a := by
  change PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) a (hc0RawMomentMean P Y X n ω) = _
  simp [hc0RawMomentMean, map_sum]

private theorem rawGram_sample {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    rawGram (hc0RawMomentMean P Y X n ω) = sampleGram X n ω := by
  ext a b
  change hc0RawMomentMean P Y X n ω (Sum.inr (Sum.inl (pairIndex a b))) = _
  rw [hc0RawMomentMean_apply]
  simp only [sampleGram, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => rawGram_row (obsError P Y X i ω) (X i ω) a b

private theorem rawScore_sample {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    rawScore (hc0RawMomentMean P Y X n ω) = (sampleXe P Y X n ω).ofLp := by
  funext a
  change hc0RawMomentMean P Y X n ω (Sum.inl a) = _
  rw [hc0RawMomentMean_apply]
  change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω a * obsError P Y X i ω) =
    PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) a (sampleXe P Y X n ω)
  simp [sampleXe, sampleCross, map_sum, mul_comm]

private def rawCoefficient {k : ℕ} (β : EuclideanSpace ℝ (Fin k)) (u : RawMomentSpace k) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((rawGram u)⁻¹ *ᵥ (rawGram u *ᵥ β.ofLp + rawScore u))

private theorem rawCoefficient_sample {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    rawCoefficient (projCoef P (Y 0) (X 0)) (hc0RawMomentMean P Y X n ω) =
      olsEstimator Y X n ω := by
  let β := projCoef P (Y 0) (X 0)
  have hsum_coord (f : ℕ → EuclideanSpace ℝ (Fin k)) (a : Fin k) :
      (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) a) _ _
  have hcross : (sampleCross X Y n ω).ofLp =
      sampleGram X n ω *ᵥ β.ofLp + (sampleXe P Y X n ω).ofLp := by
    ext a
    simp only [sampleCross, sampleXe, obsError, sampleGram, PiLp.smul_apply, hsum_coord,
      Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, PiLp.inner_apply]
    rw [Finset.sum_comm]
    have hcoef (i : ℕ) :
        ∑ b : Fin k, (n : ℝ)⁻¹ * (X i ω a * X i ω b) * β b =
          (n : ℝ)⁻¹ * ((∑ b : Fin k, β b * X i ω b) * X i ω a) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    change _ = _ + ∑ i ∈ Finset.range n,
      (n : ℝ)⁻¹ * ((Y i ω - ∑ b : Fin k, β b * X i ω b) * X i ω a)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoef]; ring
  rw [rawCoefficient, rawGram_sample, rawScore_sample, ← hcross, olsEstimator]

private def rawFittedScoreSquare {k : ℕ} (β : EuclideanSpace ℝ (Fin k)) (u : RawMomentSpace k) :
    Matrix (Fin k) (Fin k) ℝ :=
  let δ := rawCoefficient β u - β
  Matrix.of fun a b => rawScoreSquare u a b -
    2 * (∑ c : Fin k, δ c * rawMixedThird u a b c) +
    ∑ c : Fin k, ∑ d : Fin k, δ c * δ d * rawFourth u a b c d

private theorem rawFittedScoreSquare_sample {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    rawFittedScoreSquare (projCoef P (Y 0) (X 0)) (hc0RawMomentMean P Y X n ω) =
      omegaHat Y X n ω := by
  ext a b
  have hSquare : rawScoreSquare (hc0RawMomentMean P Y X n ω) a b =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω a * X i ω b * (obsError P Y X i ω)^2) := by
    rw [rawScoreSquare, hc0RawMomentMean_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => rawScoreSquare_row (obsError P Y X i ω) (X i ω) a b
  have hThird (c : Fin k) : rawMixedThird (hc0RawMomentMean P Y X n ω) a b c =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω a * X i ω b * X i ω c * obsError P Y X i ω) := by
    rw [rawMixedThird, hc0RawMomentMean_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => rawMixedThird_row (obsError P Y X i ω) (X i ω) a b c
  have hFourth (c d : Fin k) : rawFourth (hc0RawMomentMean P Y X n ω) a b c d =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω a * X i ω b * X i ω c * X i ω d) := by
    rw [rawFourth, hc0RawMomentMean_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => rawFourth_row (obsError P Y X i ω) (X i ω) a b c d
  simp only [rawFittedScoreSquare, Matrix.of_apply, rawCoefficient_sample, hSquare, hThird, hFourth]
  rw [omegaHat_eq_raw_moment_polynomial P Y X n ω a b]
  simp only [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun i _ => by ring

private def rawThetaVariance {k : ℕ} (β : EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (u : RawMomentSpace k) : ℝ :=
  let G := gradTransposed r (rawCoefficient β u)
  (Gᵀ * ((rawGram u)⁻¹ * rawFittedScoreSquare β u * (rawGram u)⁻¹) * G) 0 0

/-- ECON Theorem 7.15.
Scalar transformation of the HC0 raw mean, with the root sample size factored out. -/
def hc0SmoothMomentFunction {k : ℕ} (β : EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (u : RawMomentSpace k) : ℝ :=
  (r (rawCoefficient β u) 0 - r β 0) / Real.sqrt (rawThetaVariance β r u)

/-- ECON Theorem 7.15.
The studentized HC0 statistic is exactly a root-sample-size multiple of a
fixed function of the empirical raw moments, including on singular samples. -/
theorem hc0_tStatistic_eq_smooth_moment {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : Ω) :
    let β := projCoef P (Y 0) (X 0)
    tStatistic .hc0 Y X r (r β 0) n ω =
      Real.sqrt (n : ℝ) * hc0SmoothMomentFunction β r (hc0RawMomentMean P Y X n ω) := by
  intro β
  unfold hc0SmoothMomentFunction rawThetaVariance tStatistic stdError
  simp only [β, rawCoefficient_sample, rawGram_sample, rawFittedScoreSquare_sample,
    varHatTheta, varHatHC, varHatHC0]
  rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.sqrt_inv, div_eq_mul_inv,
    _root_.mul_inv_rev, inv_inv]
  ring

private theorem rawEntry_contDiffAt {k : ℕ} (i : OLSRawMomentIdx k) (u : RawMomentSpace k)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun z : RawMomentSpace k => z i) u :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) i).contDiff.contDiffAt

private theorem contDiffAt_det_of_entries {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin k) (Fin k) ℝ} {x : E} {m : WithTop ℕ∞}
    (h : ∀ a b, ContDiffAt ℝ m (fun z => A z a b) x) :
    ContDiffAt ℝ m (fun z => (A z).det) x := by
  simp only [Matrix.det_apply]
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.const_smul
  exact contDiffAt_prod fun i _ => h (σ i) i

private theorem contDiffAt_inv_of_entries {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin k) (Fin k) ℝ} {x : E} {m : WithTop ℕ∞}
    (h : ∀ a b, ContDiffAt ℝ m (fun z => A z a b) x) (hx : (A x).det ≠ 0)
    (i j : Fin k) : ContDiffAt ℝ m (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  apply ((contDiffAt_det_of_entries h).inv hx).mul
  apply contDiffAt_det_of_entries
  intro a b
  by_cases haj : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne haj] using h a b

private theorem contDiffAt_mul_of_entries {i j l : Type*} [Fintype j]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix i j ℝ} {B : E → Matrix j l ℝ} {x : E} {m : WithTop ℕ∞}
    (hA : ∀ a b, ContDiffAt ℝ m (fun z => A z a b) x)
    (hB : ∀ b c, ContDiffAt ℝ m (fun z => B z b c) x)
    (a : i) (c : l) : ContDiffAt ℝ m (fun z => (A z * B z) a c) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun b _ => (hA a b).mul (hB b c)

private theorem contDiffAt_rawCoefficient {k : ℕ} (β : EuclideanSpace ℝ (Fin k))
    (u : RawMomentSpace k) {m : WithTop ℕ∞} (hdet : (rawGram u).det ≠ 0) :
    ContDiffAt ℝ m (rawCoefficient β) u := by
  have hG (a b : Fin k) : ContDiffAt ℝ m (fun z : RawMomentSpace k => rawGram z a b) u :=
    rawEntry_contDiffAt _ _
  refine (contDiffAt_piLp 2).mpr fun a => ?_
  simp only [rawCoefficient, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  apply ContDiffAt.sum
  intro b _
  apply (contDiffAt_inv_of_entries hG hdet a b).mul
  simp only [Pi.add_apply]
  apply ContDiffAt.add _ (rawEntry_contDiffAt _ _)
  change ContDiffAt ℝ m (fun z => ∑ c : Fin k, rawGram z b c * β c) u
  exact ContDiffAt.sum fun c _ => (hG b c).mul contDiffAt_const

private theorem contDiffAt_rawFittedScoreSquare {k : ℕ} (β : EuclideanSpace ℝ (Fin k))
    (u : RawMomentSpace k) {m : WithTop ℕ∞} (hdet : (rawGram u).det ≠ 0) (a b : Fin k) :
    ContDiffAt ℝ m (fun z => rawFittedScoreSquare β z a b) u := by
  have hδ (c : Fin k) : ContDiffAt ℝ m (fun z => (rawCoefficient β z - β) c) u :=
    (contDiffAt_piLp 2).mp ((contDiffAt_rawCoefficient β u hdet).sub contDiffAt_const) c
  simp only [rawFittedScoreSquare, Matrix.of_apply]
  apply ContDiffAt.add
  · apply (rawEntry_contDiffAt _ _).sub
    apply contDiffAt_const.mul
    exact ContDiffAt.sum fun c _ => (hδ c).mul (rawEntry_contDiffAt _ _)
  · exact ContDiffAt.sum fun c _ =>
      ContDiffAt.sum fun d _ => ((hδ c).mul (hδ d)).mul (rawEntry_contDiffAt _ _)

private theorem contDiffAt_hc0_of_det_variance {k : ℕ} (β : EuclideanSpace ℝ (Fin k))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} {u : RawMomentSpace k}
    (hdet : (rawGram u).det ≠ 0) (hvar : 0 < rawThetaVariance β r u)
    (hr : ContDiffAt ℝ 5 r (rawCoefficient β u)) :
    ContDiffAt ℝ 4 (hc0SmoothMomentFunction β r) u := by
  have hB := contDiffAt_rawCoefficient β u (m := 4) hdet
  have hG (a b : Fin k) :
      ContDiffAt ℝ 4 (fun z : RawMomentSpace k => (rawGram z)⁻¹ a b) u :=
    contDiffAt_inv_of_entries (fun _ _ => rawEntry_contDiffAt _ _) hdet a b
  have hd := (hr.fderiv_right (m := 4) (by norm_num)).comp u hB
  have hD (a : Fin k) (b : Fin 1) :
      ContDiffAt ℝ 4 (fun z => gradTransposed r (rawCoefficient β z) a b) u := by
    simp only [gradTransposed, Matrix.transpose_apply, clmToMatrix_apply]
    exact (contDiffAt_piLp 2).mp (hd.clm_apply contDiffAt_const) b
  have hV : ContDiffAt ℝ 4 (rawThetaVariance β r) u :=
    contDiffAt_mul_of_entries (contDiffAt_mul_of_entries (fun a b => hD b a)
      (contDiffAt_mul_of_entries (contDiffAt_mul_of_entries hG
        (contDiffAt_rawFittedScoreSquare β u hdet)) hG)) hD 0 0
  have hnum : ContDiffAt ℝ 4 (fun z => r (rawCoefficient β z) 0 - r β 0) u :=
    ((contDiffAt_piLp 2).mp ((hr.of_le (by norm_num)).comp u hB) 0).sub contDiffAt_const
  exact hnum.div (hV.sqrt hvar.ne') (Real.sqrt_pos.mpr hvar).ne'

private theorem hc0_raw_population_geometry
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1))
    (he16 : MemLp (obsError P Y X 0) 16 P) (hX16 : MemLp (X 0) 16 P) :
    let β := projCoef P (Y 0) (X 0)
    let u := ∫ ω, olsRawMoments (obsError P Y X 0 ω) (X 0 ω) ∂P
    rawGram u = popGram P (X 0) ∧ rawScore u = 0 ∧ rawCoefficient β u = β ∧
      rawThetaVariance β r u = asympVarTheta P (Y 0) (X 0) r 0 0 := by
  intro β u
  let W : Ω → RawMomentSpace k := fun ω => olsRawMoments (obsError P Y X 0 ω) (X 0 ω)
  have hint : Integrable W P := (olsRawMoments_memLp_four he16 hX16).integrable (by norm_num)
  have hproj (i : OLSRawMomentIdx k) : u i = ∫ ω, W ω i ∂P :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) i).integral_comp_comm hint).symm
  have hG : rawGram u = popGram P (X 0) := by
    ext a b
    change u (Sum.inr (Sum.inl (pairIndex a b))) = _
    rw [hproj]
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      rawGram_row (obsError P Y X 0 ω) (X 0 ω) a b)
  have hS : rawScore u = 0 := by
    funext a
    change u (Sum.inl a) = 0
    rw [hproj]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v a)
      (popCross_obsError_eq_zero h2.toAssumption7_1.memLp_Y h2.toAssumption7_1.memLp_X h2.posDef_Q)
  have hB : rawCoefficient β u = β := by
    rw [rawCoefficient, hS, hG, add_zero, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Ne.isUnit h2.posDef_Q.det_pos.ne'), Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hFitted : rawFittedScoreSquare β u = scoreCov P (Y 0) (X 0) := by
    ext a b
    simp only [rawFittedScoreSquare, Matrix.of_apply, hB, sub_self, PiLp.zero_apply,
      zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
    change u (Sum.inr (Sum.inr (Sum.inl (pairIndex a b)))) = _
    rw [hproj]
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      rawScoreSquare_row (obsError P Y X 0 ω) (X 0 ω) a b)
  refine ⟨hG, hS, hB, ?_⟩
  rw [rawThetaVariance, hB, hG, hFitted]
  rfl

/-- ECON Theorem 7.15.
The HC0 transformation at the population raw mean is zero and has four continuous
derivatives in a neighborhood of that mean under the theorem's hypotheses. -/
theorem hc0_smooth_moment_contDiffAt_population
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    (hβ_mem : projCoef P (Y 0) (X 0) ∈ U)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    (hr_C5 : ContDiffOn ℝ 5 r U)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hΩ_pos : (scoreCov P (Y 0) (X 0)).PosDef)
    (he16 : MemLp (obsError P Y X 0) 16 P) (hX16 : MemLp (X 0) 16 P) :
    let β := projCoef P (Y 0) (X 0)
    let u := ∫ ω, olsRawMoments (obsError P Y X 0 ω) (X 0 ω) ∂P
    hc0SmoothMomentFunction β r u = 0 ∧ ContDiffAt ℝ 4 (hc0SmoothMomentFunction β r) u := by
  intro β u
  obtain ⟨hG, _, hB, hV⟩ := hc0_raw_population_geometry h2 r he16 hX16
  change rawGram u = popGram P (X 0) at hG
  change rawCoefficient β u = β at hB
  change rawThetaVariance β r u = _ at hV
  have hVpos : 0 < rawThetaVariance β r u := by
    rw [hV]
    exact (assumption7_4_of_posDef_scoreCov h2 h3 hΩ_pos).posDef_Vθ.diag_pos
  constructor
  · simp [hc0SmoothMomentFunction, hB]
  · apply contDiffAt_hc0_of_det_variance β (by rw [hG]; exact h2.posDef_Q.det_pos.ne') hVpos
    rw [hB]
    exact (hr_C5 _ hβ_mem).contDiffAt (hU_open.mem_nhds hβ_mem)

/-- ECON Theorem 7.15.
The raw-moment observations inherit independence and identical distribution
from the underlying regression observations. -/
theorem hc0_raw_moments_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X) :
    let W := fun i ω => olsRawMoments (obsError P Y X i ω) (X i ω)
    iIndepFun W P ∧ ∀ i, IdentDistrib (W i) (W 0) P P := by
  intro W
  let β := projCoef P (Y 0) (X 0)
  let E := EuclideanSpace ℝ (Fin k)
  let error (p : ℝ × E) := p.1 - ⟪p.2, β⟫
  let moment (p : ℝ × E) := olsRawMoments (error p) p.2
  have hmeas : Measurable moment := by
    apply Continuous.measurable
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    have he : Continuous error := by dsimp [error]; fun_prop
    have hx (a : Fin k) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin k) => p.2 a) := by fun_prop
    rcases j with a | ⟨⟨a,b⟩, _⟩ | ⟨⟨a,b⟩, _⟩ | ⟨⟨a,b,c⟩, _⟩ | ⟨⟨a,b,c,d⟩, _⟩
    · exact (hx a).mul he
    · exact (hx a).mul (hx b)
    · exact ((hx a).mul (hx b)).mul (he.pow 2)
    · exact (((hx a).mul (hx b)).mul (hx c)).mul he
    · exact (((hx a).mul (hx b)).mul (hx c)).mul (hx d)
  exact ⟨h2.indep.comp (fun _ => moment) (fun _ => hmeas), fun i => (h2.ident i).comp hmeas⟩

private def rawScoreCLM {k : ℕ} (a : Fin k) : RawMomentSpace k →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ => ℝ) (Sum.inl a)

private def rawCoefficientTangent {k : ℕ} (u : RawMomentSpace k) :
    RawMomentSpace k →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ∑ b, (rawGram u)⁻¹ a b • rawScoreCLM b)

private theorem hasFDerivAt_rawCoefficient_of_zero_score
    {k : ℕ} (β : EuclideanSpace ℝ (Fin k)) (u : RawMomentSpace k)
    (hdet : (rawGram u).det ≠ 0) (hS : rawScore u = 0) :
    HasFDerivAt (rawCoefficient β) (rawCoefficientTangent u) u := by
  let f (z : RawMomentSpace k) (a : Fin k) :=
    β a + ∑ b, (rawGram z)⁻¹ a b * rawScore z b
  have hG (a b : Fin k) :
      ContDiffAt ℝ 1 (fun z : RawMomentSpace k => (rawGram z)⁻¹ a b) u :=
    contDiffAt_inv_of_entries (fun _ _ => rawEntry_contDiffAt _ _) hdet a b
  have hC (a b : Fin k) :
      HasFDerivAt (fun z => (rawGram z)⁻¹ a b * rawScore z b)
        ((rawGram u)⁻¹ a b • rawScoreCLM b) u := by
    have h := ((hG a b).differentiableAt (by norm_num)).hasFDerivAt.mul
      (rawScoreCLM b).hasFDerivAt
    have hz : rawScoreCLM b u = 0 := congrFun hS b
    change HasFDerivAt ((fun z => (rawGram z)⁻¹ a b) * ⇑(rawScoreCLM b)) _ u
    simpa only [hz, zero_smul, add_zero] using h
  have hf (a : Fin k) : HasFDerivAt (fun z => f z a)
      (∑ b, (rawGram u)⁻¹ a b • rawScoreCLM b) u := by
    have h := (hasFDerivAt_const (x := u) (c := β a)).add (HasFDerivAt.sum
      (u := Finset.univ) fun b _ => hC a b)
    rw [zero_add] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [f, Finset.sum_apply])
  have hF := (hasFDerivAt_pi.mpr hf)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap
  have he := (e.hasFDerivAt (x := f u)).comp u hF
  have hdetC : ContinuousAt (fun z : RawMomentSpace k => (rawGram z).det) u :=
    (contDiffAt_det_of_entries (m := 0) (fun _ _ => rawEntry_contDiffAt _ _)).continuousAt
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hdetC.tendsto.eventually_ne hdet] with z hz
  have hunit : IsUnit (rawGram z).det := Ne.isUnit hz
  change rawCoefficient β z = WithLp.toLp 2 (f z)
  ext a
  simp only [rawCoefficient, WithLp.ofLp_toLp, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Pi.add_apply, f, Matrix.mulVec, dotProduct]


private theorem contDiffAt_rawThetaVariance_one
    {k : ℕ} (β : EuclideanSpace ℝ (Fin k))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} {u : RawMomentSpace k}
    (hdet : (rawGram u).det ≠ 0) (hr : ContDiffAt ℝ 2 r (rawCoefficient β u)) :
    ContDiffAt ℝ 1 (rawThetaVariance β r) u := by
  have hB := contDiffAt_rawCoefficient β u (m := 1) hdet
  have hG (a b : Fin k) :
      ContDiffAt ℝ 1 (fun z : RawMomentSpace k => (rawGram z)⁻¹ a b) u :=
    contDiffAt_inv_of_entries (fun _ _ => rawEntry_contDiffAt _ _) hdet a b
  have hd := (hr.fderiv_right (m := 1) (by norm_num)).comp u hB
  have hD (a : Fin k) (b : Fin 1) :
      ContDiffAt ℝ 1 (fun z => gradTransposed r (rawCoefficient β z) a b) u := by
    simp only [gradTransposed, Matrix.transpose_apply, clmToMatrix_apply]
    exact (contDiffAt_piLp 2).mp (hd.clm_apply contDiffAt_const) b
  exact contDiffAt_mul_of_entries (contDiffAt_mul_of_entries (fun a b => hD b a)
    (contDiffAt_mul_of_entries (contDiffAt_mul_of_entries hG
      (contDiffAt_rawFittedScoreSquare β u hdet)) hG)) hD 0 0

/-- ECON Theorem 7.15.
At the population moment the derivative of the studentized HC0 map uses
only the score coordinates. It acts by the inverse Gram matrix, the
derivative of the restriction, and the population standard deviation. -/
theorem hc0_smooth_moment_population_gradient
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    (hr : ContDiffAt ℝ 2 r (projCoef P (Y 0) (X 0)))
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hΩ_pos : (scoreCov P (Y 0) (X 0)).PosDef)
    (he16 : MemLp (obsError P Y X 0) 16 P) (hX16 : MemLp (X 0) 16 P)
    (v : EuclideanSpace ℝ (OLSRawMomentIdx k)) :
    let β := projCoef P (Y 0) (X 0)
    let u := ∫ ω, olsRawMoments (obsError P Y X 0 ω) (X 0 ω) ∂P
    fderiv ℝ (hc0SmoothMomentFunction β r) u v =
      (fderiv ℝ r β (WithLp.toLp 2 ((popGram P (X 0))⁻¹ *ᵥ (fun a => v (Sum.inl a))))) 0 /
        Real.sqrt (asympVarTheta P (Y 0) (X 0) r 0 0) := by
  intro β u
  obtain ⟨hG, hS, hB, hV⟩ := hc0_raw_population_geometry h2 r he16 hX16
  change rawGram u = popGram P (X 0) at hG
  change rawScore u = 0 at hS
  change rawCoefficient β u = β at hB
  change rawThetaVariance β r u = _ at hV
  have hdet : (rawGram u).det ≠ 0 := hG ▸ h2.posDef_Q.det_pos.ne'
  have hVpos : 0 < rawThetaVariance β r u := by
    rw [hV]
    exact (assumption7_4_of_posDef_scoreCov h2 h3 hΩ_pos).posDef_Vθ.diag_pos
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) 0
  let g : RawMomentSpace k → ℝ := fun z => r (rawCoefficient β z) 0 - r β 0
  let g' := π.comp ((fderiv ℝ r β).comp (rawCoefficientTangent u))
  have hg : HasFDerivAt g g' u := by
    have hr' : HasFDerivAt r (fderiv ℝ r β) (rawCoefficient β u) := by
      rw [hB]
      exact (hr.differentiableAt (by norm_num)).hasFDerivAt
    have h := π.hasFDerivAt.comp u (hr'.comp u
      (hasFDerivAt_rawCoefficient_of_zero_score β u hdet hS))
    have hs := h.sub (hasFDerivAt_const (r β 0) u)
    rw [sub_zero] at hs
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  let δ : RawMomentSpace k → ℝ := fun z => (Real.sqrt (rawThetaVariance β r z))⁻¹
  have hδ : DifferentiableAt ℝ δ u := by
    have hr' : ContDiffAt ℝ 2 r (rawCoefficient β u) := hB.symm ▸ hr
    exact (((contDiffAt_rawThetaVariance_one β hdet hr').sqrt hVpos.ne').inv
      (Real.sqrt_pos.mpr hVpos).ne').differentiableAt (by norm_num)
  have hgz : g u = 0 := by simp [g, hB]
  have hd : HasFDerivAt (hc0SmoothMomentFunction β r) (δ u • g') u := by
    have hm := hg.mul hδ.hasFDerivAt
    simp only [hgz, zero_smul, zero_add] at hm
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      simp [hc0SmoothMomentFunction, g, δ, div_eq_mul_inv])
  rw [hd.fderiv]
  have hT : rawCoefficientTangent u v =
      WithLp.toLp 2 ((popGram P (X 0))⁻¹ *ᵥ (fun a => v (Sum.inl a))) := by
    ext a
    simp only [rawCoefficientTangent, rawScoreCLM, hG, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.pi_apply, _root_.sum_apply, _root_.smul_apply,
      PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearEquiv.coe_coe, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct]
    rfl
  change δ u * fderiv ℝ r β (rawCoefficientTangent u v) 0 = _
  rw [hT, div_eq_mul_inv, mul_comm]
  dsimp [δ]
  rw [hV]



/-- ECON Theorem 7.15.
The population derivative of the studentized HC0 map has unit variance
when evaluated on the centered raw moment vector. -/
theorem hc0_smooth_moment_population_gradient_unit_second
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    (hr : ContDiffAt ℝ 2 r (projCoef P (Y 0) (X 0)))
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hΩ_pos : (scoreCov P (Y 0) (X 0)).PosDef)
    (he16 : MemLp (obsError P Y X 0) 16 P) (hX16 : MemLp (X 0) 16 P) :
    let β := projCoef P (Y 0) (X 0)
    let W := fun ω => olsRawMoments (obsError P Y X 0 ω) (X 0 ω)
    let u := ∫ ω, W ω ∂P
    (∫ ω, (fderiv ℝ (hc0SmoothMomentFunction β r) u (W ω - u))^2 ∂P) = 1 := by
  intro β W u
  let Q := popGram P (X 0)
  let O := scoreCov P (Y 0) (X 0)
  let D := clmToMatrix (fderiv ℝ r β)
  let c : Fin k → ℝ := fun b => (D * Q⁻¹) 0 b
  let V := asympVarTheta P (Y 0) (X 0) r 0 0
  let e := obsError P Y X 0
  let s (ω : Ω) : Fin k → ℝ := fun a => X 0 ω a * e ω
  obtain ⟨_, hS, _, _⟩ := hc0_raw_population_geometry h2 r he16 hX16
  change rawScore u = 0 at hS
  have hVpos : 0 < V := (assumption7_4_of_posDef_scoreCov h2 h3 hΩ_pos).posDef_Vθ.diag_pos
  have hρ (ω : Ω) :
      fderiv ℝ (hc0SmoothMomentFunction β r) u (W ω - u) =
        (∑ a : Fin k, c a * s ω a) / Real.sqrt V := by
    rw [hc0_smooth_moment_population_gradient h2 hr h3 hΩ_pos he16 hX16]
    have hscore (a : Fin k) : (W ω - u) (Sum.inl a) = s ω a := by
      have hz : u (Sum.inl a) = 0 := congrFun hS a
      rw [PiLp.sub_apply, hz, sub_zero]
      rfl
    simp_rw [hscore]
    conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix (fderiv ℝ r β)]
    change (D *ᵥ (Q⁻¹ *ᵥ s ω)) 0 / Real.sqrt V = _
    rw [Matrix.mulVec_mulVec]
    rfl
  have hQsymm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by ext a b; simp [Q, popGram, mul_comm]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hV : V = ∑ a : Fin k, ∑ b : Fin k, c a * c b * O a b := by
    have hMat : D * (Q⁻¹ * O * Q⁻¹) * Dᵀ = (D * Q⁻¹) * O * (D * Q⁻¹)ᵀ := by
      rw [Matrix.transpose_mul, hQsymm]
      simp only [Matrix.mul_assoc]
    change (Dᵀᵀ * (Q⁻¹ * O * Q⁻¹) * Dᵀ) 0 0 = _
    rw [Matrix.transpose_transpose, hMat]
    rw [Matrix.mul_apply]
    change (∑ b : Fin k, (∑ a : Fin k, c a * O a b) * c b) = _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hExpInt (a b : Fin k) :
      Integrable (fun ω => c a * c b * (X 0 ω a * X 0 ω b * (e ω)^2)) P :=
    ((theorem_7_2.{_, 0} h2).1 a b).const_mul (c a * c b)
  have hSecond : (∫ ω, (∑ a : Fin k, c a * s ω a)^2 ∂P) = V := by
    rw [hV]
    calc
      _ = ∫ ω, ∑ a : Fin k, ∑ b : Fin k, c a * c b *
          (X 0 ω a * X 0 ω b * (e ω)^2) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by dsimp [s]; ring
      _ = ∑ a : Fin k, ∑ b : Fin k, ∫ ω, c a * c b *
          (X 0 ω a * X 0 ω b * (e ω)^2) ∂P := by
        rw [integral_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum _ fun b _ => hExpInt a b]
        exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hExpInt a b
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul]
        rfl
  simp_rw [hρ, div_pow]
  rw [integral_div, hSecond, Real.sq_sqrt hVpos.le, div_self hVpos.ne']



end Hansen_METRICS.Ch07
