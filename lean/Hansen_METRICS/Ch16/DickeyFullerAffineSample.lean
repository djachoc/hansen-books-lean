import Hansen_METRICS.Ch16.DickeyFullerAffineFit
import Hansen_METRICS.Ch16.DickeyFullerAffineStep
import Hansen_METRICS.Ch16.DickeyFullerAffineLimitAlgebra

/-! Exact normalized sample moments for deterministic Dickey-Fuller regressions. -/

noncomputable section

open Matrix Set MeasureTheory
open scoped Matrix Interval

namespace Hansen_METRICS.Ch16

private theorem dfRightClock_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1)) = (n : ℝ) * ((n : ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem dfRightClock_squareSum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1)^2) = (n : ℝ) * ((n : ℝ)+1)*(2*(n : ℝ)+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem dfRightClock_mean {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, ((i.val : ℝ)+1)/n) = (1+(n : ℝ)⁻¹)/2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ)+1)/n), ← Finset.sum_div, dfRightClock_sum]
  field_simp

private theorem dfRightClock_secondMoment {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, (((i.val : ℝ)+1)/n)^2) =
      (2+3*(n : ℝ)⁻¹+((n : ℝ)⁻¹)^2)/6 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [div_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ)+1)^2 / (n : ℝ)^2), ← Finset.sum_div,
    dfRightClock_squareSum]
  field_simp
  ring

private theorem dfLevelDifferences_sum (z : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (z (i+1) - z i)) = z n-z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem dfClockDifferences_sum (z : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1) * (z (i+1)-z i)) =
      (n : ℝ)*z n - ∑ i ∈ Finset.range n, z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The normalized sample path for an unaugmented Dickey-Fuller regression. -/
def dickeyFullerAffineSamplePath (v : ℝ) (n : ℕ) (Y : ℤ → ℝ) : UnitPath 1 :=
  (Real.sqrt v)⁻¹ • normalizedLevelPath (scalarAsVector (fun t (_ : Unit) => Y t)) n ()

/-- The sample first-difference second moment in population variance units. -/
def dickeyFullerAffineIncrementMean (v : ℝ) (n : ℕ) (Y : ℤ → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, (Y (i.val+1 : ℤ)-Y i.val)^2)/v

def dickeyFullerAffineTime0 : UnitTime := ⟨0, le_rfl, zero_le_one⟩
def dickeyFullerAffineTime1 : UnitTime := ⟨1, zero_le_one, le_rfl⟩

private def dfSampleColumnWeight (v : ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then (Real.sqrt v)⁻¹ * (n : ℝ)⁻¹ else
  if j = 1 then (Real.sqrt n)⁻¹ else (Real.sqrt n)⁻¹ * (n : ℝ)⁻¹

set_option maxHeartbeats 750000 in
/-- Exact readout of the normalized Gram and score from the sample step path,
with the finite-sample right-endpoint time moments. -/
theorem dickeyFuller_affine_sample_fit (n : ℕ) (hn : 0 < n) (v : ℝ) (hv : 0 < v)
    (d : DFDeterministic) (hd : d = .intercept ∨ d = .trend) (Y : ℤ → ℝ) :
    let p := dickeyFullerAffineSamplePath v n Y
    let q := scalarPathSquareIntegral p
    let m := (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0
    let h := (unitPathIntegral id 0 1 p).ofLp 0
    let r := (n : ℝ)⁻¹
    let D := dickeyFullerAffineIncrementMean v n Y
    let G := dickeyFullerAffineGram d q m h r
    let s := dickeyFullerAffineScore d (p (dickeyFullerAffineTime0,0))
      (p (dickeyFullerAffineTime1,0)) m D
    IsUnit G.det →
      dickeyFullerFitReadout G s D r 0 =
      ((n : ℝ)*adfCoefficient 0 n d Y 0, adfStatistic 0 n d Y) := by
  intro p q m h r D G s hUnit
  let a := (Real.sqrt (n : ℝ))⁻¹
  let u := (Real.sqrt v)⁻¹
  let z (i : ℕ) := (u*a)*Y i
  let dy (i : Fin n) := Y ((i.val : ℤ)+1)-Y i.val
  let w (j : Fin (1+0+d.columns)) := dfSampleColumnWeight v n j.val
  let A := adfDesign 0 n d Y
  let W := A * Matrix.diagonal w
  let y := u • adfResponse 0 n Y
  let c (i : Fin n) := ((i.val : ℝ)+1)/n
  let f (i : Fin n) (j : Fin (1+0+d.columns)) :=
    if j.val = 0 then z i else if j.val = 1 then 1 else c i
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hav : a^2 = r := by
    dsimp [a, r]
    rw [inv_pow, Real.sq_sqrt hnR.le]
  have huv : u^2 = v⁻¹ := by
    dsimp [u]
    rw [inv_pow, Real.sq_sqrt hv.le]
  have hw (j : Fin (1+0+d.columns)) : w j ≠ 0 := by
    dsimp [w, dfSampleColumnWeight]
    split_ifs <;> exact ne_of_gt (by positivity)
  have hRescale : u * (w 0)⁻¹ = (n : ℝ) := by
    change u * (u * (n : ℝ)⁻¹)⁻¹ = _
    have hu : 0 < u := by dsimp [u]; positivity
    field_simp
  have hp : p = seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => z i)) := by
    apply lp.ext
    funext j
    change u * (a * Y (seriesGridIndex n j.1).val) = (u*a) * Y (seriesGridIndex n j.1).val
    ring
  have hp0 : p (dickeyFullerAffineTime0,0) = z 0 := by
    rw [hp]
    have h0 : (seriesGridIndex n dickeyFullerAffineTime0).val = 0 := by simp [seriesGridIndex, dickeyFullerAffineTime0]
    change z (seriesGridIndex n dickeyFullerAffineTime0).val = _
    rw [h0]
  have hp1 : p (dickeyFullerAffineTime1,0) = z n := by
    rw [hp]
    have h1 : (seriesGridIndex n dickeyFullerAffineTime1).val = n := by simp [seriesGridIndex, dickeyFullerAffineTime1]
    change z (seriesGridIndex n dickeyFullerAffineTime1).val = _
    rw [h1]
  have hW (i : Fin n) (j : Fin (1+0+d.columns)) : W i j = a * f i j := by
    change (A * Matrix.diagonal w) i j = _
    rw [Matrix.mul_diagonal]
    by_cases hj0 : j.val = 0
    · simp only [A, w, adfDesign, dfSampleColumnWeight, hj0, ↓reduceIte, Nat.cast_zero,
        add_zero, add_sub_cancel_right, f, z]
      change Y i.val * (u*r) = a * (u*a*Y i.val)
      rw [← hav]
      ring
    have hjNe : ¬ j.val ≤ 0 := by omega
    by_cases hj1 : j.val = 1
    · have hj0' : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
      simp [A, w, a, f, adfDesign, dfSampleColumnWeight, hj0', hj1]
    · simp only [A, w, f, adfDesign, dfSampleColumnWeight, hj0, hjNe, hj1,
        ↓reduceIte, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_natCast, Int.cast_one,
        c, div_eq_mul_inv, a]
      ring
  have hy (i : Fin n) : y i = u * dy i := by
    simp only [y, adfResponse, dy, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, add_zero]
  have hdy (i : Fin n) : z (i.val+1) - z i = (u*a)*dy i := by
    simp [z, dy, Nat.cast_add, mul_sub]
  have hQuadratic : r * (∑ i : Fin n, (z i)^2) = q := by
    change _ = scalarPathSquareIntegral p
    rw [hp, scalarPathSquareIntegral_seriesStepPath n hn z, ← Fin.sum_univ_eq_sum_range]
  have hMean : r * (∑ i : Fin n, z i) = m := by
    change _ = (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0
    rw [hp, scalarPathMean_seriesStepPath n hn z]
  have hTime : r * (∑ i : Fin n, c i * z i) = h + r*m/2 := by
    change _ = (unitPathIntegral id 0 1 p).ofLp 0 + r * (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0 / 2
    rw [hp]
    simpa only [div_mul_eq_mul_div, c, r] using scalarPathTime_seriesStepPath n hn z
  have hTime' : r * (∑ i : Fin n, z i * c i) = h + r*m/2 := by
    simpa only [mul_comm (z _)] using hTime
  have hrn : r * (n : ℝ) = 1 := inv_mul_cancel₀ hnR.ne'
  have hOne : r * (∑ _ : Fin n, (1 : ℝ)) = 1 := by simpa using hrn
  have hClock : r * (∑ i : Fin n, c i) = (1+r)/2 := dfRightClock_mean hn
  have hClockSq : r * (∑ i : Fin n, (c i)^2) = (2+3*r+r^2)/6 := dfRightClock_secondMoment hn
  have hWGram (j l : Fin (1+0+d.columns)) : (Wᵀ * W) j l = r * ∑ i : Fin n, f i j * f i l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hav]
    ring
  have hGram : Wᵀ * W = G := by
    ext j l
    rw [hWGram]
    rcases hd with rfl | rfl <;> fin_cases j <;> fin_cases l <;>
      norm_num [f, DFDeterministic.columns, G, dickeyFullerAffineGram, ← pow_two,
        hQuadratic, hMean, hTime, hTime', hOne, hClock, hClockSq, hrn] <;> rfl
  have hEnergy : (∑ i : Fin n, (z (i.val+1)-z i)^2) = D := by
    simp_rw [hdy, mul_pow, ← Finset.mul_sum, hav, huv]
    dsimp [D, dickeyFullerAffineIncrementMean, dy, r]
    ring
  have hD : r * (y ⬝ᵥ y) = D := by
    simp_rw [dotProduct, hy, ← pow_two, mul_pow, ← Finset.mul_sum, huv]
    dsimp [D, dickeyFullerAffineIncrementMean, dy, r]
    ring
  have hWs (j : Fin (1+0+d.columns)) : (Wᵀ *ᵥ y) j = ∑ i : Fin n,
        f i j * (z (i.val+1)-z i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hW, hy, hdy]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have h0 : (∑ i : Fin n, z i * (z (i.val+1)-z i)) =
      (z n ^2 - z 0 ^2 - D)/2 := by
    have hh := dickeyFuller_score_identity z n
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, hEnergy] at hh
    linarith
  have h1 : (∑ i : Fin n, (z (i.val+1)-z i)) = z n - z 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => z (i+1)-z i), dfLevelDifferences_sum]
  have h2 : (∑ i : Fin n, c i * (z (i.val+1)-z i)) = z n - m := by
    have hh := dfClockDifferences_sum z n
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hh
    simp only [c, div_eq_mul_inv]
    calc
      _ = r * (∑ i : Fin n, ((i.val : ℝ)+1) * (z (i.val+1)-z i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by dsimp [r]; ring)
      _ = _ := by rw [hh, mul_sub, hMean, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
  have hScore : Wᵀ *ᵥ y = s := by
    funext j
    rw [hWs]
    rcases hd with rfl | rfl <;> fin_cases j <;>
      norm_num [f, s, dickeyFullerAffineScore, DFDeterministic.columns, hp0, hp1, h0, h1, h2] <;> rfl
  have hfit := dickeyFuller_rescaled_fit n hn d Y w hw hRescale
  change IsUnit (Wᵀ*W).det → _ at hfit
  specialize hfit (hGram.symm ▸ hUnit)
  change dickeyFullerFitReadout (Wᵀ*W) (Wᵀ *ᵥ y) (r*(y ⬝ᵥ y)) r 0 = _ at hfit
  rwa [hGram, hScore, hD] at hfit

end Hansen_METRICS.Ch16

