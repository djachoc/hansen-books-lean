import Hansen_METRICS.Ch16.CointegratingSlopeLimit
import Hansen_METRICS.Ch16.EngleGrangerScoreEndpointsGrid

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- The left-grid level Gram after omitting initial lagged observations. -/
def engleGrangerTrimmedLevelGrid (n q : ℕ) (p : UnitPath 1) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i ∈ Finset.range (n-q), (p (levelGridTime n (q+i),0))^2

/-- ECON Theorem 16.20. Omitting a vanishing fraction of leading points
from the normalized level Gram preserves its continuous-path limit. -/
theorem engleGranger_trimmed_level_grid_tendsto {N q : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hq : Tendsto (fun k => (q k:ℝ)/N k) atTop (𝓝 0))
    {p : UnitPath 1} {X : ℕ → UnitPath 1} (hX : Tendsto X atTop (𝓝 p))
    (hp : Continuous (fun t : UnitTime => p (t,0))) :
    Tendsto (fun k => engleGrangerTrimmedLevelGrid (N k) (q k) (X k)) atTop
      (𝓝 (scalarPathSquareIntegral p)) := by
  let f (p : UnitPath 1) := p*p
  have hf : Continuous f := continuous_id.mul continuous_id
  have hpc (j : Fin 1) : Continuous (fun t : UnitTime => f p (t,j)) := by
    have hj : j = 0 := Fin.eq_zero j
    subst j
    exact hp.mul hp
  have hm := cointegrating_grid_mean_tendsto hN (hf.continuousAt.tendsto.comp hX)
    hpc (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have hR := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto).comp hm
  have hLimit : (unitPathIntegral (fun _ => 1) 0 1 (f p)).ofLp 0 = scalarPathSquareIntegral p := by
    change (∫ t in (0:ℝ)..1, 1*unitPathCoordinate (f p) 0 t) = _
    simp only [one_mul,scalarPathSquareIntegral]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [unitPathCoordinate,dite_eq_left ht,pow_two]
    rfl
  have hR' : Tendsto (fun k => (N k:ℝ)⁻¹ * ∑ i ∈ Finset.range (N k),
      (X k (levelGridTime (N k) (i+1),0))^2) atTop (𝓝 (scalarPathSquareIntegral p)) := by
    rw [← hLimit]
    change Tendsto (fun k => (weightedLevelGridReadout (fun _ => 1) (N k) 0 (N k) (N k)
      (f (X k))).ofLp 0) atTop (𝓝 ((unitPathIntegral (fun _ => 1) 0 1 (f p)).ofLp 0)) at hR
    convert hR using 1
    funext k
    simp only [weightedLevelGridReadout,Nat.zero_add,one_mul,WithLp.ofLp_toLp]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f (X k) (levelGridTime (N k) (i+1),0))]
    simp only [f,pow_two]
    rfl
  have hNpos := hN.eventually_gt_atTop 0
  let a : UnitTime := ⟨0, by constructor <;> norm_num⟩
  let b : UnitTime := ⟨1, by constructor <;> norm_num⟩
  have hZero (n : ℕ) : levelGridTime n 0 = a := by
    apply Subtype.ext
    simp [levelGridTime,a]
  have hOne {n : ℕ} (hn : n > 0) : levelGridTime n n = b := by
    apply Subtype.ext
    simp [levelGridTime,b,Nat.cast_ne_zero.mpr hn.ne']
  have hEnd (t : UnitTime) : Tendsto (fun k => X k (t,0)) atTop (𝓝 (p (t,0))) :=
    ((lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)).continuous.continuousAt.tendsto).comp hX
  have hNinv : Tendsto (fun k => (N k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  let E (k : ℕ) := (N k:ℝ)⁻¹ * ((X k (levelGridTime (N k) 0,0))^2-(X k (levelGridTime (N k) (N k),0))^2)
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := hNinv.mul (((hEnd a).pow 2).sub ((hEnd b).pow 2))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hNpos] with k hk
    simp only [E,hZero,hOne hk]
  let F (k : ℕ) (i : ℕ) := (X k (levelGridTime (N k) i,0))^2
  have hFull : Tendsto (fun k => (N k:ℝ)⁻¹ * ∑ i ∈ Finset.range (N k), F k i)
      atTop (𝓝 (scalarPathSquareIntegral p)) := by
    have h := hR'.add hE
    rw [add_zero] at h
    refine h.congr fun k => ?_
    have hSplit := (Finset.sum_range_succ (F k) (N k)).symm.trans
      (Finset.sum_range_succ' (F k) (N k))
    change ((N k:ℝ)⁻¹ * ∑ i ∈ Finset.range (N k), F k (i+1))+E k = _
    dsimp only [E]
    change _+((N k:ℝ)⁻¹*(F k 0-F k (N k))) = _
    rw [← mul_add]
    congr 1
    linarith only [hSplit]
  have hQle : ∀ᶠ k in atTop, q k ≤ N k := by
    filter_upwards [hNpos,hq.eventually (Iio_mem_nhds zero_lt_one)] with k hk hqk
    exact (Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hk)).mp (show (q k:ℝ)/N k < 1 from hqk))).le
  let D (k : ℕ) := (N k:ℝ)⁻¹ * ∑ i ∈ Finset.range (q k), F k i
  have hD : Tendsto D atTop (𝓝 0) := by
    have H := hq.mul (((continuous_norm.continuousAt.tendsto).comp hX).pow 2)
    rw [zero_mul] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · exact Eventually.of_forall fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · refine Eventually.of_forall fun k => ?_
      unfold D
      have hBound (i : ℕ) : F k i ≤ ‖X k‖^2 := by
        change (X k (levelGridTime (N k) i,0))^2 ≤ ‖X k‖^2
        rw [← sq_abs (X k (levelGridTime (N k) i,0))]
        exact pow_le_pow_left₀ (abs_nonneg _) ((lp.norm_apply_le_norm ENNReal.top_ne_zero
          (X k) (levelGridTime (N k) i,0))) 2
      calc
        _ ≤ (N k:ℝ)⁻¹ * ∑ i ∈ Finset.range (q k), ‖X k‖^2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hBound i) (by positivity)
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_eq_mul_inv,Function.comp_apply]; ring
  have ht := hFull.sub hD
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hQle] with k hk
  have h := Finset.sum_range_add (F k) (q k) (N k-q k)
  rw [Nat.add_sub_cancel' hk] at h
  change (N k:ℝ)⁻¹*(∑ i ∈ Finset.range (N k), F k i)-(N k:ℝ)⁻¹*(∑ i ∈ Finset.range (q k), F k i)=_
  unfold engleGrangerTrimmedLevelGrid
  rw [← mul_sub,h,add_sub_cancel_left]

end Hansen_METRICS.Ch16
