import Hansen_METRICS.Ch16.MartingalePathAverages
import Hansen_METRICS.Ch16.MartingaleTruncation

/-! Oscillations of bounded martingale increments on the sampling grid. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- A scalar step walk on the bounded time grid. -/
def scalarGridWalk {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (s : UnitTime) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range (seriesGridIndex n s).val, ξ i ω

private theorem grid_window {n K : ℕ} (hK : 0 < K) {s t : UnitTime} (hst : s ≤ t)
    (hclose : dist s t < ((K : ℝ)⁻¹)) :
    let L := n / K + 1
    ∃ j : Fin K, j.val*L ≤ (seriesGridIndex n s).val ∧
      (seriesGridIndex n t).val ≤ j.val*L + 2*L := by
  intro L
  let a := (seriesGridIndex n s).val
  let b := (seriesGridIndex n t).val
  have hL : 0 < L := Nat.succ_pos _
  have hKn : n < K*L := by
    dsimp [L]
    rw [Nat.mul_add, Nat.mul_one]
    calc
      n = n % K + K * (n/K) := (Nat.mod_add_div n K).symm
      _ < K + K * (n/K) := Nat.add_lt_add_right (Nat.mod_lt n hK) _
      _ = _ := Nat.add_comm _ _
  have hak : a ≤ n := Nat.le_of_lt_succ (seriesGridIndex n s).isLt
  have hj : a / L < K := (Nat.div_lt_iff_lt_mul hL).2 (hak.trans_lt hKn)
  let j : Fin K := ⟨a/L, hj⟩
  have hstart : j.val*L ≤ a := Nat.div_mul_le_self _ _
  have ha : a < j.val*L+L := by
    have h := Nat.mod_lt a hL
    have he : a % L + j.val*L = a := by simpa only [j, mul_comm] using (Nat.mod_add_div a L)
    omega
  have hb : b ≤ a+L := by
    have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    have hKL : (n : ℝ) * (K : ℝ)⁻¹ < (L : ℝ) := by
      rw [← div_eq_mul_inv]
      apply (div_lt_iff₀ hK').2
      exact_mod_cast (show n < L*K by simpa only [mul_comm] using hKn)
    have hdt : (t : ℝ) - (s : ℝ) < (K : ℝ)⁻¹ := by
      have ht : (s : ℝ) ≤ (t : ℝ) := hst
      have hd : dist s t = (t : ℝ) - (s : ℝ) := by
        change dist (s : ℝ) (t : ℝ) = _
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
      rw [hd] at hclose
      exact hclose
    have hsFloor : (n : ℝ)*(s : ℝ) < (a : ℝ)+1 := by
      dsimp [a]
      rw [seriesGridIndex_val]
      exact Nat.lt_floor_add_one _
    have htFloor : (b : ℝ) ≤ (n : ℝ)*(t : ℝ) := by
      dsimp [b]
      rw [seriesGridIndex_val]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.property.1)
    have hc := mul_le_mul_of_nonneg_left hdt.le (Nat.cast_nonneg n)
    have hd : (b : ℝ) < (a : ℝ) + (L : ℝ) + 1 := by
      linarith only [hKL, hsFloor, htFloor, hc]
    exact Nat.le_of_lt_succ (by exact_mod_cast hd)
  exact ⟨j, hstart, by omega⟩

set_option maxHeartbeats 1300000 in
/-- ECON Result (16.2 Functional Central Limit Theorem). A short grid oscillation
requires a large partial sum in at least one of the consecutive windows. -/
theorem scalarGrid_oscillation_subset_block_maxima {Ω : Type*} (ξ : ℕ → Ω → ℝ)
    {ε : ℝ} (_hε : 0 < ε) {n K : ℕ} (hK : 0 < K) (hn : K ≤ n) :
    let L := n/K+1
    let a := ε * Real.sqrt n / 2
    let T (j : Fin K) (b : ℕ) (ω : Ω) := ∑ i ∈ Finset.range b, ξ (j.val*L+i) ω
    {ω | ∃ s t : UnitTime, dist s t < ((K : ℝ)⁻¹) ∧
        ε < |scalarGridWalk ξ n ω s - scalarGridWalk ξ n ω t|} ⊆
      ⋃ j : Fin K, {ω | ∃ b ≤ 2*L, a ≤ |T j b ω|} := by
  intro L a T
  let E (j : Fin K) := {ω | ∃ b ≤ 2*L, a ≤ |T j b ω|}
  let S (b : ℕ) (ω : Ω) := ∑ i ∈ Finset.range b, ξ i ω
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.2
    (Nat.cast_pos.mpr (hK.trans_le hn))
  have hOne (ω : Ω) (s t : UnitTime) (hs : s ≤ t) (hd : dist s t < ((K : ℝ)⁻¹))
      (hεw : ε < |scalarGridWalk ξ n ω s - scalarGridWalk ξ n ω t|) : ω ∈ ⋃ j, E j := by
    obtain ⟨j, hj₁, hj₂⟩ := grid_window hK hs hd
    let u := (seriesGridIndex n s).val
    let v := (seriesGridIndex n t).val
    have huv : u ≤ v := seriesGridIndex_mono n hs
    have h₁ : j.val*L ≤ u := hj₁
    have h₂' : v ≤ j.val*L+2*L := hj₂
    let k₀ := u-j.val*L
    let k₁ := v-j.val*L
    have hk₀ : k₀ ≤ 2*L := by dsimp [k₀]; omega
    have hk₁ : k₁ ≤ 2*L := by dsimp [k₁]; omega
    have hS (b : ℕ) : S (j.val*L+b) ω = S (j.val*L) ω + T j b ω := Finset.sum_range_add _ _ _
    have hu : S u ω = S (j.val*L) ω + T j k₀ ω := by
      have he : j.val*L+k₀ = u := by dsimp [k₀]; omega
      simpa only [he] using hS k₀
    have hv : S v ω = S (j.val*L) ω + T j k₁ ω := by
      have he : j.val*L+k₁ = v := by dsimp [k₁]; omega
      simpa only [he] using hS k₁
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    by_contra hh
    have hlt₀ : |T j k₀ ω| < a := not_le.mp (fun h => hh ⟨k₀,hk₀,h⟩)
    have hlt₁ : |T j k₁ ω| < a := not_le.mp (fun h => hh ⟨k₁,hk₁,h⟩)
    have hp : |T j k₀ ω - T j k₁ ω| < 2*a := (abs_sub_le _ 0 _).trans_lt
      (by simp only [sub_zero, zero_sub, abs_neg]; linarith)
    change ε < |(Real.sqrt n)⁻¹ * S u ω - (Real.sqrt n)⁻¹ * S v ω| at hεw
    rw [hu, hv, ← mul_sub, add_sub_add_left_eq_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hroot.le), ← div_eq_inv_mul] at hεw
    have hnew := (lt_div_iff₀ hroot).1 hεw
    dsimp [a] at hp
    linarith only [hnew, hp]
  rintro ω ⟨s,t,hd,hεw⟩
  rcases le_total s t with h | h
  · exact hOne ω s t h hd hεw
  · exact hOne ω t s h (by simpa only [dist_comm t s] using hd) (by rwa [abs_sub_comm])

set_option maxHeartbeats 2400000 in
/-- A finite covering by short time windows bounds the modulus of a bounded martingale walk. -/
theorem bounded_martingale_grid_modulus {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    (hx : ∀ i, StronglyMeasurable[G (i+1)] (ξ i)) (h₂ : ∀ i, MemLp (ξ i) 2 P)
    (hz : ∀ i, P[ξ i | G i] =ᵐ[P] 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ∀ᵐ ω ∂P, |ξ i ω| ≤ B) {ε : ℝ} (hε : 0 < ε)
    {n K : ℕ} (hK : 0 < K) (hn : K ≤ n) :
    P {ω | ∃ s t : UnitTime, dist s t < ((K : ℝ)⁻¹) ∧
        ε < |scalarGridWalk ξ n ω s - scalarGridWalk ξ n ω t|} ≤
      ENNReal.ofReal (1024 * B^4 / (ε^4 * (K : ℝ))) := by
  let L := n/K+1
  let a := ε * Real.sqrt n / 2
  let T (j : Fin K) (b : ℕ) (ω : Ω) := ∑ i ∈ Finset.range b, ξ (j.val*L+i) ω
  let E (j : Fin K) := {ω | ∃ b ≤ 2*L, a ≤ |T j b ω|}
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hK.trans_le hn)
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have ha : 0 < a := by dsimp [a]; positivity
  have hcover := scalarGrid_oscillation_subset_block_maxima ξ hε hK hn
  have hL : (L : ℝ) ≤ 2*(n : ℝ)/(K : ℝ) := by
    have hDiv : (n/K : ℕ) * K ≤ n := Nat.div_mul_le_self _ _
    have hDiv' : (n/K : ℕ) ≤ (n : ℝ)/(K : ℝ) :=
      (le_div_iff₀ hK').2 (by exact_mod_cast hDiv)
    have hone : 1 ≤ (n : ℝ)/(K : ℝ) := (le_div_iff₀ hK').2 (by rw [one_mul]; exact_mod_cast hn)
    dsimp only [L]
    push_cast
    exact (add_le_add hDiv' hone).trans_eq (by ring)
  have hbnd (j : Fin K) : P (E j) ≤ ENNReal.ofReal (1024*B^4 / (ε^4*(K : ℝ)^2)) := by
    let G' : Filtration ℕ mΩ := ⟨fun b => G (j.val*L+b),
      fun _ _ h => G.mono (Nat.add_le_add_left h _), fun b => G.le (j.val*L+b)⟩
    let ξ' (i : ℕ) := ξ (j.val*L+i)
    have hξ' (i : ℕ) : StronglyMeasurable[G' (i+1)] (ξ' i) := hx (j.val*L+i)
    have hi' (i : ℕ) : Integrable (ξ' i) P := (h₂ (j.val*L+i)).integrable (by norm_num)
    have hz' (i : ℕ) : P[ξ' i | G' i] =ᵐ[P] 0 := hz (j.val*L+i)
    have hm : Martingale (T j) G' P := partialSums_martingale hξ' hi' hz'
    have hFourth (b : ℕ) := bounded_partialSums_fourthMoment hξ' (fun i => h₂ (j.val*L+i))
      hz' hB (fun i => hb (j.val*L+i)) b
    apply (martingale_even_power_probability hm (show Even (4 : ℕ) by decide)
      (fun b => (hFourth b).1) (2*L) ha).trans
    apply ENNReal.ofReal_le_ofReal
    refine (div_le_div_of_nonneg_right (hFourth (2*L)).2 (pow_nonneg ha.le _)).trans ?_
    have hL' : ((2*L : ℕ) : ℝ) ≤ 4*(n : ℝ)/(K : ℝ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hL (by norm_num)).trans_eq (by ring)
    have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg (2*L)) hL' 2
    have hPow : a^4 = ε^4 * (n : ℝ)^2 / 16 := by
      dsimp [a]
      rw [div_pow, mul_pow, show (Real.sqrt n)^4 = (n : ℝ)^2 by
        rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hn'.le]]
      norm_num
    calc
      _ ≤ 4 * (4*(n : ℝ)/(K : ℝ))^2 * B^4 / a^4 := by gcongr
      _ = _ := by rw [hPow]; field_simp [hn'.ne', hK'.ne', hε.ne']; ring
  calc
    _ ≤ P (⋃ j, E j) := measure_mono hcover
    _ ≤ ∑ j : Fin K, P (E j) := by simpa only [tsum_fintype] using measure_iUnion_le E
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (1024*B^4 / (ε^4*(K : ℝ)^2)) :=
      Finset.sum_le_sum fun j _ => hbnd j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      congr 1
      field_simp [hK'.ne', hε.ne']

end Hansen_METRICS.Ch16


