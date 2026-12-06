import Hansen_METRICS.Ch29.HonestForestPrefixDiameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology Classical BigOperators

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). Choose the grid tolerance and the depth exponent
strictly inside the available power-rate margin. -/
theorem forest_choose_diameter_rate_parameters {α p a : ℝ}
    (hα : 0 < α) (hαmax : α ≤ 1/5) (hp : p ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) (hRate : a < p*log ((1-α)⁻¹)/(2*log (α⁻¹))) :
    ∃ ε η b u : ℝ,
      ε ∈ Ioo (0 : ℝ) 1 ∧ η ∈ Ioo (0 : ℝ) b ∧ b < 1 ∧
      0 < u ∧ forestGridContraction α ε ∈ Icc (0 : ℝ) 1 ∧
      u ≤ (1-forestGridContraction α ε)*p ∧ a < u*η/log (α⁻¹) := by
  have hα₁ : α < 1 := by linarith only [hαmax]
  let L := log (α⁻¹)
  have hL : 0 < L := log_pos (by simpa only [one_div] using (one_lt_div hα).2 hα₁)
  have hD : 0 < 1-α := sub_pos.mpr hα₁
  have hInv : (1-α)⁻¹ < 2 := by
    rw [← one_div, div_lt_iff₀ hD]
    linarith only [hαmax]
  have hLog : log ((1-α)⁻¹) < 2*α := calc
    _ ≤ (1-α)⁻¹-1 := log_le_sub_one_of_pos (inv_pos.mpr hD)
    _ = α*(1-α)⁻¹ := by field_simp [hD.ne']; ring
    _ < _ := by simpa only [mul_comm] using mul_lt_mul_of_pos_left hInv hα
  have hKey : a*L < p*α := by
    have h1 := (lt_div_iff₀ (mul_pos (by norm_num : 0 < (2:ℝ)) hL)).mp hRate
    have h2 := mul_lt_mul_of_pos_left hLog hp.1
    linarith only [h1, h2]
  obtain ⟨u,huLo,huHi⟩ := exists_between hKey
  have hu : 0 < u := (mul_pos ha hL).trans huLo
  obtain ⟨η,hηLo,hηHi⟩ := exists_between ((div_lt_one hu).2 huLo)
  have hη : 0 < η := (div_pos (mul_pos ha hL) hu).trans hηLo
  obtain ⟨b,hηb,hb⟩ := exists_between hηHi
  let ε := min (1/4 : ℝ) ((p*α-u)/(32*p))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr huHi) (mul_pos (by norm_num) hp.1))
  have hε₄ : ε ≤ 1/4 := min_le_left _ _
  have hε₁ : ε < 1 := hε₄.trans_lt (by norm_num)
  have hDen : 0 < (1-ε)^2 := pow_pos (sub_pos.mpr hε₁) 2
  have hDen₄ : 1/4 ≤ (1-ε)^2 := by nlinarith only [hε₄, sq_nonneg (ε-1/4)]
  have hεGap : ε*(32*p) ≤ p*α-u :=
    (le_div_iff₀ (mul_pos (by norm_num) hp.1)).mp (min_le_right _ _)
  let q := forestGridContraction α ε
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hD.le (sq_nonneg _)) hDen.le
  have hDiff : q ≤ (1-α)+16*ε := by
    have he : q = (1-α) + (1-α)*(4*ε)/(1-ε)^2 := by
      unfold q forestGridContraction
      field_simp [hDen.ne', (sub_pos.mpr hε₁).ne']
      ring
    rw [he]
    apply add_le_add_right
    apply (div_le_iff₀ hDen).2
    calc
      _ ≤ 1*(4*ε) := mul_le_mul_of_nonneg_right (by linarith only [hα]) (by positivity)
      _ = (16*ε)*(1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDen₄ (by positivity)
  have hGap : u ≤ (1-q)*p := by
    have hh := mul_le_mul_of_nonneg_right hDiff hp.1.le
    nlinarith only [hh, hεGap, huHi]
  refine ⟨ε,η,b,u,⟨hε,hε₁⟩,⟨hη,hηb⟩,hb,hu,
    ⟨hq,sub_nonneg.mp (nonneg_of_mul_nonneg_left (hu.le.trans hGap) hp.1)⟩,hGap,?_⟩
  exact (lt_div_iff₀ hL).2 (by simpa only [mul_comm] using (div_lt_iff₀ hu).mp hηLo)

/-- The sample sizes in Result (29.17) all retain at least one third of the
observations once the full size reaches two. -/
theorem forest_estimate_card_ge_third {s c : ℕ} (hs : 2 ≤ s) (hc : c ≤ s)
    (h : c = s ∨ c = s/2 ∨ s-c = s/2) : (s:ℝ)/3 ≤ c := by
  have hn : s ≤ 3*c := by
    rcases h with rfl | h | h <;> omega
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).2
  rw [mul_comm]
  exact_mod_cast hn


/-- The deterministic prefix length used to control the tree's diameter. -/
def forestDiameterDepth (α η : ℝ) (s : ℕ) : ℕ := ⌊η*log (s:ℝ)/log (α⁻¹)⌋₊

/-- ECON Result (29.17). The logarithmic prefix retains enough observations
and makes the adaptive coordinate-count factor smaller than the target power. -/
theorem forest_diameter_depth_power_bounds {α η p q u a : ℝ} {s : ℕ} (hs : 0 < s)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hη : 0 ≤ η) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hGap : u ≤ (1-q)*p)
    (ha : a ≤ u*η/log (α⁻¹)) :
    let n := forestDiameterDepth α η s
    (s:ℝ)^(-η) ≤ α^n ∧ (1-(1-q)*p)^n ≤ exp u * (s:ℝ)^(-a) := by
  let L := log (α⁻¹)
  let y := η*log (s:ℝ)/L
  let n := forestDiameterDepth α η s
  have hsR : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hs₁ : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hLog := log_neg hα.1 hα.2
  have hL : 0 < L := by
    dsimp only [L]
    rw [log_inv]
    exact neg_pos.mpr hLog
  have hy : 0 ≤ y := div_nonneg (mul_nonneg hη (log_nonneg hs₁)) hL.le
  have hnLo : (n:ℝ) ≤ y := Nat.floor_le hy
  have hnHi : y < (n:ℝ)+1 := Nat.lt_floor_add_one y
  constructor
  · rw [← rpow_natCast, rpow_def_of_pos hα.1, rpow_def_of_pos hsR]
    apply exp_le_exp.mpr
    have he : log (s:ℝ)*(-η) = log α*y := by
      dsimp only [y, L]
      rw [log_inv]
      field_simp [hLog.ne]
    rw [he]
    exact mul_le_mul_of_nonpos_left hnLo hLog.le
  · have hP : 0 ≤ (1-q)*p := mul_nonneg (sub_nonneg.mpr hq.2) hp.1
    have hP₁ : (1-q)*p ≤ 1 :=
      (mul_le_of_le_one_right (sub_nonneg.mpr hq.2) hp.2).trans (sub_le_self _ hq.1)
    have hBase : 1-(1-q)*p ≤ exp (-u) := by
      have h := add_one_le_exp (-u)
      linarith only [h, hGap]
    calc
      _ ≤ exp (-u)^n := pow_le_pow_left₀ (sub_nonneg.mpr hP₁) hBase n
      _ = exp (-(u*(n:ℝ))) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ exp (u + log (s:ℝ)*(-a)) := by
        apply exp_le_exp.mpr
        have hDepth := mul_le_mul_of_nonneg_left hnHi.le hu.le
        have hSlope := mul_le_mul_of_nonneg_left ha (log_nonneg hs₁)
        have he : u*y = log (s:ℝ)*(u*η/L) := by dsimp only [y]; ring
        rw [he] at hDepth
        linarith only [hDepth, hSlope]
      _ = _ := by rw [exp_add, ← rpow_def_of_pos hsR]

/-- ECON Result (29.17). Using a grid with mesh 1/s and a mass cutoff
s^(-b), all finite-sample geometric gates hold eventually when η < b < 1. -/
theorem forest_diameter_rate_gates {d k : ℕ} {ε η b : ℝ}
    (hε : 0 < ε) (hη : η ∈ Ioo (0 : ℝ) b) (hb : b < 1) :
    ∀ᶠ s : ℕ in atTop,
      let p₀ := (s:ℝ)^(-b)
      2 ≤ s ∧ 0 < p₀ ∧ 2/(s:ℝ) ≤ p₀ ∧ 2*(d:ℝ)/(s:ℝ) ≤ ε*p₀ ∧
      (1+ε)*(p₀+2*(2*(d:ℝ)/(s:ℝ))) < (s:ℝ)^(-η) ∧
      ((2*k-1 : ℕ) : ℝ) ≤ (s:ℝ)^(-η)*((s:ℝ)/3) := by
  let v (s : ℕ) := (s:ℝ)^(b-1)
  let w (s : ℕ) := ((1+ε)*((s:ℝ)^(η-b)+4*(d:ℝ)*(s:ℝ)^(η-1)))
  let r (s : ℕ) := (s:ℝ)^(1-η)
  have hv : Tendsto v atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop using 1
    ext s
    simp only [v, Function.comp_apply]
    congr 1
    ring
  have hw₁ : Tendsto (fun s : ℕ => (s:ℝ)^(η-b)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (sub_pos.mpr hη.2)).comp tendsto_natCast_atTop_atTop using 1
    ext s
    simp only [Function.comp_apply]
    congr 1
    ring
  have hw₂ : Tendsto (fun s : ℕ => (s:ℝ)^(η-1)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (sub_pos.mpr (hη.2.trans hb))).comp tendsto_natCast_atTop_atTop using 1
    ext s
    simp only [Function.comp_apply]
    congr 1
    ring
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w, mul_zero, add_zero] using (hw₁.add (hw₂.const_mul (4*(d:ℝ)))).const_mul (1+ε)
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr (hη.2.trans hb))).comp tendsto_natCast_atTop_atTop
  have hv₁ := (hv.const_mul 2).eventually_lt_const (by norm_num : 2*0 < (1:ℝ))
  have hvD := (hv.const_mul (2*(d:ℝ))).eventually_lt_const
    (show (2*(d:ℝ))*0 < ε by simpa using hε)
  have hw' := hw.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  have hr' := (tendsto_atTop.1 hr) (3*((2*k-1 : ℕ) : ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hv₁, hvD, hw', hr'] with s hs hvS hvDS hwS hrS
  have hsR : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  let p₀ := (s:ℝ)^(-b)
  have hp₀ : 0 < p₀ := rpow_pos_of_pos hsR _
  have hvEq : v s * p₀ = (s:ℝ)⁻¹ := by
    rw [show v s = (s:ℝ)^(b-1) from rfl, show p₀ = (s:ℝ)^(-b) from rfl, ← rpow_add hsR,
      show b-1 + -b = -1 by ring, rpow_neg_one]
  have hMeshEq (C : ℝ) : C/(s:ℝ) = (C*v s)*p₀ := by
    rw [mul_assoc, hvEq, div_eq_mul_inv]
  have hwEq : (1+ε)*(p₀+2*(2*(d:ℝ)/(s:ℝ))) =
      w s * (s:ℝ)^(-η) := by
    have f₁ : (s:ℝ)^(η-b)*(s:ℝ)^(-η) = p₀ := by
      rw [← rpow_add hsR, show η-b + -η = -b by ring]
    have f₂ : (s:ℝ)^(η-1)*(s:ℝ)^(-η) = (s:ℝ)⁻¹ := by
      rw [← rpow_add hsR, show η-1 + -η = -1 by ring, rpow_neg_one]
    calc
      _ = (1+ε)*((s:ℝ)^(η-b)*(s:ℝ)^(-η)+4*(d:ℝ)*((s:ℝ)^(η-1)*(s:ℝ)^(-η))) := by
        rw [f₁, f₂, div_eq_mul_inv]
        ring
      _ = _ := by dsimp only [w]; ring
  have hrEq : r s = (s:ℝ)^(-η)*(s:ℝ) := by
    calc
      _ = (s:ℝ)^(-η+1) := by unfold r; congr 1; ring
      _ = _ := by rw [rpow_add hsR, rpow_one]
  refine ⟨hs, hp₀, ?_, ?_, ?_, ?_⟩
  · rw [hMeshEq]
    have hs1 : 2*v s < 1 := by simpa using hvS
    exact mul_le_of_le_one_left hp₀.le hs1.le
  · rw [hMeshEq]
    have hsD : (2*(d:ℝ))*v s < ε := by simpa using hvDS
    exact mul_le_mul_of_nonneg_right hsD.le hp₀.le
  · rw [hwEq]
    exact mul_lt_of_lt_one_left (rpow_pos_of_pos hsR _) hwS
  · rw [hrEq] at hrS
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).2
    rwa [mul_comm]


private theorem forest_grid_card_le {d s : ℕ} (hs : 1 ≤ s) :
    (Fintype.card (ForestGridIndex d s):ℝ) ≤ 2*2^(2*d)*(s:ℝ)^(2*d) := by
  have hs' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hCard : (Fintype.card (ForestGridIndex d s):ℝ) = 2*((s:ℝ)+1)^(2*d) := by
    simp only [ForestGridIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show 2*d = d+d by omega, pow_add]
  calc
    _ = 2*((s:ℝ)+1)^(2*d) := hCard
    _ ≤ 2*(2*(s:ℝ))^(2*d) := by gcongr; linarith only [hs']
    _ = _ := by rw [mul_pow]; ring

/-- ECON Result (29.17). The grid exception probability is negligible against
every polynomial factor when its minimum expected count diverges as a power. -/
theorem forest_grid_exception_power_tendsto (d : ℕ) {ε b a : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hb : b < 1) :
    let rate (c : ℝ) := c * log c - c + 1
    Tendsto (fun s : ℕ => (s:ℝ)^a * (Fintype.card (ForestGridIndex d s):ℝ) *
      (exp (-((s:ℝ)/3*(s:ℝ)^(-b))*rate (1-ε)) +
        exp (-((s:ℝ)/3*(s:ℝ)^(-b))*rate (1+ε)))) atTop (𝓝 0) := by
  intro rate
  let γ := 1-b
  let A := a+((2*d:ℕ):ℝ)
  have hγ : 0 < γ := sub_pos.mpr hb
  have hC₁ : 0 < rate (1-ε) := forest_relative_occupancy_rate_pos (sub_pos.mpr hε.2)
    (by linarith only [hε.1])
  have hC₂ : 0 < rate (1+ε) := forest_relative_occupancy_rate_pos (by linarith only [hε.1])
    (by linarith only [hε.1])
  have hPow : Tendsto (fun s : ℕ => (s:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hTerm (C : ℝ) (hC : 0 < C) :
      Tendsto (fun s : ℕ => (s:ℝ)^A*exp (-((s:ℝ)^γ)*(C/3))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A/γ) (C/3) (by positivity)).comp
      hPow).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
    have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
    simp only [Function.comp_apply]
    rw [← rpow_mul hs'.le, show γ*(A/γ) = A by field_simp]
    congr 1
    congr 1
    ring
  let Cgrid : ℝ := 2*2^(2*d)
  have hUp := ((hTerm _ hC₁).add (hTerm _ hC₂)).const_mul Cgrid
  simp only [add_zero, mul_zero] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun s => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with s hs
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hMean : (s:ℝ)/3*(s:ℝ)^(-b) = (s:ℝ)^γ/3 := by
    unfold γ
    rw [div_mul_eq_mul_div]
    congr 1
    rw [show (s:ℝ)*(s:ℝ)^(-b) = (s:ℝ)^(1:ℝ)*(s:ℝ)^(-b) by rw [rpow_one],
      ← rpow_add hs', sub_eq_add_neg]
  have hExp (C : ℝ) : -((s:ℝ)/3*(s:ℝ)^(-b))*C = -((s:ℝ)^γ)*(C/3) := by
    rw [hMean]
    ring
  have hFactors : (s:ℝ)^a*(s:ℝ)^(2*d:ℕ) = (s:ℝ)^A := by
    unfold A
    rw [← rpow_natCast, ← rpow_add hs']
  simp only [hExp]
  calc
    _ ≤ (s:ℝ)^a*(Cgrid*(s:ℝ)^(2*d))*
          (exp (-((s:ℝ)^γ)*(rate (1-ε)/3)) + exp (-((s:ℝ)^γ)*(rate (1+ε)/3))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (forest_grid_card_le (d := d) hs)
        (rpow_nonneg hs'.le _)) (by positivity)
    _ = _ := by rw [show (s:ℝ)^a*(Cgrid*(s:ℝ)^(2*d)) =
        Cgrid*((s:ℝ)^a*(s:ℝ)^(2*d)) by ring, hFactors]; ring

end Hansen_METRICS.Ch29
