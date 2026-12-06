import Hansen_METRICS.Ch28.Criteria
import Hansen_METRICS.AppB.TailAndMaximalInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # ECON Chapter 28: Mallows Risk Optimality -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open Hansen_METRICS.AppB
open scoped Matrix Topology ENNReal ProbabilityTheory

noncomputable section

namespace Hansen_METRICS.Ch28

private lemma minimum_relative_risk_bound {S : Finset ℕ} {R C : ℕ → ℝ}
    {j j₀ : ℕ} (hj : j ∈ S) (hj₀ : j₀ ∈ S) (hR : ∀ k ∈ S, 0 < R k)
    (hMinR : ∀ k ∈ S, R j₀ ≤ R k) (hMinC : ∀ k ∈ S, C j ≤ C k)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hClose : ∀ k ∈ S, |C k - R k| ≤ δ * R k) :
    |R j / R j₀ - 1| ≤ 4 * δ := by
  have hLower : (1 - δ) * R j ≤ C j := by linarith only [(abs_le.mp (hClose j hj)).1]
  have hUpper : C j₀ ≤ (1 + δ) * R j₀ := by linarith only [(abs_le.mp (hClose j₀ hj₀)).2]
  have hRatio : (1 - δ) * (R j / R j₀) ≤ 1 + δ := by
    rw [← mul_div_assoc, div_le_iff₀ (hR j₀ hj₀)]
    exact hLower.trans ((hMinC _ hj₀).trans hUpper)
  have hLeast : 1 ≤ R j / R j₀ := (one_le_div (hR j₀ hj₀)).mpr (hMinR _ hj)
  rw [abs_of_nonneg (sub_nonneg.mpr hLeast)]
  have hVal : (1 - δ) * (R j / R j₀ - 1) ≤ 2 * δ := by linarith only [hRatio]
  have hVal' : (1 / 2) * (R j / R j₀ - 1) ≤
      (1 - δ) * (R j / R j₀ - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hLeast)
  linarith only [hVal'.trans hVal]

private lemma summable_risk_envelope {σ r : ℝ} (hσ : 0 < σ) (hr : 1 < r) :
    Summable (fun k : ℕ => ((σ * ((k : ℝ) + 1)) ^ (-r))) := by
  have hSum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-r)) :=
    ((Real.summable_one_div_nat_add_rpow 1 r).2 hr).congr (fun k => by
      have hk : 0 ≤ (k : ℝ) + 1 := by positivity
      rw [abs_of_nonneg hk, Real.rpow_neg hk, one_div])
  have h := hSum.mul_left (σ ^ (-r))
  exact h.congr fun k => (Real.mul_rpow (z := -r) hσ.le (by positivity)).symm

private lemma risk_envelope_tendsto {σ r : ℝ} (hσ : 0 < σ) (hr : 1 < r) :
    Tendsto (fun b : ℝ => ∑' k : ℕ, (max b (σ * ((k : ℝ) + 1))) ^ (-r)) atTop (𝓝 0) := by
  have hSum := summable_risk_envelope hσ hr
  have hrPos : 0 < r := by linarith
  have h := tendsto_tsum_of_dominated_convergence (G := ℝ)
    (f := fun (b : ℝ) (k : ℕ) => (max b (σ * ((k : ℝ) + 1))) ^ (-r))
    (g := fun _ => 0) hSum
    (fun k => (tendsto_rpow_neg_atTop hrPos).comp
      (tendsto_atTop.mpr fun y => (eventually_ge_atTop y).mono fun x hx =>
        hx.trans (le_max_left x (σ * ((k : ℝ) + 1)))))
    (Eventually.of_forall fun b k => by
      have hBase : 0 < σ * ((k : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hBase.le.trans (le_max_right _ _)) _)]
      exact Real.rpow_le_rpow_of_nonpos hBase (le_max_right _ _) (neg_nonpos.mpr hrPos.le))
  simpa using h

/-- A conditional tail bound of order `R⁻ʳ`, uniformly over candidate
dimensions, gives asymptotic risk optimality of the Mallows minimizer. -/
theorem mallows_consistency_of_conditional_tails
    {D : Type*} [MeasurableSpace D] {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (ν : ℕ → Measure D) [∀ n, IsProbabilityMeasure (ν n)]
    (P : (n : ℕ) → D → Measure (E n)) [∀ n x, IsProbabilityMeasure (P n x)]
    (candidates : ℕ → D → Finset ℕ)
    (R : ℕ → D → ℕ → ℝ) (C : (n : ℕ) → D → E n → ℕ → ℝ)
    (opt : ℕ → D → ℕ) (chosen : (n : ℕ) → D → E n → ℕ)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 1 < r)
    (hOpt : ∀ n x, opt n x ∈ candidates n x)
    (hChoose : ∀ n x e, chosen n x e ∈ candidates n x)
    (hRMin : ∀ n x k, k ∈ candidates n x → R n x (opt n x) ≤ R n x k)
    (hCMin : ∀ n x e k, k ∈ candidates n x → C n x e (chosen n x e) ≤ C n x e k)
    (hBound : ∀ n x k, k ∈ candidates n x → σ * ((k : ℝ) + 1) ≤ R n x k)
    (hDiv : ∀ b : ℝ, (∀ n, MeasurableSet {x | R n x (opt n x) ≤ b}) ∧
      Tendsto (fun n => ν n {x | R n x (opt n x) ≤ b}) atTop (𝓝 0))
    (hTail : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ ∀ n x k, k ∈ candidates n x →
      P n x {e | δ * R n x k ≤ |C n x e k - R n x k|} ≤
        ENNReal.ofReal (A * (R n x k) ^ (-r))) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∫⁻ x, P n x {e | ε ≤ |R n x (chosen n x e) / R n x (opt n x) - 1|}
        ∂(ν n)) atTop (𝓝 0) := by
  intro ε hε
  let δ := min (ε / 8) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδHalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : 4 * δ < ε := by linarith [min_le_left (ε / 8) (1 / 2)]
  obtain ⟨A, hA, hA_bound⟩ := hTail δ hδ
  let H := fun b : ℝ => ∑' k : ℕ, (max b (σ * ((k : ℝ) + 1))) ^ (-r)
  have hHab : Tendsto (fun b => A * H b) atTop (𝓝 0) := by
    simpa using (risk_envelope_tendsto hσ hr).const_mul A
  have hCond (b : ℝ) (n : ℕ) (x : D) (hx : b < R n x (opt n x)) :
      P n x {e | ε ≤ |R n x (chosen n x e) / R n x (opt n x) - 1|} ≤
        ENNReal.ofReal (A * H b) := by
    let event (k : ℕ) := {e | δ * R n x k ≤ |C n x e k - R n x k|}
    have hCover : {e | ε ≤ |R n x (chosen n x e) / R n x (opt n x) - 1|} ⊆
        ⋃ k ∈ candidates n x, event k := by
      intro e he
      by_contra he'
      have hClose (k : ℕ) (hk : k ∈ candidates n x) : |C n x e k - R n x k| ≤ δ * R n x k :=
        le_of_lt (lt_of_not_ge fun h => he' (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, h⟩⟩))
      have hp (k : ℕ) (hk : k ∈ candidates n x) : 0 < R n x k :=
        (show 0 < σ * ((k : ℝ) + 1) by positivity).trans_le (hBound n x k hk)
      have h := minimum_relative_risk_bound (hChoose n x e) (hOpt n x) hp
        (hRMin n x) (hCMin n x e) hδHalf hClose
      exact hδε.not_ge (he.trans h)
    have hS : Summable (fun k : ℕ => (max b (σ * ((k : ℝ) + 1))) ^ (-r)) := by
      apply (summable_risk_envelope hσ hr).of_nonneg_of_le
      · intro k
        exact Real.rpow_nonneg (le_trans (by positivity) (le_max_right _ _)) _
      · intro k
        apply Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _)
        linarith
    have hFinite : ∀ k : ℕ, 0 ≤ A * (max b (σ * ((k : ℝ) + 1))) ^ (-r) :=
      fun k => mul_nonneg hA (Real.rpow_nonneg (le_trans (by positivity) (le_max_right _ _)) _)
    calc
      _ ≤ P n x (⋃ k ∈ candidates n x, event k) := measure_mono hCover
      _ ≤ ∑ k ∈ candidates n x, P n x (event k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ candidates n x, ENNReal.ofReal (A * (max b (σ * ((k : ℝ) + 1))) ^ (-r)) := by
        apply Finset.sum_le_sum
        intro k hk
        refine (hA_bound n x k hk).trans (ENNReal.ofReal_le_ofReal ?_)
        apply mul_le_mul_of_nonneg_left _ hA
        exact Real.rpow_le_rpow_of_nonpos
          ((show 0 < σ * ((k : ℝ) + 1) by positivity).trans_le (le_max_right _ _))
          (max_le (hx.le.trans (hRMin n x k hk)) (hBound n x k hk)) (by linarith)
      _ ≤ ENNReal.ofReal (A * H b) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hFinite k), ← tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal ((hS.mul_left A).sum_le_tsum _ (fun k _ => hFinite k))
  rw [tendsto_order]
  refine ⟨fun c hc => (not_lt_of_ge bot_le hc).elim, ?_⟩
  intro c hc
  obtain ⟨q, hq, hqc⟩ : ∃ q : ℝ, 0 < q ∧ ENNReal.ofReal (2 * q) < c := by
    rcases eq_or_ne c ∞ with rfl | hct
    · exact ⟨1, by norm_num, ENNReal.ofReal_lt_top⟩
    · have hcPos := ENNReal.toReal_pos hc.ne' hct
      refine ⟨c.toReal / 4, by positivity, ?_⟩
      calc
        _ < ENNReal.ofReal c.toReal := (ENNReal.ofReal_lt_ofReal_iff hcPos).2 (by linarith)
        _ = c := ENNReal.ofReal_toReal hct
  obtain ⟨b, hb⟩ := (hHab.eventually (gt_mem_nhds hq)).exists
  have hDesign := (hDiv b).2
  filter_upwards [hDesign.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hq))] with n hn
  let bad := {x | R n x (opt n x) ≤ b}
  have hBad : MeasurableSet bad := (hDiv b).1 n
  have hInt : (∫⁻ x, P n x {e | ε ≤ |R n x (chosen n x e) / R n x (opt n x) - 1|} ∂ν n)
      ≤ ν n bad + ENNReal.ofReal (A * H b) := by
    have hMaj (x : D) : P n x {e | ε ≤ |R n x (chosen n x e) / R n x (opt n x) - 1|} ≤
        bad.indicator (fun _ => (1 : ℝ≥0∞)) x + ENNReal.ofReal (A * H b) := by
      by_cases hx : x ∈ bad
      · rw [indicator_of_mem hx]
        exact prob_le_one.trans le_self_add
      · rw [indicator_of_notMem hx, zero_add]
        exact hCond b n x (lt_of_not_ge hx)
    apply le_trans (lintegral_mono hMaj)
    rw [lintegral_add_left (measurable_const.indicator hBad), lintegral_indicator hBad,
      setLIntegral_const, lintegral_const, measure_univ, one_mul, mul_one]
  exact hInt.trans_lt ((add_le_add hn.le (ENNReal.ofReal_le_ofReal hb.le)).trans_lt (by
    rw [← ENNReal.ofReal_add hq.le hq.le, ← two_mul]
    exact hqc))

private lemma markov_absolute_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f μ) {a r M : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hI : Integrable (fun x => |f x| ^ r) μ)
    (hM : (∫ x, |f x| ^ r ∂μ) ≤ M) :
    μ {x | a ≤ |f x|} ≤ ENNReal.ofReal (M / (a ^ r)) := by
  let g := fun x => ENNReal.ofReal (|f x| ^ r)
  have hg : AEMeasurable g μ :=
    ((continuous_abs.rpow_const (fun _ => Or.inr hr.le)).measurable.aemeasurable.comp_aemeasurable hf)
      |>.ennreal_ofReal
  have haR : 0 < a ^ r := Real.rpow_pos_of_pos ha _
  have hSubset : {x | a ≤ |f x|} ⊆ {x | ENNReal.ofReal (a ^ r) ≤ g x} :=
    fun x hx => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hx hr.le)
  have hMark := meas_ge_le_lintegral_div hg
    (ENNReal.ofReal_pos.mpr haR).ne' ENNReal.ofReal_ne_top
  refine (measure_mono hSubset).trans (hMark.trans ?_)
  change (∫⁻ x, ENNReal.ofReal (|f x| ^ r) ∂μ) / ENNReal.ofReal (a ^ r) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_div_of_pos haR]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hM) _

private lemma rpow_integrable_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    Integrable (fun x => |f x| ^ r) μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma centered_projection_quadratic_integral {N : ℕ}
    {μ : Measure (Fin N → ℝ)} [IsProbabilityMeasure μ] (A : Matrix (Fin N) (Fin N) ℝ)
    (hLp : ∀ i, MemLp (fun z => z i) 2 μ)
    (hindep : iIndepFun (fun i z => z i) μ) (hMean : ∀ i, (∫ z, z i ∂μ) = 0)
    (σ : ℝ) (hVar : ∀ i, (∫ z, (z i) ^ 2 ∂μ) = σ) :
    (∫ z, z ⬝ᵥ A *ᵥ z ∂μ) = σ * A.trace := by
  have hCov (i j : Fin N) :
      (∫ z, z i * z j ∂μ) = if i = j then σ else 0 := by
    by_cases hij : i = j
    · subst j
      simpa only [ite_true, pow_two] using hVar i
    · rw [ite_eq_right hij, (hindep.indepFun hij).integral_fun_mul_eq_mul_integral
        (hLp i).aestronglyMeasurable (hLp j).aestronglyMeasurable, hMean, zero_mul]
  have hForm (z : Fin N → ℝ) : z ⬝ᵥ A *ᵥ z = ∑ i, ∑ j, A i j * (z i * z j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hForm]
  have hJ (i j : Fin N) : Integrable (fun z => A i j * (z i * z j)) μ :=
    ((hLp i).integrable_mul (hLp j)).const_mul _
  have hI (i : Fin N) : Integrable (fun z => ∑ j, A i j * (z i * z j)) μ :=
    integrable_finsetSum _ (fun j _ => hJ i j)
  rw [integral_finsetSum _ (fun i _ => hI i)]
  have hRow (i : Fin N) : (∫ z, ∑ j, A i j * (z i * z j) ∂μ) =
      ∑ j, A i j * (if i = j then σ else 0) := by
    rw [integral_finsetSum _ (fun j _ => hJ i j)]
    simp only [integral_const_mul, hCov]
  simp_rw [hRow]
  simp [Matrix.trace, mul_ite, Finset.mul_sum, mul_comm]

private lemma idempotent_quadratic_as_squared {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (hT : Mᵀ = M) (hIdem : M * M = M)
    (z : Fin N → ℝ) : z ⬝ᵥ M *ᵥ z = (M *ᵥ z) ⬝ᵥ (M *ᵥ z) := by
  calc
    _ = z ⬝ᵥ Mᵀ *ᵥ (M *ᵥ z) := by rw [Matrix.mulVec_mulVec, hT, hIdem]
    _ = _ := Matrix.dotProduct_transpose_mulVec _ _ _

private lemma mallows_adjusted_expansion {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (hHT : Hᵀ = H) (hHIdem : H * H = H)
    (m z : Fin N → ℝ) :
    let M := 1 - H
    let C := ((M *ᵥ (m + z)) ⬝ᵥ (M *ᵥ (m + z))) - (z ⬝ᵥ z)
    C = ((M *ᵥ m) ⬝ᵥ (M *ᵥ m)) + 2 * ((M *ᵥ m) ⬝ᵥ z) - (z ⬝ᵥ H *ᵥ z) := by
  intro M C
  have hMT : Mᵀ = M := by simp only [M, Matrix.transpose_sub, Matrix.transpose_one, hHT]
  have hMIdem : M * M = M := by
    change (1 - H) * (1 - H) = 1 - H
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hHIdem, sub_self, sub_zero]
  have hSym : m ⬝ᵥ M *ᵥ z = (M *ᵥ m) ⬝ᵥ z := by
    rw [← hMT, Matrix.dotProduct_transpose_mulVec, hMT, dotProduct_comm]
  change _ - (z ⬝ᵥ z) = _
  rw [← idempotent_quadratic_as_squared M hMT hMIdem,
    ← idempotent_quadratic_as_squared M hMT hMIdem, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, hSym]
  have hz : z ⬝ᵥ M *ᵥ z = (z ⬝ᵥ z) - (z ⬝ᵥ H *ᵥ z) := by
    change z ⬝ᵥ (1 - H) *ᵥ z = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hmz : z ⬝ᵥ M *ᵥ m = (M *ᵥ m) ⬝ᵥ z := dotProduct_comm _ _
  rw [hz, hmz]
  ring

private lemma mallows_conditional_tail {N k : ℕ} {μ : Measure (Fin N → ℝ)}
    [IsProbabilityMeasure μ] {r B σ : ℝ} (hr : 1 < r) (_hB : 0 ≤ B) (hσ : 0 < σ)
    (hindep : iIndepFun (fun i z => z i) μ)
    (hMean : ∀ i, (∫ z, z i ∂μ) = 0)
    (hVar : ∀ i, (∫ z, (z i) ^ 2 ∂μ) = σ)
    (hLp : ∀ i, MemLp (fun z => z i) (ENNReal.ofReal (4 * r)) μ)
    (hMom : ∀ i, (∫ z, |z i| ^ (4 * r) ∂μ) ≤ B)
    (H : Matrix (Fin N) (Fin N) ℝ) (hHT : Hᵀ = H) (hHIdem : H * H = H)
    (hTr : H.trace = (k : ℝ)) (hk : 0 < k)
    (m : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let a := (1 - H) *ᵥ m
    let R := (a ⬝ᵥ a) + σ * (k : ℝ)
    let C := fun z => (((1 - H) *ᵥ (m + z)) ⬝ᵥ ((1 - H) *ᵥ (m + z))) +
      2 * σ * (k : ℝ) - (z ⬝ᵥ z)
    let L := max 0 (mzConst (2 * r) * (1 + B))
    let Q := max 0 ((4 : ℝ) ^ (2 * r) * khintchineConst (2 * r) *
      mzConst (4 * r) ^ ((1 : ℝ) / 2) * B) * σ ^ (-r)
    μ {z | δ * R ≤ |C z - R|} ≤
      ENNReal.ofReal ((L / ((δ / 4) ^ (2 * r)) + Q / ((δ / 2) ^ (2 * r))) * R ^ (-r)) := by
  intro a R C L Q
  have hrPos : 0 < r := by linarith
  have hr₂ : 2 ≤ 2 * r := by linarith
  have hB₀ : 0 ≤ a ⬝ᵥ a := by unfold dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hR₀ : 0 < R := add_pos_of_nonneg_of_pos hB₀ (mul_pos hσ (Nat.cast_pos.2 hk))
  have hVarLe : σ * (k : ℝ) ≤ R := by unfold R; linarith only [hB₀]
  have hBiasLe : a ⬝ᵥ a ≤ R := le_add_of_nonneg_right (by positivity)
  let lin := fun z : Fin N → ℝ => a ⬝ᵥ z
  let quad := fun z : Fin N → ℝ => (z ⬝ᵥ H *ᵥ z) - σ * (k : ℝ)
  have hLowLp (i : Fin N) : MemLp (fun z => z i) (ENNReal.ofReal (2 * r)) μ :=
    (hLp i).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have h₂Lp (i : Fin N) : MemLp (fun z => z i) 2 μ :=
    (hLowLp i).mono_exponent (by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal hr₂)
  have hLowMom (i : Fin N) : (∫ z, |z i| ^ (2 * r) ∂μ) ≤ 1 + B := by
    have hI := rpow_integrable_of_memLp (show 0 < 4 * r by positivity) (hLp i)
    have hJ := rpow_integrable_of_memLp (show 0 < 2 * r by positivity) (hLowLp i)
    have h := integral_mono hJ ((integrable_const (1 : ℝ)).add hI) fun z => by
      have hPos := abs_nonneg (z i)
      by_cases hOne : |z i| ≤ 1
      · exact (Real.rpow_le_one hPos hOne (by positivity)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hPos _))
      · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hOne)
          (show 2 * r ≤ 4 * r by linarith)
        exact h.trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ (∫ z, (1 : ℝ) + |z i| ^ (4 * r) ∂μ) := h
      _ = 1 + ∫ z, |z i| ^ (4 * r) ∂μ := by
        rw [integral_add (integrable_const (1 : ℝ)) hI, integral_const, probReal_univ, one_smul]
      _ ≤ _ := add_le_add le_rfl (hMom i)
  have hLinLp : MemLp lin (ENNReal.ofReal (2 * r)) μ := by
    exact memLp_finsetSum _ fun i _ => (hLowLp i).const_mul (a i)
  have hQuadLp : MemLp quad (ENNReal.ofReal (2 * r)) μ := by
    let _ : ENNReal.HolderTriple (ENNReal.ofReal (4 * r)) (ENNReal.ofReal (4 * r))
        (ENNReal.ofReal (2 * r)) := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 4 * r),
        ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * r),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring⟩
    have hForm (z : Fin N → ℝ) : z ⬝ᵥ H *ᵥ z = ∑ i, ∑ j, H i j * (z i * z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hLpForm : MemLp (fun z => ∑ i, ∑ j, H i j * (z i * z j)) (ENNReal.ofReal (2 * r)) μ :=
      memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
        ((hLp i).fun_mul (hLp j)).const_mul (H i j)
    have hSub := hLpForm.sub (memLp_const (σ * (k : ℝ)))
    exact MemLp.ae_eq (Eventually.of_forall fun z => by simp [quad, hForm]) hSub
  have hMeanQuad := centered_projection_quadratic_integral H h₂Lp hindep hMean σ hVar
  rw [hTr] at hMeanQuad
  have hLC : (∫ z, |lin z| ^ (2 * r) ∂μ) ≤ L * R ^ r := by
    have h := result_whittle_linear_b_48 hr₂ hindep hLowLp hMean hLowMom a
    have hSq : (∑ i, (a i) ^ 2) = a ⬝ᵥ a := by simp [dotProduct, pow_two]
    rw [hSq, show 2 * r / 2 = r by ring] at h
    refine h.trans ?_
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hB₀ hBiasLe hrPos.le)
      (Real.rpow_nonneg hB₀ _) (le_max_left _ _)
  have hQC : (∫ z, |quad z| ^ (2 * r) ∂μ) ≤ Q * R ^ r := by
    have h := result_whittle_quadratic_b_49 hr₂ hindep
      (show ∀ i, MemLp (fun z => z i) (ENNReal.ofReal (2 * (2 * r))) μ from by
        simpa only [show 2 * (2 * r) = 4 * r by ring] using hLp)
      hMean (by simpa only [show 2 * (2 * r) = 4 * r by ring] using hMom) H
    rw [hMeanQuad, hHT, hHIdem, hTr, show 2 * r / 2 = r by ring,
      show 2 * (2 * r) = 4 * r by ring] at h
    have hkBound : (k : ℝ) ^ r ≤ σ ^ (-r) * R ^ r := by
      have hh : (k : ℝ) ≤ σ⁻¹ * R := by
        rw [← div_eq_inv_mul, le_div_iff₀ hσ, mul_comm]
        exact hVarLe
      exact (Real.rpow_le_rpow (Nat.cast_nonneg k) hh hrPos.le).trans_eq
        (by rw [Real.mul_rpow (inv_nonneg.mpr hσ.le) hR₀.le, Real.inv_rpow hσ.le,
          Real.rpow_neg hσ.le])
    refine h.trans ?_
    let qC := (4 : ℝ) ^ (2 * r) * khintchineConst (2 * r) *
      mzConst (4 * r) ^ ((1 : ℝ) / 2) * B
    change qC * (k : ℝ) ^ r ≤ (max 0 qC * σ ^ (-r)) * R ^ r
    rw [mul_assoc (max 0 qC)]
    exact mul_le_mul (le_max_right _ _) hkBound (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      (le_max_left _ _)
  have hScale (d Z : ℝ) (hd : 0 < d) :
      Z * R ^ r / (d * R) ^ (2 * r) = (Z / d ^ (2 * r)) * R ^ (-r) := by
    rw [Real.mul_rpow hd.le hR₀.le, show 2 * r = r + r by ring,
      Real.rpow_add hR₀, Real.rpow_neg hR₀.le]
    field_simp [Real.rpow_pos_of_pos hd (r + r) |>.ne', Real.rpow_pos_of_pos hR₀ r |>.ne']
  have hLinTail := markov_absolute_rpow hLinLp.aemeasurable
    (mul_pos (show 0 < δ / 4 by positivity) hR₀) (show 0 < 2 * r by positivity)
    (rpow_integrable_of_memLp (by positivity) hLinLp) hLC
  rw [hScale (δ / 4) L (by positivity)] at hLinTail
  have hQuadTail := markov_absolute_rpow hQuadLp.aemeasurable
    (mul_pos (show 0 < δ / 2 by positivity) hR₀) (show 0 < 2 * r by positivity)
    (rpow_integrable_of_memLp (by positivity) hQuadLp) hQC
  rw [hScale (δ / 2) Q (by positivity)] at hQuadTail
  have hCover :
      {z | δ * R ≤ |C z - R|} ⊆
        {z | (δ / 4) * R ≤ |lin z|} ∪ {z | (δ / 2) * R ≤ |quad z|} := by
    intro z hz
    by_contra hNot
    have hLin : |lin z| < (δ / 4) * R := lt_of_not_ge fun h => hNot (Or.inl h)
    have hQuad : |quad z| < (δ / 2) * R := lt_of_not_ge fun h => hNot (Or.inr h)
    have hExpand : C z - R = 2 * lin z - quad z := by
      have h := mallows_adjusted_expansion H hHT hHIdem m z
      dsimp only at h
      dsimp [C, R, lin, quad, a]
      linarith only [h]
    change δ * R ≤ |C z - R| at hz
    rw [hExpand] at hz
    have hh : |2 * lin z - quad z| ≤ 2 * |lin z| + |quad z| := by
      simpa using abs_sub (2 * lin z) (quad z)
    linarith only [hLin, hQuad, hz, hh]
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hLinTail hQuadTail).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

section ConditionalDesign

variable {D : Type*} [MeasurableSpace D]

/-- Nested least-squares projections, with candidate index `k` representing
dimension `k + 1` and sample index `n` representing sample size `n + 1`. -/
structure MallowsDesign (D : Type*) where
  candidates : ℕ → D → Finset ℕ
  m : (n : ℕ) → D → Fin (n + 1) → ℝ
  H : (n : ℕ) → D → ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  symmetric : ∀ n x k, k ∈ candidates n x → (H n x k)ᵀ = H n x k
  idempotent : ∀ n x k, k ∈ candidates n x → H n x k * H n x k = H n x k
  dimension : ∀ n x k, k ∈ candidates n x → (H n x k).trace = (k : ℝ) + 1
  nested : ∀ n x i j, i ∈ candidates n x → j ∈ candidates n x → i ≤ j →
    H n x i * H n x j = H n x i

namespace MallowsDesign

variable (M : MallowsDesign D)

def conditionalRisk (σ : ℝ) (n : ℕ) (x : D) (k : ℕ) : ℝ :=
  let a := (1 - M.H n x k) *ᵥ M.m n x
  a ⬝ᵥ a + σ * ((k : ℝ) + 1)

def criterion (σ : ℝ) (n : ℕ) (x : D) (z : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  let e := (1 - M.H n x k) *ᵥ (M.m n x + z)
  e ⬝ᵥ e + 2 * σ * ((k : ℝ) + 1)

omit [MeasurableSpace D] in
/-- The squared prediction loss has conditional expectation equal to the sum
of omitted-variable bias and the rank-times-variance contribution. -/
theorem conditionalRisk_eq_expected_loss
    {n k : ℕ} {x : D} (hk : k ∈ M.candidates n x)
    {P : Measure (Fin (n + 1) → ℝ)} [IsProbabilityMeasure P]
    (hLp : ∀ i, MemLp (fun z => z i) 2 P) (hindep : iIndepFun (fun i z => z i) P)
    (hMean : ∀ i, (∫ z, z i ∂P) = 0) (σ : ℝ) (hVar : ∀ i, (∫ z, (z i) ^ 2 ∂P) = σ) :
    (∫ z, (M.m n x - M.H n x k *ᵥ (M.m n x + z)) ⬝ᵥ
      (M.m n x - M.H n x k *ᵥ (M.m n x + z)) ∂P) = M.conditionalRisk σ n x k := by
  let H := M.H n x k
  let m := M.m n x
  let a := (1 - H) *ᵥ m
  have hT : Hᵀ = H := M.symmetric n x k hk
  have hIdem : H * H = H := M.idempotent n x k hk
  have hHA : H *ᵥ a = 0 := by
    have hMul : H * (1 - H) = 0 := by rw [mul_sub, mul_one, hIdem, sub_self]
    unfold a
    rw [Matrix.mulVec_mulVec, hMul, Matrix.zero_mulVec]
  have hPt (z : Fin (n + 1) → ℝ) :
      (m - H *ᵥ (m + z)) ⬝ᵥ (m - H *ᵥ (m + z)) = a ⬝ᵥ a + (z ⬝ᵥ H *ᵥ z) := by
    have hResid : m - H *ᵥ (m + z) = a - H *ᵥ z := by
      unfold a
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add]
      abel
    have hCross : a ⬝ᵥ H *ᵥ z = 0 := by
      rw [← hT, Matrix.dotProduct_transpose_mulVec, hHA, dotProduct_zero]
    rw [hResid, sub_dotProduct, dotProduct_sub, dotProduct_sub, hCross, dotProduct_comm (H *ᵥ z) a,
      hCross, sub_zero, zero_sub, sub_neg_eq_add, ← idempotent_quadratic_as_squared H hT hIdem]
  have hInt : Integrable (fun z => z ⬝ᵥ H *ᵥ z) P := by
    have hForm (z : Fin (n + 1) → ℝ) : z ⬝ᵥ H *ᵥ z = ∑ i, ∑ j, H i j * (z i * z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hForm]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hLp i).integrable_mul (hLp j)).const_mul _
  change (∫ z, (m - H *ᵥ (m + z)) ⬝ᵥ (m - H *ᵥ (m + z)) ∂P) = _
  simp_rw [hPt]
  rw [integral_add (integrable_const _) hInt, integral_const, probReal_univ, one_smul,
    centered_projection_quadratic_integral H hLp hindep hMean σ hVar,
    show H.trace = (k : ℝ) + 1 from M.dimension n x k hk]
  rfl

end MallowsDesign

/-- ECON Theorem 28.9.
In the conditional-law representation of the homoskedastic regression design,
known-variance Mallows selection attains the minimum conditional prediction
risk asymptotically. The probability integrates over the design distribution. -/
theorem theorem_28_9 (M : MallowsDesign D)
    (ν : ℕ → Measure D) [∀ n, IsProbabilityMeasure (ν n)]
    (P : (n : ℕ) → D → Measure (Fin (n + 1) → ℝ))
    [∀ n x, IsProbabilityMeasure (P n x)]
    {σ r B : ℝ} (hσ : 0 < σ) (hr : 1 < r) (hB : 0 ≤ B)
    (hInd : ∀ n x, iIndepFun (fun (i : Fin (n + 1)) z => z i) (P n x))
    (hMean : ∀ n x i, (∫ z, z i ∂P n x) = 0)
    (hVar : ∀ n x i, (∫ z, (z i) ^ 2 ∂P n x) = σ)
    (hLp : ∀ n x i, MemLp (fun z => z i) (ENNReal.ofReal (4 * r)) (P n x))
    (hMom : ∀ n x i, (∫ z, |z i| ^ (4 * r) ∂P n x) ≤ B)
    (opt : ℕ → D → ℕ) (chosen : (n : ℕ) → D → (Fin (n + 1) → ℝ) → ℕ)
    (hOpt : ∀ n x, opt n x ∈ M.candidates n x)
    (hChoose : ∀ n x z, chosen n x z ∈ M.candidates n x)
    (hRMin : ∀ n x k, k ∈ M.candidates n x → M.conditionalRisk σ n x (opt n x) ≤
      M.conditionalRisk σ n x k)
    (hCMin : ∀ n x z k, k ∈ M.candidates n x → M.criterion σ n x z (chosen n x z) ≤
      M.criterion σ n x z k)
    (hDiv : ∀ b : ℝ, (∀ n, MeasurableSet {x | M.conditionalRisk σ n x (opt n x) ≤ b}) ∧
      Tendsto (fun n => ν n {x | M.conditionalRisk σ n x (opt n x) ≤ b}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∫⁻ x, P n x {z | ε ≤
        |M.conditionalRisk σ n x (chosen n x z) / M.conditionalRisk σ n x (opt n x) - 1|}
        ∂(ν n)) atTop (𝓝 0) := by
  let C := fun (n : ℕ) (x : D) (z : Fin (n + 1) → ℝ) (k : ℕ) =>
    M.criterion σ n x z k - (z ⬝ᵥ z)
  refine mallows_consistency_of_conditional_tails ν P M.candidates (M.conditionalRisk σ) C
    opt chosen hσ hr hOpt hChoose hRMin ?_ ?_ hDiv ?_
  · intro n x z k hk
    exact sub_le_sub_right (hCMin n x z k hk) _
  · intro n x k _hk
    unfold MallowsDesign.conditionalRisk
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (n + 1))))
      (f := fun i => (((1 - M.H n x k) *ᵥ M.m n x) i) ^ 2) (fun _ _ => sq_nonneg _)
    simp only [pow_two] at h
    exact le_add_of_nonneg_left h
  · intro δ hδ
    let L := max 0 (mzConst (2 * r) * (1 + B))
    let Q := max 0 ((4 : ℝ) ^ (2 * r) * khintchineConst (2 * r) *
      mzConst (4 * r) ^ ((1 : ℝ) / 2) * B) * σ ^ (-r)
    refine ⟨L / ((δ / 4) ^ (2 * r)) + Q / ((δ / 2) ^ (2 * r)), by positivity, ?_⟩
    intro n x k hk
    have hTr : (M.H n x k).trace = ((k + 1 : ℕ) : ℝ) := by simpa using M.dimension n x k hk
    have h := mallows_conditional_tail hr hB hσ (hInd n x) (hMean n x) (hVar n x)
      (hLp n x) (hMom n x) (M.H n x k) (M.symmetric n x k hk) (M.idempotent n x k hk)
      hTr (Nat.succ_pos k) (M.m n x) hδ
    simpa only [C, MallowsDesign.criterion, MallowsDesign.conditionalRisk,
      Nat.cast_add, Nat.cast_one, L, Q] using h

end ConditionalDesign

/-- Mallows risk optimality with the variance, moment order, and risk divergence
from Assumption 28.1. The conditional sample law supplies its own moment bounds. -/
theorem theorem_28_9_of_assumption_28_1 {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {Y e : ℕ → D → ℝ} {X : ℕ → D → S} {mean : S → ℝ}
    {σ r B : ℝ} {risk : ℕ → D → ℝ} {columns : ℕ → ℕ → Finset ℕ}
    (h : Assumption28_1 μ Y X e mean σ r B risk columns)
    (M : MallowsDesign D)
    (_hMeanDesign : ∀ n x (i : Fin (n + 1)), M.m n x i = mean (X i.val x))
    (P : (n : ℕ) → D → Measure (Fin (n + 1) → ℝ))
    [∀ n x, IsProbabilityMeasure (P n x)]
    (hB : 0 ≤ B)
    (hInd : ∀ n x, iIndepFun (fun (i : Fin (n + 1)) z => z i) (P n x))
    (hMean : ∀ n x i, (∫ z, z i ∂P n x) = 0)
    (hVar : ∀ n x i, (∫ z, (z i) ^ 2 ∂P n x) = σ)
    (hLp : ∀ n x i, MemLp (fun z => z i) (ENNReal.ofReal (4 * r)) (P n x))
    (hMom : ∀ n x i, (∫ z, |z i| ^ (4 * r) ∂P n x) ≤ B)
    (opt : ℕ → D → ℕ) (chosen : (n : ℕ) → D → (Fin (n + 1) → ℝ) → ℕ)
    (hOpt : ∀ n x, opt n x ∈ M.candidates n x)
    (hChoose : ∀ n x z, chosen n x z ∈ M.candidates n x)
    (hRMin : ∀ n x k, k ∈ M.candidates n x → M.conditionalRisk σ n x (opt n x) ≤
      M.conditionalRisk σ n x k)
    (hCMin : ∀ n x z k, k ∈ M.candidates n x → M.criterion σ n x z (chosen n x z) ≤
      M.criterion σ n x z k)
    (hRisk : ∀ n x, risk n x = M.conditionalRisk σ n x (opt n x))
    (hMeas : ∀ n b, MeasurableSet {x | risk n x ≤ b}) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∫⁻ x, P n x {z | ε ≤
        |M.conditionalRisk σ n x (chosen n x z) / M.conditionalRisk σ n x (opt n x) - 1|}
        ∂μ) atTop (𝓝 0) := by
  refine theorem_28_9 M (fun _ => μ) P h.variance_positive h.moment_order hB hInd hMean hVar
    hLp hMom opt chosen hOpt hChoose hRMin hCMin ?_
  intro b
  simpa only [hRisk] using And.intro (fun n => hMeas n b) (h.optimal_risk_diverges b)

end Hansen_METRICS.Ch28
