import Hansen_PSE.Ch14.ExactAndAsymptoticIntervals
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
PSE Chapter 14: Test Inversion and Uniform Coverage.

Formalizes Theorems 14.1 and 14.2 (finite-sample and asymptotic test-inversion coverage duality),
Result 14.8 (algebraic inversion of two-sided `t`-statistics), and Result 14.10 (exact uniform
coverage of the Student confidence interval across normal sampling distributions) of Hansen (2022),
*Probability and Statistics for Economists*, Chapter 14 (Confidence Intervals).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch14

/-- PSE Theorem 14.1.
Test-inversion coverage duality: for a statistical model `P : Θ → Measure Ω` of probability
measures and `C ω = invertedSet T c ω = {θ | T θ ω ≤ c θ}` with `{ω | c θ < T θ ω}` measurable for
every `θ : Θ`,
1. `coverage (P θ) (invertedSet T c) θ = 1 - (P θ).real {ω | c θ < T θ ω}`,
2. if `(P θ).real {ω | c θ < T θ ω} = α` for all `θ`, then `coverage (P θ) (invertedSet T c) θ = 1 - α`
   for all `θ`,
3. if `(P θ).real {ω | c θ < T θ ω} ≤ α` for all `θ`, then `1 - α ≤ coverage (P θ) (invertedSet T c) θ`
   for all `θ`. -/
theorem theorem_14_1 {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (T : Θ → Ω → ℝ) (c : Θ → ℝ)
    (hm : ∀ θ : Θ, MeasurableSet {ω : Ω | c θ < T θ ω}) (α : ℝ) :
    (∀ θ : Θ, coverage (P θ) (invertedSet T c) θ = 1 - (P θ).real {ω : Ω | c θ < T θ ω}) ∧
      ((∀ θ : Θ, (P θ).real {ω : Ω | c θ < T θ ω} = α) →
        ∀ θ : Θ, coverage (P θ) (invertedSet T c) θ = 1 - α) ∧
      ((∀ θ : Θ, (P θ).real {ω : Ω | c θ < T θ ω} ≤ α) →
        ∀ θ : Θ, 1 - α ≤ coverage (P θ) (invertedSet T c) θ) := by
  have hid : ∀ θ : Θ, coverage (P θ) (invertedSet T c) θ =
      1 - (P θ).real {ω : Ω | c θ < T θ ω} := by
    intro θ
    unfold coverage invertedSet
    have hcompl : {ω : Ω | T θ ω ≤ c θ} = {ω : Ω | c θ < T θ ω}ᶜ := by
      ext ω; simp [not_lt]
    change (P θ).real {ω : Ω | T θ ω ≤ c θ} = _
    rw [hcompl, probReal_compl_eq_one_sub (hm θ)]
  refine ⟨hid, fun heq θ => ?_, fun hle θ => ?_⟩
  · rw [hid θ, heq θ]
  · linarith [hid θ, hle θ]

/-- PSE Theorem 14.1.
Composite-null / nuisance-parameter test-inversion duality: for a model `P : ι → Measure Ω` with
parameter functional `θ : ι → Θ`, if `(P f).real {ω | c (θ f) < T (θ f) ω} ≤ α` across `f ∈ 𝓕`,
then `1 - α ≤ coverage (P f) (invertedSet T c) (θ f)` for every `f ∈ 𝓕` (and
`1 - α ≤ uniformCoverage P 𝓕 θ (invertedSet T c)` when `𝓕.Nonempty`). -/
theorem theorem_14_1_nuisance {ι Ω Θ : Type*} [MeasurableSpace Ω]
    (P : ι → Measure Ω) [∀ f, IsProbabilityMeasure (P f)]
    (𝓕 : Set ι) (θ : ι → Θ) (T : Θ → Ω → ℝ) (c : Θ → ℝ)
    (hm : ∀ t : Θ, MeasurableSet {ω : Ω | c t < T t ω}) {α : ℝ}
    (hle : ∀ f ∈ 𝓕, (P f).real {ω : Ω | c (θ f) < T (θ f) ω} ≤ α) :
    (∀ f ∈ 𝓕, 1 - α ≤ coverage (P f) (invertedSet T c) (θ f)) ∧
      (𝓕.Nonempty → 1 - α ≤ uniformCoverage P 𝓕 θ (invertedSet T c)) := by
  have hcov : ∀ f ∈ 𝓕, 1 - α ≤ coverage (P f) (invertedSet T c) (θ f) := by
    intro f hf
    unfold coverage invertedSet
    have hcompl : {ω : Ω | T (θ f) ω ≤ c (θ f)} = {ω : Ω | c (θ f) < T (θ f) ω}ᶜ := by
      ext ω; simp [not_lt]
    change 1 - α ≤ (P f).real {ω : Ω | T (θ f) ω ≤ c (θ f)}
    rw [hcompl, probReal_compl_eq_one_sub (hm (θ f))]
    linarith [hle f hf]
  refine ⟨hcov, fun hne => ?_⟩
  have : Nonempty 𝓕 := hne.to_subtype
  exact le_ciInf fun f => hcov f.1 f.2

/-- PSE Theorem 14.1.
Uniform test-inversion duality with nuisance parameters: for a model `P : ι → Measure Ω`, a
parameter functional `θ : ι → Θ` and a nonempty model class `𝓕`,
1. `coverage Q (invertedSet T c) t = 1 - Q.real {ω | c t < T t ω}` for every probability measure
   `Q` and every `t : Θ` (at `t ≠ θ(F)` this is false coverage = one minus power),
2. `uniformCoverage P 𝓕 θ (invertedSet T c) = 1 - ⨆ f : 𝓕, (P f).real {ω | c (θ f) < T (θ f) ω}`,
3. hence the uniform coverage is `1 - α` iff the uniform size is `α`, and is `≥ 1 - α` iff the
   uniform size is `≤ α`. -/
theorem theorem_14_1_uniform {ι Ω Θ : Type*} [MeasurableSpace Ω]
    (P : ι → Measure Ω) [∀ f, IsProbabilityMeasure (P f)]
    (𝓕 : Set ι) (h𝓕 : 𝓕.Nonempty) (θ : ι → Θ) (T : Θ → Ω → ℝ) (c : Θ → ℝ)
    (hm : ∀ t : Θ, MeasurableSet {ω : Ω | c t < T t ω}) :
    (∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (t : Θ),
        coverage Q (invertedSet T c) t = 1 - Q.real {ω : Ω | c t < T t ω}) ∧
      uniformCoverage P 𝓕 θ (invertedSet T c) =
        1 - ⨆ f : 𝓕, (P f.1).real {ω : Ω | c (θ f.1) < T (θ f.1) ω} ∧
      ∀ α : ℝ,
        (uniformCoverage P 𝓕 θ (invertedSet T c) = 1 - α ↔
          ⨆ f : 𝓕, (P f.1).real {ω : Ω | c (θ f.1) < T (θ f.1) ω} = α) ∧
        (1 - α ≤ uniformCoverage P 𝓕 θ (invertedSet T c) ↔
          ⨆ f : 𝓕, (P f.1).real {ω : Ω | c (θ f.1) < T (θ f.1) ω} ≤ α) := by
  have hid : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (t : Θ),
      coverage Q (invertedSet T c) t = 1 - Q.real {ω : Ω | c t < T t ω} := by
    intro Q _ t
    unfold coverage invertedSet
    have hcompl : {ω : Ω | T t ω ≤ c t} = {ω : Ω | c t < T t ω}ᶜ := by
      ext ω; simp [not_lt]
    change Q.real {ω : Ω | T t ω ≤ c t} = _
    rw [hcompl, probReal_compl_eq_one_sub (hm t)]
  have : Nonempty 𝓕 := h𝓕.to_subtype
  set b : 𝓕 → ℝ := fun f => (P f.1).real {ω : Ω | c (θ f.1) < T (θ f.1) ω} with hb_def
  have hb1 : ∀ f, b f ≤ 1 := fun _ => measureReal_le_one
  have hbA : BddAbove (Set.range b) := ⟨1, by rintro _ ⟨f, rfl⟩; exact hb1 f⟩
  have hbB : BddBelow (Set.range fun f => 1 - b f) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; linarith [hb1 f]⟩
  have hU : uniformCoverage P 𝓕 θ (invertedSet T c) = 1 - ⨆ f, b f := by
    have hcov : (fun f : 𝓕 => coverage (P f.1) (invertedSet T c) (θ f.1)) =
        fun f => 1 - b f := by
      funext f; exact hid (P f.1) (θ f.1)
    unfold uniformCoverage
    rw [hcov]
    apply le_antisymm
    · have hle : ⨆ f, b f ≤ 1 - ⨅ f, (1 - b f) :=
        ciSup_le fun f => by linarith [ciInf_le hbB f]
      linarith
    · exact le_ciInf fun f => by linarith [le_ciSup hbA f]
  refine ⟨hid, hU, fun α => ⟨?_, ?_⟩⟩
  · rw [hU]; constructor <;> intro h <;> linarith
  · rw [hU]; constructor <;> intro h <;> linarith

/-- PSE Theorem 14.1.
Simple-null uniform coverage: if `T θ` has exact size `α` under `P θ` at every `θ` of a nonempty
parameter space `Θ`, the inverted set has uniform coverage exactly `1 - α` over `Θ`. -/
theorem theorem_14_1_uniform_exact {Ω Θ : Type*} [MeasurableSpace Ω] [Nonempty Θ]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (T : Θ → Ω → ℝ) (c : Θ → ℝ)
    (hm : ∀ θ : Θ, MeasurableSet {ω : Ω | c θ < T θ ω}) {α : ℝ}
    (hsize : ∀ θ : Θ, (P θ).real {ω : Ω | c θ < T θ ω} = α) :
    uniformCoverage P Set.univ id (invertedSet T c) = 1 - α := by
  have h := (theorem_14_1 P T c hm α).2.1 hsize
  have : Nonempty (Set.univ : Set Θ) := ⟨⟨Classical.arbitrary Θ, trivial⟩⟩
  unfold uniformCoverage
  have hcov : (fun f : (Set.univ : Set Θ) => coverage (P f.1) (invertedSet T c) (id f.1)) =
      fun _ => 1 - α := by
    funext f; exact h f.1
  rw [hcov, ciInf_const]

private lemma liminf_one_sub_eq_one_sub_limsup {a : ℕ → ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) :
    Filter.liminf (fun n => 1 - a n) atTop = 1 - Filter.limsup a atTop := by
  set S_inf : Set ℝ := {x : ℝ | ∀ᶠ n in atTop, x ≤ 1 - a n}
  set S_sup : Set ℝ := {y : ℝ | ∀ᶠ n in atTop, a n ≤ y}
  have hS_inf_ne : S_inf.Nonempty := ⟨0, Eventually.of_forall fun n => by linarith [ha1 n]⟩
  have hS_inf_bdd : BddAbove S_inf := ⟨1, fun x hx => by
    obtain ⟨n, hn⟩ := hx.exists
    linarith [ha0 n]⟩
  have hS_sup_ne : S_sup.Nonempty := ⟨1, Eventually.of_forall ha1⟩
  have hS_sup_bdd : BddBelow S_sup := ⟨0, fun y hy => by
    obtain ⟨n, hn⟩ := hy.exists
    linarith [ha0 n]⟩
  change sSup S_inf = 1 - sInf S_sup
  apply le_antisymm
  · refine csSup_le hS_inf_ne fun x hx => ?_
    have hmem : 1 - x ∈ S_sup := hx.mono fun n hn => by linarith
    have hle := csInf_le hS_sup_bdd hmem
    linarith
  · have h1 : sInf S_sup ≥ 1 - sSup S_inf := by
      refine le_csInf hS_sup_ne fun y hy => ?_
      have hmem : 1 - y ∈ S_inf := hy.mono fun _n hn => by linarith
      have hle := le_csSup hS_inf_bdd hmem
      linarith
    linarith

/-- PSE Theorem 14.2.
Asymptotic test-inversion duality (`ℝ` formulation): for a sequence of probability models
`P : ∀ n, Θ → Measure (Ω n)` and inverted confidence sets `C n ω = invertedSet (T n) (c n) ω` with
`{ω | c n θ < T n θ ω}` measurable for all `n` and `θ`,
1. `asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ =
    1 - limsup_{n → ∞} (P n θ).real {ω | c n θ < T n θ ω}`,
2. if `limsup_{n → ∞} (P n θ).real {ω | c n θ < T n θ ω} = α` for all `θ`, then
   `asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ = 1 - α` for all `θ`,
3. if `limsup_{n → ∞} (P n θ).real {ω | c n θ < T n θ ω} ≤ α` for all `θ`, then
   `1 - α ≤ asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ` for all `θ`. -/
theorem theorem_14_2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Θ : Type*}
    (P : ∀ n, Θ → Measure (Ω n)) [∀ n θ, IsProbabilityMeasure (P n θ)]
    (T : ∀ n, Θ → Ω n → ℝ) (c : ℕ → Θ → ℝ)
    (hm : ∀ (n) (θ : Θ), MeasurableSet {ω : Ω n | c n θ < T n θ ω}) (α : ℝ) :
    (∀ θ : Θ, asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ =
        1 - Filter.limsup (fun n => (P n θ).real {ω : Ω n | c n θ < T n θ ω}) atTop) ∧
      ((∀ θ : Θ, Filter.limsup (fun n => (P n θ).real {ω : Ω n | c n θ < T n θ ω}) atTop = α) →
        ∀ θ : Θ, asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ = 1 - α) ∧
      ((∀ θ : Θ, Filter.limsup (fun n => (P n θ).real {ω : Ω n | c n θ < T n θ ω}) atTop ≤ α) →
        ∀ θ : Θ, 1 - α ≤ asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ) := by
  have hid : ∀ θ : Θ,
      asymptoticCoverage (fun n => P n θ) (fun n => invertedSet (T n) (c n)) θ =
        1 - Filter.limsup (fun n => (P n θ).real {ω : Ω n | c n θ < T n θ ω}) atTop := by
    intro θ
    unfold asymptoticCoverage
    have hpt : (fun n => coverage (P n θ) (invertedSet (T n) (c n)) θ) =
        fun n => 1 - (P n θ).real {ω : Ω n | c n θ < T n θ ω} := by
      funext n
      exact (theorem_14_1 (P n) (T n) (c n) (hm n) α).1 θ
    rw [hpt]
    exact liminf_one_sub_eq_one_sub_limsup (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  refine ⟨hid, fun heq θ => ?_, fun hle θ => ?_⟩
  · rw [hid θ, heq θ]
  · linarith [hid θ, hle θ]

/-- PSE Theorem 14.2.
`ℝ≥0∞` probability formulation of Theorem 14.2 via `ENNReal.liminf_const_sub` and `measure_compl`:
if `limsup_{n → ∞} P n θ {ω | c n θ < T n θ ω} = α` for all `θ`, then
`liminf_{n → ∞} P n θ {ω | θ ∈ invertedSet (T n) (c n) ω} = 1 - α` for all `θ`. -/
theorem theorem_14_2_ennreal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Θ : Type*}
    (P : ∀ n, Θ → Measure (Ω n)) [∀ n θ, IsProbabilityMeasure (P n θ)]
    (T : ∀ n, Θ → Ω n → ℝ) (c : ℕ → Θ → ℝ)
    (hm : ∀ (n) (θ : Θ), MeasurableSet {ω : Ω n | c n θ < T n θ ω})
    {α : ℝ≥0∞}
    (hsize : ∀ θ : Θ, Filter.limsup (fun n => P n θ {ω : Ω n | c n θ < T n θ ω}) atTop = α) :
    ∀ θ : Θ, Filter.liminf (fun n => P n θ {ω : Ω n | θ ∈ invertedSet (T n) (c n) ω}) atTop =
      1 - α := by
  intro θ
  have hpt : (fun n => P n θ {ω : Ω n | θ ∈ invertedSet (T n) (c n) ω}) =
      fun n => 1 - P n θ {ω : Ω n | c n θ < T n θ ω} := by
    funext n
    unfold invertedSet
    have hcompl : {ω : Ω n | T n θ ω ≤ c n θ} = {ω : Ω n | c n θ < T n θ ω}ᶜ := by
      ext ω; simp [not_lt]
    change P n θ {ω : Ω n | T n θ ω ≤ c n θ} = _
    rw [hcompl, prob_compl_eq_one_sub (hm n θ)]
  rw [hpt, ENNReal.liminf_const_sub atTop _ ENNReal.one_ne_top, hsize θ]

/-- PSE Theorem 14.2.
Uniform asymptotic test-inversion duality: for models `P n : ι → Measure (Ω n)`, a parameter
functional `θ : ι → Θ` and a nonempty class `𝓕`,
`uniformAsymptoticCoverage P 𝓕 θ (fun n => invertedSet (T n) (c n)) =
  1 - limsup_n ⨆ f : 𝓕, (P n f).real {ω | c n (θ f) < T n (θ f) ω}`.
Hence the asymptotic uniform coverage is `1 - α` (resp. `≥ 1 - α`) iff the uniform asymptotic size
is `α` (resp. `≤ α`). -/
theorem theorem_14_2_uniform {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ι Θ : Type*}
    (P : ∀ n, ι → Measure (Ω n)) [∀ n f, IsProbabilityMeasure (P n f)]
    (𝓕 : Set ι) (h𝓕 : 𝓕.Nonempty) (θ : ι → Θ)
    (T : ∀ n, Θ → Ω n → ℝ) (c : ℕ → Θ → ℝ)
    (hm : ∀ (n) (t : Θ), MeasurableSet {ω : Ω n | c n t < T n t ω}) :
    uniformAsymptoticCoverage P 𝓕 θ (fun n => invertedSet (T n) (c n)) =
        1 - Filter.limsup (fun n => ⨆ f : 𝓕,
          (P n f.1).real {ω : Ω n | c n (θ f.1) < T n (θ f.1) ω}) atTop ∧
      ∀ α : ℝ,
        (uniformAsymptoticCoverage P 𝓕 θ (fun n => invertedSet (T n) (c n)) = 1 - α ↔
          Filter.limsup (fun n => ⨆ f : 𝓕,
            (P n f.1).real {ω : Ω n | c n (θ f.1) < T n (θ f.1) ω}) atTop = α) ∧
        (1 - α ≤ uniformAsymptoticCoverage P 𝓕 θ (fun n => invertedSet (T n) (c n)) ↔
          Filter.limsup (fun n => ⨆ f : 𝓕,
            (P n f.1).real {ω : Ω n | c n (θ f.1) < T n (θ f.1) ω}) atTop ≤ α) := by
  have : Nonempty 𝓕 := h𝓕.to_subtype
  set a : ℕ → ℝ := fun n => ⨆ f : 𝓕, (P n f.1).real {ω : Ω n | c n (θ f.1) < T n (θ f.1) ω}
    with ha_def
  have ha0 : ∀ n, 0 ≤ a n := by
    intro n
    obtain ⟨f⟩ := ‹Nonempty 𝓕›
    have hbA : BddAbove (Set.range fun g : 𝓕 =>
        (P n g.1).real {ω : Ω n | c n (θ g.1) < T n (θ g.1) ω}) :=
      ⟨1, by rintro _ ⟨g, rfl⟩; exact measureReal_le_one⟩
    exact le_trans measureReal_nonneg (le_ciSup hbA f)
  have ha1 : ∀ n, a n ≤ 1 := fun n => ciSup_le fun _ => measureReal_le_one
  have hpt : (fun n => uniformCoverage (P n) 𝓕 θ (invertedSet (T n) (c n))) =
      fun n => 1 - a n := by
    funext n
    exact (theorem_14_1_uniform (P n) 𝓕 h𝓕 θ (T n) (c n) (hm n)).2.1
  have hid : uniformAsymptoticCoverage P 𝓕 θ (fun n => invertedSet (T n) (c n)) =
      1 - Filter.limsup a atTop := by
    unfold uniformAsymptoticCoverage
    rw [hpt]
    set S_inf : Set ℝ := {x : ℝ | ∀ᶠ n in atTop, x ≤ 1 - a n}
    set S_sup : Set ℝ := {y : ℝ | ∀ᶠ n in atTop, a n ≤ y}
    have hS_inf_ne : S_inf.Nonempty := ⟨0, Eventually.of_forall fun n => by linarith [ha1 n]⟩
    have hS_inf_bdd : BddAbove S_inf := ⟨1, fun x hx => by
      obtain ⟨n, hn⟩ := hx.exists
      linarith [ha0 n]⟩
    have hS_sup_ne : S_sup.Nonempty := ⟨1, Eventually.of_forall ha1⟩
    have hS_sup_bdd : BddBelow S_sup := ⟨0, fun y hy => by
      obtain ⟨n, hn⟩ := hy.exists
      linarith [ha0 n]⟩
    change sSup S_inf = 1 - sInf S_sup
    apply le_antisymm
    · refine csSup_le hS_inf_ne fun x hx => ?_
      have hmem : 1 - x ∈ S_sup := hx.mono fun n hn => by linarith
      have hle := csInf_le hS_sup_bdd hmem
      linarith
    · have h1 : sInf S_sup ≥ 1 - sSup S_inf := by
        refine le_csInf hS_sup_ne fun y hy => ?_
        have hmem : 1 - y ∈ S_inf := hy.mono fun _n hn => by linarith
        have hle := le_csSup hS_inf_bdd hmem
        linarith
      linarith
  refine ⟨hid, fun α => ⟨?_, ?_⟩⟩
  · rw [hid]; constructor <;> intro h <;> linarith
  · rw [hid]; constructor <;> intro h <;> linarith

/-- PSE Result (14.8 inversion of t-statistics).
For `0 < s` and `0 ≤ c`, inverting the two-sided t-statistic `|θ_hat - θ| / s ≤ c` over `ℝ` yields
the symmetric closed interval `[θ_hat - c * s, θ_hat + c * s]`. -/
theorem result_14_8_inversion_t_statistics (θ_hat s c : ℝ) (hs : 0 < s) (_hc : 0 ≤ c) :
    {θ : ℝ | |θ_hat - θ| / s ≤ c} = Icc (θ_hat - c * s) (θ_hat + c * s) := by
  ext θ
  simp only [Set.mem_ofPred_eq, mem_Icc, div_le_iff₀ hs, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- PSE Result (14.8 inversion of t-statistics).
Restricted parameter-space version: for any `Θ_set : Set ℝ`, `0 < s`, and `0 ≤ c`,
`{θ ∈ Θ_set | |θ_hat - θ| / s ≤ c} = Θ_set ∩ Icc (θ_hat - c * s) (θ_hat + c * s)`. -/
theorem result_14_8_inversion_t_statistics_on (Θ_set : Set ℝ) (θ_hat s c : ℝ)
    (hs : 0 < s) (hc : 0 ≤ c) :
    {θ ∈ Θ_set | |θ_hat - θ| / s ≤ c} = Θ_set ∩ Icc (θ_hat - c * s) (θ_hat + c * s) := by
  rw [← result_14_8_inversion_t_statistics θ_hat s c hs hc]
  rfl

/-- PSE Result (14.8 inversion of t-statistics).
The inversion identity needs no sign condition on the critical value: for `0 < s` and every real
`c`, `{θ | |θ_hat - θ| / s ≤ c} = Icc (θ_hat - c * s) (θ_hat + c * s)` (both sides are empty when
`c < 0`), and the cleared-denominator set `{θ | |θ_hat - θ| ≤ c * s}` equals the same interval for
all real `s` and `c`, including `s = 0`. -/
theorem result_14_8_inversion_t_statistics_any_c (θ_hat s c : ℝ) :
    (0 < s → {θ : ℝ | |θ_hat - θ| / s ≤ c} = Icc (θ_hat - c * s) (θ_hat + c * s)) ∧
      {θ : ℝ | |θ_hat - θ| ≤ c * s} = Icc (θ_hat - c * s) (θ_hat + c * s) := by
  refine ⟨fun hs => ?_, ?_⟩
  · ext θ
    simp only [Set.mem_ofPred_eq, mem_Icc, div_le_iff₀ hs, abs_sub_le_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · ext θ
    simp only [Set.mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- PSE Result (14.10 uniform Student interval under normal sampling).
For `n ≥ 2` and `α ∈ (0, 1)`, the two-sided Student confidence interval
`[X̄_n - q_{1-α/2} * s_n / √n, X̄_n + q_{1-α/2} * s_n / √n]` on `Fin n → ℝ` has exact uniform
coverage `1 - α` across the entire non-degenerate normal sampling family
`{(μ, σ²) : ℝ × ℝ≥0 | 0 < σ²}` (and likewise over `{(μ, σ²) : ℝ × ℝ | 0 < σ²}`). -/
theorem result_14_10_uniform_student_interval_normal {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
    let X_bar := Hansen_PSE.Ch06.sampleMean (fun (i : Fin n) (x : Fin n → ℝ) => x i)
    let s := Hansen_PSE.Ch06.sampleStdDev (fun (i : Fin n) (x : Fin n → ℝ) => x i)
    let C : (Fin n → ℝ) → Set ℝ := fun x =>
      Icc (X_bar x - q * s x / Real.sqrt n) (X_bar x + q * s x / Real.sqrt n)
    uniformCoverage
        (fun p : ℝ × ℝ≥0 => Measure.pi (fun _ : Fin n => gaussianReal p.1 p.2))
        {p : ℝ × ℝ≥0 | 0 < p.2} Prod.fst C = 1 - α ∧
      uniformCoverage
        (fun p : ℝ × ℝ => Measure.pi (fun _ : Fin n => gaussianReal p.1 p.2.toNNReal))
        {p : ℝ × ℝ | 0 < p.2} Prod.fst C = 1 - α := by
  dsimp only
  set q := StatLean.HypothesisTesting.quantile
    (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
  let X_coord : Fin n → (Fin n → ℝ) → ℝ := fun i x => x i
  let C : (Fin n → ℝ) → Set ℝ := fun x =>
    Icc (Hansen_PSE.Ch06.sampleMean X_coord x - q * Hansen_PSE.Ch06.sampleStdDev X_coord x / Real.sqrt n)
      (Hansen_PSE.Ch06.sampleMean X_coord x + q * Hansen_PSE.Ch06.sampleStdDev X_coord x / Real.sqrt n)
  have hpt : ∀ (μ : ℝ) (v : ℝ≥0), 0 < v →
      coverage (Measure.pi fun _ : Fin n => gaussianReal μ v) C μ = 1 - α := by
    intro μ v hv
    have hind : iIndepFun X_coord (Measure.pi fun _ : Fin n => gaussianReal μ v) :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hX : ∀ i : Fin n, HasLaw (X_coord i) (gaussianReal μ v)
        (Measure.pi fun _ : Fin n => gaussianReal μ v) := fun i =>
      ⟨(measurable_pi_apply i).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal μ v) i).map_eq⟩
    exact (result_14_4_exact_interval_normal_mean _ hn hv hind hX hα0 hα1).2
  refine ⟨?_, ?_⟩
  · have : Nonempty {p : ℝ × ℝ≥0 | 0 < p.2} := ⟨⟨(0, 1), by simp⟩⟩
    unfold uniformCoverage
    have hcongr : (fun f : {p : ℝ × ℝ≥0 | 0 < p.2} =>
        coverage (Measure.pi fun _ : Fin n => gaussianReal f.1.1 f.1.2) C f.1.1) =
        fun _ => 1 - α := by
      funext f
      exact hpt f.1.1 f.1.2 f.2
    rw [hcongr, ciInf_const]
  · have : Nonempty {p : ℝ × ℝ | 0 < p.2} := ⟨⟨(0, 1), by simp⟩⟩
    unfold uniformCoverage
    have hcongr : (fun f : {p : ℝ × ℝ | 0 < p.2} =>
        coverage (Measure.pi fun _ : Fin n => gaussianReal f.1.1 f.1.2.toNNReal) C f.1.1) =
        fun _ => 1 - α := by
      funext f
      exact hpt f.1.1 f.1.2.toNNReal (Real.toNNReal_pos.mpr f.2)
    rw [hcongr, ciInf_const]

/-- PSE Result (14.10 uniform Student interval under normal sampling).
Asymptotic uniform version (Definition 14.9): for `α ∈ (0, 1)`, the Student interval sequence
`C_n = [X̄_n - q_{1-α/2}(t_{n-1}) s_n / √n, X̄_n + q_{1-α/2}(t_{n-1}) s_n / √n]` has asymptotic
uniform coverage `1 - α` over `{(μ, σ²) : ℝ × ℝ≥0 | 0 < σ²}`. -/
theorem result_14_10_uniform_student_interval_normal_asymptotic
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    uniformAsymptoticCoverage
        (fun (n : ℕ) (p : ℝ × ℝ≥0) => Measure.pi (fun _ : Fin n => gaussianReal p.1 p.2))
        {p : ℝ × ℝ≥0 | 0 < p.2} Prod.fst
        (fun (n : ℕ) (x : Fin n → ℝ) =>
          Icc (Hansen_PSE.Ch06.sampleMean (fun (i : Fin n) (y : Fin n → ℝ) => y i) x -
              StatLean.HypothesisTesting.quantile
                  (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1))))
                  (1 - α / 2) *
                Hansen_PSE.Ch06.sampleStdDev (fun (i : Fin n) (y : Fin n → ℝ) => y i) x /
                Real.sqrt n)
            (Hansen_PSE.Ch06.sampleMean (fun (i : Fin n) (y : Fin n → ℝ) => y i) x +
              StatLean.HypothesisTesting.quantile
                  (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1))))
                  (1 - α / 2) *
                Hansen_PSE.Ch06.sampleStdDev (fun (i : Fin n) (y : Fin n → ℝ) => y i) x /
                Real.sqrt n)) = 1 - α := by
  unfold uniformAsymptoticCoverage
  refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := result_14_10_uniform_student_interval_normal hn hα0 hα1
  dsimp only at h
  exact h.1.symm

end Hansen_PSE.Ch14
