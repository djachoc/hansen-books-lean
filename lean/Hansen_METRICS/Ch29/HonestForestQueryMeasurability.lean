import Hansen_METRICS.Ch29.HonestForestAdaptedSplits

noncomputable section

open MeasureTheory Set Function

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
On a fixed branch, a query-history event can be tested using that branch's
history and the event that the query follows the branch. -/
theorem forest_query_history_trace {Ω H : Type*}
    [mH : MeasurableSpace H] {m : MeasurableSpace Ω}
    {query branch : Ω → H} (hBranch : Measurable[m,mH] branch)
    {route : Set Ω} (hRoute : MeasurableSet[m] route) (hEq : EqOn query branch route)
    {s : Set Ω} (hs : MeasurableSet[mH.comap query] s) :
    MeasurableSet[m] (s ∩ route) := by
  obtain ⟨t, ht, rfl⟩ := hs
  have h : query ⁻¹' t ∩ route = branch ⁻¹' t ∩ route := by
    ext ω
    constructor
    · intro ⟨hω,hr⟩
      refine ⟨?_,hr⟩
      change branch ω ∈ t
      rw [← hEq hr]
      exact hω
    · intro ⟨hω,hr⟩
      refine ⟨?_,hr⟩
      change query ω ∈ t
      rw [hEq hr]
      exact hω
  rw [h]
  exact (hBranch ht).inter hRoute

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A history agreeing with a measurable branch history on each route is measurable. -/
theorem forest_measurable_query_history {Ω H I : Type*} [Countable I]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace H] (branch : I → Ω → H)
    (hBranch : ∀ i, Measurable (branch i)) (route : Ω → I)
    (hRoute : ∀ i, MeasurableSet {ω | route ω = i})
    {query : Ω → H} (hEq : ∀ i, EqOn query (branch i) {ω | route ω = i}) :
    Measurable query := by
  intro s hs
  have he : query ⁻¹' s = ⋃ i, branch i ⁻¹' s ∩ {ω | route ω = i} := by
    ext ω
    constructor
    · intro h
      refine Set.mem_iUnion.mpr ⟨route ω, ?_⟩
      refine ⟨?_,rfl⟩
      change branch (route ω) ω ∈ s
      rw [← hEq (route ω) (show route ω ∈ ({route ω} : Set I) from rfl)]
      exact h
    · rintro h
      obtain ⟨i,hi,hr⟩ := Set.mem_iUnion.mp h
      change query ω ∈ s
      rw [hEq i hr]
      exact hi
  rw [he]
  exact MeasurableSet.iUnion fun i => (hBranch i hs).inter (hRoute i)

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Counting every inactive step as a success preserves a uniform conditional
probability bound for the lifetime of a path, with inactive steps padded. -/
theorem forest_padded_split_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A C : Set Ω} (hA : @MeasurableSet Ω mΩ A) (hC : @MeasurableSet Ω mΩ C) (hCA : C ⊆ A)
    {p : ℝ} (hp : p ≤ 1)
    (hProb : ∀ᵐ ω ∂μ, p * μ[A.indicator (fun _ => (1 : ℝ)) | m] ω ≤
      μ[C.indicator (fun _ => (1 : ℝ)) | m] ω) :
    ∀ᵐ ω ∂μ, p ≤ μ[(Aᶜ ∪ C).indicator (fun _ => (1 : ℝ)) | m] ω := by
  classical
  let one : Ω → ℝ := fun _ => 1
  let a := A.indicator one
  let c := C.indicator one
  have ha : Integrable a μ := (integrable_const (1 : ℝ)).indicator hA
  have hc : Integrable c μ := (integrable_const (1 : ℝ)).indicator hC
  have hPad : (Aᶜ ∪ C).indicator one = one - a + c := by
    funext ω
    by_cases hω : ω ∈ A <;> by_cases hω' : ω ∈ C
    · simp [hω,hω',a,c,one]
    · simp [hω,hω',a,c,one]
    · exact False.elim (hω (hCA hω'))
    · simp [hω,hω',a,c,one]
  let _ : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hUpper : μ[a | m] ≤ᵐ[μ] μ[one | m] :=
    condExp_mono ha (integrable_const (1 : ℝ)) (ae_of_all μ fun ω => by
      by_cases hω : ω ∈ A <;> simp [a,one,hω])
  have hAdd := condExp_add ((integrable_const (1 : ℝ)).sub ha) hc m
  have hSub := condExp_sub (integrable_const (1 : ℝ)) ha m
  rw [hPad]
  filter_upwards [hProb,hUpper,hAdd,hSub] with ω hpω huω hadd hsub
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, show μ[one | m] = one from condExp_const hm _]
  change p ≤ 1 - μ[a | m] ω + μ[c | m] ω
  have hu : μ[a | m] ω ≤ 1 := by simpa only [one,condExp_const hm _] using huω
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu),hpω]

end Hansen_METRICS.Ch29
