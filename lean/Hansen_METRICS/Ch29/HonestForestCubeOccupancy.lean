import Hansen_METRICS.Ch29.HonestForestLeafWeights
import Hansen_METRICS.Ch29.HonestForestBoxBracketing
import Hansen_METRICS.Ch29.HonestForestUniformOccupancy

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Classical BigOperators ENNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). Each bit of the estimation set is recoverable from a
measurable prediction on a fixed artificial sample. -/
theorem forest_measurableSet_estimateSet_mem {d s : ℕ} {Seed : Type*}
    [MeasurableSpace Seed] (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (i : Fin s)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) 0 j * (z.1 j).2)) :
    MeasurableSet {seed | i ∈ I seed} := by
  classical
  let data : Fin s → (Fin d → ℝ) × ℝ := fun j => (0, if j = i then 1 else 0)
  have hM := hPred.comp (measurable_const.prodMk measurable_id :
    Measurable (fun seed => (data, seed)))
  convert measurableSet_lt measurable_const hM using 1
  ext seed
  simp only [mem_ofPred_eq, Function.comp_apply]
  change (i ∈ I seed) ↔
    0 < ∑ j, (tree data seed).leafWeight (I seed) (fun _ => 0) 0 j *
      (if j = i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    AxisTree.leafWeight, Finset.filter_true]
  by_cases hi : i ∈ I seed
  · have hcard : 0 < ((I seed).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
    simpa only [hi, ite_true, true_iff] using inv_pos.mpr hcard
  · simp only [hi, ite_false, lt_self_iff_false]

/-- ECON Result (29.17). The upper Chernoff tail works with a common upper bound
on the sampling probabilities, even if the actual box has zero volume. -/
theorem forest_occupancy_upper_chernoff_of_prob_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hi : iIndepFun (fun i => (A i).indicator (fun _ => (1 : ℝ))) μ)
    {p : ℝ} (hp : ∀ i, μ.real (A i) ≤ p) {c : ℝ} (hc : 1 ≤ c) :
    let ν := (s.card : ℝ)*p
    let K (ω : Ω) := ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) ω
    μ.real {ω | c*ν ≤ K ω} ≤ exp (-ν*(c*log c-c+1)) := by
  classical
  intro ν K
  let X (i : ι) := (A i).indicator (fun _ => (1 : ℝ))
  let t := log c
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have he : exp t = c := exp_log hcpos
  have hM (i : ι) : Measurable (X i) := measurable_const.indicator (hA i)
  have hexp (i : ι) :
      (fun ω => exp (t * X i ω)) = fun ω => 1 + (exp t - 1) * X i ω := by
    funext ω
    by_cases hω : ω ∈ A i <;> simp [X, hω]
  have hXInt (i : ι) : Integrable (X i) μ :=
    (integrable_const (1 : ℝ)).indicator (hA i)
  have hInt (i : ι) : Integrable (fun ω => exp (t * X i ω)) μ := by
    rw [hexp i]
    exact (integrable_const (1 : ℝ)).add ((hXInt i).const_mul (exp t-1))
  have hSumInt : Integrable (fun ω => exp (t * K ω)) μ := by
    simpa only [K, Finset.sum_apply] using hi.integrable_exp_mul_sum (s := s) hM (fun i _ => hInt i)
  have hOne (i : ι) : mgf (X i) μ t ≤ exp (p * (exp t - 1)) := by
    rw [mgf, hexp i, integral_add (integrable_const (1 : ℝ)) ((hXInt i).const_mul _),
      integral_const_mul, show X i = _ from rfl, integral_indicator (hA i),
      setIntegral_one_eq_measureReal]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc
      _ ≤ 1 + (exp t - 1) * p := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hp i)
          (sub_nonneg.mpr (he.symm ▸ hc))) 1
      _ ≤ _ := by simpa only [add_comm, mul_comm] using add_one_le_exp (p * (exp t - 1))
  have hMgf : mgf K μ t ≤ exp (ν * (exp t - 1)) := by
    have hK : K = ∑ i ∈ s, X i := by
      funext ω
      simp only [K, X, Finset.sum_apply]
    rw [hK, hi.mgf_sum hM s]
    calc
      _ ≤ ∏ i ∈ s, exp (p * (exp t - 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => hOne i)
      _ = _ := by
        simp only [Finset.prod_const, ← exp_nat_mul, ν]
        congr 1
        ring
  have hExp : exp (-t * (c*ν)) * exp (ν * (exp t-1)) = exp (-ν*(c*log c-c+1)) := by
    rw [← exp_add, he]
    congr 1
    simp only [t]
    ring
  exact (measure_ge_le_exp_mul_mgf (c*ν) (log_nonneg hc) hSumInt).trans
    ((mul_le_mul_of_nonneg_left hMgf (exp_pos _).le).trans_eq hExp)



/-- ECON Result (29.17). Simultaneously over a finite family, every box has a
capped upper occupancy bound. Large boxes also have a relative lower bound. -/
theorem forest_finite_family_capped_occupancy {Ω E I J : Type*} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : J → Ω → E) (hX : iIndepFun X μ) (hXm : ∀ j, Measurable (X j))
    (s : Finset J) (B : I → Set E) (hB : ∀ i, MeasurableSet (B i))
    (p : I → ℝ) (hp : ∀ i j, μ.real (X j ⁻¹' B i) = p i)
    {p₀ ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let N := (s.card : ℝ)
    let K (i : I) (ω : Ω) := ∑ j ∈ s, (B i).indicator (fun _ => (1 : ℝ)) (X j ω)
    let rate (c : ℝ) := c * log c - c + 1
    μ.real {ω | ∃ i, (p₀ ≤ p i ∧ K i ω ≤ (1-ε)*N*p i) ∨
        (1+ε)*N*max (p i) p₀ ≤ K i ω} ≤
      (Fintype.card I : ℝ) *
        (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε))) := by
  classical
  intro N K rate
  let D (i : I) := {ω | (p₀ ≤ p i ∧ K i ω ≤ (1-ε)*N*p i) ∨
     (1+ε)*N*max (p i) p₀ ≤ K i ω}
  have hUnion : {ω | ∃ i, (p₀ ≤ p i ∧ K i ω ≤ (1-ε)*N*p i) ∨
     (1+ε)*N*max (p i) p₀ ≤ K i ω} = ⋃ i, D i := by
    ext ω
    simp [D]
  have hr₁ : 0 < rate (1-ε) := forest_relative_occupancy_rate_pos
    (sub_pos.mpr hε.2) (by linarith only [hε.1])
  have hr₂ : 0 < rate (1+ε) := forest_relative_occupancy_rate_pos
    (by linarith only [hε.1]) (by linarith only [hε.1])
  have hOne (i : I) : μ.real (D i) ≤ exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε)) := by
    let A (j : J) := X j ⁻¹' B i
    have hId (j : J) : (A j).indicator (fun _ => (1 : ℝ)) =
        (B i).indicator (fun _ => (1 : ℝ)) ∘ X j := rfl
    have hAIndep : iIndepFun (fun j => (A j).indicator (fun _ => (1 : ℝ))) μ := by
      simp_rw [hId]
      exact hX.comp (fun _ => (B i).indicator (fun _ => (1 : ℝ)))
        (fun _ => measurable_const.indicator (hB i))
    have hA (j : J) : MeasurableSet (A j) := (hXm j) (hB i)
    let L := {ω | p₀ ≤ p i ∧ K i ω ≤ (1-ε)*N*p i}
    let U := {ω | (1+ε)*N*max (p i) p₀ ≤ K i ω}
    have hL : μ.real L ≤ exp (-(N*p₀)*rate (1-ε)) := by
      by_cases hpi : p₀ ≤ p i
      · have hl := (forest_occupancy_relative_chernoff (c := 1-ε)
          s A hA hAIndep (hp i) (sub_pos.mpr hε.2)).2 (by linarith only [hε.1])
        have he : L = {ω | K i ω ≤ (1-ε)*(N*p i)} := by
          ext ω
          simp [L, hpi, mul_assoc]
        rw [he]
        exact (show μ.real {ω | K i ω ≤ (1-ε)*(N*p i)} ≤ exp (-(N*p i)*rate (1-ε))
          from hl).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg (mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg _))) hr₁.le))
      · rw [show L = ∅ by ext ω; simp [L, hpi], measureReal_empty]
        positivity
    have hU : μ.real U ≤ exp (-(N*p₀)*rate (1+ε)) := by
      have hu := forest_occupancy_upper_chernoff_of_prob_le (p := max (p i) p₀) (c := 1+ε)
        s A hA hAIndep (fun j => (hp i j).trans_le (le_max_left _ _)) (by linarith only [hε.1])
      rw [show U = {ω | (1+ε)*(N*max (p i) p₀) ≤ K i ω} by ext ω; simp [U, mul_assoc]]
      exact (show μ.real {ω | (1+ε)*(N*max (p i) p₀) ≤ K i ω} ≤
        exp (-(N*max (p i) p₀)*rate (1+ε)) from hu).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))) hr₂.le))
    rw [show D i = L ∪ U from rfl]
    exact (measureReal_union_le _ _).trans (add_le_add hL hU)
  rw [hUnion]
  calc
    _ ≤ ∑ i, μ.real (D i) := measureReal_iUnion_fintype_le D
    _ ≤ ∑ _ : I, (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε))) :=
      Finset.sum_le_sum fun i _ => hOne i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem forest_cube_grid_rounding {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ l u : Fin (m+1),
      l.val / (m : ℝ) ≤ x ∧ x ≤ u.val / (m : ℝ) ∧
      |x - l.val / (m : ℝ)| ≤ 1/(m : ℝ) ∧ |x - u.val / (m : ℝ)| ≤ 1/(m : ℝ) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let y := x*(m:ℝ)
  have hy₀ : 0 ≤ y := mul_nonneg hx.1 hmR.le
  have hy₁ : y ≤ m := mul_le_of_le_one_left hmR.le hx.2
  let l : Fin (m+1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hy₁)⟩
  let u : Fin (m+1) := ⟨⌈y⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr hy₁)⟩
  have hlo : (l.val : ℝ)/(m : ℝ) ≤ x :=
    (div_le_iff₀ hmR).2 (Nat.floor_le hy₀)
  have hhi : x ≤ (u.val : ℝ)/(m : ℝ) :=
    (le_div_iff₀ hmR).2 (Nat.le_ceil y)
  refine ⟨l,u,hlo,hhi,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    apply (le_div_iff₀ hmR).2
    rw [sub_mul,div_mul_cancel₀ _ hmR.ne']
    have hp : y < (⌊y⌋₊ : ℝ)+1 := Nat.lt_floor_add_one y
    change y - (⌊y⌋₊ : ℝ) ≤ 1
    linarith only [hp]
  · rw [abs_of_nonpos (sub_nonpos.mpr hhi),neg_sub]
    apply (le_div_iff₀ hmR).2
    rw [sub_mul,div_mul_cancel₀ _ hmR.ne']
    have hp : (⌈y⌉₊ : ℝ) < y+1 := Nat.ceil_lt_add_one hy₀
    change (⌈y⌉₊ : ℝ) - y ≤ 1
    linarith only [hp]


def forestGridPoint {d m : ℕ} (u : Fin d → Fin (m+1)) (i : Fin d) : ℝ :=
  (u i).val/(m:ℝ)

private theorem forestGridPoint_mem_cube {d m : ℕ} (hm : 0 < m)
    (u : Fin d → Fin (m+1)) (i : Fin d) : forestGridPoint u i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold forestGridPoint; positivity, (div_le_one (Nat.cast_pos.mpr hm)).2 ?_⟩
  exact_mod_cast Nat.le_of_lt_succ (u i).isLt

/-- ECON Result (29.17). Outward rounding gives a grid bracket even when an
axis is degenerate or narrower than the mesh. -/
theorem forest_cube_box_outer_grid_bracket {d m : ℕ} (hm : 0 < m)
    (a b : Fin d → ℝ) (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∃ al bu : Fin d → Fin (m+1),
      let outer := Icc (forestGridPoint al) (forestGridPoint bu)
      Icc a b ⊆ outer ∧
      |(volume : Measure (Fin d → ℝ)).real (Icc a b) - volume.real outer| ≤ 2*(d:ℝ)/(m:ℝ) := by
  choose al au hAl hAu hAlErr hAuErr using fun i => forest_cube_grid_rounding hm (ha i)
  choose bl bu hBl hBu hBlErr hBuErr using fun i => forest_cube_grid_rounding hm (hb i)
  have hOuter (i : Fin d) : forestGridPoint al i ≤ forestGridPoint bu i :=
    (hAl i).trans ((hab i).trans (hBu i))
  refine ⟨al, bu, ?_, ?_⟩
  · intro z hz
    exact ⟨fun i => (hAl i).trans (hz.1 i), fun i => (hz.2 i).trans (hBu i)⟩
  · simpa only [mul_one_div] using
      forest_box_measureReal_abs_sub_le_of_mesh a b (forestGridPoint al) (forestGridPoint bu)
        ha hb (forestGridPoint_mem_cube hm al) (forestGridPoint_mem_cube hm bu) hab hOuter hAlErr hBuErr

/-- The finite family contains both open and closed versions of every grid
rectangle, so branch-boundary conventions in adaptive boxes need no measurability. -/
abbrev ForestGridIndex (d m : ℕ) := Bool × (Fin d → Fin (m+1)) × (Fin d → Fin (m+1))

/-- The family of open and closed grid rectangles used to bracket a tree node. -/
def forestGridBox {d m : ℕ} (u : ForestGridIndex d m) : Set (Fin d → ℝ) :=
  if u.1 then Set.pi univ (fun i => Ioo (forestGridPoint u.2.1 i) (forestGridPoint u.2.2 i))
  else Icc (forestGridPoint u.2.1) (forestGridPoint u.2.2)

private theorem forestGridBox_measurableSet {d m : ℕ} (u : ForestGridIndex d m) :
    MeasurableSet (forestGridBox u) := by
  obtain ⟨b,l,r⟩ := u
  cases b
  · exact measurableSet_Icc
  · exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)

private theorem forestGridBox_subset_cube {d m : ℕ} (hm : 0 < m) (u : ForestGridIndex d m) :
    forestGridBox u ⊆ Icc (0 : Fin d → ℝ) 1 := by
  obtain ⟨b,l,r⟩ := u
  cases b
  · intro z hz
    exact ⟨fun i => (forestGridPoint_mem_cube hm l i).1.trans (hz.1 i),
      fun i => (hz.2 i).trans (forestGridPoint_mem_cube hm r i).2⟩
  · intro z hz
    exact ⟨fun i => (forestGridPoint_mem_cube hm l i).1.trans (hz i (mem_univ i)).1.le,
      fun i => (hz i (mem_univ i)).2.le.trans (forestGridPoint_mem_cube hm r i).2⟩

/-- Count visits to a set in a finite sample. -/
def forestOccupancyCount {J E : Type*} (s : Finset J) (X : J → E) (B : Set E) : ℝ :=
  ∑ j ∈ s, B.indicator (fun _ => (1 : ℝ)) (X j)

private theorem forestOccupancyCount_mono {J E : Type*}
    (s : Finset J) (X : J → E) {A B : Set E} (hAB : A ⊆ B) :
    forestOccupancyCount s X A ≤ forestOccupancyCount s X B := by
  classical
  apply Finset.sum_le_sum
  intro j _
  by_cases hA : X j ∈ A
  · simp [hA, hAB hA]
  · by_cases hB : X j ∈ B <;> simp [hA, hB]

/-- Bad grid occupancy includes upper deviations for arbitrarily small boxes
and lower deviations for boxes above the cutoff. -/
def ForestGridBad {J : Type*} {d m : ℕ}
    (s : Finset J) (X : J → Fin d → ℝ) (p₀ ε : ℝ) : Prop :=
  let N := (s.card : ℝ)
  ∃ u : ForestGridIndex d m,
    let p := (volume : Measure (Fin d → ℝ)).real (forestGridBox u)
    let K := forestOccupancyCount s X (forestGridBox u)
    (p₀ ≤ p ∧ K ≤ (1-ε)*N*p) ∨ (1+ε)*N*max p p₀ ≤ K

/-- ECON Result (29.17). The bad event for the fixed grid is measurable. -/
theorem forest_measurableSet_gridBad {Ω J : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (X : J → Ω → Fin d → ℝ) (hXm : ∀ j, Measurable (X j))
    (s : Finset J) (p₀ ε : ℝ) :
    MeasurableSet {ω | ForestGridBad (m := m) s (fun j => X j ω) p₀ ε} := by
  let K (u : ForestGridIndex d m) (ω : Ω) := forestOccupancyCount s (fun j => X j ω) (forestGridBox u)
  let p (u : ForestGridIndex d m) := (volume : Measure (Fin d → ℝ)).real (forestGridBox u)
  let N : ℝ := s.card
  have hK (u : ForestGridIndex d m) : Measurable (K u) :=
    Finset.measurable_sum s fun j _ =>
      (measurable_const.indicator (forestGridBox_measurableSet u)).comp (hXm j)
  rw [show {ω | ForestGridBad (m := m) s (fun j => X j ω) p₀ ε} =
      ⋃ u : ForestGridIndex d m,
        ({ω | p₀ ≤ p u} ∩ {ω | K u ω ≤ (1-ε)*N*p u}) ∪
          {ω | (1+ε)*N*max (p u) p₀ ≤ K u ω} by ext ω; simp [ForestGridBad, K, p, N]]
  apply MeasurableSet.iUnion
  intro u
  exact ((MeasurableSet.const (p₀ ≤ p u)).inter
      (measurableSet_le (hK u) measurable_const)).union
    (measurableSet_le measurable_const (hK u))

/-- ECON Result (29.17). Independent uniform cube observations satisfy the
capped occupation law on the full grid with an explicit finite-size bound. -/
theorem forest_cube_grid_bad_probability {Ω J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} (hm : 0 < m)
    (X : J → Ω → Fin d → ℝ) (hX : iIndepFun X μ) (hXm : ∀ j, Measurable (X j))
    (hLaw : ∀ j, Measure.map (X j) μ = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (s : Finset J) {p₀ ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let N := (s.card : ℝ)
    let rate (c : ℝ) := c * log c - c + 1
    μ.real {ω | ForestGridBad (m := m) s (fun j => X j ω) p₀ ε} ≤
      (Fintype.card (ForestGridIndex d m) : ℝ) *
        (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε))) := by
  intro N rate
  let B := @forestGridBox d m
  let p (u : ForestGridIndex d m) := (volume : Measure (Fin d → ℝ)).real (B u)
  have hp (u : ForestGridIndex d m) (j : J) : μ.real (X j ⁻¹' B u) = p u := by
    simp only [measureReal_def, p]
    rw [← Measure.map_apply (hXm j) (forestGridBox_measurableSet u), hLaw j,
      Measure.restrict_apply (forestGridBox_measurableSet u),
      inter_eq_left.mpr (forestGridBox_subset_cube hm u)]
  exact forest_finite_family_capped_occupancy X hX hXm s B forestGridBox_measurableSet p hp hε


/-- The componentwise open rectangle inside the closed cube rectangle. -/
def forestOpenBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi univ (fun i => Ioo (a i) (b i))

/-- A cube rectangle has volume at most the width of any one of its sides. -/
theorem forest_cube_box_volume_le_width {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ Icc (0 : Fin d → ℝ) 1) (hb : b ∈ Icc (0 : Fin d → ℝ) 1)
    (hab : a ≤ b) (i : Fin d) :
    (volume : Measure (Fin d → ℝ)).real (Icc a b) ≤ b i - a i := by
  classical
  rw [measureReal_def, Real.volume_Icc_pi_toReal hab,
    ← Finset.mul_prod_erase Finset.univ (fun j => b j - a j) (Finset.mem_univ i)]
  have hProduct : (∏ j ∈ Finset.univ.erase i, (b j - a j)) ≤ 1 := by
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (hab j))
          (fun j _ => by linarith only [(show b j ≤ 1 from hb.2 j), (show 0 ≤ a j from ha.1 j)])
      _ = 1 := by simp
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hab i)) hProduct

/-- ECON Result (29.17). A good grid controls every rectangle sandwiched between
its componentwise open interior and closed envelope, even when the rectangle
is chosen from the observed data. Large rectangles receive a lower bound and
all rectangles receive a capped upper bound. -/
theorem forest_cube_good_grid_occupancy {J : Type*} {d m : ℕ} (hm : 0 < m)
    (s : Finset J) (X : J → Fin d → ℝ) {p₀ ε : ℝ}
    (hp₀ : 0 < p₀) (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hGood : ¬ ForestGridBad (m := m) s X p₀ ε)
    {a b : Fin d → ℝ} (ha : a ∈ Icc (0 : Fin d → ℝ) 1)
    (hb : b ∈ Icc (0 : Fin d → ℝ) 1) (hab : a ≤ b)
    (C : Set (Fin d → ℝ)) (hInner : forestOpenBox a b ⊆ C) (hOuter : C ⊆ Icc a b) :
    let N := (s.card : ℝ)
    let p := (volume : Measure (Fin d → ℝ)).real (Icc a b)
    let Δ := 2*(d:ℝ)/(m:ℝ)
    let K := forestOccupancyCount s X C
    K ≤ (1+ε)*N*max (p+Δ) p₀ ∧
      (p₀+Δ ≤ p → (1-ε)*N*(p-Δ) ≤ K) := by
  classical
  intro N p Δ K
  let vol := (volume : Measure (Fin d → ℝ)).real
  have hE (u : ForestGridIndex d m) :
      forestOccupancyCount s X (forestGridBox u) ≤ (1+ε)*N*max (vol (forestGridBox u)) p₀ ∧
      (p₀ ≤ vol (forestGridBox u) → (1-ε)*N*vol (forestGridBox u) ≤
        forestOccupancyCount s X (forestGridBox u)) := by
    constructor
    · exact (lt_of_not_ge (fun h => hGood ⟨u, Or.inr h⟩)).le
    · exact fun hu => (lt_of_not_ge (fun h => hGood ⟨u, Or.inl ⟨hu, h⟩⟩)).le
  have ha' (i : Fin d) : a i ∈ Icc (0 : ℝ) 1 := ⟨ha.1 i, ha.2 i⟩
  have hb' (i : Fin d) : b i ∈ Icc (0 : ℝ) 1 := ⟨hb.1 i, hb.2 i⟩
  obtain ⟨al,bu,hOB,hOerr⟩ := forest_cube_box_outer_grid_bracket hm a b ha' hb' hab
  let o : ForestGridIndex d m := (false, al, bu)
  have hoc : C ⊆ forestGridBox o := hOuter.trans hOB
  have hop : vol (forestGridBox o) ≤ p+Δ := by
    have h := (abs_le.mp hOerr).1
    change -Δ ≤ p - vol (forestGridBox o) at h
    linarith only [h]
  have hUp := (forestOccupancyCount_mono s X hoc).trans (hE o).1
  have hmul : 0 ≤ (1+ε)*N := mul_nonneg
    (by linarith only [hε.1]) (Nat.cast_nonneg _)
  refine ⟨hUp.trans (mul_le_mul_of_nonneg_left (max_le_max hop le_rfl) hmul), ?_⟩
  intro hLarge
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hWidth (i : Fin d) : 2/(m:ℝ) ≤ b i - a i :=
    hMesh.trans (((le_add_of_nonneg_right hΔ).trans hLarge).trans
      (forest_cube_box_volume_le_width ha hb hab i))
  obtain ⟨al',au',bl',bu',hIB,_,hIerr,_⟩ :=
    forest_cube_box_finite_grid_bracket hm a b ha' hb' hWidth
  let a' := forestGridPoint au'
  let b' := forestGridPoint bl'
  have hlp : p-Δ ≤ vol (Icc a' b') := by
    have h := (abs_le.mp hIerr).2
    change p - vol (Icc a' b') ≤ Δ at h
    linarith only [h]
  have hp₀i : p₀ ≤ vol (Icc a' b') := (le_sub_iff_add_le.mpr hLarge).trans hlp
  have hpos := hp₀.trans_le hp₀i
  have hab' : a' ≤ b' := by
    by_contra hn
    have he : Icc a' b' = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun z hz => hn (hz.1.trans hz.2))
    simp only [he, measureReal_empty, lt_irrefl, vol] at hpos
  have hae := hIB (show a' ∈ Icc a' b' from ⟨le_rfl, hab'⟩)
  have hbe := hIB (show b' ∈ Icc a' b' from ⟨hab', le_rfl⟩)
  let i : ForestGridIndex d m := (true, au', bl')
  have hIC : forestGridBox i ⊆ C := by
    apply subset_trans _ hInner
    intro z hz j _
    have hj : z j ∈ Ioo (a' j) (b' j) := hz j (mem_univ j)
    exact ⟨(hae.1 j).trans_lt hj.1, hj.2.trans_le (hbe.2 j)⟩
  have hVol : vol (forestGridBox i) = vol (Icc a' b') := by
    change (volume (Set.pi univ (fun j => Ioo (a' j) (b' j)))).toReal =
      (volume (Icc a' b')).toReal
    rw [Real.volume_pi_Ioo, Real.volume_Icc_pi]
  have hh : 0 ≤ (1-ε)*N :=
    mul_nonneg (sub_nonneg.mpr hε.2.le) (Nat.cast_nonneg _)
  calc
    _ ≤ (1-ε)*N*vol (Icc a' b') := mul_le_mul_of_nonneg_left hlp hh
    _ ≤ forestOccupancyCount s X (forestGridBox i) := hVol ▸ (hE i).2 (hVol.symm ▸ hp₀i)
    _ ≤ _ := forestOccupancyCount_mono s X hIC


/-- The real-valued count agrees with the cardinality of the filtered index set. -/
theorem forestOccupancyCount_eq_card_filter {J E : Type*}
    (s : Finset J) (X : J → E) (B : Set E) :
    forestOccupancyCount s X B = ((s.filter fun j => X j ∈ B).card : ℝ) := by
  classical
  simp [forestOccupancyCount, Set.indicator_apply, Finset.sum_boole]

/-- ECON Result (29.17). A rectangle with enough observations lies above the
population cutoff. Its empirical count and population volume then have
two-sided multiplicative control. -/
theorem forest_cube_good_grid_occupancy_relative {J : Type*} {d m : ℕ} (hm : 0 < m)
    (s : Finset J) (X : J → Fin d → ℝ) {p₀ ε : ℝ}
    (hp₀ : 0 < p₀) (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hDelta : 2*(d:ℝ)/(m:ℝ) ≤ ε*p₀) (hGood : ¬ ForestGridBad (m := m) s X p₀ ε)
    {a b : Fin d → ℝ} (ha : a ∈ Icc (0 : Fin d → ℝ) 1)
    (hb : b ∈ Icc (0 : Fin d → ℝ) 1) (hab : a ≤ b)
    (C : Set (Fin d → ℝ)) (hInner : forestOpenBox a b ⊆ C) (hOuter : C ⊆ Icc a b)
    (hLarge : (1+ε)*(s.card:ℝ)*(p₀+2*(2*(d:ℝ)/(m:ℝ))) < forestOccupancyCount s X C) :
    let N := (s.card : ℝ)
    let p := (volume : Measure (Fin d → ℝ)).real (Icc a b)
    let K := forestOccupancyCount s X C
    0 < p ∧ (1-ε)^2*N*p ≤ K ∧ K ≤ (1+ε)^2*N*p := by
  intro N p K
  let Δ := 2*(d:ℝ)/(m:ℝ)
  have hD : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hOne : 0 ≤ 1+ε := by linarith only [hε.1]
  have hTwo : 0 ≤ 1-ε := sub_nonneg.mpr hε.2.le
  have hp := forest_cube_good_grid_occupancy hm s X hp₀ hMesh hε hGood ha hb hab C hInner hOuter
  change K ≤ (1+ε)*N*max (p+Δ) p₀ ∧ (p₀+Δ ≤ p → (1-ε)*N*(p-Δ) ≤ K) at hp
  change (1+ε)*N*(p₀+2*Δ) < K at hLarge
  have hpLarge : p₀+Δ ≤ p := by
    by_contra! h
    have hpCap : max (p+Δ) p₀ ≤ p₀+2*Δ := max_le (by linarith only [h]) (by linarith only [hD])
    exact hLarge.not_ge (hp.1.trans (mul_le_mul_of_nonneg_left hpCap (mul_nonneg hOne hN)))
  have hp₀' : p₀ ≤ p := (le_add_of_nonneg_right hD).trans hpLarge
  have hErr : Δ ≤ ε*p := hDelta.trans (mul_le_mul_of_nonneg_left hp₀' hε.1.le)
  have hMaxCap : max (p+Δ) p₀ ≤ (1+ε)*p :=
    max_le (by linarith only [hErr]) (hp₀'.trans (by linarith only [hErr, hD]))
  refine ⟨hp₀.trans_le hp₀', ?_, ?_⟩
  · calc
      _ = (1-ε)*N*((1-ε)*p) := by ring
      _ ≤ (1-ε)*N*(p-Δ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hErr]) (mul_nonneg hTwo hN)
      _ ≤ K := hp.2 hpLarge
  · calc
      _ ≤ (1+ε)*N*max (p+Δ) p₀ := hp.1
      _ ≤ (1+ε)*N*((1+ε)*p) := mul_le_mul_of_nonneg_left hMaxCap (mul_nonneg hOne hN)
      _ = _ := by ring

end Hansen_METRICS.Ch29
