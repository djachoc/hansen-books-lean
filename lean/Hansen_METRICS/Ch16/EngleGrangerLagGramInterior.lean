import Hansen_METRICS.Ch16.EngleGrangerScalarLagGram
import Hansen_METRICS.Ch16.ADFLagMoments
import Hansen_METRICS.Ch16.EngleGrangerGramBoundaryRows

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The padded rows lying outside the finite augmented-regression window. -/
def engleGrangerLagBoundary (n q : ℕ) : Finset (Fin (n+q)) :=
  Finset.univ.filter fun i => i.val < q ∨ n ≤ i.val

theorem engleGranger_lag_boundary_card_le (n q : ℕ) :
    (engleGrangerLagBoundary n q).card ≤ 2*q := by
  let front : Fin q ↪ Fin (n+q) := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (congrArg (@Fin.val (n+q)) h)⟩
  let back : Fin q ↪ Fin (n+q) := ⟨fun i => ⟨n+i.val,by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hSub : engleGrangerLagBoundary n q ⊆
      Finset.univ.map front ∪ Finset.univ.map back := by
    intro i hi
    simp only [engleGrangerLagBoundary,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    apply Finset.mem_union.mpr
    rcases hi with hfront | hback
    · exact Or.inl (Finset.mem_map.mpr ⟨⟨i.val,hfront⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    · have hi' := i.isLt
      refine Or.inr (Finset.mem_map.mpr ⟨⟨i.val-n,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩)
      change n+(i.val-n) = i.val
      omega
  refine (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans ?_)
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin,two_mul,le_rfl]

/-- ECON Theorem 16.20. The interior padded Gram is the actual ADF
lag design Gram for the same finite observations. -/
theorem engleGranger_interior_gram_eq_adf {n q : ℕ} (u y : ℤ → ℝ)
    (hΔ : ∀ t : ℤ, y t - y (t-1) = u t) :
    let X := engleGrangerPaddedLagMatrix (engleGrangerPadSample u n) n q
    let Z : Matrix (Fin (n+q)) (Fin q) ℝ :=
      fun i j => if i ∈ engleGrangerLagBoundary n q then 0 else X i j
    Zᵀ * Z = (adfLagMatrix q (n-q) y)ᵀ * adfLagMatrix q (n-q) y := by
  intro X Z
  ext j k
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  let e : Fin (n-q) ↪ Fin (n+q) := ⟨fun i => ⟨q+i.val,by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hRet (i : Fin (n+q)) : i ∉ engleGrangerLagBoundary n q ↔ i ∈ Finset.univ.map e := by
    simp only [engleGrangerLagBoundary,Finset.mem_filter,Finset.mem_univ,true_and,not_or,
      not_lt,not_le,Finset.mem_map,true_and]
    constructor
    · intro ⟨hl,hu⟩
      exact ⟨⟨i.val-q,by omega⟩,Fin.ext (by change q+(i.val-q) = i.val; omega)⟩
    · rintro ⟨v,rfl⟩
      have hv := v.isLt
      change q ≤ q+v.val ∧ q+v.val < n
      omega
  have hZ : (∑ i : Fin (n+q), Z i j * Z i k) = ∑ i ∈ Finset.univ.map e, X i j * X i k := by
    calc
      _ = ∑ i ∈ Finset.univ.map e, Z i j * Z i k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hh : i ∈ engleGrangerLagBoundary n q := not_not.mp ((hRet i).not.mpr hi)
        simp only [Z,ite_eq_left hh,mul_zero]
      _ = _ := Finset.sum_congr rfl fun i hi => by
        simp only [Z,ite_eq_right ((hRet i).mpr hi)]
  rw [hZ,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hOne (l : Fin q) : X (e i) l = adfLagMatrix q (n-q) y i l := by
    have hi := i.isLt
    have hl := l.isLt
    have hs : 0 ≤ ((q+i.val:ℕ):ℤ)-l.val ∧ ((q+i.val:ℕ):ℤ)-l.val < n := by omega
    change engleGrangerPadSample u n (((q+i.val:ℕ):ℤ)-l.val) = _
    have he : ((q+i.val:ℕ):ℤ)-l.val = (i.val:ℤ)+q-l.val := by push_cast; ring
    rw [engleGrangerPadSample,ite_eq_left hs,he]
    simp only [adfLagMatrix,Nat.cast_add,Nat.cast_one]
    rw [show (i.val:ℤ)+(q:ℤ)+1-(l.val+1:ℤ) = (i.val:ℤ)+(q:ℤ)-l.val by omega]
    exact (hΔ ((i.val:ℤ)+q-l.val)).symm
  rw [hOne,hOne]

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The actual interior ADF lag Gram for a scalar
stationary increment mark has the population Toeplitz limit. This uses
the theorem's original strong mixing, marginal r > 2 and q³/n conditions. -/
theorem engleGranger_scalar_adf_lag_gram_consistent {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) (hS : Ch14.StrictlyStationary P Y)
    {r : ℝ} (hr : 2 < r)
    (hMix : Summable (fun h : ℕ => (Ch14.alphaMix P Y h)^(1-2/r)))
    {f : E → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (Y 0 ω)) (ENNReal.ofReal r) P)
    (h0 : (∫ ω, f (Y 0 ω) ∂P) = 0)
    (Z : ℤ → Ω → ℝ) (hΔ : ∀ t : ℤ, ∀ᵐ ω ∂P, Z t ω - Z (t-1) ω = f (Y t ω))
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) :
    let X (t : ℤ) (ω : Ω) := f (Y t ω)
    let Γ (h : ℕ) := ∫ ω, X 0 ω * X h ω ∂P
    let G (n : ℕ) : Matrix (Fin (q n)) (Fin (q n)) ℝ := fun i j =>
      Γ ((i.val:ℤ)-j.val).natAbs
    TendstoInMeasure P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (fun t => Z t ω)
      ‖(n:ℝ)⁻¹ • (Aᵀ * A) - G n‖) atTop (fun _ => 0) := by
  intro X Γ G
  let A (n : ℕ) (ω : Ω) :=
    engleGrangerPaddedLagMatrix (engleGrangerPadSample (fun t => X t ω) n) n (q n)
  let s (n : ℕ) := engleGrangerLagBoundary n (q n)
  let B (n : ℕ) (ω : Ω) : Matrix (Fin (n+q n)) (Fin (q n)) ℝ :=
    fun i j => if i ∈ s n then 0 else A n ω i j
  let C := ∫ ω, (X 0 ω)^2 ∂P
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hp2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hX (t : ℤ) : MemLp (X t) 2 P ∧ (∫ ω, (X t ω)^2 ∂P) = C := by
    have his := (Ch14.strictlyStationary_identDistrib hY hS t).comp hf
    exact ⟨(his.memLp_iff.mpr hF).mono_exponent hp2, (his.comp (measurable_id.pow_const 2)).integral_eq⟩
  have hAI (n : ℕ) (i : Fin (n+q n)) (j : Fin (q n)) :
      Integrable (fun ω => (A n ω i j)^2) P ∧ (∫ ω, (A n ω i j)^2 ∂P) ≤ C := by
    let t : ℤ := (i.val:ℤ)-j.val
    by_cases ht : 0 ≤ t ∧ t < (n:ℤ)
    · have he (ω : Ω) : A n ω i j = X t ω :=
        ite_eq_left ht
      simp_rw [he]
      exact ⟨(hX t).1.integrable_sq,(hX t).2.le⟩
    · have he (ω : Ω) : A n ω i j = 0 := ite_eq_right ht
      simp_rw [he]
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),integral_zero] using ⟨integrable_const (μ := P) (0:ℝ),hC⟩
  have hCard (n : ℕ) : ((s n).card:ℝ) ≤ 2*(q n:ℝ) := by
    exact_mod_cast engleGranger_lag_boundary_card_le n (q n)
  have hq2 : Tendsto (fun n : ℕ => (q n:ℝ)^2/n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
      (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [hq.eventually_ge_atTop 1] with n hn
    have h1 : (1:ℝ) ≤ q n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (q n:ℝ))]
  have hBoundary := engleGranger_gram_remove_growing_boundary_tendsto (P := P)
    (fun n => n+q n) q A s hC hCard (fun n i j => (hAI n i j).1) (fun n i j => (hAI n i j).2) hq2
  have hFull := engleGranger_scalar_padded_lag_gram_consistent hY hS hr hMix hf hF h0 q hq hRate
  have hFull' : TendstoInMeasure P (fun (n : ℕ) ω => ‖(n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω) - G n‖)
      atTop (fun _ => 0) := by
    simp_rw [show ∀ (n:ℕ) ω, (n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω) =
        (fun i j => engleGrangerLagAverage X X n ((i.val:ℤ)-j.val).natAbs ω) from
      fun n ω => engleGranger_padded_lag_gram_eq_lag_average X n (q n) ω]
    exact hFull
  have hB : TendstoInMeasure P
      (fun (n:ℕ) ω => ‖(n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω - (B n ω)ᵀ * B n ω)‖) atTop (fun _ => 0) :=
    hBoundary
  have h := adf_tendstoInMeasure_zero_add hB hFull'
  refine adf_tendstoInMeasure_zero_of_abs_le h (Eventually.of_forall fun n => ?_)
  filter_upwards [ae_all_iff.mpr hΔ] with ω hω
  let E := (n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω - (B n ω)ᵀ * B n ω)
  let D := (n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω) - G n
  let F := (n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω) - G n
  have he : D - E = F := by
    dsimp only [D,E,F]
    rw [smul_sub]
    abel
  have hNorm := norm_sub_le D E
  rw [he,add_comm] at hNorm
  let W := adfLagMatrix (q n) (n-q n) (fun t => Z t ω)
  have hWB : (B n ω)ᵀ * B n ω = Wᵀ * W :=
    engleGranger_interior_gram_eq_adf (fun t => X t ω) (fun t => Z t ω) hω
  change |‖(n:ℝ)⁻¹ • (Wᵀ * W) - G n‖| ≤ |‖E‖+‖D‖|
  rw [← hWB,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (add_nonneg (norm_nonneg E) (norm_nonneg D))]
  exact hNorm

end Hansen_METRICS.Ch16
