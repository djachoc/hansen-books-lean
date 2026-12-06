import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.PosDef
import StatLean.AsymptoticStatistics.ForMathlib.MultivariateGaussianWeakLimit

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix AsymptoticStatistics
open scoped Topology Matrix

namespace Hansen_METRICS.Ch12

private theorem measurableSet_linearIndependent_fin (k ℓ : ℕ) :
    MeasurableSet {v : Fin k → (Fin ℓ → ℝ) | LinearIndependent ℝ v} :=
  isOpen_setOfPred_linearIndependent.measurableSet

private theorem ae_const_not_mem_span_fin {k ℓ : ℕ} (h : k < ℓ)
    (v : Fin k → (Fin ℓ → ℝ)) :
    ∀ᵐ x ∂(volume : Measure (Fin ℓ → ℝ)), x ∉ Submodule.span ℝ (range v) := by
  have hK : Submodule.span ℝ (range v) ≠ ⊤ := by
    intro htop
    have hh := finrank_le_of_span_eq_top htop
    simp at hh
    omega
  apply ae_iff.mpr
  have hEq : {x : Fin ℓ → ℝ | ¬ x ∉ Submodule.span ℝ (range v)} =
      ((Submodule.span ℝ (range v)) : Set (Fin ℓ → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
    rfl
  rw [hEq]
  exact Measure.addHaar_submodule (volume : Measure (Fin ℓ → ℝ)) _ hK

private theorem ae_prod_cons_linearIndependent {k ℓ : ℕ}
    (h : k < ℓ)
    (hTail : ∀ᵐ v ∂(volume : Measure (Fin k → (Fin ℓ → ℝ))), LinearIndependent ℝ v) :
    ∀ᵐ a ∂((volume : Measure (Fin ℓ → ℝ)).prod
      (volume : Measure (Fin k → (Fin ℓ → ℝ)))), LinearIndependent ℝ (Fin.cons a.1 a.2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin ℓ → ℝ) (0 : Fin (k+1))
  have hEq (a : (Fin ℓ → ℝ) × (Fin k → (Fin ℓ → ℝ))) : e.symm a = Fin.cons a.1 a.2 := by
    rw [show e.symm a = Fin.insertNth (0 : Fin (k+1)) a.1 a.2 from rfl, Fin.insertNth_zero']
  have hm : MeasurableSet {a : (Fin ℓ → ℝ) × (Fin k → (Fin ℓ → ℝ)) |
      LinearIndependent ℝ (Fin.cons a.1 a.2)} := by
    have heqSet : {a : (Fin ℓ → ℝ) × (Fin k → (Fin ℓ → ℝ)) |
        LinearIndependent ℝ (Fin.cons a.1 a.2)} =
        e.symm ⁻¹' {v | LinearIndependent ℝ v} := by
      ext a
      change LinearIndependent ℝ (Fin.cons a.1 a.2) ↔ LinearIndependent ℝ (e.symm a)
      rw [hEq]
    rw [heqSet]
    exact e.symm.measurable (measurableSet_linearIndependent_fin (k+1) ℓ)
  apply (Measure.ae_prod_iff_ae_ae hm).2
  apply (Measure.ae_ae_comm hm).2
  filter_upwards [hTail] with v hv
  filter_upwards [ae_const_not_mem_span_fin h v] with x hx
  exact linearIndependent_finCons.mpr ⟨hv, hx⟩

/-- Lebesgue-a.e. family of k vectors in ℝˡ is linearly independent for k≤l. -/
theorem ae_linearIndependent_volume_fin {k ℓ : ℕ} (h : k ≤ ℓ) :
    ∀ᵐ v ∂(volume : Measure (Fin k → (Fin ℓ → ℝ))), LinearIndependent ℝ v := by
  induction k with
  | zero => exact ae_of_all _ fun _ => linearIndependent_empty_type
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Fin ℓ → ℝ) (0 : Fin (k+1))
    have hMap : MeasurePreserving e (volume : Measure (Fin (k+1) → (Fin ℓ → ℝ)))
        ((volume : Measure (Fin ℓ → ℝ)).prod (volume : Measure (Fin k → (Fin ℓ → ℝ)))) :=
      volume_preserving_piFinSuccAbove _ _
    have hP := ae_prod_cons_linearIndependent (show k < ℓ by omega) (ih (by omega : k ≤ ℓ))
    have hm : MeasurableSet {a : (Fin ℓ → ℝ) × (Fin k → (Fin ℓ → ℝ)) |
        LinearIndependent ℝ (e.symm a)} :=
      e.symm.measurable (measurableSet_linearIndependent_fin (k+1) ℓ)
    have hF : ∀ᵐ a ∂(volume : Measure (Fin (k+1) → (Fin ℓ → ℝ))).map e,
        LinearIndependent ℝ (e.symm a) := by
      rw [hMap.map_eq]
      filter_upwards [hP] with a ha
      simpa only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero'] using ha
    have hh := (ae_map_iff hMap.measurable.aemeasurable hm).mp hF
    simpa only [MeasurableEquiv.symm_apply_apply] using hh

/-- Dropping the first vector leaves an a.e. independent family when the
remaining family satisfies the dimension bound. -/
theorem ae_linearIndependent_volume_tail {k ℓ : ℕ} (h : k ≤ ℓ) :
    ∀ᵐ v ∂(volume : Measure (Fin (k+1) → (Fin ℓ → ℝ))), LinearIndependent ℝ (Fin.tail v) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Fin ℓ → ℝ) (0 : Fin (k+1))
  have hMap : MeasurePreserving e (volume : Measure (Fin (k+1) → (Fin ℓ → ℝ)))
      ((volume : Measure (Fin ℓ → ℝ)).prod (volume : Measure (Fin k → (Fin ℓ → ℝ)))) :=
    volume_preserving_piFinSuccAbove _ _
  have hm : MeasurableSet {a : (Fin ℓ → ℝ) × (Fin k → (Fin ℓ → ℝ)) | LinearIndependent ℝ a.2} :=
    measurable_snd (measurableSet_linearIndependent_fin k ℓ)
  have hF : ∀ᵐ a ∂(volume : Measure (Fin (k+1) → (Fin ℓ → ℝ))).map e, LinearIndependent ℝ a.2 := by
    rw [hMap.map_eq]
    exact (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun _ => ae_linearIndependent_volume_fin h)
  exact (ae_map_iff hMap.measurable.aemeasurable hm).mp hF

/-- The score's equation and instrument coordinates reassemble into a family of columns. -/
def weakIVColumnsEquiv (k ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (1 + k) × Fin ℓ) ≃L[ℝ] (Fin (k+1) → (Fin ℓ → ℝ)) :=
  let e : Fin (k+1) ≃ Fin (1+k) := finCongr (Nat.add_comm k 1)
  (show EuclideanSpace ℝ (Fin (1+k) × Fin ℓ) ≃ₗ[ℝ] (Fin (k+1) → (Fin ℓ → ℝ)) from
    { toFun := fun x j i => x.ofLp (e j, i)
      invFun := fun f => WithLp.toLp 2 (fun p => f (e.symm p.1) p.2)
      left_inv := fun x => by apply PiLp.ext; intro ⟨j,i⟩; simp
      right_inv := fun f => by funext j i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

/-- ECON Theorem 12.18. The shifted Gaussian column law is
absolutely continuous with respect to product Lebesgue measure. -/
theorem weakIVGaussianColumns_absolutelyContinuous {k ℓ : ℕ}
    {S : Matrix (Fin (1+k) × Fin ℓ) (Fin (1+k) × Fin ℓ) ℝ} (hS : S.PosDef)
    (D : Fin (k+1) → Fin ℓ → ℝ) :
    ((multivariateGaussian 0 S).map (fun x => D + weakIVColumnsEquiv k ℓ x)).AbsolutelyContinuous
      volume := by
  let e := weakIVColumnsEquiv k ℓ
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin (1+k) × Fin ℓ))).map e
  have hHaar : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have hVol : ν.AbsolutelyContinuous (volume : Measure (Fin (k+1) → (Fin ℓ → ℝ))) := by
    let _ : ν.IsAddHaarMeasure := hHaar
    have hTarget : (volume : Measure (Fin (k+1) → (Fin ℓ → ℝ))).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin (k+1) => (volume : Measure (Fin ℓ → ℝ)))
    have : SigmaFinite ν := Measure.IsAddHaarMeasure.sigmaFinite ν
    exact Measure.absolutelyContinuous_isAddHaarMeasure ν _
  have hA := (multivariateGaussian_absolutelyContinuous_volume_of_posDef hS).map e.continuous.measurable
  have hAc : ((multivariateGaussian 0 S).map e).AbsolutelyContinuous volume := hA.trans hVol
  have hAdd := measurePreserving_add_left (volume : Measure (Fin (k+1) → Fin ℓ → ℝ)) D
  change ((multivariateGaussian 0 S).map ((D + ·) ∘ e)).AbsolutelyContinuous volume
  rw [← Measure.map_map hAdd.measurable e.continuous.measurable, ← hAdd.map_eq]
  exact hAc.map hAdd.measurable

/-- ECON Theorem 12.18. A shifted nondegenerate Gaussian reduced-form matrix
has almost surely independent regressor columns under the order condition. -/
theorem ae_linearIndependent_weakIVGaussian_tail {k ℓ : ℕ} (h : k ≤ ℓ)
    {S : Matrix (Fin (1+k) × Fin ℓ) (Fin (1+k) × Fin ℓ) ℝ} (hS : S.PosDef)
    (D : Fin (k+1) → Fin ℓ → ℝ) :
    ∀ᵐ x ∂(multivariateGaussian 0 S),
      LinearIndependent ℝ (Fin.tail (D + weakIVColumnsEquiv k ℓ x)) := by
  have hTail : Measurable (Fin.tail : (Fin (k+1) → (Fin ℓ → ℝ)) → (Fin k → (Fin ℓ → ℝ))) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ
  have hTailMeas : MeasurableSet {v : Fin (k+1) → (Fin ℓ → ℝ) |
      LinearIndependent ℝ (Fin.tail v)} := hTail (measurableSet_linearIndependent_fin k ℓ)
  have hm : Measurable (fun x => D + weakIVColumnsEquiv k ℓ x) :=
    measurable_const.add (weakIVColumnsEquiv k ℓ).continuous.measurable
  exact (ae_map_iff hm.aemeasurable hTailMeas).1
    ((weakIVGaussianColumns_absolutelyContinuous hS D).ae_le (ae_linearIndependent_volume_tail h))

end Hansen_METRICS.Ch12
