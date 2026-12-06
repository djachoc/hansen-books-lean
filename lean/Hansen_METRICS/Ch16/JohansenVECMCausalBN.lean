import Hansen_METRICS.Ch16.GrangerFiniteVECM
import Hansen_METRICS.Ch16.GrangerCointegration
import Hansen_METRICS.Ch16.JohansenCausalBN
import Hansen_METRICS.Ch16.JohansenStationaryMoments
import Hansen_METRICS.Ch16.JohansenStationaryLagGram

/-! The causal Beveridge-Nelson state under the original stable VECM roots. -/

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_rotated_coefficient_sum_unit {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : ∀ j, p ≤ j → G j = 0)
    (hComplement : IsUnit (Apᵀ*(1-∑' j, G j)*Bp)) :
    let H := grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G
    IsUnit (∑ j ∈ range (p+2), H j) := by
  intro H
  have hGsum : Summable (fun j => ‖G j‖) := by
    apply summable_of_ne_finset_zero (s:=range p)
    intro j hj
    rw [hG j (not_lt.mp (mem_range.not.mp hj)),norm_zero]
  have he : (∑' j, H j) = ∑ j ∈ range (p+2), H j := by
    apply tsum_eq_sum
    intro j hj
    have hj' := not_lt.mp (mem_range.not.mp hj)
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k+2 := ⟨j-2,by omega⟩
    have hk : p ≤ k := by omega
    have hk' : p ≤ k+1 := by omega
    simp [H,grangerRotatedCoefficients,grangerDifferenceFactor,grangerCurrent,grangerDelay,
      hG k hk,hG (k+1) hk']
  rw [← he]
  change IsUnit (∑' j, grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G j)
  rw [granger_rotated_sum hGsum (grangerProjection B) (grangerProjection Bp) (A*Bᵀ)
    (granger_complement_resolution hr B Bp hB hBp hOB)]
  exact granger_rotated_at_one hr A B Ap Bp (1-∑' j,G j) hA hB hBp hOA hOB hComplement

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. The zero-intercept, finite-lag VECM admits a square-integrable causal
stationary rotated state with a measurable Beveridge-Nelson correction.
Its forward deviation from the observed state is summable in L². -/
theorem johansen_vecm_stationary_bn_state_with_coefficients {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (Y E : ℤ → TimeSeriesL2 P m) (e : VectorSeries Ω m)
    (hE : ∀ t, E t =ᵐ[P] e t) (hSE : StrictStationaryL2 E)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : ∀ j, p ≤ j → G j = 0)
    (hR : satisfiesVECM P Y E A B G 0)
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hComplement : IsUnit (Apᵀ*(1-∑' j,G j)*Bp)) :
    let H := grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
    let D := ∑ j ∈ range (p+2), H j
    ∃ (C : ℕ → Matrix (Fin m) (Fin m) ℝ) (S : ℤ → TimeSeriesL2 P m),
      Summable (fun j => ‖C j‖) ∧ C 0 = 1 ∧
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (C j) (E (t-j))) (S t)) ∧
      StrictStationaryL2 S ∧ Summable (fun n : ℕ => ‖V (n:ℤ)-S (n:ℤ)‖) ∧
      ∃ phi psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
        Measurable phi ∧ Measurable psi ∧
        MemLp (fun ω => phi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P ∧
        MemLp (fun ω => psi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P ∧
        (∀ t : ℤ, S t =ᵐ[P] fun ω => phi (fun j : ℕ => e (t-j) ω)) ∧
        (∀ t : ℤ, S t =ᵐ[P] fun ω =>
          Matrix.toEuclideanCLM (𝕜:=ℝ) D⁻¹ (e t ω) +
            psi (fun j : ℕ => e (t-j) ω) - psi (fun j : ℕ => e (t-1-j) ω)) := by
  intro H V D
  obtain ⟨C,S,hC,hInv,hRep,hStat,hRec,hErr⟩ :=
    granger_finite_vecm_causal_plus_transient_with_recurrence hr A B Ap Bp hA hB hBp hOA hOB
      Y E 0 hG hR hSE hRoot hComplement
  have hRep' (t : ℤ) : HasSum (fun j : ℕ => woldApply (C j) (E (t-j))) (S t) := by
    simpa only [granger_constant_zero,zero_add] using hRep t
  have hRec' (t : ℤ) : (∑ j ∈ range (p+2), woldApply (H j) (S (t-j))) = E t := by
    simpa only [granger_constant_zero,zero_add] using hRec t
  have hNorm (t : ℤ) : ‖E t‖ ≤ ‖E 0‖ :=
    le_of_eq (granger_stationary_norm E hSE t)
  obtain ⟨phi,hm,hPhi⟩ := granger_wold_causal_history_version C hC E S e hE hRep' hNorm
  have hD : IsUnit D :=
    johansen_rotated_coefficient_sum_unit hr A B Ap Bp hA hB hBp hOA hOB G hG hComplement
  obtain ⟨psi,hpsi,hPsi₂,hPsi⟩ := johansen_finite_bn_history H S E e hE phi hm hPhi hRec' hD
  have hC₀ : C 0 = 1 := johansen_rotated_inverse_current (grangerProjection B) (A*Bᵀ) G C hInv
  refine ⟨C,S,hC,hC₀,hRep',hStat,hErr,phi,psi,hm,hpsi,?_,hPsi₂,hPhi,hPsi⟩
  have hPhi₀ := (memLp_congr_ae (hPhi 0)).mp (Lp.memLp (S 0))
  simpa only [zero_sub] using hPhi₀

/-- ECON Theorem 16.22. The zero-intercept, finite-lag VECM admits a square-integrable causal
stationary rotated state with a measurable Beveridge-Nelson correction.
Its forward deviation from the observed state is summable in L². -/
theorem johansen_vecm_stationary_bn_state {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOA : Apᵀ*A = 0) (hOB : Bᵀ*Bp = 0)
    (Y E : ℤ → TimeSeriesL2 P m) (e : VectorSeries Ω m)
    (hE : ∀ t, E t =ᵐ[P] e t) (hSE : StrictStationaryL2 E)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : ∀ j, p ≤ j → G j = 0)
    (hR : satisfiesVECM P Y E A B G 0)
    (hRoot : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hComplement : IsUnit (Apᵀ*(1-∑' j,G j)*Bp)) :
    let H := grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
    let D := ∑ j ∈ range (p+2), H j
    ∃ S : ℤ → TimeSeriesL2 P m,
      StrictStationaryL2 S ∧ Summable (fun n : ℕ => ‖V (n:ℤ)-S (n:ℤ)‖) ∧
      ∃ phi psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
        Measurable phi ∧ Measurable psi ∧
        MemLp (fun ω => phi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P ∧
        MemLp (fun ω => psi (fun j : ℕ => e (-(j:ℤ)) ω)) 2 P ∧
        (∀ t : ℤ, S t =ᵐ[P] fun ω => phi (fun j : ℕ => e (t-j) ω)) ∧
        (∀ t : ℤ, S t =ᵐ[P] fun ω =>
          Matrix.toEuclideanCLM (𝕜:=ℝ) D⁻¹ (e t ω) +
            psi (fun j : ℕ => e (t-j) ω) - psi (fun j : ℕ => e (t-1-j) ω)) := by
  intro H V D
  obtain ⟨_,S,_,_,_,hStat,hErr,phi,psi,hm,hpsi,hPhi₂,hPsi₂,hPhi,hPsi⟩ :=
    johansen_vecm_stationary_bn_state_with_coefficients hr A B Ap Bp hA hB hBp hOA hOB
      Y E e hE hSE G hG hR hRoot hComplement
  exact ⟨S,hStat,hErr,phi,psi,hm,hpsi,hPhi₂,hPsi₂,hPhi,hPsi⟩

end Hansen_METRICS.Ch16
