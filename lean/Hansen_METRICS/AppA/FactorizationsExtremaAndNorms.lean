import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Appendix A Part B: Factorizations, Extrema of Quadratic Forms, Derivatives, Kronecker Products and Norms.

Formalization of the remaining results of Appendix A of Bruce E. Hansen's *Econometrics* (2022):
Jordan matrix decomposition (`Result A.13`), generalized eigenvalues and eigenvectors
(`Result A.14`, `Theorem A.5`), Rayleigh-Ritz, Ky Fan, Poincaré, and generalized extrema of
quadratic forms (`Result A.15`), Cholesky and QR decompositions (`Result A.17`), matrix calculus
and Jacobi's determinant derivative (`Theorem A.6`), Kronecker products and `vec` (`Theorem A.7`),
and Frobenius and spectral matrix norms (`Result A.23`).
-/

namespace Hansen_METRICS.AppA

noncomputable section

/-! ### Jordan Matrix Decomposition (`Result A.13`) -/

section JordanDecomposition

open scoped Matrix Polynomial
open Module

/-- ECON Result (A.13 Jordan matrix decomposition).
An `s × s` upper-triangular Jordan block over `ℂ` with eigenvalue `μ` on the main diagonal and
`1` on the superdiagonal (`i + 1 = j`), matching equation (A.7). -/
def jordanBlock (μ : ℂ) (s : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then μ else if i.1 + 1 = j.1 then 1 else 0

private lemma jordanBlock_isUpperTriangular (μ : ℂ) (s : ℕ) :
    (jordanBlock μ s).IsUpperTriangular := by
  intro i j hij
  change j.1 < i.1 at hij
  have h1 : i.1 ≠ j.1 := by omega
  have h2 : i.1 + 1 ≠ j.1 := by omega
  simp [jordanBlock, h1, h2]

private def mkBasisOfLiCard {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {v : ι → V}
    (hli : LinearIndependent ℂ v) (hcard : Fintype.card ι = finrank ℂ V) :
    Module.Basis ι ℂ V :=
  Module.Basis.mk hli <| by
    have htop : Submodule.span ℂ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, hcard])
    rw [htop]

private lemma mkBasisOfLiCard_apply {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {v : ι → V}
    (hli : LinearIndependent ℂ v) (hcard : Fintype.card ι = finrank ℂ V) (i : ι) :
    mkBasisOfLiCard hli hcard i = v i :=
  Module.Basis.mk_apply hli _ i

private def sigmaAddSize {B₁ B₂ : ℕ} (sz₁ : Fin B₁ → ℕ) (sz₂ : Fin B₂ → ℕ)
    (idx : Fin (B₁ + B₂)) : ℕ :=
  if h : idx.1 < B₁ then sz₁ ⟨idx.1, h⟩ else sz₂ ⟨idx.1 - B₁, by omega⟩

private def sigmaAddEquiv {B₁ B₂ : ℕ} (sz₁ : Fin B₁ → ℕ) (sz₂ : Fin B₂ → ℕ) :
    ((Σ r : Fin B₁, Fin (sz₁ r)) ⊕ (Σ t : Fin B₂, Fin (sz₂ t))) ≃
      (Σ idx : Fin (B₁ + B₂), Fin (sigmaAddSize sz₁ sz₂ idx)) where
  toFun
    | Sum.inl ⟨r, j⟩ =>
        ⟨⟨r.1, by omega⟩, ⟨j.1, by simp only [sigmaAddSize, r.2, ↓reduceDIte]; exact j.2⟩⟩
    | Sum.inr ⟨t, k⟩ =>
        ⟨⟨B₁ + t.1, by omega⟩, ⟨k.1, by
          have hnot : ¬ (B₁ + t.1 < B₁) := by omega
          simp only [sigmaAddSize, hnot, ↓reduceDIte]
          have hsub : (⟨B₁ + t.1 - B₁, by omega⟩ : Fin B₂) = t := by ext; dsimp; omega
          rw [hsub]; exact k.2⟩⟩
  invFun p :=
    if h : p.1.1 < B₁ then
      Sum.inl ⟨⟨p.1.1, h⟩, ⟨p.2.1, by
        have hp := p.2.2; simp only [sigmaAddSize, h, ↓reduceDIte] at hp; exact hp⟩⟩
    else
      Sum.inr ⟨⟨p.1.1 - B₁, by omega⟩, ⟨p.2.1, by
        have hp := p.2.2; simp only [sigmaAddSize, h, ↓reduceDIte] at hp; exact hp⟩⟩
  left_inv x := by
    rcases x with ⟨r, j⟩ | ⟨t, k⟩
    · simp only [r.2, ↓reduceDIte, Fin.eta]
    · have hnot : ¬ (B₁ + t.1 < B₁) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      refine Sigma.ext ?_ ?_
      · ext; dsimp; omega
      · refine (Fin.heq_ext_iff ?_).mpr rfl
        congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨idx, j⟩
    by_cases h : idx.1 < B₁
    · simp only [h, ↓reduceDIte, Fin.eta]
    · simp only [h, ↓reduceDIte]
      refine Sigma.ext ?_ ?_
      · ext; dsimp; omega
      · refine (Fin.heq_ext_iff ?_).mpr rfl
        congr 1; ext; dsimp; omega

private lemma exists_nilpotent_jordan_basis {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (N : Module.End ℂ W) (hN : IsNilpotent N) :
    ∃ (B : ℕ) (sz : Fin B → ℕ) (b : Module.Basis (Σ r : Fin B, Fin (sz r)) ℂ W),
      (∀ r, 0 < sz r) ∧
      ∀ r (j : Fin (sz r)),
        N (b ⟨r, j⟩) = if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ else 0 := by
  revert hN
  suffices ∀ n, finrank ℂ W = n → IsNilpotent N →
      ∃ (B : ℕ) (sz : Fin B → ℕ) (b : Module.Basis (Σ r : Fin B, Fin (sz r)) ℂ W),
        (∀ r, 0 < sz r) ∧
        ∀ r (j : Fin (sz r)),
          N (b ⟨r, j⟩) = if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ else 0 by
    exact this (finrank ℂ W) rfl
  intro n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro h_dim hNil
    rcases n with _ | m
    · let sz0 : Fin 0 → ℕ := Fin.elim0
      have hEmpty : IsEmpty (Σ r : Fin 0, Fin (sz0 r)) := ⟨fun p => Fin.elim0 p.1⟩
      have hli : LinearIndependent ℂ (fun _ : Σ r : Fin 0, Fin (sz0 r) => (0 : W)) :=
        linearIndependent_empty_type
      have hcard : Fintype.card (Σ r : Fin 0, Fin (sz0 r)) = finrank ℂ W := by
        rw [Fintype.card_eq_zero, h_dim]
      exact ⟨0, sz0, mkBasisOfLiCard hli hcard, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    · have hW_nontriv : Nontrivial W :=
        (Module.finrank_pos_iff (R := ℂ) (M := W)).mp (by omega)
      have hker_ne : LinearMap.ker N ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective N := LinearMap.ker_eq_bot.mp hbot
        obtain ⟨d, hd⟩ := hNil
        obtain ⟨x, hx⟩ := exists_ne (0 : W)
        have hd_inj : Function.Injective (⇑(N ^ d)) := by
          rw [Module.End.coe_pow]
          exact hinj.iterate d
        apply hx
        apply hd_inj
        rw [hd, LinearMap.zero_apply, map_zero]
      let K : Submodule ℂ W := LinearMap.ker N
      let R : Submodule ℂ W := LinearMap.range N
      have hK_pos : 0 < finrank ℂ K :=
        (Module.finrank_pos_iff (R := ℂ) (M := K)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
      have hRK_dim : finrank ℂ R + finrank ℂ K = finrank ℂ W :=
        LinearMap.finrank_range_add_finrank_ker N
      have hR_lt : finrank ℂ R < m + 1 := by omega
      have hNR : ∀ x ∈ R, N x ∈ R := fun x _ => LinearMap.mem_range_self N x
      let N_R : Module.End ℂ R := N.restrict hNR
      have hNR_nil : IsNilpotent N_R := by
        obtain ⟨d, hd⟩ := hNil
        refine ⟨d, ?_⟩
        ext ⟨x, hx⟩
        dsimp only [N_R]
        rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, Module.End.pow_restrict,
          LinearMap.restrict_apply, Subtype.coe_mk, hd, LinearMap.zero_apply]
      obtain ⟨B₀, sz₀, b₀, hpos₀, hchain₀⟩ := ih (finrank ℂ R) hR_lt N_R rfl hNR_nil
      have hchain₀_val : ∀ r (j : Fin (sz₀ r)),
          N (b₀ ⟨r, j⟩ : W) = if hj : 0 < j.1 then (b₀ ⟨r, ⟨j.1 - 1, by omega⟩⟩ : W) else 0 := by
        intro r j
        have h := congr_arg Subtype.val (hchain₀ r j)
        dsimp only [N_R] at h
        rw [LinearMap.restrict_apply, Subtype.coe_mk] at h
        rw [h]
        split_ifs <;> rfl
      let u₀ : Fin B₀ → K := fun r =>
        ⟨(b₀ ⟨r, ⟨0, hpos₀ r⟩⟩ : W), by rw [LinearMap.mem_ker, hchain₀_val]; simp⟩
      have hu₀_li : LinearIndependent ℂ u₀ := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcW : ∑ r : Fin B₀, c r • (b₀ ⟨r, ⟨0, hpos₀ r⟩⟩ : W) = 0 := by
          have := congr_arg Subtype.val hc
          simpa [u₀, AddSubmonoidClass.coe_finsetSum] using this
        have hcR : ∑ r : Fin B₀, c r • b₀ ⟨r, ⟨0, hpos₀ r⟩⟩ = 0 := by
          apply Subtype.ext
          simpa [AddSubmonoidClass.coe_finsetSum] using hcW
        let botEmb : Fin B₀ → Σ r : Fin B₀, Fin (sz₀ r) := fun r => ⟨r, ⟨0, hpos₀ r⟩⟩
        have hbot_inj : Function.Injective botEmb := fun r₁ r₂ h => (Sigma.mk.inj_iff.mp h).1
        exact Fintype.linearIndependent_iff.mp
          (b₀.linearIndependent.comp botEmb hbot_inj) c hcR
      have htop_mem : ∀ r : Fin B₀,
          ∃ w : W, N w = (b₀ ⟨r, ⟨sz₀ r - 1, Nat.sub_lt (hpos₀ r) Nat.zero_lt_one⟩⟩ : W) :=
        fun r => (b₀ ⟨r, ⟨sz₀ r - 1, Nat.sub_lt (hpos₀ r) Nat.zero_lt_one⟩⟩).2
      let w : Fin B₀ → W := fun r => Classical.choose (htop_mem r)
      have hw : ∀ r : Fin B₀,
          N (w r) = (b₀ ⟨r, ⟨sz₀ r - 1, Nat.sub_lt (hpos₀ r) Nat.zero_lt_one⟩⟩ : W) :=
        fun r => Classical.choose_spec (htop_mem r)
      let S₀ : Submodule ℂ K := Submodule.span ℂ (Set.range u₀)
      have hS₀_dim : finrank ℂ S₀ = B₀ := by
        rw [finrank_span_eq_card hu₀_li, Fintype.card_fin]
      obtain ⟨C_sub, hCompl⟩ := Submodule.exists_isCompl S₀
      let q : ℕ := finrank ℂ C_sub
      let bC : Module.Basis (Fin q) ℂ C_sub := Module.finBasis ℂ C_sub
      have hBq_eq_K : B₀ + q = finrank ℂ K := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₀ C_sub
        rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hS₀_dim]
          at hsup
        exact hsup.symm
      let sz₁ : Fin B₀ → ℕ := fun r => sz₀ r + 1
      let sz₂ : Fin q → ℕ := fun _ => 1
      let vecSum : ((Σ r : Fin B₀, Fin (sz₁ r)) ⊕ (Σ t : Fin q, Fin (sz₂ t))) → W
        | Sum.inl ⟨r, j⟩ =>
            if hj : j.1 < sz₀ r then (b₀ ⟨r, ⟨j.1, hj⟩⟩ : W) else w r
        | Sum.inr ⟨t, _⟩ => ((bC t : K) : W)
      have hN_inl_zero : ∀ r : Fin B₀, N (vecSum (Sum.inl ⟨r, ⟨0, by dsimp [sz₁]; omega⟩⟩)) = 0 := by
        intro r
        have hr0 : (0 : ℕ) < sz₀ r := hpos₀ r
        simp only [vecSum, hr0, ↓reduceDIte, hchain₀_val, lt_self_iff_false]
      have hN_inl_succ : ∀ (r : Fin B₀) (k : Fin (sz₀ r)),
          N (vecSum (Sum.inl ⟨r, k.succ⟩)) = (b₀ ⟨r, k⟩ : W) := by
        intro r k
        by_cases hk : k.1 + 1 < sz₀ r
        · have hv : vecSum (Sum.inl ⟨r, k.succ⟩) = (b₀ ⟨r, ⟨k.1 + 1, hk⟩⟩ : W) := by
            simp only [vecSum, Fin.val_succ, hk, ↓reduceDIte]
          rw [hv, hchain₀_val]
          have hpos1 : 0 < k.1 + 1 := Nat.succ_pos k.1
          simp only [hpos1, ↓reduceDIte]
          congr 2
        · have hk_eq : k.1 = sz₀ r - 1 := by omega
          have hv : vecSum (Sum.inl ⟨r, k.succ⟩) = w r := by
            simp only [vecSum, Fin.val_succ, hk, ↓reduceDIte]
          rw [hv, hw]
          have hk_fin : (⟨sz₀ r - 1, Nat.sub_lt (hpos₀ r) Nat.zero_lt_one⟩ : Fin (sz₀ r)) = k :=
            Fin.ext hk_eq.symm
          rw [hk_fin]
      have hN_inr : ∀ (t : Fin q) (k : Fin (sz₂ t)), N (vecSum (Sum.inr ⟨t, k⟩)) = 0 := by
        intro t k
        exact (bC t : K).2
      have hvecSum_li : LinearIndependent ℂ vecSum := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hNc : ∑ x, c x • N (vecSum x) = 0 := by
          have := congr_arg N hc
          rwa [map_sum, map_zero, Finset.sum_congr rfl (fun x _ => map_smul N (c x) (vecSum x))]
            at this
        rw [Fintype.sum_sum_type] at hNc
        have hinr0 : (∑ y : Σ t : Fin q, Fin (sz₂ t), c (Sum.inr y) • N (vecSum (Sum.inr y))) = 0 :=
          Finset.sum_eq_zero fun ⟨t, k⟩ _ => by rw [hN_inr t k, smul_zero]
        rw [hinr0, add_zero, Fintype.sum_sigma] at hNc
        have hinl_succ : ∑ r : Fin B₀, ∑ k : Fin (sz₀ r),
            c (Sum.inl ⟨r, k.succ⟩) • (b₀ ⟨r, k⟩ : W) = 0 := by
          rw [← hNc]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_succ]
          have hz : N (vecSum (Sum.inl ⟨r, 0⟩)) = 0 := hN_inl_zero r
          rw [hz, smul_zero, zero_add]
          refine Finset.sum_congr rfl fun k _ => by rw [hN_inl_succ]
        have hinl_sigma : (∑ p : Σ r : Fin B₀, Fin (sz₀ r),
            c (Sum.inl ⟨p.1, p.2.succ⟩) • (b₀ p : W)) = 0 := by
          rw [Fintype.sum_sigma]; exact hinl_succ
        have hinl_R : ∑ p : Σ r : Fin B₀, Fin (sz₀ r),
            c (Sum.inl ⟨p.1, p.2.succ⟩) • b₀ p = 0 := by
          apply Subtype.ext
          simpa [AddSubmonoidClass.coe_finsetSum] using hinl_sigma
        have hc_succ : ∀ (r : Fin B₀) (k : Fin (sz₀ r)), c (Sum.inl ⟨r, k.succ⟩) = 0 := by
          intro r k
          exact Fintype.linearIndependent_iff.mp b₀.linearIndependent
            (fun p => c (Sum.inl ⟨p.1, p.2.succ⟩)) hinl_R ⟨r, k⟩
        rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma] at hc
        have hc_inl_bot :
            (∑ r : Fin B₀, ∑ j : Fin (sz₁ r), c (Sum.inl ⟨r, j⟩) • vecSum (Sum.inl ⟨r, j⟩)) =
              ∑ r : Fin B₀, c (Sum.inl ⟨r, 0⟩) • (u₀ r : W) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_succ]
          have hrest : ∑ k : Fin (sz₀ r), c (Sum.inl ⟨r, k.succ⟩) • vecSum (Sum.inl ⟨r, k.succ⟩) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hc_succ r k, zero_smul]
          rw [hrest, add_zero]
          have hr0 : (0 : ℕ) < sz₀ r := hpos₀ r
          simp only [vecSum, Fin.val_zero, hr0, ↓reduceDIte, u₀]
        have hc_inr_bot :
            (∑ t : Fin q, ∑ k : Fin (sz₂ t), c (Sum.inr ⟨t, k⟩) • vecSum (Sum.inr ⟨t, k⟩)) =
              ∑ t : Fin q, c (Sum.inr ⟨t, 0⟩) • ((bC t : K) : W) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Fin.sum_univ_one]
        rw [hc_inl_bot, hc_inr_bot] at hc
        let s₁ : K := ∑ r : Fin B₀, c (Sum.inl ⟨r, 0⟩) • u₀ r
        let s₂ : K := ∑ t : Fin q, c (Sum.inr ⟨t, 0⟩) • (bC t : K)
        have hs12 : s₁ + s₂ = 0 := by
          apply Subtype.ext
          simpa [s₁, s₂, AddSubmonoidClass.coe_finsetSum] using hc
        have hs₁_mem : s₁ ∈ S₀ :=
          Submodule.sum_mem S₀ fun r _ =>
            Submodule.smul_mem S₀ _ (Submodule.subset_span ⟨r, rfl⟩)
        have hs₂_mem : s₂ ∈ C_sub :=
          Submodule.sum_mem C_sub fun t _ => Submodule.smul_mem C_sub _ (bC t).2
        have hs₁_in_C : s₁ ∈ C_sub := by
          have : s₁ = -s₂ := eq_neg_of_add_eq_zero_left hs12
          rw [this]; exact C_sub.neg_mem hs₂_mem
        have hs₁_zero : s₁ = 0 := by
          have hmem : s₁ ∈ S₀ ⊓ C_sub := ⟨hs₁_mem, hs₁_in_C⟩
          rwa [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem
        have hs₂_zero : s₂ = 0 := by
          have : s₂ = -s₁ := eq_neg_of_add_eq_zero_right hs12
          rw [this, hs₁_zero, neg_zero]
        have hc_inl0 : ∀ r : Fin B₀, c (Sum.inl ⟨r, 0⟩) = 0 :=
          Fintype.linearIndependent_iff.mp hu₀_li (fun r => c (Sum.inl ⟨r, 0⟩)) hs₁_zero
        have hs₂_C : ∑ t : Fin q, c (Sum.inr ⟨t, 0⟩) • bC t = 0 := by
          apply Subtype.ext
          simpa [s₂, AddSubmonoidClass.coe_finsetSum] using hs₂_zero
        have hc_inr0 : ∀ t : Fin q, c (Sum.inr ⟨t, 0⟩) = 0 :=
          Fintype.linearIndependent_iff.mp bC.linearIndependent
            (fun t => c (Sum.inr ⟨t, 0⟩)) hs₂_C
        intro x
        rcases x with ⟨r, j⟩ | ⟨t, k⟩
        · refine Fin.cases (hc_inl0 r) (fun k => hc_succ r k) j
        · have hk0 : k = 0 := Subsingleton.elim k 0
          rw [hk0]; exact hc_inr0 t
      have hcardSum : Fintype.card ((Σ r : Fin B₀, Fin (sz₁ r)) ⊕ (Σ t : Fin q, Fin (sz₂ t))) =
          finrank ℂ W := by
        have hR_card : finrank ℂ R = ∑ r : Fin B₀, sz₀ r := by
          rw [Module.finrank_eq_card_basis b₀, Fintype.card_sigma]
          simp [Fintype.card_fin]
        rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
        simp only [sz₁, sz₂, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, mul_one]
        omega
      let bSum : Module.Basis ((Σ r : Fin B₀, Fin (sz₁ r)) ⊕ (Σ t : Fin q, Fin (sz₂ t))) ℂ W :=
        mkBasisOfLiCard hvecSum_li hcardSum
      let bFinal := bSum.reindex (sigmaAddEquiv sz₁ sz₂)
      have hb_apply : ∀ p, bFinal p = vecSum ((sigmaAddEquiv sz₁ sz₂).symm p) := by
        intro p
        rw [Module.Basis.reindex_apply, mkBasisOfLiCard_apply]
      refine ⟨B₀ + q, sigmaAddSize sz₁ sz₂, bFinal, ?_, ?_⟩
      · intro idx
        dsimp only [sigmaAddSize, sz₁, sz₂]
        split_ifs <;> omega
      · intro idx j
        rw [hb_apply]
        by_cases h : idx.1 < B₀
        · have hj_sz : j.1 < sz₀ ⟨idx.1, h⟩ + 1 := by
            have hp := j.2; simp only [sigmaAddSize, sz₁, h, ↓reduceDIte] at hp; exact hp
          have hsymm : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, j⟩ =
              Sum.inl ⟨⟨idx.1, h⟩, ⟨j.1, hj_sz⟩⟩ := by
            simp [sigmaAddEquiv, h]
          rw [hsymm]
          by_cases hj0 : 0 < j.1
          · let k : Fin (sz₀ ⟨idx.1, h⟩) := ⟨j.1 - 1, by omega⟩
            have hjk : (⟨j.1, hj_sz⟩ : Fin (sz₁ ⟨idx.1, h⟩)) = k.succ := by
              ext; dsimp [k]; omega
            rw [hjk, hN_inl_succ]
            have hsymm_pred : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, ⟨j.1 - 1, by omega⟩⟩ =
                Sum.inl ⟨⟨idx.1, h⟩, ⟨j.1 - 1, by dsimp [sz₁]; omega⟩⟩ := by
              simp [sigmaAddEquiv, h]
            have hk_lt : j.1 - 1 < sz₀ ⟨idx.1, h⟩ := by omega
            simp only [hj0, ↓reduceDIte, hb_apply, hsymm_pred, vecSum, hk_lt]
            rfl
          · have hj_eq0 : (⟨j.1, hj_sz⟩ : Fin (sz₁ ⟨idx.1, h⟩)) = ⟨0, by dsimp [sz₁]; omega⟩ := by
              ext; dsimp; omega
            rw [hj_eq0, hN_inl_zero]
            simp only [hj0, ↓reduceDIte]
        · have hj_sz : j.1 < 1 := by
            have hp := j.2; simp only [sigmaAddSize, sz₂, h, ↓reduceDIte] at hp; exact hp
          have hj0 : ¬ 0 < j.1 := by omega
          have hsymm : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, j⟩ =
              Sum.inr ⟨⟨idx.1 - B₀, by omega⟩, ⟨j.1, hj_sz⟩⟩ := by
            simp [sigmaAddEquiv, h]
          rw [hsymm, hN_inr ⟨idx.1 - B₀, by omega⟩ ⟨j.1, hj_sz⟩]
          simp only [hj0, ↓reduceDIte]

private lemma exists_jordan_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    ∃ (B : ℕ) (μ : Fin B → ℂ) (sz : Fin B → ℕ)
      (b : Module.Basis (Σ r : Fin B, Fin (sz r)) ℂ V),
      (∀ r, 0 < sz r) ∧
      ∀ r (j : Fin (sz r)),
        f (b ⟨r, j⟩) = μ r • b ⟨r, j⟩ +
          if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ else 0 := by
  suffices ∀ n, finrank ℂ V = n →
      ∃ (B : ℕ) (μ : Fin B → ℂ) (sz : Fin B → ℕ)
        (b : Module.Basis (Σ r : Fin B, Fin (sz r)) ℂ V),
        (∀ r, 0 < sz r) ∧
        ∀ r (j : Fin (sz r)),
          f (b ⟨r, j⟩) = μ r • b ⟨r, j⟩ +
            if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ else 0 by
    exact this (finrank ℂ V) rfl
  intro n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    intro h_dim
    rcases n with _ | m
    · let sz0 : Fin 0 → ℕ := Fin.elim0
      have hEmpty : IsEmpty (Σ r : Fin 0, Fin (sz0 r)) := ⟨fun p => Fin.elim0 p.1⟩
      have hli : LinearIndependent ℂ (fun _ : Σ r : Fin 0, Fin (sz0 r) => (0 : V)) :=
        linearIndependent_empty_type
      have hcard : Fintype.card (Σ r : Fin 0, Fin (sz0 r)) = finrank ℂ V := by
        rw [Fintype.card_eq_zero, h_dim]
      exact ⟨0, Fin.elim0, sz0, mkBasisOfLiCard hli hcard,
        fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    · have hV_nontriv : Nontrivial V :=
        (Module.finrank_pos_iff (R := ℂ) (M := V)).mp (by omega)
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f
      let ES := f.genEigenspace μ₀ (finrank ℂ V)
      let ER := f.genEigenrange μ₀ (finrank ℂ V)
      have h_dim_ES_pos : 0 < finrank ℂ ES := by
        dsimp +instances only [ES]
        rw [h_dim]
        exact Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hμ₀ (Nat.zero_lt_succ m)
      have h_dim_add : finrank ℂ ER + finrank ℂ ES = finrank ℂ V := by
        dsimp +instances only [ER, ES]
        rw [Module.End.genEigenspace_nat, Module.End.genEigenrange_nat]
        exact LinearMap.finrank_range_add_finrank_ker _
      have h_disjoint : Disjoint ER ES :=
        Module.End.generalized_eigenvec_disjoint_range_ker f μ₀
      have h_N_ES : ∀ x ∈ ES, (f - μ₀ • (1 : Module.End ℂ V)) x ∈ ES := fun x hx =>
        f.mapsTo_genEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ₀) μ₀ (finrank ℂ V) hx
      let N₁ : Module.End ℂ ES := (f - μ₀ • 1).restrict h_N_ES
      have hN₁_nil : IsNilpotent N₁ :=
        f.isNilpotent_restrict_genEigenspace_nat μ₀ (finrank ℂ V)
      obtain ⟨B₁, sz₁, b₁, hpos₁, hchain₁⟩ := exists_nilpotent_jordan_basis N₁ hN₁_nil
      have hchain₁_val : ∀ r (j : Fin (sz₁ r)),
          f (b₁ ⟨r, j⟩ : V) = μ₀ • (b₁ ⟨r, j⟩ : V) +
            if hj : 0 < j.1 then (b₁ ⟨r, ⟨j.1 - 1, by omega⟩⟩ : V) else 0 := by
        intro r j
        have h := congr_arg Subtype.val (hchain₁ r j)
        dsimp only [N₁] at h
        rw [LinearMap.restrict_apply, Subtype.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply] at h
        have hsub : f (b₁ ⟨r, j⟩ : V) = μ₀ • (b₁ ⟨r, j⟩ : V) +
            (f (b₁ ⟨r, j⟩ : V) - μ₀ • (b₁ ⟨r, j⟩ : V)) := (add_sub_cancel _ _).symm
        rw [hsub, h]
        congr 1
        split_ifs <;> rfl
      have h_f_ER : ∀ x : V, x ∈ ER → f x ∈ ER := fun x hx =>
        Module.End.map_genEigenrange_le (Submodule.mem_map_of_mem hx)
      let f₂ : Module.End ℂ ER := f.restrict h_f_ER
      have hER_lt : finrank ℂ ER < m + 1 := by omega
      obtain ⟨B₂, μ₂, sz₂, b₂, hpos₂, hchain₂⟩ := ih (finrank ℂ ER) hER_lt f₂ rfl
      have hchain₂_val : ∀ t (k : Fin (sz₂ t)),
          f (b₂ ⟨t, k⟩ : V) = μ₂ t • (b₂ ⟨t, k⟩ : V) +
            if hk : 0 < k.1 then (b₂ ⟨t, ⟨k.1 - 1, by omega⟩⟩ : V) else 0 := by
        intro t k
        have h := congr_arg Subtype.val (hchain₂ t k)
        simp only [f₂, LinearMap.restrict_apply, Submodule.coe_add, SetLike.val_smul] at h
        rw [h]
        congr 1
        split_ifs <;> rfl
      let vecSum : ((Σ r : Fin B₁, Fin (sz₁ r)) ⊕ (Σ t : Fin B₂, Fin (sz₂ t))) → V :=
        Sum.elim (fun p => (b₁ p : V)) (fun q => (b₂ q : V))
      have hvecSum_li : LinearIndependent ℂ vecSum := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fintype.sum_sum_type] at hc
        let s₁ : V := ∑ p : Σ r : Fin B₁, Fin (sz₁ r), c (Sum.inl p) • (b₁ p : V)
        let s₂ : V := ∑ q : Σ t : Fin B₂, Fin (sz₂ t), c (Sum.inr q) • (b₂ q : V)
        have hs12 : s₁ + s₂ = 0 := hc
        have hs₁_mem : s₁ ∈ ES :=
          Submodule.sum_mem ES fun p _ => Submodule.smul_mem ES _ (b₁ p).2
        have hs₂_mem : s₂ ∈ ER :=
          Submodule.sum_mem ER fun q _ => Submodule.smul_mem ER _ (b₂ q).2
        have hs₂_in_ES : s₂ ∈ ES := by
          have : s₂ = -s₁ := eq_neg_of_add_eq_zero_right hs12
          rw [this]; exact ES.neg_mem hs₁_mem
        have hs₂_zero : s₂ = 0 := by
          have hmem : s₂ ∈ ER ⊓ ES := ⟨hs₂_mem, hs₂_in_ES⟩
          rwa [h_disjoint.eq_bot, Submodule.mem_bot] at hmem
        have hs₁_zero : s₁ = 0 := by
          have : s₁ = -s₂ := eq_neg_of_add_eq_zero_left hs12
          rw [this, hs₂_zero, neg_zero]
        have hc₁ : ∑ p, c (Sum.inl p) • b₁ p = 0 := by
          apply Subtype.ext
          simpa [s₁, AddSubmonoidClass.coe_finsetSum] using hs₁_zero
        have hc₂ : ∑ q, c (Sum.inr q) • b₂ q = 0 := by
          apply Subtype.ext
          simpa [s₂, AddSubmonoidClass.coe_finsetSum] using hs₂_zero
        intro x
        rcases x with p | q
        · exact Fintype.linearIndependent_iff.mp b₁.linearIndependent
            (fun p => c (Sum.inl p)) hc₁ p
        · exact Fintype.linearIndependent_iff.mp b₂.linearIndependent
            (fun q => c (Sum.inr q)) hc₂ q
      have hcardSum : Fintype.card ((Σ r : Fin B₁, Fin (sz₁ r)) ⊕ (Σ t : Fin B₂, Fin (sz₂ t))) =
          finrank ℂ V := by
        rw [Fintype.card_sum, ← Module.finrank_eq_card_basis b₁,
          ← Module.finrank_eq_card_basis b₂]
        omega
      let bSum : Module.Basis ((Σ r : Fin B₁, Fin (sz₁ r)) ⊕ (Σ t : Fin B₂, Fin (sz₂ t))) ℂ V :=
        mkBasisOfLiCard hvecSum_li hcardSum
      let bFinal := bSum.reindex (sigmaAddEquiv sz₁ sz₂)
      let μFinal : Fin (B₁ + B₂) → ℂ := fun idx =>
        if h : idx.1 < B₁ then μ₀ else μ₂ ⟨idx.1 - B₁, by omega⟩
      have hb_apply : ∀ p, bFinal p = vecSum ((sigmaAddEquiv sz₁ sz₂).symm p) := by
        intro p
        rw [Module.Basis.reindex_apply, mkBasisOfLiCard_apply]
      refine ⟨B₁ + B₂, μFinal, sigmaAddSize sz₁ sz₂, bFinal, ?_, ?_⟩
      · intro idx
        dsimp only [sigmaAddSize]
        split_ifs with h
        · exact hpos₁ ⟨idx.1, h⟩
        · exact hpos₂ ⟨idx.1 - B₁, by omega⟩
      · intro idx j
        rw [hb_apply]
        by_cases h : idx.1 < B₁
        · have hj_sz : j.1 < sz₁ ⟨idx.1, h⟩ := by
            have hp := j.2; simp only [sigmaAddSize, h, ↓reduceDIte] at hp; exact hp
          have hsymm : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, j⟩ =
              Sum.inl ⟨⟨idx.1, h⟩, ⟨j.1, hj_sz⟩⟩ := by
            simp [sigmaAddEquiv, h]
          rw [hsymm]
          dsimp only [vecSum, Sum.elim_inl, μFinal]
          simp only [h, ↓reduceDIte]
          rw [hchain₁_val]
          congr 1
          by_cases hj0 : 0 < j.1
          · have hsymm_pred : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, ⟨j.1 - 1, by omega⟩⟩ =
                Sum.inl ⟨⟨idx.1, h⟩, ⟨j.1 - 1, by omega⟩⟩ := by
              simp [sigmaAddEquiv, h]
            simp only [hj0, ↓reduceDIte, hb_apply, hsymm_pred, vecSum, Sum.elim_inl]
          · simp only [hj0, ↓reduceDIte]
        · have hj_sz : j.1 < sz₂ ⟨idx.1 - B₁, by omega⟩ := by
            have hp := j.2; simp only [sigmaAddSize, h, ↓reduceDIte] at hp; exact hp
          have hsymm : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, j⟩ =
              Sum.inr ⟨⟨idx.1 - B₁, by omega⟩, ⟨j.1, hj_sz⟩⟩ := by
            simp [sigmaAddEquiv, h]
          rw [hsymm]
          dsimp only [vecSum, Sum.elim_inr, μFinal]
          simp only [h, ↓reduceDIte]
          rw [hchain₂_val]
          congr 1
          by_cases hj0 : 0 < j.1
          · have hsymm_pred : (sigmaAddEquiv sz₁ sz₂).symm ⟨idx, ⟨j.1 - 1, by omega⟩⟩ =
                Sum.inr ⟨⟨idx.1 - B₁, by omega⟩, ⟨j.1 - 1, by omega⟩⟩ := by
              simp [sigmaAddEquiv, h]
            simp only [hj0, ↓reduceDIte, hb_apply, hsymm_pred, vecSum, Sum.elim_inr]
          · simp only [hj0, ↓reduceDIte]

private lemma rootMultiplicity_X_sub_C_pow (lam c : ℂ) (m : ℕ) :
    Polynomial.rootMultiplicity lam ((Polynomial.X - Polynomial.C c) ^ m) =
      if c = lam then m else 0 := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero d (Polynomial.X_sub_C_ne_zero c))
        (Polynomial.X_sub_C_ne_zero c)), ih]
    by_cases hc : c = lam
    · subst hc
      rw [Polynomial.rootMultiplicity_X_sub_C]
      simp
    · have hnot_root : ¬ Polynomial.IsRoot (Polynomial.X - Polynomial.C c) lam := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (Ne.symm hc)
      rw [Polynomial.rootMultiplicity_eq_zero hnot_root]
      simp [hc]

private lemma rootMultiplicity_prod_X_sub_C_pow {B : ℕ} (μ : Fin B → ℂ) (sz : Fin B → ℕ)
    (lam : ℂ) :
    Polynomial.rootMultiplicity lam
      (∏ b : Fin B, (Polynomial.X - Polynomial.C (μ b)) ^ (sz b)) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin B => μ b = lam), sz b := by
  suffices ∀ s : Finset (Fin B),
      (∏ b ∈ s, (Polynomial.X - Polynomial.C (μ b)) ^ (sz b)) ≠ 0 ∧
      Polynomial.rootMultiplicity lam
        (∏ b ∈ s, (Polynomial.X - Polynomial.C (μ b)) ^ (sz b)) =
        ∑ b ∈ s.filter (fun b : Fin B => μ b = lam), sz b by
    exact (this Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hne_s, hrm_s⟩ := ih
    have hne_a : (Polynomial.X - Polynomial.C (μ a)) ^ (sz a) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Finset.prod_insert ha]
    refine ⟨mul_ne_zero hne_a hne_s, ?_⟩
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne_a hne_s),
      rootMultiplicity_X_sub_C_pow, hrm_s, Finset.filter_insert]
    split_ifs with hμ
    · rw [Finset.sum_insert (by simp [ha])]
    · exact zero_add _

/-- ECON Result (A.13 Jordan matrix decomposition).
Over `ℂ`, every `k × k` matrix `A` (including `A₀.map Complex.ofRealHom` for any real `k × k`
matrix `A₀`) has a similarity decomposition `A = P * J * P⁻¹` (`P⁻¹ * A * P = J`) with `P`
invertible and `J` an upper-triangular contiguous block-diagonal direct sum of `B` Jordan blocks
`jordanBlock (μ b) (sz b)` (`sz b > 0`). Moreover, for every `lam : ℂ`, the number of Jordan
blocks with eigenvalue `lam` equals the geometric multiplicity `dim ker(A - lam • I)`, and the sum
of their sizes equals the algebraic multiplicity `rootMultiplicity lam A.charpoly`. -/
theorem result_A_13_jordan_matrix_decomposition {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∃ (B : ℕ) (μ : Fin B → ℂ) (sz : Fin B → ℕ)
      (e : (Σ b : Fin B, Fin (sz b)) ≃ Fin k)
      (P : Matrix (Fin k) (Fin k) ℂ),
      let J : Matrix (Fin k) (Fin k) ℂ :=
        Matrix.reindex e e (Matrix.blockDiagonal' fun b => jordanBlock (μ b) (sz b))
      (∀ b, 0 < sz b) ∧
      (∀ b₁ b₂ j₁ j₂, b₁ < b₂ → e ⟨b₁, j₁⟩ < e ⟨b₂, j₂⟩) ∧
      (∀ b j₁ j₂, j₁ < j₂ → e ⟨b, j₁⟩ < e ⟨b, j₂⟩) ∧
      IsUnit P ∧
      J.IsUpperTriangular ∧
      A = P * J * P⁻¹ ∧
      P⁻¹ * A * P = J ∧
      A.charpoly = ∏ b : Fin B, (Polynomial.X - Polynomial.C (μ b)) ^ (sz b) ∧
      ∀ lam : ℂ,
        (Finset.univ.filter fun b : Fin B => μ b = lam).card =
          Module.finrank ℂ (LinearMap.ker (A - lam • 1).mulVecLin) ∧
        (∑ b ∈ Finset.univ.filter (fun b : Fin B => μ b = lam), sz b) =
          Polynomial.rootMultiplicity lam A.charpoly := by
  let f : Module.End ℂ (Fin k → ℂ) := A.mulVecLin
  obtain ⟨B, μ, sz, b, hpos, hchain⟩ := exists_jordan_basis f
  have hcard_sig : Fintype.card (Σ r : Fin B, Fin (sz r)) = k := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  have hcard_lex : Fintype.card (Lex (Σ r : Fin B, Fin (sz r))) = k := hcard_sig
  let iso : Fin k ≃o Lex (Σ r : Fin B, Fin (sz r)) :=
    Fintype.orderIsoFinOfCardEq (Lex (Σ r : Fin B, Fin (sz r))) hcard_lex
  let e : (Σ r : Fin B, Fin (sz r)) ≃ Fin k := toLex.trans iso.symm.toEquiv
  have he_lt_iff : ∀ p q : Σ r : Fin B, Fin (sz r), e p < e q ↔ toLex p < toLex q := by
    intro p q
    exact iso.symm.lt_iff_lt
  have he_block_mono : ∀ b₁ b₂ j₁ j₂, b₁ < b₂ → e ⟨b₁, j₁⟩ < e ⟨b₂, j₂⟩ := by
    intro b₁ b₂ j₁ j₂ hb
    rw [he_lt_iff, Sigma.Lex.lt_def]
    exact Or.inl hb
  have he_inner_mono : ∀ r j₁ j₂, j₁ < j₂ → e ⟨r, j₁⟩ < e ⟨r, j₂⟩ := by
    intro r j₁ j₂ hj
    rw [he_lt_iff, Sigma.Lex.lt_def]
    exact Or.inr ⟨rfl, hj⟩
  let J_sig : Matrix (Σ r : Fin B, Fin (sz r)) (Σ r : Fin B, Fin (sz r)) ℂ :=
    Matrix.blockDiagonal' fun r => jordanBlock (μ r) (sz r)
  let J : Matrix (Fin k) (Fin k) ℂ := Matrix.reindex e e J_sig
  have hJ_tri : J.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hlex : toLex (e.symm j) < toLex (e.symm i) := by
      rw [← he_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hij
    rw [Sigma.Lex.lt_def] at hlex
    rcases ei : e.symm i with ⟨ri, ji⟩
    rcases ej : e.symm j with ⟨rj, jj⟩
    have hJ_ij : J i j = J_sig ⟨ri, ji⟩ ⟨rj, jj⟩ := by simp [J, ei, ej]
    rw [hJ_ij]
    rw [ei, ej] at hlex
    rcases hlex with hlt | ⟨heq, hjlt⟩
    · have hne : ri ≠ rj := ne_of_gt hlt
      simp [J_sig, Matrix.blockDiagonal'_apply, hne]
    · change rj = ri at heq
      subst heq
      change jj < ji at hjlt
      have hdiag : J_sig ⟨rj, ji⟩ ⟨rj, jj⟩ = jordanBlock (μ rj) (sz rj) ji jj := by simp [J_sig]
      rw [hdiag]
      exact jordanBlock_isUpperTriangular (μ rj) (sz rj) hjlt
  let bFin : Module.Basis (Fin k) ℂ (Fin k → ℂ) := b.reindex e
  let stdB : Module.Basis (Fin k) ℂ (Fin k → ℂ) := Pi.basisFun ℂ (Fin k)
  let P : Matrix (Fin k) (Fin k) ℂ := stdB.toMatrix bFin
  let Q : Matrix (Fin k) (Fin k) ℂ := bFin.toMatrix stdB
  have hPQ : P * Q = 1 := stdB.toMatrix_mul_toMatrix_flip bFin
  have hQP : Q * P = 1 := bFin.toMatrix_mul_toMatrix_flip stdB
  have hP_unit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hP_entry : ∀ (row col : Fin k), P row col = b (e.symm col) row := by
    intro row col
    simp [P, stdB, bFin, Module.Basis.toMatrix_apply]
  have hAP_eq_PJ : A * P = P * J := by
    ext row col
    obtain ⟨⟨r, j⟩, rfl⟩ := e.surjective col
    have hLHS : (A * P) row (e ⟨r, j⟩) =
        μ r * b ⟨r, j⟩ row +
          (if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ row else 0) := by
      have hcol : (fun s => P s (e ⟨r, j⟩)) = b ⟨r, j⟩ := by
        ext s; rw [hP_entry, Equiv.symm_apply_apply]
      calc (A * P) row (e ⟨r, j⟩)
        _ = (A *ᵥ fun s => P s (e ⟨r, j⟩)) row := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        _ = (f (b ⟨r, j⟩)) row := by rw [hcol]; rfl
        _ = μ r * b ⟨r, j⟩ row +
              (if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ row else 0) := by
          rw [hchain r j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          split_ifs <;> rfl
    have hRHS : (P * J) row (e ⟨r, j⟩) =
        μ r * b ⟨r, j⟩ row +
          (if hj : 0 < j.1 then b ⟨r, ⟨j.1 - 1, by omega⟩⟩ row else 0) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp e]
      simp only [hP_entry, J, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single r]
      · simp_rw [J_sig, Matrix.blockDiagonal'_apply_eq]
        have hsplit : ∀ j' : Fin (sz r),
            b ⟨r, j'⟩ row * jordanBlock (μ r) (sz r) j' j =
              (if j' = j then μ r * b ⟨r, j⟩ row else 0) +
              (if j'.1 + 1 = j.1 then b ⟨r, j'⟩ row else 0) := by
          intro j'
          dsimp only [jordanBlock]
          rw [Matrix.of_apply]
          by_cases h1 : j' = j
          · subst h1
            simp [mul_comm]
          · have h1' : j'.1 ≠ j.1 := fun hv => h1 (Fin.ext hv)
            simp only [h1, h1', ↓reduceIte, zero_add]
            split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        by_cases hj : 0 < j.1
        · simp only [hj, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
          · have hpred : (j.1 - 1) + 1 = j.1 := by omega
            simp [hpred]
          · intro j' _ hj'_ne
            have hne : j'.1 + 1 ≠ j.1 := by
              intro heq
              apply hj'_ne
              ext; dsimp; omega
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · simp only [hj, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j' _ => ?_
          have hne : j'.1 + 1 ≠ j.1 := by omega
          simp [hne]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [J_sig, Matrix.blockDiagonal'_apply, hr']
      · intro habs; exact absurd (Finset.mem_univ r) habs
    rw [hLHS, hRHS]
  have hA_eq : A = P * J * P⁻¹ := by
    calc A
      _ = A * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = (A * P) * P⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = P * J * P⁻¹ := by rw [hAP_eq_PJ]
  have hPAP_eq : P⁻¹ * A * P = J := by
    rw [Matrix.mul_assoc, hAP_eq_PJ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_det,
      Matrix.one_mul]
  have hJ_diag : ∀ p : Σ r : Fin B, Fin (sz r), J (e p) (e p) = μ p.1 := by
    rintro ⟨r, j⟩
    simp [J, J_sig, jordanBlock]
  have hcharpoly : A.charpoly = ∏ r : Fin B, (Polynomial.X - Polynomial.C (μ r)) ^ (sz r) := by
    have hsim : A.charpoly = J.charpoly := by
      rw [hA_eq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc J P⁻¹ P,
        Matrix.nonsing_inv_mul P hP_det, Matrix.mul_one]
    rw [hsim, Matrix.charpoly_of_isUpperTriangular J hJ_tri, ← Equiv.prod_comp e]
    simp_rw [hJ_diag]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [Finset.prod_const, Fintype.card_fin]
  refine ⟨B, μ, sz, e, P, hpos, he_block_mono, he_inner_mono, hP_unit, hJ_tri,
    hA_eq, hPAP_eq, hcharpoly, fun lam => ⟨?_, ?_⟩⟩
  · have hSub_AP : (A - lam • 1) * P = P * (J - lam • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hAP_eq_PJ]
    have hJ_sub_mulVec : ∀ u : (Σ r : Fin B, Fin (sz r)) → ℂ,
        (J - lam • 1) *ᵥ (u ∘ e.symm) = ((J_sig - lam • 1) *ᵥ u) ∘ e.symm := by
      intro u
      ext row
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ => ?_
      have heq_iff : (row = e p) ↔ (e.symm row = p) :=
        ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩
      simp [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, heq_iff]
    let simToKer : LinearMap.ker (J_sig - lam • 1).mulVecLin →ₗ[ℂ]
        LinearMap.ker (A - lam • 1).mulVecLin :=
      { toFun := fun ⟨u, hu⟩ =>
          ⟨P *ᵥ (u ∘ e.symm), by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hSub_AP,
              ← Matrix.mulVec_mulVec, hJ_sub_mulVec]
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
            rw [hu]
            exact Matrix.mulVec_zero P⟩
        map_add' := fun ⟨u₁, _⟩ ⟨u₂, _⟩ => by
          ext i
          have : (u₁ + u₂) ∘ e.symm = u₁ ∘ e.symm + u₂ ∘ e.symm := rfl
          simp [this, Matrix.mulVec_add]
        map_smul' := fun c ⟨u, _⟩ => by
          ext i
          have : (c • u) ∘ e.symm = c • (u ∘ e.symm) := rfl
          simp [this, Matrix.mulVec_smul] }
    have hSub_PinvA : (J - lam • 1) * P⁻¹ = P⁻¹ * (A - lam • 1) := by
      calc (J - lam • 1) * P⁻¹
        _ = P⁻¹ * P * (J - lam • 1) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP_det, Matrix.one_mul]
        _ = P⁻¹ * ((A - lam • 1) * P) * P⁻¹ := by
          rw [Matrix.mul_assoc P⁻¹ P, ← hSub_AP]
        _ = P⁻¹ * (A - lam • 1) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
    let simInvFun : LinearMap.ker (A - lam • 1).mulVecLin →
        LinearMap.ker (J_sig - lam • 1).mulVecLin := fun ⟨v, hv⟩ =>
      ⟨(P⁻¹ *ᵥ v) ∘ e, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        have hcomp : (((J_sig - lam • 1) *ᵥ ((P⁻¹ *ᵥ v) ∘ e)) ∘ e.symm) = 0 := by
          rw [← hJ_sub_mulVec]
          have he : ((P⁻¹ *ᵥ v) ∘ e) ∘ e.symm = P⁻¹ *ᵥ v := by ext x; simp
          rw [he, Matrix.mulVec_mulVec, hSub_PinvA, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
        ext p
        have := congr_fun hcomp (e p)
        simpa using this⟩
    let simEquiv : LinearMap.ker (J_sig - lam • 1).mulVecLin ≃ₗ[ℂ]
        LinearMap.ker (A - lam • 1).mulVecLin :=
      LinearEquiv.ofLinearMap simToKer
        { toFun := simInvFun
          map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ => by
            ext p; simp [simInvFun, Matrix.mulVec_add]
          map_smul' := fun c ⟨v, _⟩ => by
            ext p; simp [simInvFun, Matrix.mulVec_smul] }
        (by
          ext ⟨v, hv⟩ row
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
            simToKer, simInvFun, LinearMap.coe_mk, AddHom.coe_mk]
          have he : ((P⁻¹ *ᵥ v) ∘ e) ∘ e.symm = P⁻¹ *ᵥ v := by ext x; simp
          rw [he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec])
        (by
          ext ⟨u, hu⟩ p
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
            simToKer, simInvFun, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec]
          simp)
    have hJsig_apply : ∀ (u : (Σ r : Fin B, Fin (sz r)) → ℂ) (r : Fin B) (j : Fin (sz r)),
        ((J_sig - lam • 1) *ᵥ u) ⟨r, j⟩ =
          (μ r - lam) * u ⟨r, j⟩ +
            if hj : j.1 + 1 < sz r then u ⟨r, ⟨j.1 + 1, hj⟩⟩ else 0 := by
      intro u r j
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sigma, Finset.sum_eq_single r]
      · have hterm : ∀ j' : Fin (sz r),
            (J_sig - lam • 1) ⟨r, j⟩ ⟨r, j'⟩ * u ⟨r, j'⟩ =
              (if j' = j then (μ r - lam) * u ⟨r, j⟩ else 0) +
              (if j.1 + 1 = j'.1 then u ⟨r, j'⟩ else 0) := by
          intro j'
          simp only [J_sig, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.blockDiagonal'_apply_eq, jordanBlock, Matrix.of_apply, Matrix.one_apply,
            Sigma.mk.inj_iff, true_and, heq_eq_eq]
          by_cases h1 : j' = j
          · subst h1
            simp [sub_mul]
          · have h1' : j.1 ≠ j'.1 := fun hv => h1 (Fin.ext hv.symm)
            have h1'' : j ≠ j' := Ne.symm h1
            simp only [h1, h1', h1'', ↓reduceIte, zero_add]
            split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        by_cases hj : j.1 + 1 < sz r
        · simp only [hj, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
          · simp
          · intro j' _ hj'_ne
            have hne : j.1 + 1 ≠ j'.1 := fun heq => hj'_ne (Fin.ext heq.symm)
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · simp only [hj, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j' _ => ?_
          have hne : j.1 + 1 ≠ j'.1 := by omega
          simp [hne]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne_sig : (⟨r, j⟩ : Σ x, Fin (sz x)) ≠ ⟨r', j'⟩ := fun h => hr' (Sigma.mk.inj_iff.mp h).1.symm
        simp [J_sig, Matrix.blockDiagonal'_apply, hr'.symm, Matrix.one_apply_ne hne_sig]
      · intro habs; exact absurd (Finset.mem_univ r) habs
    have hker_mem_char : ∀ u : (Σ r : Fin B, Fin (sz r)) → ℂ,
        u ∈ LinearMap.ker (J_sig - lam • 1).mulVecLin ↔
          (∀ r (j : Fin (sz r)), μ r ≠ lam → u ⟨r, j⟩ = 0) ∧
          (∀ r (j : Fin (sz r)), μ r = lam → 0 < j.1 → u ⟨r, j⟩ = 0) := by
      intro u
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hu
        have hrow : ∀ r (j : Fin (sz r)),
            (μ r - lam) * u ⟨r, j⟩ +
              (if hj : j.1 + 1 < sz r then u ⟨r, ⟨j.1 + 1, hj⟩⟩ else 0) = 0 := by
          intro r j
          have := congr_fun hu ⟨r, j⟩
          rwa [hJsig_apply, Pi.zero_apply] at this
        refine ⟨?_, ?_⟩
        · intro r j hne
          have hsub_ne : μ r - lam ≠ 0 := sub_ne_zero.mpr hne
          suffices ∀ d (j' : Fin (sz r)), sz r - 1 - j'.1 = d → u ⟨r, j'⟩ = 0 from
            this (sz r - 1 - j.1) j rfl
          intro d
          induction d with
          | zero =>
            intro j' hd
            have hj_top : ¬ (j'.1 + 1 < sz r) := by omega
            have hr := hrow r j'
            simp only [hj_top, ↓reduceDIte, add_zero] at hr
            exact (mul_eq_zero.mp hr).resolve_left hsub_ne
          | succ m ih =>
            intro j' hd
            have hj_lt : j'.1 + 1 < sz r := by omega
            have hnext : u ⟨r, ⟨j'.1 + 1, hj_lt⟩⟩ = 0 := ih ⟨j'.1 + 1, hj_lt⟩ (by dsimp; omega)
            have hr := hrow r j'
            simp only [hj_lt, ↓reduceDIte, hnext, add_zero] at hr
            exact (mul_eq_zero.mp hr).resolve_left hsub_ne
        · intro r j heq hj0
          have hr := hrow r ⟨j.1 - 1, by omega⟩
          have hj_lt : (j.1 - 1) + 1 < sz r := by omega
          simp only [heq, sub_self, zero_mul, zero_add, hj_lt, ↓reduceDIte] at hr
          have hfin : (⟨(j.1 - 1) + 1, hj_lt⟩ : Fin (sz r)) = j := by ext; dsimp; omega
          rwa [hfin] at hr
      · rintro ⟨hne_zero, heq_pos_zero⟩
        ext ⟨r, j⟩
        rw [hJsig_apply, Pi.zero_apply]
        by_cases hμ : μ r = lam
        · rw [hμ, sub_self, zero_mul, zero_add]
          split_ifs with hj
          · exact heq_pos_zero r ⟨j.1 + 1, hj⟩ hμ (Nat.succ_pos _)
          · rfl
        · rw [hne_zero r j hμ, mul_zero, zero_add]
          split_ifs with hj
          · exact hne_zero r ⟨j.1 + 1, hj⟩ hμ
          · rfl
    let kerCoordEquiv : LinearMap.ker (J_sig - lam • 1).mulVecLin ≃ₗ[ℂ]
        ({r : Fin B // μ r = lam} → ℂ) :=
      LinearEquiv.ofLinearMap
        { toFun := fun ⟨u, _⟩ ⟨r, _⟩ => u ⟨r, ⟨0, hpos r⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun c =>
            ⟨fun ⟨r, j⟩ => if hr : μ r = lam then (if j.1 = 0 then c ⟨r, hr⟩ else 0) else 0, by
              rw [hker_mem_char]
              refine ⟨fun r j hne => by simp [hne], fun r j heq hj0 => ?_⟩
              have hj_ne0 : j.1 ≠ 0 := by omega
              simp [heq, hj_ne0]⟩
          map_add' := fun c₁ c₂ => by
            ext ⟨r, j⟩
            by_cases hr : μ r = lam <;> by_cases hj : j.1 = 0 <;> simp [hr, hj]
          map_smul' := fun a c => by
            ext ⟨r, j⟩
            by_cases hr : μ r = lam <;> by_cases hj : j.1 = 0 <;> simp [hr, hj] }
        (by
          ext c ⟨r, hr⟩
          simp [hr])
        (by
          ext ⟨u, hu⟩ ⟨r, j⟩
          obtain ⟨h1, h2⟩ := (hker_mem_char u).mp hu
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
            LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hr : μ r = lam
          · by_cases hj : j.1 = 0
            · have hj_eq : j = ⟨0, hpos r⟩ := by ext; exact hj
              subst hj_eq; simp [hr]
            · simp only [hr, ↓reduceDIte, hj, ↓reduceIte]
              exact (h2 r j hr (Nat.pos_of_ne_zero hj)).symm
          · simp only [hr, ↓reduceDIte]
            exact (h1 r j hr).symm)
    rw [← simEquiv.finrank_eq, kerCoordEquiv.finrank_eq, Module.finrank_pi]
    exact (Fintype.card_of_subtype _ (fun _ => by simp)).symm
  · rw [hcharpoly, rootMultiplicity_prod_X_sub_C_pow]

end JordanDecomposition

/-! ### Generalized Eigenvalues, Dual Pencils, and Cholesky/QR (`Result A.14`, `Theorem A.5`, `Result A.17`) -/

section GenEigenAndQR

open Matrix Finset Polynomial
open scoped MatrixOrder

/-- ECON Result (A.14 properties of generalized eigenvalues and eigenvectors).
For symmetric `A : Matrix k k ℝ` and positive definite `B : Matrix k k ℝ`, setting
`S = B^{-1/2} * A * (B^{-1/2})ᵀ` via `CFC.sqrt B`: `S` is symmetric,
`det(μ B - A) = det B · det(μ I - S)` over both `ℝ` and `ℂ`, all complex roots of
`det(μ B - A) = 0` are real, `V = (B^{-1/2})ᵀ * H` is invertible and satisfies `Vᵀ * B * V = 1`
and `A * V = B * V * M`, and `A *ᵥ v = μ • (B *ᵥ v)` implies `(B - A) *ᵥ v = (1 - μ) • (B *ᵥ v)`. -/
theorem result_A_14_properties_generalized_eigenvalues_eigenvectors
    {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    let Bsqrt : Matrix k k ℝ := CFC.sqrt B
    let BinvSqrt : Matrix k k ℝ := Bsqrt⁻¹
    let S : Matrix k k ℝ := BinvSqrt * A * BinvSqrtᵀ
    have hSH : S.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp [S, Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
    let H : Matrix k k ℝ := (hSH.eigenvectorUnitary : Matrix k k ℝ)
    let M : Matrix k k ℝ := Matrix.diagonal hSH.eigenvalues
    let V : Matrix k k ℝ := BinvSqrtᵀ * H
    S.IsSymm ∧
      (∀ μ : ℝ, (μ • B - A).det = B.det * (μ • (1 : Matrix k k ℝ) - S).det) ∧
      (∀ μ : ℂ, (μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom).det =
        (B.det : ℂ) * (μ • (1 : Matrix k k ℂ) - S.map Complex.ofRealHom).det) ∧
      (∀ μ : ℂ, (μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom).det = 0 ↔
        (μ • (1 : Matrix k k ℂ) - S.map Complex.ofRealHom).det = 0) ∧
      (∀ μ : ℂ, (μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom).det = 0 → μ.im = 0) ∧
      IsUnit V ∧ Vᵀ * B * V = 1 ∧ A * V = B * V * M ∧
      (∀ (v : k → ℝ) (μ : ℝ), A *ᵥ v = μ • (B *ᵥ v) → (B - A) *ᵥ v = (1 - μ) • (B *ᵥ v)) := by
  intro Bsqrt BinvSqrt S hSH H M V
  have hS_symm : S.IsSymm := by
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hSH
  have hBsqrt_psd : Bsqrt.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hBsqrt_symm : Bsqrtᵀ = Bsqrt := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hBsqrt_psd.isHermitian
  have hBsqrt_sq : Bsqrt * Bsqrt = B := by simpa [Bsqrt, sq] using CFC.sq_sqrt B
  have hB_eq : B = Bsqrt * Bsqrtᵀ := by rw [hBsqrt_symm, hBsqrt_sq]
  have hBsqrt_unit : IsUnit Bsqrt := by
    have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    rw [← hBsqrt_sq, Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det Bsqrt).mpr (isUnit_of_mul_isUnit_left hdet)
  have hBsqrt_det : IsUnit Bsqrt.det := (Matrix.isUnit_iff_isUnit_det Bsqrt).mp hBsqrt_unit
  have hmul_inv : Bsqrt * BinvSqrt = 1 := Matrix.mul_nonsing_inv Bsqrt hBsqrt_det
  have hinv_mul : BinvSqrt * Bsqrt = 1 := Matrix.nonsing_inv_mul Bsqrt hBsqrt_det
  have hBinv_symm : BinvSqrtᵀ = BinvSqrt := by
    dsimp [BinvSqrt]; rw [Matrix.transpose_nonsing_inv, hBsqrt_symm]
  have hA_eq : A = Bsqrt * S * Bsqrtᵀ := by
    dsimp [S]
    calc A
      _ = 1 * A * 1 := by simp
      _ = (Bsqrt * BinvSqrt) * A * (BinvSqrtᵀ * Bsqrtᵀ) := by
        rw [hmul_inv, hBinv_symm, hBsqrt_symm, hinv_mul]
      _ = Bsqrt * (BinvSqrt * A * BinvSqrtᵀ) * Bsqrtᵀ := by simp only [Matrix.mul_assoc]
  have hdet_real : ∀ μ : ℝ, (μ • B - A).det = B.det * (μ • (1 : Matrix k k ℝ) - S).det := by
    intro μ
    have hfac : μ • B - A = Bsqrt * (μ • (1 : Matrix k k ℝ) - S) * Bsqrtᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← hB_eq, ← hA_eq]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← hB_eq]
  have hdet_complex : ∀ μ : ℂ,
      (μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom).det =
        (B.det : ℂ) * (μ • (1 : Matrix k k ℂ) - S.map Complex.ofRealHom).det := by
    intro μ
    have hBC : B.map Complex.ofRealHom =
        Bsqrt.map Complex.ofRealHom * (Bsqrt.map Complex.ofRealHom)ᵀ := by
      conv_lhs => rw [hB_eq]
      rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        Matrix.transpose_map]
    have hAC : A.map Complex.ofRealHom =
        Bsqrt.map Complex.ofRealHom * S.map Complex.ofRealHom * (Bsqrt.map Complex.ofRealHom)ᵀ := by
      conv_lhs => rw [hA_eq]
      rw [← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.transpose_map]
    have hfac : μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom =
        Bsqrt.map Complex.ofRealHom * (μ • (1 : Matrix k k ℂ) - S.map Complex.ofRealHom) *
          (Bsqrt.map Complex.ofRealHom)ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← hBC, ← hAC]
    have hBdetC : (B.map Complex.ofRealHom).det = (B.det : ℂ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.ofRealHom_eq_coe]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← hBC, hBdetC]
  have hBdet_ne : (B.det : ℂ) ≠ 0 := by
    exact_mod_cast ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit).ne_zero
  have hiff : ∀ μ : ℂ, (μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom).det = 0 ↔
      (μ • (1 : Matrix k k ℂ) - S.map Complex.ofRealHom).det = 0 := by
    intro μ
    rw [hdet_complex μ, mul_eq_zero, or_iff_right hBdet_ne]
  have hreal_eigs : ∀ μ : ℂ,
      (μ • B.map Complex.ofRealHom - A.map Complex.ofRealHom).det = 0 → μ.im = 0 := by
    intro μ hμ
    rw [hiff] at hμ
    have hSC : (S.map Complex.ofRealHom).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        RCLike.star_def, Complex.conj_ofReal]
      exact congr_arg Complex.ofReal (congr_fun (congr_fun hS_symm.eq i) j)
    have hscalar_eq : Matrix.scalar k μ = μ • (1 : Matrix k k ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    have heval : Polynomial.eval μ (S.map Complex.ofRealHom).charpoly = 0 := by
      rw [Matrix.eval_charpoly, hscalar_eq]
      exact hμ
    rw [hSC.charpoly_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
    obtain ⟨i, _, hi⟩ := heval
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi]
    exact Complex.ofReal_im (hSC.eigenvalues i)
  have hV_unit : IsUnit V := by
    have hBinv_unit : IsUnit BinvSqrtᵀ := by
      rw [hBinv_symm]
      exact Matrix.isUnit_nonsing_inv_iff.mpr hBsqrt_unit
    exact hBinv_unit.mul Unitary.isUnit_coe
  have hHH : Hᵀ * H = 1 := by
    simpa [H, star_eq_conjTranspose] using Unitary.coe_star_mul_self hSH.eigenvectorUnitary
  have hSH_eq : S * H = H * M := by
    have hspec := hSH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hcast : (RCLike.ofReal ∘ hSH.eigenvalues : k → ℝ) = hSH.eigenvalues := rfl
    rw [hcast, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hspec
    calc S * H
      _ = (H * M * Hᵀ) * H := by rw [← hspec]
      _ = H * M * (Hᵀ * H) := by simp only [Matrix.mul_assoc]
      _ = H * M := by rw [hHH, Matrix.mul_one]
  have hVBV : Vᵀ * B * V = 1 := by
    dsimp [V]
    calc (BinvSqrtᵀ * H)ᵀ * B * (BinvSqrtᵀ * H)
      _ = Hᵀ * (BinvSqrt * Bsqrt) * (Bsqrtᵀ * BinvSqrtᵀ) * H := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hB_eq]
        simp only [Matrix.mul_assoc]
      _ = Hᵀ * H := by
        rw [hinv_mul, hBsqrt_symm, hBinv_symm, hmul_inv, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hHH
  have hAV : A * V = B * V * M := by
    dsimp [V]
    calc A * (BinvSqrtᵀ * H)
      _ = Bsqrt * S * (Bsqrtᵀ * BinvSqrtᵀ) * H := by
        conv_lhs => rw [hA_eq]
        simp only [Matrix.mul_assoc]
      _ = Bsqrt * (S * H) := by
        rw [hBsqrt_symm, hBinv_symm, hmul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = Bsqrt * (H * M) := by rw [hSH_eq]
      _ = B * (BinvSqrtᵀ * H) * M := by
        rw [hB_eq, hBsqrt_symm, hBinv_symm]
        calc Bsqrt * (H * M)
          _ = Bsqrt * (Bsqrt * BinvSqrt) * H * M := by
            rw [hmul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (Bsqrt * Bsqrt) * (BinvSqrt * H) * M := by simp only [Matrix.mul_assoc]
  have hshift : ∀ (v : k → ℝ) (μ : ℝ),
      A *ᵥ v = μ • (B *ᵥ v) → (B - A) *ᵥ v = (1 - μ) • (B *ᵥ v) := by
    intro v μ hv
    rw [Matrix.sub_mulVec, hv, sub_smul, one_smul]
  exact ⟨hS_symm, hdet_real, hdet_complex, hiff, hreal_eigs, hV_unit, hVBV, hAV, hshift⟩

/-- ECON Result (A.14 properties of generalized eigenvalues and eigenvectors).
The eigenvalue shift `A v = μ B v → (B - A) v = (1 - μ) B v` holds for arbitrary square
matrices over any commutative ring, with no symmetry or definiteness hypothesis. -/
theorem result_A_14_properties_generalized_eigenvalues_eigenvectors_shift
    {R k : Type*} [CommRing R] [Fintype k] (A B : Matrix k k R) (v : k → R) (μ : R)
    (h : A *ᵥ v = μ • (B *ᵥ v)) : (B - A) *ᵥ v = (1 - μ) • (B *ᵥ v) := by
  rw [Matrix.sub_mulVec, h, sub_smul, one_smul]

private lemma det_dual_pencil_field {p r 𝔽 : Type*} [Fintype p] [Fintype r]
    [DecidableEq p] [DecidableEq r] [Field 𝔽]
    (Af : Matrix p r 𝔽) (Bf : Matrix p p 𝔽) (Cf : Matrix r r 𝔽)
    (hBf : IsUnit Bf) (hCf : IsUnit Cf) {μ : 𝔽} (hμ : μ ≠ 0) :
    (μ • Bf - Af * Cf⁻¹ * Afᵀ).det =
      μ ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) * (Bf.det / Cf.det) *
        (μ • Cf - Afᵀ * Bf⁻¹ * Af).det := by
  have hμB : IsUnit (μ • Bf) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact ((IsUnit.mk0 μ hμ).pow _).mul ((Matrix.isUnit_iff_isUnit_det Bf).mp hBf)
  let _ : Invertible (μ • Bf) := hμB.invertible
  let _ : Invertible Cf := hCf.invertible
  let _ : Invertible Bf := hBf.invertible
  have h1 := Matrix.det_fromBlocks₁₁ (μ • Bf) Af Afᵀ Cf
  have h2 := Matrix.det_fromBlocks₂₂ (μ • Bf) Af Afᵀ Cf
  rw [invOf_eq_nonsing_inv] at h1 h2
  have heq : (μ • Bf).det * (Cf - Afᵀ * (μ • Bf)⁻¹ * Af).det =
      Cf.det * (μ • Bf - Af * Cf⁻¹ * Afᵀ).det := h1.symm.trans h2
  have hinv_smul : (μ • Bf)⁻¹ = μ⁻¹ • Bf⁻¹ := by
    have hBdet : IsUnit Bf.det := (Matrix.isUnit_iff_isUnit_det Bf).mp hBf
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul,
      Matrix.mul_nonsing_inv Bf hBdet]
  have hscale : Cf - Afᵀ * (μ • Bf)⁻¹ * Af = μ⁻¹ • (μ • Cf - Afᵀ * Bf⁻¹ * Af) := by
    rw [hinv_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]
  rw [hscale, Matrix.det_smul, Matrix.det_smul] at heq
  have hCf_ne : Cf.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Cf).mp hCf).ne_zero
  have hpow : μ ^ Fintype.card p * (μ⁻¹) ^ Fintype.card r =
      μ ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) := by
    rw [zpow_sub₀ hμ, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  apply mul_left_cancel₀ hCf_ne
  calc Cf.det * (μ • Bf - Af * Cf⁻¹ * Afᵀ).det
    _ = μ ^ Fintype.card p * Bf.det * ((μ⁻¹) ^ Fintype.card r * (μ • Cf - Afᵀ * Bf⁻¹ * Af).det) :=
      heq.symm
    _ = (μ ^ Fintype.card p * (μ⁻¹) ^ Fintype.card r) * Bf.det *
        (μ • Cf - Afᵀ * Bf⁻¹ * Af).det := by ring
    _ = Cf.det * (μ ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) * (Bf.det / Cf.det) *
        (μ • Cf - Afᵀ * Bf⁻¹ * Af).det) := by
      rw [hpow]; field_simp [hCf_ne]

/-- ECON Theorem A.5.
For invertible `p × p` matrix `B`, invertible `r × r` matrix `C`, and `p × r` matrix `A`,
`det(μ B - A C⁻¹ Aᵀ) = μ^{p - r} (det B / det C) det(μ C - Aᵀ B⁻¹ A)` for all `μ ≠ 0` over
`ℝ` and `ℂ`, so both generalized eigenvalue problems (A.8) and (A.9) share their nonzero roots
with equal algebraic multiplicity. Moreover, when `B > 0` and `C > 0`, any nonzero generalized
eigenpair `(μ, v)` of (A.8) satisfies `μ > 0`, and `w = μ^{-1/2} C⁻¹ Aᵀ v` is a nonzero
generalized eigenvector of (A.9) preserving normalization `vᵀ B v = 1 → wᵀ C w = 1`. -/
theorem theorem_A_5 {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    (A : Matrix p r ℝ) (B : Matrix p p ℝ) (C : Matrix r r ℝ) :
    (IsUnit B → IsUnit C →
      (∀ {μ : ℝ}, μ ≠ 0 →
        (μ • B - A * C⁻¹ * Aᵀ).det =
          μ ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) * (B.det / C.det) *
            (μ • C - Aᵀ * B⁻¹ * A).det) ∧
      (∀ {μ : ℂ}, μ ≠ 0 →
        (μ • B.map Complex.ofRealHom -
            A.map Complex.ofRealHom * (C.map Complex.ofRealHom)⁻¹ *
              (A.map Complex.ofRealHom)ᵀ).det =
          μ ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) * ((B.det : ℂ) / (C.det : ℂ)) *
            (μ • C.map Complex.ofRealHom -
              (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
                A.map Complex.ofRealHom).det) ∧
      (∀ {μ : ℂ}, μ ≠ 0 →
        Polynomial.rootMultiplicity μ
          ((Polynomial.C (1 : ℂ) * Polynomial.X) •
              (B.map Complex.ofRealHom).map Polynomial.C -
            (A * C⁻¹ * Aᵀ).map (Polynomial.C ∘ Complex.ofRealHom)).det =
        Polynomial.rootMultiplicity μ
          ((Polynomial.C (1 : ℂ) * Polynomial.X) •
              (C.map Complex.ofRealHom).map Polynomial.C -
            (Aᵀ * B⁻¹ * A).map (Polynomial.C ∘ Complex.ofRealHom)).det)) ∧
    (B.PosDef → C.PosDef → ∀ {μ : ℝ} {v : p → ℝ},
      μ ≠ 0 → v ≠ 0 → (A * C⁻¹ * Aᵀ) *ᵥ v = μ • (B *ᵥ v) →
        0 < μ ∧
        let w : r → ℝ := (Real.sqrt μ)⁻¹ • ((C⁻¹ * Aᵀ) *ᵥ v)
        w ≠ 0 ∧ (Aᵀ * B⁻¹ * A) *ᵥ w = μ • (C *ᵥ w) ∧
          (v ⬝ᵥ (B *ᵥ v) = 1 → w ⬝ᵥ (C *ᵥ w) = 1)) := by
  refine ⟨fun hB hC => ?_, fun hB hC μ v hμ hv heig => ?_⟩
  · have hBC : IsUnit (B.map Complex.ofRealHom) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det B).mp hB).map Complex.ofRealHom
    have hCC : IsUnit (C.map Complex.ofRealHom) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det C).mp hC).map Complex.ofRealHom
    have hBC_C : ∀ {μ : ℂ}, μ ≠ 0 →
        (μ • B.map Complex.ofRealHom -
            A.map Complex.ofRealHom * (C.map Complex.ofRealHom)⁻¹ *
              (A.map Complex.ofRealHom)ᵀ).det =
          μ ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) * ((B.det : ℂ) / (C.det : ℂ)) *
            (μ • C.map Complex.ofRealHom -
              (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
                A.map Complex.ofRealHom).det := by
      intro μ hμ
      have h := det_dual_pencil_field (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
        (C.map Complex.ofRealHom) hBC hCC hμ
      have hBd : (B.map Complex.ofRealHom).det = (B.det : ℂ) := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.ofRealHom_eq_coe]
      have hCd : (C.map Complex.ofRealHom).det = (C.det : ℂ) := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.ofRealHom_eq_coe]
      rwa [hBd, hCd] at h
    refine ⟨fun hμ => det_dual_pencil_field A B C hB hC hμ, hBC_C, fun {μ} hμ => ?_⟩
    set P₁ : ℂ[X] := ((Polynomial.C (1 : ℂ) * Polynomial.X) •
        (B.map Complex.ofRealHom).map Polynomial.C -
      (A * C⁻¹ * Aᵀ).map (Polynomial.C ∘ Complex.ofRealHom)).det
    set P₂ : ℂ[X] := ((Polynomial.C (1 : ℂ) * Polynomial.X) •
        (C.map Complex.ofRealHom).map Polynomial.C -
      (Aᵀ * B⁻¹ * A).map (Polynomial.C ∘ Complex.ofRealHom)).det
    let c : ℂ := (B.det : ℂ) / (C.det : ℂ)
    have hc : c ≠ 0 := div_ne_zero
      (by exact_mod_cast ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero)
      (by exact_mod_cast ((Matrix.isUnit_iff_isUnit_det C).mp hC).ne_zero)
    have hBinv_map : (B.map Complex.ofRealHom)⁻¹ = B⁻¹.map Complex.ofRealHom := by
      have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
      apply Matrix.inv_eq_right_inv
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        Matrix.mul_nonsing_inv B hBdet, map_one]
    have hCinv_map : (C.map Complex.ofRealHom)⁻¹ = C⁻¹.map Complex.ofRealHom := by
      have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
      apply Matrix.inv_eq_right_inv
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        Matrix.mul_nonsing_inv C hCdet, map_one]
    have heval₁ : ∀ z : ℂ, P₁.eval z =
        (z • B.map Complex.ofRealHom -
          A.map Complex.ofRealHom * (C.map Complex.ofRealHom)⁻¹ *
            (A.map Complex.ofRealHom)ᵀ).det := by
      intro z
      have hprod1 : (A * C⁻¹ * Aᵀ).map Complex.ofRealHom =
          A.map Complex.ofRealHom * (C.map Complex.ofRealHom)⁻¹ *
            (A.map Complex.ofRealHom)ᵀ := by
        rw [hCinv_map]
        ext i j
        simp [Matrix.mul_apply, Finset.sum_mul]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, ← hprod1]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, one_mul, Function.comp_apply]
    have heval₂ : ∀ z : ℂ, P₂.eval z =
        (z • C.map Complex.ofRealHom -
          (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
            A.map Complex.ofRealHom).det := by
      intro z
      have hprod2 : (Aᵀ * B⁻¹ * A).map Complex.ofRealHom =
          (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
            A.map Complex.ofRealHom := by
        rw [hBinv_map]
        ext i j
        simp [Matrix.mul_apply, Finset.sum_mul]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, ← hprod2]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, one_mul, Function.comp_apply]
    have hpoly : Polynomial.X ^ Fintype.card r * P₁ =
        Polynomial.C c * (Polynomial.X ^ Fintype.card p * P₂) := by
      by_contra hne
      let Q : ℂ[X] := Polynomial.X ^ Fintype.card r * P₁ -
        Polynomial.C c * (Polynomial.X ^ Fintype.card p * P₂)
      have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hne
      have hQ_eval : ∀ z : ℂ, z ≠ 0 → Q.eval z = 0 := by
        intro z hz
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [heval₁ z, heval₂ z, hBC_C hz]
        have hzpow : z ^ Fintype.card r * z ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) =
            z ^ Fintype.card p := by
          rw [← zpow_natCast z (Fintype.card r), ← zpow_add₀ hz, add_sub_cancel, zpow_natCast]
        calc z ^ Fintype.card r *
            (z ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) * c *
              (z • C.map Complex.ofRealHom -
                (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
                  A.map Complex.ofRealHom).det) -
            c * (z ^ Fintype.card p *
              (z • C.map Complex.ofRealHom -
                (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
                  A.map Complex.ofRealHom).det)
          _ = (z ^ Fintype.card r * z ^ ((Fintype.card p : ℤ) - (Fintype.card r : ℤ)) -
              z ^ Fintype.card p) * c *
              (z • C.map Complex.ofRealHom -
                (A.map Complex.ofRealHom)ᵀ * (B.map Complex.ofRealHom)⁻¹ *
                  A.map Complex.ofRealHom).det := by ring
          _ = 0 := by rw [hzpow, sub_self, zero_mul, zero_mul]
      let S_pts : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun n : ℕ => ((n + 1 : ℕ) : ℂ))
      have hcard_S : S_pts.card = Q.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by exact_mod_cast Nat.succ.inj (by exact_mod_cast hab)),
          Finset.card_range]
      have hsub : S_pts ⊆ Q.roots.toFinset := by
        intro z hz
        simp only [S_pts, Finset.mem_image, Finset.mem_range] at hz
        obtain ⟨n, _, rfl⟩ := hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
        exact hQ_eval _ (by exact_mod_cast Nat.succ_ne_zero n)
      have hle1 : S_pts.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      have hle2 : Q.roots.toFinset.card ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
      have hle3 : Multiset.card Q.roots ≤ Q.natDegree := Polynomial.card_roots' Q
      omega
    have hX_ne : ∀ n : ℕ, Polynomial.rootMultiplicity μ (Polynomial.X ^ n : ℂ[X]) = 0 := by
      intro n; apply Polynomial.rootMultiplicity_eq_zero; simp [hμ]
    by_cases hP₂0 : P₂ = 0
    · have hP₁0 : P₁ = 0 := by
        have : Polynomial.X ^ Fintype.card r * P₁ = 0 := by rw [hpoly, hP₂0, mul_zero, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
      rw [hP₁0, hP₂0]
    · have hXP₂ : Polynomial.X ^ Fintype.card p * P₂ ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hP₂0
      have hRHS_ne : Polynomial.C c * (Polynomial.X ^ Fintype.card p * P₂) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hXP₂
      have hLHS_ne : Polynomial.X ^ Fintype.card r * P₁ ≠ 0 := hpoly ▸ hRHS_ne
      have hm := congr_arg (Polynomial.rootMultiplicity μ) hpoly
      rw [Polynomial.rootMultiplicity_mul hLHS_ne, Polynomial.rootMultiplicity_mul hRHS_ne,
        Polynomial.rootMultiplicity_mul hXP₂, Polynomial.rootMultiplicity_C,
        hX_ne, hX_ne, zero_add, zero_add, zero_add] at hm
      exact hm
  · have hBv_pos : 0 < v ⬝ᵥ (B *ᵥ v) := by
      simpa [star_trivial] using hB.dotProduct_mulVec_pos hv
    have hCinv_pd : C⁻¹.PosDef := hC.inv
    have hACA_psd : (A * C⁻¹ * Aᵀ).PosSemidef := by
      have := hCinv_pd.posSemidef.conjTranspose_mul_mul_same Aᵀ
      simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
    have hACA_nn : 0 ≤ v ⬝ᵥ ((A * C⁻¹ * Aᵀ) *ᵥ v) := by
      simpa [star_trivial] using hACA_psd.dotProduct_mulVec_nonneg v
    have hquad : v ⬝ᵥ ((A * C⁻¹ * Aᵀ) *ᵥ v) = μ * (v ⬝ᵥ (B *ᵥ v)) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hμ_nn : 0 ≤ μ := nonneg_of_mul_nonneg_left (hquad ▸ hACA_nn) hBv_pos
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn hμ.symm
    refine ⟨hμ_pos, ?_⟩
    intro w
    have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
    have hmul_sqrt : (Real.sqrt μ)⁻¹ * μ = Real.sqrt μ :=
      (inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne').mpr (Real.mul_self_sqrt hμ_pos.le).symm
    have hAw : A *ᵥ w = Real.sqrt μ • (B *ᵥ v) := by
      dsimp [w]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, heig, smul_smul, hmul_sqrt]
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, Matrix.mulVec_zero] at hAw
      have hBv0 : B *ᵥ v = 0 := (smul_eq_zero.mp hAw.symm).resolve_left hsqrt_pos.ne'
      have : v ⬝ᵥ (B *ᵥ v) = 0 := by rw [hBv0, dotProduct_zero]
      linarith
    have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
    have hw_eig : (Aᵀ * B⁻¹ * A) *ᵥ w = μ • (C *ᵥ w) := by
      have hsqrt_eq : Real.sqrt μ = μ * (Real.sqrt μ)⁻¹ := by rw [mul_comm, hmul_sqrt]
      calc (Aᵀ * B⁻¹ * A) *ᵥ w
        _ = (Aᵀ * B⁻¹) *ᵥ (A *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Real.sqrt μ • ((Aᵀ * (B⁻¹ * B)) *ᵥ v) := by
          rw [hAw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Real.sqrt μ • (Aᵀ *ᵥ v) := by rw [Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one]
        _ = Real.sqrt μ • ((C * C⁻¹ * Aᵀ) *ᵥ v) := by
          rw [Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
        _ = μ • (C *ᵥ w) := by
          dsimp [w]
          rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          conv_lhs => rw [hsqrt_eq]
    have hw_norm : v ⬝ᵥ (B *ᵥ v) = 1 → w ⬝ᵥ (C *ᵥ w) = 1 := by
      intro hv1
      have hCsymm : Cᵀ = C := by
        simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
      have hCinvsymm : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCsymm]
      dsimp [w]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hinner : ((C⁻¹ * Aᵀ) *ᵥ v) ⬝ᵥ (C *ᵥ ((C⁻¹ * Aᵀ) *ᵥ v)) = μ * (v ⬝ᵥ (B *ᵥ v)) := by
        rw [← hquad, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
        have hmat : (C⁻¹ * Aᵀ)ᵀ * C * (C⁻¹ * Aᵀ) = A * C⁻¹ * Aᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, hCinvsymm]
          calc A * C⁻¹ * C * (C⁻¹ * Aᵀ)
            _ = A * (C⁻¹ * C) * C⁻¹ * Aᵀ := by simp only [Matrix.mul_assoc]
            _ = A * C⁻¹ * Aᵀ := by rw [Matrix.nonsing_inv_mul C hCdet, Matrix.mul_one]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hmat, ← Matrix.dotProduct_mulVec]
      rw [hinner, hv1, mul_one, hmul_sqrt, inv_mul_cancel₀ hsqrt_pos.ne']
    exact ⟨hw_ne, hw_eig, hw_norm⟩

/-- ECON Theorem A.5.
The eigenvector maps `v ↦ μ^{-1/2} C⁻¹ Aᵀ v` and `w ↦ μ^{-1/2} B⁻¹ A w` are mutually inverse on
the generalized eigenvectors of (A.8) and (A.9) for `μ > 0`. -/
theorem theorem_A_5_roundtrip {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p]
    [DecidableEq r] (A : Matrix p r ℝ) (B : Matrix p p ℝ) (C : Matrix r r ℝ) {μ : ℝ}
    (hμ : 0 < μ) :
    (IsUnit B → ∀ v : p → ℝ, (A * C⁻¹ * Aᵀ) *ᵥ v = μ • (B *ᵥ v) →
      (Real.sqrt μ)⁻¹ • ((B⁻¹ * A) *ᵥ ((Real.sqrt μ)⁻¹ • ((C⁻¹ * Aᵀ) *ᵥ v))) = v) ∧
    (IsUnit C → ∀ w : r → ℝ, (Aᵀ * B⁻¹ * A) *ᵥ w = μ • (C *ᵥ w) →
      (Real.sqrt μ)⁻¹ • ((C⁻¹ * Aᵀ) *ᵥ ((Real.sqrt μ)⁻¹ • ((B⁻¹ * A) *ᵥ w))) = w) := by
  have hs : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * μ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  refine ⟨fun hB v heig => ?_, fun hC w heig => ?_⟩
  · have h1 : (B⁻¹ * A) *ᵥ ((C⁻¹ * Aᵀ) *ᵥ v) = μ • v := by
      rw [Matrix.mulVec_mulVec,
        show B⁻¹ * A * (C⁻¹ * Aᵀ) = B⁻¹ * (A * C⁻¹ * Aᵀ) by simp only [Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB), Matrix.one_mulVec]
    rw [Matrix.mulVec_smul, h1, smul_smul, smul_smul, hs, one_smul]
  · have h1 : (C⁻¹ * Aᵀ) *ᵥ ((B⁻¹ * A) *ᵥ w) = μ • w := by
      rw [Matrix.mulVec_mulVec,
        show C⁻¹ * Aᵀ * (B⁻¹ * A) = C⁻¹ * (Aᵀ * B⁻¹ * A) by simp only [Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC), Matrix.one_mulVec]
    rw [Matrix.mulVec_smul, h1, smul_smul, smul_smul, hs, one_smul]

/-- ECON Theorem A.5.
Eigenvector transfer (A.10) under invertibility of `B` and `C` alone, with no symmetry or
definiteness: over any field, if `μ = s * s` with `s ≠ 0` and `v ≠ 0` solves (A.8), then
`w = s⁻¹ C⁻¹ Aᵀ v` is nonzero and solves (A.9). Over `ℝ` take `s = √μ` for `μ > 0`. Over `ℂ`
any square root of a nonzero `μ` works. -/
theorem theorem_A_5_eigvec_isUnit {𝕜 p r : Type*} [Field 𝕜] [Fintype p] [Fintype r]
    [DecidableEq p] [DecidableEq r] (A : Matrix p r 𝕜) (B : Matrix p p 𝕜) (C : Matrix r r 𝕜)
    (hB : IsUnit B) (hC : IsUnit C) {s : 𝕜} (hs : s ≠ 0) {v : p → 𝕜} (hv : v ≠ 0)
    (heig : (A * C⁻¹ * Aᵀ) *ᵥ v = (s * s) • (B *ᵥ v)) :
    let w : r → 𝕜 := s⁻¹ • ((C⁻¹ * Aᵀ) *ᵥ v)
    w ≠ 0 ∧ (Aᵀ * B⁻¹ * A) *ᵥ w = (s * s) • (C *ᵥ w) := by
  intro w
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hCd : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hL : (Aᵀ * B⁻¹ * A) *ᵥ ((C⁻¹ * Aᵀ) *ᵥ v) = (s * s) • (Aᵀ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec,
      show Aᵀ * B⁻¹ * A * (C⁻¹ * Aᵀ) = Aᵀ * B⁻¹ * (A * C⁻¹ * Aᵀ) by simp only [Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul B hBd, Matrix.mul_one]
  have hR : C *ᵥ ((C⁻¹ * Aᵀ) *ᵥ v) = Aᵀ *ᵥ v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCd, Matrix.one_mul]
  refine ⟨fun hw0 => ?_, ?_⟩
  · have h0 : (C⁻¹ * Aᵀ) *ᵥ v = 0 := (smul_eq_zero.mp hw0).resolve_left (inv_ne_zero hs)
    have h2 : (A * C⁻¹ * Aᵀ) *ᵥ v = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [heig] at h2
    have hBv : B *ᵥ v = 0 := (smul_eq_zero.mp h2).resolve_left (mul_ne_zero hs hs)
    apply hv
    have h3 := congrArg (fun x => B⁻¹ *ᵥ x) hBv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBd, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
  · simp only [w, Matrix.mulVec_smul, hL, hR, smul_smul]
    congr 1
    ring

private lemma lowerTriangular_diag_inv {r : Type*} [Fintype r] [LinearOrder r]
    {L : Matrix r r ℝ} (hL : L.IsLowerTriangular) (hu : IsUnit L) (i : r) :
    L⁻¹ i i = (L i i)⁻¹ := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hu
  let _ : Invertible L := hu.invertible
  have hLinv : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL
  have hmul : (L * L⁻¹) i i = 1 := by rw [Matrix.mul_nonsing_inv L hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hmul
  have hsum : ∑ j, L i j * L⁻¹ j i = L i i * L⁻¹ i i := by
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
    rcases lt_or_gt_of_ne hj with hij | hji
    · rw [hLinv hij, mul_zero]
    · rw [hL hji, zero_mul]
  rw [hsum] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma cholesky_exists_unique {r : Type*} [Fintype r] [LinearOrder r] [WellFoundedLT r]
    [LocallyFiniteOrderBot r] {S : Matrix r r ℝ} (hS : S.PosDef) :
    ∃! L : Matrix r r ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ S = L * Lᵀ := by
  classical
  have hLDL := LDL.lower_conj_diag hS
  rw [conjTranspose_eq_transpose_of_trivial] at hLDL
  let L₀ : Matrix r r ℝ := LDL.lower hS
  have hL₀_tri : L₀.IsLowerTriangular := LDL.isLowerTriangular_lower hS
  have hL₀_unit : IsUnit L₀ := by
    change IsUnit (LDL.lowerInv hS)⁻¹
    exact Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_of_invertible _)
  have hL₀_det : L₀.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det L₀).mp hL₀_unit).ne_zero
  have hL₀_det_eq : L₀.det = ∏ i, L₀ i i := Matrix.det_of_isLowerTriangular L₀ hL₀_tri
  rw [hL₀_det_eq] at hL₀_det
  have hL₀_diag_ne : ∀ i, L₀ i i ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp hL₀_det) i (Finset.mem_univ i)
  have hD_pos : ∀ i, 0 < LDL.diagEntries hS i := by
    intro i
    have hv_ne : LDL.lowerInv hS i ≠ 0 := by
      intro h0
      have hdet0 : (LDL.lowerInv hS).det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (by simp [h0])
      exact (isUnit_of_invertible (LDL.lowerInv hS) |>
        (Matrix.isUnit_iff_isUnit_det _).mp).ne_zero hdet0
    simpa [LDL.diagEntries, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] using
      hS.dotProduct_mulVec_pos hv_ne
  let d : r → ℝ := fun i =>
    (if 0 < L₀ i i then 1 else -1) * Real.sqrt (LDL.diagEntries hS i)
  let L : Matrix r r ℝ := L₀ * Matrix.diagonal d
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij; dsimp [L]; rw [Matrix.mul_diagonal, hL₀_tri hij, zero_mul]
  have hL_pos : ∀ i, 0 < L i i := by
    intro i; dsimp [L, d]; rw [Matrix.mul_diagonal]
    have hsqrt : 0 < Real.sqrt (LDL.diagEntries hS i) := Real.sqrt_pos.mpr (hD_pos i)
    rcases lt_or_gt_of_ne (hL₀_diag_ne i) with hneg | hpos
    · have : ¬ 0 < L₀ i i := not_lt.mpr hneg.le
      simp only [this, ↓reduceIte]; nlinarith
    · simp only [hpos, ↓reduceIte, one_mul]; exact mul_pos hpos hsqrt
  have hL_eq : S = L * Lᵀ := by
    dsimp [L]; rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hdd : Matrix.diagonal d * Matrix.diagonal d = LDL.diag hS := by
      rw [Matrix.diagonal_mul_diagonal, LDL.diag]
      congr 1; ext i; dsimp [d]
      have hsq1 : (if 0 < L₀ i i then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      calc ((if 0 < L₀ i i then (1 : ℝ) else -1) * Real.sqrt (LDL.diagEntries hS i)) *
            ((if 0 < L₀ i i then (1 : ℝ) else -1) * Real.sqrt (LDL.diagEntries hS i))
        _ = (if 0 < L₀ i i then (1 : ℝ) else -1) ^ 2 *
            (Real.sqrt (LDL.diagEntries hS i) * Real.sqrt (LDL.diagEntries hS i)) := by ring
        _ = LDL.diagEntries hS i := by rw [hsq1, one_mul, Real.mul_self_sqrt (hD_pos i).le]
    calc S
      _ = L₀ * LDL.diag hS * L₀ᵀ := hLDL.symm
      _ = L₀ * (Matrix.diagonal d * Matrix.diagonal d) * L₀ᵀ := by rw [hdd]
      _ = L₀ * Matrix.diagonal d * (Matrix.diagonal d * L₀ᵀ) := by simp only [Matrix.mul_assoc]
  refine ⟨L, ⟨hL_tri, hL_pos, hL_eq⟩, ?_⟩
  rintro L₁ ⟨hL₁_tri, hL₁_pos, hL₁_eq⟩
  have hunit : ∀ {M : Matrix r r ℝ}, M.IsLowerTriangular → (∀ i, 0 < M i i) → IsUnit M := by
    intro M htri hpos
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular M htri, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ => (hpos i).ne'
  have hL_u : IsUnit L := hunit hL_tri hL_pos
  have hL₁_u : IsUnit L₁ := hunit hL₁_tri hL₁_pos
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL_u
  let _ : Invertible L := hL_u.invertible
  have hLinv_tri : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL_tri
  let U : Matrix r r ℝ := L⁻¹ * L₁
  have hU_tri : U.IsLowerTriangular := hLinv_tri.mul hL₁_tri
  have hU_u : IsUnit U := (Matrix.isUnit_nonsing_inv_iff.mpr hL_u).mul hL₁_u
  let _ : Invertible U := hU_u.invertible
  have hUUT : U * Uᵀ = 1 := by
    dsimp [U]; rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc L⁻¹ * L₁ * (L₁ᵀ * (Lᵀ)⁻¹)
      _ = L⁻¹ * (L₁ * L₁ᵀ) * (Lᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (L * Lᵀ) * (Lᵀ)⁻¹ := by rw [← hL₁_eq, ← hL_eq]
      _ = (L⁻¹ * L) * (Lᵀ * (Lᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        have hLT_det : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
        rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_nonsing_inv Lᵀ hLT_det, Matrix.mul_one]
  have hUT_lower : Uᵀ.IsLowerTriangular := by
    rw [(Matrix.inv_eq_right_inv hUUT).symm]
    exact blockTriangular_inv_of_blockTriangular hU_tri
  have hU_diag : ∀ i j, i ≠ j → U i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hU_tri hlt
    · simpa [Matrix.transpose_apply] using hUT_lower hgt
  have hU_pos : ∀ i, 0 < U i i := by
    intro i; dsimp [U]; rw [Matrix.mul_apply]
    have hsingle : ∑ j, L⁻¹ i j * L₁ j i = L⁻¹ i i * L₁ i i := by
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
      rcases lt_or_gt_of_ne hj with hij | hji
      · rw [hL₁_tri hij, mul_zero]
      · rw [hLinv_tri hji, zero_mul]
    rw [hsingle, lowerTriangular_diag_inv hL_tri hL_u i]
    exact mul_pos (inv_pos.mpr (hL_pos i)) (hL₁_pos i)
  have hU_one : U = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsq : U i i * U i i = 1 := by
        have h1 := congr_fun (congr_fun hUUT i) i
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
        have hsingle : ∑ m, U i m * Uᵀ m i = U i i * U i i := by
          refine Finset.sum_eq_single i (fun m _ hm => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
          rw [hU_diag i m hm.symm, zero_mul]
        rwa [hsingle] at h1
      rw [Matrix.one_apply_eq]; nlinarith [hU_pos i]
    · rw [hU_diag i j hij, Matrix.one_apply_ne hij]
  calc L₁
    _ = L * U := by dsimp [U]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_det, Matrix.one_mul]
    _ = L * 1 := by rw [hU_one]
    _ = L := Matrix.mul_one L

/-- ECON Result (A.17 existence of the QR decomposition).
Existence and uniqueness of both the Cholesky decomposition (`Definition A.16`: every positive
definite `r × r` matrix `S` has a unique lower-triangular factor `L` with strictly positive
diagonal satisfying `S = L * Lᵀ`) and the thin QR decomposition (`Result A.17`: every `k × r`
matrix `A` of full column rank `A.rank = card r` satisfies `card r ≤ card k` and has a unique
pair `(Q, R)` with `Qᵀ * Q = 1`, `R` upper-triangular with strictly positive diagonal, and
`A = Q * R`). -/
theorem result_A_17_existence_qr_decomposition
    {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k]
    [LinearOrder r] [WellFoundedLT r] [LocallyFiniteOrderBot r] :
    (∀ {S : Matrix r r ℝ}, S.PosDef →
      ∃! L : Matrix r r ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ S = L * Lᵀ) ∧
    (∀ {A : Matrix k r ℝ}, A.rank = Fintype.card r →
      Fintype.card r ≤ Fintype.card k ∧
        ∃! QR : Matrix k r ℝ × Matrix r r ℝ,
          QR.1ᵀ * QR.1 = 1 ∧ QR.2.IsUpperTriangular ∧ (∀ i, 0 < QR.2 i i) ∧ A = QR.1 * QR.2) := by
  refine ⟨fun hS => cholesky_exists_unique hS, fun {A} hrank => ?_⟩
  have hle : Fintype.card r ≤ Fintype.card k := by
    rw [← hrank]; exact Matrix.rank_le_card_height A
  have hinj : Function.Injective A.mulVecLin := by
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hnull
    have hrange : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
    rw [hrange, hrank] at hnull
    have hker0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  have hATA : (Aᵀ * A).PosDef := by
    have h1 : (1 : Matrix k k ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj
  obtain ⟨L, ⟨hL_tri, hL_pos, hL_eq⟩, hL_uniq⟩ := cholesky_exists_unique hATA
  let R : Matrix r r ℝ := Lᵀ
  have hR_tri : R.IsUpperTriangular := hL_tri.transpose
  have hR_pos : ∀ i, 0 < R i i := fun i => hL_pos i
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri,
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ => (hR_pos i).ne'
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  let Q : Matrix k r ℝ := A * R⁻¹
  have hA_QR : A = Q * R := by
    dsimp [Q]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
  have hQTQ : Qᵀ * Q = 1 := by
    dsimp [Q]
    have hRT_det : IsUnit Rᵀ.det := by rwa [Matrix.det_transpose]
    calc (A * R⁻¹)ᵀ * (A * R⁻¹)
      _ = (R⁻¹)ᵀ * (Aᵀ * A) * R⁻¹ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Rᵀ)⁻¹ * (Rᵀ * R) * R⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hL_eq]; dsimp [R]; rw [Matrix.transpose_transpose]
      _ = ((Rᵀ)⁻¹ * Rᵀ) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul Rᵀ hRT_det, Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
  refine ⟨hle, ⟨(Q, R), ⟨hQTQ, hR_tri, hR_pos, hA_QR⟩, ?_⟩⟩
  rintro ⟨Q₁, R₁⟩ ⟨hQ₁, hR₁_tri, hR₁_pos, hA₁⟩
  have hL₁_eq : Aᵀ * A = R₁ᵀ * (R₁ᵀ)ᵀ := by
    rw [hA₁, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc R₁ᵀ * Q₁ᵀ * (Q₁ * R₁)
      _ = R₁ᵀ * (Q₁ᵀ * Q₁) * R₁ := by simp only [Matrix.mul_assoc]
      _ = R₁ᵀ * R₁ := by rw [hQ₁, Matrix.mul_one]
  have hR₁T_eq : R₁ᵀ = L := hL_uniq R₁ᵀ ⟨hR₁_tri.transpose, fun i => hR₁_pos i, hL₁_eq⟩
  have hR₁_eq : R₁ = R := by rw [← Matrix.transpose_transpose R₁, hR₁T_eq]
  subst hR₁_eq
  have hQ₁_eq : Q₁ = Q := by
    dsimp [Q]; rw [hA₁, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
  exact Prod.ext hQ₁_eq rfl

end GenEigenAndQR

/-! ### Matrix Derivatives and Jacobi's Formula (`Theorem A.6`) -/

section MatrixDerivatives

open Matrix Finset
open scoped Matrix.Norms.Elementwise

/-- ECON Theorem A.6.
Continuous linear functional `H ↦ (B * H).trace` on `Matrix k r ℝ` (under the elementwise matrix
norm), representing the Fréchet derivative `dX ↦ tr(B · dX)` with `(i, j)` coordinate partial
derivative `(Bᵀ)_{i j} = B j i`. -/
def matrixTraceInnerCLM {k r : Type*} [Fintype k] [Fintype r]
    (B : Matrix r k ℝ) : Matrix k r ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => (B * H).trace
      map_add' := fun H₁ H₂ => by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c H => by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

private lemma differentiable_det {k : Type*} [Fintype k] [DecidableEq k] :
    Differentiable ℝ (Matrix.det : Matrix k k ℝ → ℝ) := by
  have hdet_eq : (Matrix.det : Matrix k k ℝ → ℝ) =
      fun A => ∑ σ : Equiv.Perm k, (Equiv.Perm.sign σ : ℝ) * ∏ i : k, A (σ i) i := by
    ext A; simp [Matrix.det_apply']
  rw [hdet_eq]
  refine Differentiable.fun_sum (𝕜 := ℝ) fun σ _ => Differentiable.const_mul ?_ _
  have hprod : ∀ (s : Finset k), Differentiable ℝ (fun A : Matrix k k ℝ => ∏ i ∈ s, A (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using differentiable_const (1 : ℝ)
    | @insert a s ha ih =>
      have hfn : (fun A : Matrix k k ℝ => ∏ i ∈ insert a s, A (σ i) i) =
          fun A => A (σ a) a * ∏ i ∈ s, A (σ i) i := by
        ext A; exact Finset.prod_insert ha
      rw [hfn]
      let proj : Matrix k k ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A => A (σ a) a
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact proj.toContinuousLinearMap.differentiable.mul ih
  exact hprod Finset.univ

private lemma matrixTraceInnerCLM_single {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] (B : Matrix r k ℝ) (i : k) (j : r) :
    matrixTraceInnerCLM B (Matrix.single i j (1 : ℝ)) = B j i := by
  change (B * Matrix.single i j (1 : ℝ)).trace = B j i
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun p _ hp => ?_) (fun h => absurd (Finset.mem_univ j) h)]
  · rw [Finset.sum_eq_single i (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · simp
    · simp [hq.symm]
  · refine Finset.sum_eq_zero fun q _ => ?_
    simp [hp.symm]

private lemma comp_matrix_line {k r : Type*} [Fintype k] [Fintype r]
    {f : Matrix k r ℝ → ℝ} {f' : Matrix k r ℝ →L[ℝ] ℝ} {A : Matrix k r ℝ}
    (hf : HasFDerivAt f f' A) (E : Matrix k r ℝ) :
    HasDerivAt (fun t : ℝ => f (A + t • E)) (f' E) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hf_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  let g : ℝ → Matrix k r ℝ := fun t => t • E
  have hg_tendsto : Filter.Tendsto g (nhds 0) (nhds 0) := by
    have hcont : Continuous g := continuous_id.smul continuous_const
    simpa [g] using hcont.tendsto 0
  have hcomp : (fun t : ℝ => f (A + g t) - f A - f' (g t)) =o[nhds 0] g :=
    hf_o.comp_tendsto hg_tendsto
  have hg_O : g =O[nhds 0] (fun t : ℝ => t) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖E‖, Filter.Eventually.of_forall fun t => ?_⟩
    simp only [g, norm_smul, mul_comm]
    exact le_rfl
  have hlittle := hcomp.trans_isBigO hg_O
  refine hlittle.congr' (Filter.Eventually.of_forall fun t => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp [g, map_smul, smul_eq_mul]

private lemma hasFDerivAt_det_jacobi {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℝ) :
    HasFDerivAt (Matrix.det : Matrix k k ℝ → ℝ) (matrixTraceInnerCLM A.adjugate) A := by
  have hdiff : HasFDerivAt (Matrix.det : Matrix k k ℝ → ℝ) (fderiv ℝ Matrix.det A) A :=
    differentiable_det.differentiableAt.hasFDerivAt
  suffices hfderiv : fderiv ℝ Matrix.det A = matrixTraceInnerCLM A.adjugate by rwa [← hfderiv]
  ext H
  have hH_decomp : H = ∑ i : k, ∑ j : k, H i j • Matrix.single i j (1 : ℝ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single r (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ r) h)]
    · rw [Finset.sum_eq_single s (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ s) h)]
      · simp
      · simp [hj]
    · refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
  conv_lhs => rw [hH_decomp]
  conv_rhs => rw [hH_decomp]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  congr 1
  let E : Matrix k k ℝ := Matrix.single i j 1
  have hd1 : HasDerivAt (fun t : ℝ => (A + t • E).det) ((fderiv ℝ Matrix.det A) E) 0 :=
    comp_matrix_line hdiff E
  have hdet_line : ∀ t : ℝ, (A + t • E).det = A.det + t * A.adjugate j i := by
    intro t
    have hupd : A + t • E = A.updateRow i (A i + t • Pi.single j 1) := by
      ext r s
      by_cases hr : r = i
      · subst hr
        by_cases hs : s = j
        · subst hs; simp [E]
        · simp [hs, Ne.symm hs, E]
      · simp [hr, Ne.symm hr, E]
    rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      Matrix.adjugate_apply]
  have hd2 : HasDerivAt (fun t : ℝ => (A + t • E).det) (A.adjugate j i) 0 := by
    simp_rw [hdet_line]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A.adjugate j i)).const_add A.det
  rw [hd1.unique hd2, ← matrixTraceInnerCLM_single A.adjugate i j]

private lemma quadForm_hasGradientAt {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (z : EuclideanSpace ℝ k) :
    HasGradientAt (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))
      (WithLp.toLp 2 ((M + Mᵀ) *ᵥ z.ofLp)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let B : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k :=
    (toEuclideanLin M).toContinuousLinearMap
  have hfn : (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) =
      fun y : EuclideanSpace ℝ k => @inner ℝ (EuclideanSpace ℝ k) _ y (B y) := by
    ext y
    simp [B, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hfn]
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ k => @inner ℝ (EuclideanSpace ℝ k) _ y (B y))
      ((fderivInnerCLM ℝ (z, B z)).comp ((ContinuousLinearMap.id ℝ _).prod B)) z :=
    (hasFDerivAt_id z).inner ℝ (B.hasFDerivAt (x := z))
  have heq_clm : ((fderivInnerCLM ℝ (z, B z)).comp ((ContinuousLinearMap.id ℝ _).prod B)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k) (WithLp.toLp 2 ((M + Mᵀ) *ᵥ z.ofLp)) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, B, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_comm (M *ᵥ h.ofLp) z.ofLp,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm (Mᵀ *ᵥ z.ofLp) h.ofLp, dotProduct_comm (M *ᵥ z.ofLp) h.ofLp, add_comm]
  exact heq_clm ▸ hfd

/-- ECON Theorem A.6.
Vector and matrix calculus rules. (1) `∇(aᵀ x) = ∇(xᵀ a) = a`. (2) `∂(xᵀ A)/∂x = A` and
`∂(A x)/∂xᵀ = A`. (3) `∇(xᵀ A x) = (A + Aᵀ) x`. (4) Hessian `∂²(xᵀ A x)/(∂x ∂xᵀ) = A + Aᵀ`.
(5) `d(tr(B X)) = tr(B · dX)` with entrywise derivative `∂ tr(B A)/∂ a_{i j} = (Bᵀ)_{i j}`.
(6) Jacobi's determinant derivative `d(det X) = tr(adj(A) · dX)` and, on `{det A ≠ 0}`
(where `Real.log x = log |x|`, matching `log(det A)` on `{det A > 0}`),
`d(log det X) = tr(A⁻¹ · dX)` with entrywise derivative `∂ log det A / ∂ a_{i j} = ((A⁻¹)ᵀ)_{i j}`. -/
theorem theorem_A_6 {k m r : Type*} [Fintype k] [Fintype m] [Fintype r]
    [DecidableEq k] [DecidableEq m] [DecidableEq r] :
    (∀ (a x : EuclideanSpace ℝ k),
      HasGradientAt (fun y : EuclideanSpace ℝ k => a.ofLp ⬝ᵥ y.ofLp) a x ∧
        HasGradientAt (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ a.ofLp) a x) ∧
    (∀ (A : Matrix k m ℝ) (x : k → ℝ),
      HasFDerivAt (fun y : k → ℝ => y ᵥ* A) (Matrix.vecMulLinear A).toContinuousLinearMap x ∧
        (LinearMap.toMatrix (Pi.basisFun ℝ k) (Pi.basisFun ℝ m) (Matrix.vecMulLinear A))ᵀ = A) ∧
    (∀ (A : Matrix m k ℝ) (x : k → ℝ),
      HasFDerivAt (fun y : k → ℝ => A *ᵥ y) A.mulVecLin.toContinuousLinearMap x ∧
        LinearMap.toMatrix (Pi.basisFun ℝ k) (Pi.basisFun ℝ m) A.mulVecLin = A) ∧
    (∀ (A : Matrix k k ℝ) (x : EuclideanSpace ℝ k),
      HasGradientAt (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ (A *ᵥ y.ofLp))
        (WithLp.toLp 2 ((A + Aᵀ) *ᵥ x.ofLp)) x) ∧
    (∀ (A : Matrix k k ℝ) (x : EuclideanSpace ℝ k),
      HasFDerivAt (gradient (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)))
        (toEuclideanLin (A + Aᵀ)).toContinuousLinearMap x) ∧
    (∀ (B : Matrix r k ℝ) (A : Matrix k r ℝ),
      HasFDerivAt (fun X : Matrix k r ℝ => (B * X).trace) (matrixTraceInnerCLM B) A ∧
      ∀ (i : k) (j : r),
        HasDerivAt (fun t : ℝ => (B * (A + t • Matrix.single i j 1)).trace) (Bᵀ i j) 0) ∧
    (∀ A : Matrix k k ℝ,
      HasFDerivAt (Matrix.det : Matrix k k ℝ → ℝ) (matrixTraceInnerCLM A.adjugate) A) ∧
    (∀ {A : Matrix k k ℝ}, A.det ≠ 0 →
      HasFDerivAt (fun X : Matrix k k ℝ => Real.log X.det) (matrixTraceInnerCLM A⁻¹) A ∧
      ∀ (i j : k),
        HasDerivAt (fun t : ℝ => Real.log (A + t • Matrix.single i j 1).det) ((A⁻¹)ᵀ i j) 0) := by
  refine ⟨?_, ?_, ?_, quadForm_hasGradientAt, ?_, ?_, hasFDerivAt_det_jacobi, ?_⟩
  · intro a x
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ k => a.ofLp ⬝ᵥ y.ofLp) a x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : (fun y : EuclideanSpace ℝ k => a.ofLp ⬝ᵥ y.ofLp) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k) a) := by
        ext y
        simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k) a).hasFDerivAt
    have h2 : HasGradientAt (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ a.ofLp) a x := by
      have : (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ a.ofLp) =
          (fun y : EuclideanSpace ℝ k => a.ofLp ⬝ᵥ y.ofLp) := by
        ext y; exact dotProduct_comm _ _
      rwa [this]
    exact ⟨h1, h2⟩
  · intro A x
    refine ⟨(Matrix.vecMulLinear A).toContinuousLinearMap.hasFDerivAt, ?_⟩
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.single_vecMul]
  · intro A x
    refine ⟨A.mulVecLin.toContinuousLinearMap.hasFDerivAt, ?_⟩
    ext i j
    simp [LinearMap.toMatrix_apply]
  · intro A x
    have hgrad_eq : gradient (fun y : EuclideanSpace ℝ k => y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) =
        (toEuclideanLin (A + Aᵀ)).toContinuousLinearMap := by
      ext z i
      rw [(quadForm_hasGradientAt A z).gradient]
      rfl
    rw [hgrad_eq]
    exact (toEuclideanLin (A + Aᵀ)).toContinuousLinearMap.hasFDerivAt
  · intro B A
    have hfd : HasFDerivAt (fun X : Matrix k r ℝ => (B * X).trace) (matrixTraceInnerCLM B) A :=
      (matrixTraceInnerCLM B).hasFDerivAt
    refine ⟨hfd, fun i j => ?_⟩
    have hd := comp_matrix_line hfd (Matrix.single i j 1)
    rwa [matrixTraceInnerCLM_single B i j] at hd
  · intro A hAdet
    have hjac := hasFDerivAt_det_jacobi A
    have hlog : HasFDerivAt (fun X : Matrix k k ℝ => Real.log X.det)
        ((A.det)⁻¹ • matrixTraceInnerCLM A.adjugate) A :=
      (Real.hasDerivAt_log hAdet).comp_hasFDerivAt A hjac
    have heqL : (A.det)⁻¹ • matrixTraceInnerCLM A.adjugate = matrixTraceInnerCLM A⁻¹ := by
      ext H
      change (A.det)⁻¹ * (A.adjugate * H).trace = (A⁻¹ * H).trace
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hfd : HasFDerivAt (fun X : Matrix k k ℝ => Real.log X.det) (matrixTraceInnerCLM A⁻¹) A :=
      heqL ▸ hlog
    refine ⟨hfd, fun i j => ?_⟩
    have hd := comp_matrix_line hfd (Matrix.single i j 1)
    rwa [matrixTraceInnerCLM_single A⁻¹ i j] at hd

end MatrixDerivatives

/-! ### Extrema of Quadratic Forms (`Result A.15` ×4) -/

section QuadraticFormExtrema

open Matrix Finset
open scoped MatrixOrder

private theorem symmIsSymmetric {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    (toEuclideanLin A).IsSymmetric := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymmetric_toEuclideanLin_iff.mpr hH

private def symmEigenvalues {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    Fin k → ℝ :=
  (symmIsSymmetric hA).eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))

private def symmEigenvectors {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r j =>
    ((symmIsSymmetric hA).eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)) j).ofLp r

private lemma symmEigenvalues_antitone {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    Antitone (symmEigenvalues hA) :=
  (symmIsSymmetric hA).eigenvalues_antitone _

private lemma mul_self_transpose_of_transpose_mul_self {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hdet : IsUnit Q.det := by
    have hd := congr_arg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    exact IsUnit.mk0 Q.det (fun h0 => by rw [h0, zero_mul] at hd; exact zero_ne_one hd)
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ
  rw [← hinv, Matrix.mul_nonsing_inv Q hdet]

private lemma symmEigenvectors_transpose_mul_self {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) :
    (symmEigenvectors hA)ᵀ * symmEigenvectors hA = 1 := by
  let b := (symmIsSymmetric hA).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  ext i j
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  have hij := horth i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hij
  simpa [symmEigenvectors, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hij

private lemma symmEigenvectors_mul_transpose_self {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) :
    symmEigenvectors hA * (symmEigenvectors hA)ᵀ = 1 :=
  mul_self_transpose_of_transpose_mul_self (symmEigenvectors_transpose_mul_self hA)

private lemma symmEigenvectors_mul_diag {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) :
    A * symmEigenvectors hA = symmEigenvectors hA * Matrix.diagonal (symmEigenvalues hA) := by
  let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)
  let b := (symmIsSymmetric hA).eigenvectorBasis hn
  ext r j
  have hb := (symmIsSymmetric hA).apply_eigenvectorBasis hn j
  have hcoord := congr_fun (congr_arg WithLp.ofLp hb) r
  simp only [toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  calc (A * symmEigenvectors hA) r j
    _ = (A *ᵥ (b j).ofLp) r := by
      dsimp [b, hn]
      simp [symmEigenvectors, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = symmEigenvalues hA j * (b j).ofLp r := hcoord
    _ = (symmEigenvectors hA * Matrix.diagonal (symmEigenvalues hA)) r j := by
      rw [Matrix.mul_diagonal]; simp only [symmEigenvectors, Matrix.of_apply]; ring

private lemma symmSpectral_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    A = symmEigenvectors hA * Matrix.diagonal (symmEigenvalues hA) * (symmEigenvectors hA)ᵀ := by
  calc A
    _ = A * (symmEigenvectors hA * (symmEigenvectors hA)ᵀ) := by
      rw [symmEigenvectors_mul_transpose_self hA, Matrix.mul_one]
    _ = (A * symmEigenvectors hA) * (symmEigenvectors hA)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = symmEigenvectors hA * Matrix.diagonal (symmEigenvalues hA) * (symmEigenvectors hA)ᵀ := by
      rw [symmEigenvectors_mul_diag hA]

private lemma symmEigenvalues_det {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    A.det = ∏ i : Fin k, symmEigenvalues hA i := by
  conv_lhs => rw [symmSpectral_eq hA]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    symmEigenvectors_mul_transpose_self hA, Matrix.det_one, one_mul, Matrix.det_diagonal]

private lemma symmEigenvalues_nonneg {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hSymm : A.IsSymm) :
    ∀ i : Fin k, 0 ≤ symmEigenvalues hSymm i := by
  intro i
  let u : Fin k → ℝ := fun r => symmEigenvectors hSymm r i
  have hu_norm : u ⬝ᵥ u = 1 := by
    have := congr_fun (congr_fun (symmEigenvectors_transpose_mul_self hSymm) i) i
    simpa [u, Matrix.mul_apply, dotProduct] using this
  have hAu : A *ᵥ u = symmEigenvalues hSymm i • u := by
    ext r
    have h1 := congr_fun (congr_fun (symmEigenvectors_mul_diag hSymm) r) i
    rw [Matrix.mul_diagonal] at h1
    simpa only [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      mul_comm] using h1
  have hnn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg u
  rw [hAu, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hnn
  exact hnn

private lemma symmEigenvalues_eq_of_orth_diag {k : ℕ} {M Q : Matrix (Fin k) (Fin k) ℝ}
    {d : Fin k → ℝ} (hM : M.IsSymm) (hQ : Qᵀ * Q = 1) (hd : Antitone d)
    (hMQ : M = Q * Matrix.diagonal d * Qᵀ) :
    symmEigenvalues hM = d := by
  have hcp_M : (toEuclideanLin M).charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (d i)) := by
    have htoMat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (toEuclideanLin M) = M := by
      rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin k) ℝ).toBasis, htoMat]
    rw [hMQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hsort := (symmIsSymmetric hM).sort_roots_charpoly_eq_eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  have hroots : (toEuclideanLin M).charpoly.roots =
      Multiset.map d (Finset.univ : Finset (Fin k)).val := by
    rw [hcp_M, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hroots] at hsort
  have hre : Multiset.map RCLike.re (Multiset.map d (Finset.univ : Finset (Fin k)).val) =
      (List.ofFn d : Multiset ℝ) := by
    rw [Multiset.map_map, Fin.univ_val_map]
    rfl
  rw [hre, Multiset.coe_sort] at hsort
  have hsorted : List.mergeSort (List.ofFn d) (fun a b : ℝ => decide (a ≥ b)) = List.ofFn d := by
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hd.sortedGE_ofFn
  rw [hsorted] at hsort
  exact (List.ofFn_inj.mp hsort).symm

private lemma rev_sum_eq {k ℓ : ℕ} (hℓ : ℓ ≤ k) (f : Fin k → ℝ) :
    (∑ j : Fin ℓ, f ⟨k - 1 - j.1, by omega⟩) = ∑ j : Fin ℓ, f ⟨k - ℓ + j.1, by omega⟩ := by
  let rev : Fin ℓ ≃ Fin ℓ :=
    { toFun := fun j => ⟨ℓ - 1 - j.1, by omega⟩
      invFun := fun j => ⟨ℓ - 1 - j.1, by omega⟩
      left_inv := fun j => by ext; dsimp; omega
      right_inv := fun j => by ext; dsimp; omega }
  rw [← Equiv.sum_comp rev]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ext; dsimp [rev]; omega

private lemma rev_prod_eq {k ℓ : ℕ} (hℓ : ℓ ≤ k) (f : Fin k → ℝ) :
    (∏ j : Fin ℓ, f ⟨k - 1 - j.1, by omega⟩) = ∏ j : Fin ℓ, f ⟨k - ℓ + j.1, by omega⟩ := by
  let rev : Fin ℓ ≃ Fin ℓ :=
    { toFun := fun j => ⟨ℓ - 1 - j.1, by omega⟩
      invFun := fun j => ⟨ℓ - 1 - j.1, by omega⟩
      left_inv := fun j => by ext; dsimp; omega
      right_inv := fun j => by ext; dsimp; omega }
  rw [← Equiv.prod_comp rev]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1; ext; dsimp [rev]; omega

private lemma kyFan_weights_upper {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {d w : Fin k → ℝ} (hd : Antitone d)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hwsum : ∑ i, w i = (ℓ : ℝ)) :
    ∑ i : Fin k, d i * w i ≤ ∑ j : Fin ℓ, d (Fin.castLE hℓk j) := by
  let S_top : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < ℓ)
  let S_bot : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ℓ ≤ i.1)
  have hdisj : Disjoint S_top S_bot := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : S_top ∪ S_bot = Finset.univ := by
    ext i; simp only [S_top, S_bot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact lt_or_ge i.1 ℓ
  have htop_eq : (∑ j : Fin ℓ, d (Fin.castLE hℓk j)) = ∑ i ∈ S_top, d i := by
    have himg : S_top = Finset.univ.map ⟨Fin.castLE hℓk, Fin.castLE_injective hℓk⟩ := by
      ext i
      simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
      rintro ⟨j, rfl⟩; exact j.2
    rw [himg, Finset.sum_map]; rfl
  have hcard_top : (S_top.card : ℝ) = (ℓ : ℝ) := by
    have himg : S_top = Finset.univ.map ⟨Fin.castLE hℓk, Fin.castLE_injective hℓk⟩ := by
      ext i
      simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
      rintro ⟨j, rfl⟩; exact j.2
    rw [himg, Finset.card_map, Finset.card_fin]
  let piv : Fin k := ⟨ℓ - 1, by omega⟩
  have hsplit_dw : ∑ i : Fin k, d i * w i =
      (∑ i ∈ S_top, d i * w i) + (∑ i ∈ S_bot, d i * w i) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsplit_w : (∑ i ∈ S_top, w i) + (∑ i ∈ S_bot, w i) = (ℓ : ℝ) := by
    rw [← Finset.sum_union hdisj, hunion, hwsum]
  have hdiff : (∑ j : Fin ℓ, d (Fin.castLE hℓk j)) - (∑ i : Fin k, d i * w i) =
      (∑ i ∈ S_top, (d i - d piv) * (1 - w i)) + (∑ i ∈ S_bot, (d piv - d i) * w i) := by
    rw [htop_eq, hsplit_dw]
    have h1 : ∑ i ∈ S_top, (d i - d piv) * (1 - w i) =
        (∑ i ∈ S_top, d i) - (∑ i ∈ S_top, d i * w i) -
          d piv * ((S_top.card : ℝ) - ∑ i ∈ S_top, w i) := by
      simp_rw [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 : ∑ i ∈ S_bot, (d piv - d i) * w i =
        d piv * (∑ i ∈ S_bot, w i) - (∑ i ∈ S_bot, d i * w i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hcard_top, ← hsplit_w]
    ring
  have hnn1 : 0 ≤ ∑ i ∈ S_top, (d i - d piv) * (1 - w i) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (by linarith [hw1 i])
    simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hip : i ≤ piv := by change i.1 ≤ ℓ - 1; omega
    linarith [hd hip]
  have hnn2 : 0 ≤ ∑ i ∈ S_bot, (d piv - d i) * w i := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (hw0 i)
    simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hpi : piv ≤ i := by change ℓ - 1 ≤ i.1; omega
    linarith [hd hpi]
  linarith

private lemma poincare_upper {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm)
    {X : Matrix (Fin k) (Fin ℓ) ℝ} (hX : Xᵀ * X = 1) :
    let hXAX : (Xᵀ * A * X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hA.eq, Matrix.mul_assoc]
    ∀ j : Fin ℓ, symmEigenvalues hXAX j ≤ symmEigenvalues hA (Fin.castLE hℓk j) := by
  intro hXAX j
  let U := symmEigenvectors hA
  let lam := symmEigenvalues hA
  let W := symmEigenvectors hXAX
  let nu := symmEigenvalues hXAX
  let Y : Matrix (Fin k) (Fin ℓ) ℝ := Uᵀ * X
  have hYTY : Yᵀ * Y = 1 := by
    dsimp [Y]
    calc (Uᵀ * X)ᵀ * (Uᵀ * X)
      _ = Xᵀ * (U * Uᵀ) * X := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [symmEigenvectors_mul_transpose_self hA, Matrix.mul_one, hX]
  let zOf : (Fin (j.1 + 1) → ℝ) → (Fin ℓ → ℝ) := fun c r =>
    ∑ m : Fin (j.1 + 1), c m * W r ⟨m.1, by omega⟩
  let L : (Fin (j.1 + 1) → ℝ) →ₗ[ℝ] (Fin j.1 → ℝ) :=
    { toFun := fun c i => (Y *ᵥ zOf c) ⟨i.1, by omega⟩
      map_add' := fun c₁ c₂ => by
        ext i
        have hz : zOf (c₁ + c₂) = zOf c₁ + zOf c₂ := by
          ext r; simp [zOf, add_mul, Finset.sum_add_distrib]
        rw [hz, Matrix.mulVec_add]; rfl
      map_smul' := fun α c => by
        ext i
        have hz : zOf (α • c) = α • zOf c := by
          ext r; simp [zOf, mul_assoc, Finset.mul_sum]
        rw [hz, Matrix.mulVec_smul]; rfl }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hc_mem
  let z := zOf c
  let y := Y *ᵥ z
  have hy_zero : ∀ i : Fin k, i.1 < j.1 → y i = 0 := by
    intro i hi
    exact congr_fun hc_mem ⟨i.1, hi⟩
  have hcsq_pos : 0 < ∑ m : Fin (j.1 + 1), (c m) ^ 2 := by
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hc_ne
    exact Finset.sum_pos' (fun m _ => sq_nonneg (c m)) ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero hm₀⟩
  have hWTW : Wᵀ * W = 1 := symmEigenvectors_transpose_mul_self hXAX
  let cExt : Fin ℓ → ℝ := fun r => if hr : r.1 < j.1 + 1 then c ⟨r.1, hr⟩ else 0
  let emb : Fin (j.1 + 1) ↪ Fin ℓ := ⟨fun m => ⟨m.1, by omega⟩, fun a b h => by
    ext; exact Fin.mk.inj h⟩
  have hcExt_emb : ∀ m : Fin (j.1 + 1), cExt (emb m) = c m := by
    intro m
    change (if hr : m.1 < j.1 + 1 then c ⟨m.1, hr⟩ else 0) = c m
    simp [m.2]
  have hcExt_out : ∀ r' : Fin ℓ, r' ∉ Finset.univ.map emb → cExt r' = 0 := by
    intro r' hr'
    have hge : ¬ r'.1 < j.1 + 1 := fun hlt =>
      hr' (Finset.mem_map.mpr ⟨⟨r'.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    change (if hr : r'.1 < j.1 + 1 then c ⟨r'.1, hr⟩ else 0) = 0
    split_ifs; rfl
  have hz_eq : z = W *ᵥ cExt := by
    ext r
    simp only [z, zOf, Matrix.mulVec, dotProduct]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcExt_emb m, mul_comm]; rfl
    · intro r' _ hr'; rw [hcExt_out r' hr', mul_zero]
  have hz_norm : z ⬝ᵥ z = ∑ m : Fin (j.1 + 1), (c m) ^ 2 := by
    have hcExt_sq : cExt ⬝ᵥ cExt = ∑ m : Fin (j.1 + 1), (c m) ^ 2 := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hcExt_emb m, sq]
      · intro r' _ hr'; rw [hcExt_out r' hr', mul_zero]
    calc z ⬝ᵥ z
      _ = (W *ᵥ cExt) ⬝ᵥ (W *ᵥ cExt) := by rw [hz_eq]
      _ = cExt ⬝ᵥ ((Wᵀ * W) *ᵥ cExt) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]
      _ = ∑ m : Fin (j.1 + 1), (c m) ^ 2 := by rw [hWTW, Matrix.one_mulVec, hcExt_sq]
  have hz_quad_low : nu j * (∑ m : Fin (j.1 + 1), (c m) ^ 2) ≤ z ⬝ᵥ ((Xᵀ * A * X) *ᵥ z) := by
    have hdiag_quad : z ⬝ᵥ ((Xᵀ * A * X) *ᵥ z) =
        ∑ m : Fin (j.1 + 1), nu ⟨m.1, by omega⟩ * (c m) ^ 2 := by
      calc z ⬝ᵥ ((Xᵀ * A * X) *ᵥ z)
        _ = (W *ᵥ cExt) ⬝ᵥ ((W * Matrix.diagonal nu * Wᵀ) *ᵥ (W *ᵥ cExt)) := by
          rw [hz_eq, ← symmSpectral_eq hXAX]
        _ = cExt ⬝ᵥ (Matrix.diagonal nu *ᵥ cExt) := by
          have : (W * Matrix.diagonal nu * Wᵀ) *ᵥ (W *ᵥ cExt) =
              W *ᵥ (Matrix.diagonal nu *ᵥ ((Wᵀ * W) *ᵥ cExt)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [this, hWTW, Matrix.one_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
            ← Matrix.dotProduct_mulVec, hWTW, Matrix.one_mulVec]
        _ = ∑ m : Fin (j.1 + 1), nu ⟨m.1, by omega⟩ * (c m) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hemb : emb m = ⟨m.1, by omega⟩ := rfl
            rw [hcExt_emb m, hemb]; ring
          · intro r' _ hr'; rw [hcExt_out r' hr', zero_mul]
    rw [hdiag_quad, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hmj : (⟨m.1, by omega⟩ : Fin ℓ) ≤ j := by change m.1 ≤ j.1; omega
    exact mul_le_mul_of_nonneg_right (symmEigenvalues_antitone hXAX hmj) (sq_nonneg _)
  have hy_norm : y ⬝ᵥ y = ∑ m : Fin (j.1 + 1), (c m) ^ 2 := by
    calc y ⬝ᵥ y
      _ = z ⬝ᵥ ((Yᵀ * Y) *ᵥ z) := by
        dsimp [y]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ z := by rw [hYTY, Matrix.one_mulVec]
      _ = ∑ m : Fin (j.1 + 1), (c m) ^ 2 := hz_norm
  have hz_quad_upp : z ⬝ᵥ ((Xᵀ * A * X) *ᵥ z) ≤
      lam (Fin.castLE hℓk j) * (∑ m : Fin (j.1 + 1), (c m) ^ 2) := by
    have heq_y : z ⬝ᵥ ((Xᵀ * A * X) *ᵥ z) = ∑ i : Fin k, lam i * (y i) ^ 2 := by
      have hXAX_Y : Xᵀ * A * X = Yᵀ * Matrix.diagonal lam * Y := by
        dsimp [Y, U, lam]
        conv_lhs => rw [symmSpectral_eq hA]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      calc z ⬝ᵥ ((Xᵀ * A * X) *ᵥ z)
        _ = z ⬝ᵥ ((Yᵀ * Matrix.diagonal lam * Y) *ᵥ z) := by rw [hXAX_Y]
        _ = y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
          dsimp only [y]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec z Yᵀ, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            ← Matrix.mulVec_mulVec z (Matrix.diagonal lam) Y]
        _ = ∑ i : Fin k, lam i * (y i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => by ring
    have hy_sum : ∑ m : Fin (j.1 + 1), (c m) ^ 2 = ∑ i : Fin k, (y i) ^ 2 := by
      rw [← hy_norm]; simp [dotProduct, sq]
    rw [heq_y, hy_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge i.1 j.1 with hij | hji
    · rw [hy_zero i hij]; simp
    · have hj_le : Fin.castLE hℓk j ≤ i := hji
      exact mul_le_mul_of_nonneg_right (symmEigenvalues_antitone hA hj_le) (sq_nonneg _)
  exact le_of_mul_le_mul_right (hz_quad_low.trans hz_quad_upp) hcsq_pos

private lemma poincare_separation {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm)
    {X : Matrix (Fin k) (Fin ℓ) ℝ} (hX : Xᵀ * X = 1) :
    let hXAX : (Xᵀ * A * X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hA.eq, Matrix.mul_assoc]
    ∀ j : Fin ℓ,
      symmEigenvalues hA ⟨k - ℓ + j.1, by omega⟩ ≤ symmEigenvalues hXAX j ∧
        symmEigenvalues hXAX j ≤ symmEigenvalues hA (Fin.castLE hℓk j) := by
  intro hXAX j
  refine ⟨?_, poincare_upper hℓk hA hX j⟩
  have hNegA : (-A).IsSymm := hA.neg
  have hNegXAX : (Xᵀ * (-A) * X).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hNegA.eq, Matrix.mul_assoc]
  have hNeg_eigs : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
      (hNM : (-M).IsSymm),
      symmEigenvalues hNM = fun i : Fin m => - symmEigenvalues hM ⟨m - 1 - i.1, by omega⟩ := by
    intro m M hM hNM
    let UM := symmEigenvectors hM
    let revM : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨m - 1 - i.1, by omega⟩
        invFun := fun i => ⟨m - 1 - i.1, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    let Q : Matrix (Fin m) (Fin m) ℝ := UM.submatrix id revM
    have hQTQ : Qᵀ * Q = 1 := by
      ext r s
      have h1 := congr_fun (congr_fun (symmEigenvectors_transpose_mul_self hM) (revM r)) (revM s)
      simpa [Q, UM, Matrix.mul_apply, Matrix.one_apply, revM.injective.eq_iff] using h1
    have hd_anti : Antitone (fun i : Fin m => - symmEigenvalues hM (revM i)) := by
      intro a b hab
      have hrev : revM b ≤ revM a := by change m - 1 - b.1 ≤ m - 1 - a.1; omega
      exact neg_le_neg (symmEigenvalues_antitone hM hrev)
    have hMQ : -M = Q * Matrix.diagonal (fun i => - symmEigenvalues hM (revM i)) * Qᵀ := by
      conv_lhs => rw [symmSpectral_eq hM]
      ext r s
      rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_neg_distrib, ← Equiv.sum_comp revM]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
      simp only [UM, Q, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
      ring
    exact symmEigenvalues_eq_of_orth_diag hNM hQTQ hd_anti hMQ
  let j' : Fin ℓ := ⟨ℓ - 1 - j.1, by omega⟩
  have hupp := poincare_upper hℓk hNegA hX j'
  have heq1 : Xᵀ * (-A) * X = -(Xᵀ * A * X) := by simp [Matrix.mul_neg, Matrix.neg_mul]
  have hNegXAX' : (-(Xᵀ * A * X)).IsSymm := hXAX.neg
  have hcongr_eig : symmEigenvalues hNegXAX j' = symmEigenvalues hNegXAX' j' := by
    have : ∀ (M₁ M₂ : Matrix (Fin ℓ) (Fin ℓ) ℝ) (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm),
        M₁ = M₂ → symmEigenvalues h₁ j' = symmEigenvalues h₂ j' := by
      rintro M₁ _ h₁ h₂ rfl; rfl
    exact this _ _ hNegXAX hNegXAX' heq1
  rw [hcongr_eig, hNeg_eigs hXAX hNegXAX', hNeg_eigs hA hNegA] at hupp
  dsimp [j', Fin.castLE] at hupp
  have hidx1 : (⟨ℓ - 1 - (ℓ - 1 - j.1), by omega⟩ : Fin ℓ) = j := by ext; dsimp; omega
  have hidx2 : (⟨k - 1 - (ℓ - 1 - j.1), by omega⟩ : Fin k) = ⟨k - ℓ + j.1, by omega⟩ := by
    ext; dsimp; omega
  rw [hidx1, hidx2] at hupp
  linarith

private lemma exists_orthonormal_factor_of_full_rank {k ℓ : ℕ}
    {X : Matrix (Fin k) (Fin ℓ) ℝ} (hrank : X.rank = ℓ) :
    (Xᵀ * X).PosDef ∧
      ∃ (X₀ : Matrix (Fin k) (Fin ℓ) ℝ) (G : Matrix (Fin ℓ) (Fin ℓ) ℝ),
        X₀ᵀ * X₀ = 1 ∧ G.IsSymm ∧ IsUnit G ∧ G * G = Xᵀ * X ∧ X = X₀ * G := by
  have hinj : Function.Injective X.mulVecLin := by
    have hnull := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have hrange : Module.finrank ℝ (LinearMap.range X.mulVecLin) = X.rank := rfl
    rw [hrange, hrank] at hnull
    have hker0 : Module.finrank ℝ (LinearMap.ker X.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  have hXTX : (Xᵀ * X).PosDef := by
    have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj
  let G : Matrix (Fin ℓ) (Fin ℓ) ℝ := CFC.sqrt (Xᵀ * X)
  have hG_psd : G.PosSemidef := (CFC.sqrt_nonneg (Xᵀ * X)).posSemidef
  have hG_symm : G.IsSymm := by
    have hH := hG_psd.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH
  have hGG : G * G = Xᵀ * X := by simpa [G, sq] using CFC.sq_sqrt (Xᵀ * X)
  have hG_unit : IsUnit G := by
    have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXTX.isUnit
    rw [← hGG, Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_of_mul_isUnit_left hdet)
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_unit
  let X₀ : Matrix (Fin k) (Fin ℓ) ℝ := X * G⁻¹
  have hX_eq : X = X₀ * G := by
    dsimp [X₀]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG_det, Matrix.mul_one]
  have hX₀TX₀ : X₀ᵀ * X₀ = 1 := by
    dsimp [X₀]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hG_symm.eq]
    calc G⁻¹ * Xᵀ * (X * G⁻¹)
      _ = G⁻¹ * (Xᵀ * X) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (G⁻¹ * G) * (G * G⁻¹) := by rw [← hGG]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul G hG_det, Matrix.mul_nonsing_inv G hG_det, Matrix.mul_one]
  exact ⟨hXTX, X₀, G, hX₀TX₀, hG_symm, hG_unit, hGG, hX_eq⟩

private lemma top_eigenvector_block_props {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    let U := symmEigenvectors hA
    let lam := symmEigenvalues hA
    let X_top : Matrix (Fin k) (Fin ℓ) ℝ := U.submatrix id (Fin.castLE hℓk)
    X_topᵀ * X_top = 1 ∧ X_top.rank = ℓ ∧
      X_topᵀ * A * X_top = Matrix.diagonal (fun j : Fin ℓ => lam (Fin.castLE hℓk j)) := by
  intro U lam X_top
  have hXT : X_topᵀ * X_top = 1 := by
    ext i j
    have := congr_fun (congr_fun (symmEigenvectors_transpose_mul_self hA)
      (Fin.castLE hℓk i)) (Fin.castLE hℓk j)
    simpa [X_top, U, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hℓk).eq_iff] using this
  have hrank : X_top.rank = ℓ := by
    have hinj : Function.Injective X_top.mulVecLin := by
      intro u v huv
      have h1 := congr_arg X_topᵀ.mulVecLin huv
      change X_topᵀ *ᵥ (X_top *ᵥ u) = X_topᵀ *ᵥ (X_top *ᵥ v) at h1
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXT, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    have hnull := LinearMap.finrank_range_add_finrank_ker X_top.mulVecLin
    rw [Module.finrank_fin_fun, LinearMap.ker_eq_bot.mpr hinj, finrank_bot,
      add_zero] at hnull
    exact hnull
  have hXAX : X_topᵀ * A * X_top = Matrix.diagonal (fun j : Fin ℓ => lam (Fin.castLE hℓk j)) := by
    have hAX : A * X_top = X_top * Matrix.diagonal (fun j : Fin ℓ => lam (Fin.castLE hℓk j)) := by
      ext r j
      have h1 := congr_fun (congr_fun (symmEigenvectors_mul_diag hA) r) (Fin.castLE hℓk j)
      rw [Matrix.mul_diagonal] at h1
      rw [Matrix.mul_diagonal]
      simpa [X_top, U, lam, Matrix.mul_apply] using h1
    rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, hXT, Matrix.one_mul]
  exact ⟨hXT, hrank, hXAX⟩

private lemma bot_eigenvector_block_props {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    let U := symmEigenvectors hA
    let lam := symmEigenvalues hA
    let X_bot : Matrix (Fin k) (Fin ℓ) ℝ :=
      Matrix.of fun r (j : Fin ℓ) => U r ⟨k - ℓ + j.1, by omega⟩
    X_botᵀ * X_bot = 1 ∧ X_bot.rank = ℓ ∧
      X_botᵀ * A * X_bot = Matrix.diagonal (fun j : Fin ℓ => lam ⟨k - ℓ + j.1, by omega⟩) := by
  intro U lam X_bot
  let emb : Fin ℓ ↪ Fin k :=
    ⟨fun j => ⟨k - ℓ + j.1, by omega⟩, fun a b h => by ext; have := Fin.mk.inj h; omega⟩
  have hXeq : X_bot = U.submatrix id emb := rfl
  have hXT : X_botᵀ * X_bot = 1 := by
    ext i j
    have := congr_fun (congr_fun (symmEigenvectors_transpose_mul_self hA) (emb i)) (emb j)
    simpa [hXeq, U, Matrix.mul_apply, Matrix.one_apply, emb.injective.eq_iff] using this
  have hrank : X_bot.rank = ℓ := by
    have hinj : Function.Injective X_bot.mulVecLin := by
      intro u v huv
      have h1 := congr_arg X_botᵀ.mulVecLin huv
      change X_botᵀ *ᵥ (X_bot *ᵥ u) = X_botᵀ *ᵥ (X_bot *ᵥ v) at h1
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXT, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    have hnull := LinearMap.finrank_range_add_finrank_ker X_bot.mulVecLin
    rw [Module.finrank_fin_fun, LinearMap.ker_eq_bot.mpr hinj, finrank_bot,
      add_zero] at hnull
    exact hnull
  have hXAX : X_botᵀ * A * X_bot = Matrix.diagonal (fun j : Fin ℓ => lam (emb j)) := by
    have hAX : A * X_bot = X_bot * Matrix.diagonal (fun j : Fin ℓ => lam (emb j)) := by
      ext r j
      have h1 := congr_fun (congr_fun (symmEigenvectors_mul_diag hA) r) (emb j)
      rw [Matrix.mul_diagonal] at h1
      rw [Matrix.mul_diagonal]
      simpa [hXeq, U, lam, Matrix.mul_apply] using h1
    rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, hXT, Matrix.one_mul]
  exact ⟨hXT, hrank, hXAX⟩

/-- ECON Result (A.15 quadratic form and trace extrema).
Rayleigh-Ritz and Ky Fan trace extrema for a real symmetric `k × k` matrix `A` (`1 ≤ ℓ ≤ k`)
with ordered eigenvalues `λ_1 ≥ ... ≥ λ_k`: constrained and Rayleigh-quotient vector bounds
between `λ_k` and `λ_1`, multivariate trace bounds `∑_{j=1}^ℓ λ_{k+1-j} ≤ tr(Xᵀ A X) ≤ ∑_{j=1}^ℓ λ_j`
over `Xᵀ X = I_ℓ` and `tr((Xᵀ X)⁻¹ Xᵀ A X)` over full-column-rank `X`, and exact attainment at
the top and bottom eigenvector blocks of `A`. -/
theorem result_A_15_quadratic_form_trace_extrema {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    ∃ (lam : Fin k → ℝ) (H : Matrix (Fin k) (Fin k) ℝ),
      Antitone lam ∧ Hᵀ * H = 1 ∧ A = H * Matrix.diagonal lam * Hᵀ ∧
      (∀ x : Fin k → ℝ, x ⬝ᵥ x = 1 →
        lam ⟨k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ lam ⟨0, by omega⟩) ∧
      (∀ x : Fin k → ℝ, x ≠ 0 →
        lam ⟨k - 1, by omega⟩ ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) ∧
          (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) ≤ lam ⟨0, by omega⟩) ∧
      ((fun r => H r ⟨0, by omega⟩) ⬝ᵥ (fun r => H r ⟨0, by omega⟩) = 1 ∧
        (fun r => H r ⟨0, by omega⟩) ⬝ᵥ (A *ᵥ fun r => H r ⟨0, by omega⟩) = lam ⟨0, by omega⟩) ∧
      ((fun r => H r ⟨k - 1, by omega⟩) ⬝ᵥ (fun r => H r ⟨k - 1, by omega⟩) = 1 ∧
        (fun r => H r ⟨k - 1, by omega⟩) ⬝ᵥ (A *ᵥ fun r => H r ⟨k - 1, by omega⟩) =
          lam ⟨k - 1, by omega⟩) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * X = 1 →
        (∑ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).trace ∧
          (Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, lam (Fin.castLE hℓk j)) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
        (∑ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) ≤ ((Xᵀ * X)⁻¹ * Xᵀ * A * X).trace ∧
          ((Xᵀ * X)⁻¹ * Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, lam (Fin.castLE hℓk j)) ∧
      (let X_top := H.submatrix id (Fin.castLE hℓk);
        X_topᵀ * X_top = 1 ∧ X_top.rank = ℓ ∧
          (X_topᵀ * A * X_top).trace = ∑ j : Fin ℓ, lam (Fin.castLE hℓk j)) ∧
      (let X_bot := Matrix.of fun r (j : Fin ℓ) => H r ⟨k - ℓ + j.1, by omega⟩;
        X_botᵀ * X_bot = 1 ∧ X_bot.rank = ℓ ∧
          (X_botᵀ * A * X_bot).trace = ∑ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) := by
  let lam := symmEigenvalues hA
  let H := symmEigenvectors hA
  have hanti : Antitone lam := symmEigenvalues_antitone hA
  have hHTH : Hᵀ * H = 1 := symmEigenvectors_transpose_mul_self hA
  have hHHT : H * Hᵀ = 1 := symmEigenvectors_mul_transpose_self hA
  have hspec : A = H * Matrix.diagonal lam * Hᵀ := symmSpectral_eq hA
  have hquad_eq : ∀ x : Fin k → ℝ,
      x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin k, lam i * ((Hᵀ *ᵥ x) i) ^ 2 ∧
        ∑ i : Fin k, ((Hᵀ *ᵥ x) i) ^ 2 = x ⬝ᵥ x := by
    intro x
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec x H, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    · calc ∑ i : Fin k, ((Hᵀ *ᵥ x) i) ^ 2
        _ = (Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x) := by simp [dotProduct, sq]
        _ = x ⬝ᵥ ((H * Hᵀ) *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec, dotProduct_comm]
        _ = x ⬝ᵥ x := by rw [hHHT, Matrix.one_mulVec]
  have hvec_unit : ∀ x : Fin k → ℝ, x ⬝ᵥ x = 1 →
      lam ⟨k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ lam ⟨0, by omega⟩ := by
    intro x hx1
    obtain ⟨hq, hyn⟩ := hquad_eq x
    rw [hx1] at hyn
    rw [hq]
    refine ⟨?_, ?_⟩
    · calc lam ⟨k - 1, by omega⟩
        _ = lam ⟨k - 1, by omega⟩ * ∑ i : Fin k, ((Hᵀ *ᵥ x) i) ^ 2 := by rw [hyn, mul_one]
        _ = ∑ i : Fin k, lam ⟨k - 1, by omega⟩ * ((Hᵀ *ᵥ x) i) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin k, lam i * ((Hᵀ *ᵥ x) i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact hanti (by change i.1 ≤ k - 1; omega)
    · calc ∑ i : Fin k, lam i * ((Hᵀ *ᵥ x) i) ^ 2
        _ ≤ ∑ i : Fin k, lam ⟨0, by omega⟩ * ((Hᵀ *ᵥ x) i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact hanti (by change 0 ≤ i.1; omega)
        _ = lam ⟨0, by omega⟩ * ∑ i : Fin k, ((Hᵀ *ᵥ x) i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = lam ⟨0, by omega⟩ := by rw [hyn, mul_one]
  have hvec_ratio : ∀ x : Fin k → ℝ, x ≠ 0 →
      lam ⟨k - 1, by omega⟩ ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) ∧
        (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) ≤ lam ⟨0, by omega⟩ := by
    intro x hx
    have hxx_pos : 0 < x ⬝ᵥ x := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hnorm_pos : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hxx_pos
    have hmul_sqrt : (Real.sqrt (x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ x) = Real.sqrt (x ⬝ᵥ x) :=
      (inv_mul_eq_iff_eq_mul₀ hnorm_pos.ne').mpr (Real.mul_self_sqrt hxx_pos.le).symm
    let u : Fin k → ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x
    have hu1 : u ⬝ᵥ u = 1 := by
      dsimp [u]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hmul_sqrt,
        inv_mul_cancel₀ hnorm_pos.ne']
    have huq : u ⬝ᵥ (A *ᵥ u) = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) := by
      dsimp [u]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsq_inv : (Real.sqrt (x ⬝ᵥ x))⁻¹ * (Real.sqrt (x ⬝ᵥ x))⁻¹ = (x ⬝ᵥ x)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hxx_pos.le]
      rw [← mul_assoc, hsq_inv, div_eq_inv_mul]
    rw [← huq]
    exact hvec_unit u hu1
  have hcol_attain : ∀ idx : Fin k,
      (fun r => H r idx) ⬝ᵥ (fun r => H r idx) = 1 ∧
        (fun r => H r idx) ⬝ᵥ (A *ᵥ fun r => H r idx) = lam idx := by
    intro idx
    have hn1 : (fun r => H r idx) ⬝ᵥ (fun r => H r idx) = 1 := by
      have := congr_fun (congr_fun hHTH idx) idx
      simpa [Matrix.mul_apply, dotProduct] using this
    have hAx : A *ᵥ (fun r => H r idx) = lam idx • (fun r => H r idx) := by
      ext r
      have h1 := congr_fun (congr_fun (symmEigenvectors_mul_diag hA) r) idx
      rw [Matrix.mul_diagonal] at h1
      simpa only [H, lam, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, mul_comm] using h1
    refine ⟨hn1, ?_⟩
    rw [hAx, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  have htr_orth : ∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * X = 1 →
      (∑ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).trace ∧
        (Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, lam (Fin.castLE hℓk j) := by
    intro X hX
    let Y : Matrix (Fin k) (Fin ℓ) ℝ := Hᵀ * X
    have hYTY : Yᵀ * Y = 1 := by
      dsimp [Y]
      calc (Hᵀ * X)ᵀ * (Hᵀ * X)
        _ = Xᵀ * (H * Hᵀ) * X := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hHHT, Matrix.mul_one, hX]
    let P : Matrix (Fin k) (Fin k) ℝ := Y * Yᵀ
    have hPP : P * P = P := by
      dsimp [P]
      calc (Y * Yᵀ) * (Y * Yᵀ)
        _ = Y * (Yᵀ * Y) * Yᵀ := by simp only [Matrix.mul_assoc]
        _ = Y * Yᵀ := by rw [hYTY, Matrix.mul_one]
    let w : Fin k → ℝ := fun i => P i i
    have hw_eq : ∀ i, w i = ∑ j : Fin ℓ, (Y i j) ^ 2 := by
      intro i; simp [w, P, Matrix.mul_apply, sq]
    have hw0 : ∀ i, 0 ≤ w i := fun i => by
      rw [hw_eq i]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have hw1 : ∀ i, w i ≤ 1 := by
      intro i
      have hsq_le : (w i) ^ 2 ≤ w i := by
        have hPii : P i i = ∑ r : Fin k, (P i r) ^ 2 := by
          have := congr_fun (congr_fun hPP i) i
          have hPT : ∀ r, P r i = P i r := fun r => by simp [P, Matrix.mul_apply, mul_comm]
          rw [← this, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => by rw [hPT r, sq]
        have hle := Finset.single_le_sum (fun r _ => sq_nonneg (P i r)) (Finset.mem_univ i)
        dsimp [w]; linarith
      nlinarith
    have hwsum : ∑ i : Fin k, w i = (ℓ : ℝ) := by
      change P.trace = (ℓ : ℝ)
      dsimp [P]
      rw [Matrix.trace_mul_comm, hYTY, Matrix.trace_one, Fintype.card_fin]
    have htr_eq : (Xᵀ * A * X).trace = ∑ i : Fin k, lam i * w i := by
      have hXAX_Y : Xᵀ * A * X = Yᵀ * Matrix.diagonal lam * Y := by
        dsimp [Y]; conv_lhs => rw [hspec]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      rw [hXAX_Y, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Y * Yᵀ)]
      change (Matrix.diagonal lam * P).trace = _
      simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, w]
    rw [htr_eq]
    refine ⟨?_, kyFan_weights_upper hℓ1 hℓk hanti hw0 hw1 hwsum⟩
    let revK : Fin k ≃ Fin k :=
      { toFun := fun i => ⟨k - 1 - i.1, by omega⟩
        invFun := fun i => ⟨k - 1 - i.1, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    let d' : Fin k → ℝ := fun i => - lam (revK i)
    let w' : Fin k → ℝ := fun i => w (revK i)
    have hd' : Antitone d' := by
      intro a b hab
      have hrev : revK b ≤ revK a := by change k - 1 - b.1 ≤ k - 1 - a.1; omega
      exact neg_le_neg (hanti hrev)
    have hw'0 : ∀ i, 0 ≤ w' i := fun i => hw0 (revK i)
    have hw'1 : ∀ i, w' i ≤ 1 := fun i => hw1 (revK i)
    have hw'sum : ∑ i : Fin k, w' i = (ℓ : ℝ) := by
      dsimp [w']; rw [Equiv.sum_comp revK, hwsum]
    have hupp' := kyFan_weights_upper hℓ1 hℓk hd' hw'0 hw'1 hw'sum
    have hsum_neg : ∑ i : Fin k, d' i * w' i = - ∑ i : Fin k, lam i * w i := by
      dsimp [d', w']
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      congr 1
      exact Equiv.sum_comp revK (fun i => lam i * w i)
    have htop_neg : ∑ j : Fin ℓ, d' (Fin.castLE hℓk j) =
        - ∑ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩ := by
      dsimp [d', revK, Fin.castLE]
      rw [Finset.sum_neg_distrib]
    linarith
  have htr_rank : ∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
      (∑ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) ≤ ((Xᵀ * X)⁻¹ * Xᵀ * A * X).trace ∧
        ((Xᵀ * X)⁻¹ * Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, lam (Fin.castLE hℓk j) := by
    intro X hrank
    obtain ⟨hXTX, X₀, G, hX₀, hG_symm, hG_u, hGG, hX_eq⟩ :=
      exists_orthonormal_factor_of_full_rank hrank
    have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_u
    have hXTX_inv : (Xᵀ * X)⁻¹ = G⁻¹ * G⁻¹ := by
      rw [← hGG, Matrix.mul_inv_rev]
    have htr_eq : ((Xᵀ * X)⁻¹ * Xᵀ * A * X).trace = (X₀ᵀ * A * X₀).trace := by
      conv_lhs => rw [hXTX_inv, hX_eq]
      rw [Matrix.transpose_mul, hG_symm.eq]
      have hmid : G⁻¹ * G⁻¹ * (G * X₀ᵀ) * A * (X₀ * G) = G⁻¹ * (X₀ᵀ * A * X₀ * G) := by
        calc G⁻¹ * G⁻¹ * (G * X₀ᵀ) * A * (X₀ * G)
          _ = G⁻¹ * (G⁻¹ * G) * X₀ᵀ * A * X₀ * G := by simp only [Matrix.mul_assoc]
          _ = G⁻¹ * (X₀ᵀ * A * X₀ * G) := by
            rw [Matrix.nonsing_inv_mul G hG_det, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      rw [hmid, Matrix.trace_mul_comm, Matrix.mul_assoc (X₀ᵀ * A * X₀) G G⁻¹,
        Matrix.mul_nonsing_inv G hG_det, Matrix.mul_one]
    rw [htr_eq]
    exact htr_orth X₀ hX₀
  obtain ⟨hXt1, hXt2, hXt3⟩ := top_eigenvector_block_props hℓk hA
  obtain ⟨hXb1, hXb2, hXb3⟩ := bot_eigenvector_block_props hℓk hA
  refine ⟨lam, H, hanti, hHTH, hspec, hvec_unit, hvec_ratio,
    hcol_attain ⟨0, by omega⟩, hcol_attain ⟨k - 1, by omega⟩,
    htr_orth, htr_rank,
    ⟨hXt1, hXt2, by rw [hXt3, Matrix.trace_diagonal]⟩,
    ⟨hXb1, hXb2, by rw [hXb3, Matrix.trace_diagonal, rev_sum_eq hℓk lam]⟩⟩

/-- ECON Result (A.15 determinant extrema of quadratic forms).
Poincaré-Ky Fan determinant extrema for a real symmetric `k × k` matrix `A` (`1 ≤ ℓ ≤ k`)
with ordered eigenvalues `λ_1 ≥ ... ≥ λ_k`: under `A ≥ 0`,
`∏_{j=1}^ℓ λ_{k+1-j} ≤ det(Xᵀ A X) ≤ ∏_{j=1}^ℓ λ_j` over `Xᵀ X = I_ℓ` (and for the ratio
`det(Xᵀ A X)/det(Xᵀ X)` over `rank X = ℓ`). Under `(I - A) ≥ 0` or `ℓ = 1`,
`∏_{j=1}^ℓ (1 - λ_j) ≤ det(Xᵀ (I - A) X) ≤ ∏_{j=1}^ℓ (1 - λ_{k+1-j})`. All bounds are attained
exactly at the top and bottom eigenvector blocks of `A`. -/
theorem result_A_15_determinant_extrema_quadratic_forms {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    ∃ (lam : Fin k → ℝ) (H : Matrix (Fin k) (Fin k) ℝ),
      Antitone lam ∧ Hᵀ * H = 1 ∧ A = H * Matrix.diagonal lam * Hᵀ ∧
      (A.PosSemidef →
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * X = 1 →
          (∏ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).det ∧
            (Xᵀ * A * X).det ≤ ∏ j : Fin ℓ, lam (Fin.castLE hℓk j)) ∧
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
          (∏ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).det / (Xᵀ * X).det ∧
            (Xᵀ * A * X).det / (Xᵀ * X).det ≤ ∏ j : Fin ℓ, lam (Fin.castLE hℓk j))) ∧
      (let X_top := H.submatrix id (Fin.castLE hℓk);
        X_topᵀ * X_top = 1 ∧ X_top.rank = ℓ ∧
          (X_topᵀ * A * X_top).det = ∏ j : Fin ℓ, lam (Fin.castLE hℓk j) ∧
          (X_topᵀ * (1 - A) * X_top).det = ∏ j : Fin ℓ, (1 - lam (Fin.castLE hℓk j))) ∧
      (let X_bot := Matrix.of fun r (j : Fin ℓ) => H r ⟨k - ℓ + j.1, by omega⟩;
        X_botᵀ * X_bot = 1 ∧ X_bot.rank = ℓ ∧
          (X_botᵀ * A * X_bot).det = ∏ j : Fin ℓ, lam ⟨k - 1 - j.1, by omega⟩ ∧
          (X_botᵀ * (1 - A) * X_bot).det = ∏ j : Fin ℓ, (1 - lam ⟨k - 1 - j.1, by omega⟩)) ∧
      (((1 - A).PosSemidef ∨ ℓ = 1) →
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * X = 1 →
          (∏ j : Fin ℓ, (1 - lam (Fin.castLE hℓk j))) ≤ (Xᵀ * (1 - A) * X).det ∧
            (Xᵀ * (1 - A) * X).det ≤ ∏ j : Fin ℓ, (1 - lam ⟨k - 1 - j.1, by omega⟩)) ∧
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
          (∏ j : Fin ℓ, (1 - lam (Fin.castLE hℓk j))) ≤
            (Xᵀ * (1 - A) * X).det / (Xᵀ * X).det ∧
          (Xᵀ * (1 - A) * X).det / (Xᵀ * X).det ≤
            ∏ j : Fin ℓ, (1 - lam ⟨k - 1 - j.1, by omega⟩))) := by
  let lam := symmEigenvalues hA
  let H := symmEigenvectors hA
  have hanti : Antitone lam := symmEigenvalues_antitone hA
  have hHTH : Hᵀ * H = 1 := symmEigenvectors_transpose_mul_self hA
  have hspec : A = H * Matrix.diagonal lam * Hᵀ := symmSpectral_eq hA
  have hpsd_det : ∀ {M : Matrix (Fin k) (Fin k) ℝ} (hMs : M.IsSymm), M.PosSemidef →
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * X = 1 →
        (∏ j : Fin ℓ, symmEigenvalues hMs ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * M * X).det ∧
          (Xᵀ * M * X).det ≤ ∏ j : Fin ℓ, symmEigenvalues hMs (Fin.castLE hℓk j)) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
        (∏ j : Fin ℓ, symmEigenvalues hMs ⟨k - 1 - j.1, by omega⟩) ≤
          (Xᵀ * M * X).det / (Xᵀ * X).det ∧
        (Xᵀ * M * X).det / (Xᵀ * X).det ≤
          ∏ j : Fin ℓ, symmEigenvalues hMs (Fin.castLE hℓk j)) := by
    intro M hMs hMpsd
    have hM_nn : ∀ i, 0 ≤ symmEigenvalues hMs i := symmEigenvalues_nonneg hMpsd hMs
    have horth : ∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * X = 1 →
        (∏ j : Fin ℓ, symmEigenvalues hMs ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * M * X).det ∧
          (Xᵀ * M * X).det ≤ ∏ j : Fin ℓ, symmEigenvalues hMs (Fin.castLE hℓk j) := by
      intro X hX
      have hXMX : (Xᵀ * M * X).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hMs.eq, Matrix.mul_assoc]
      have hpoinc := poincare_separation hℓk hMs hX
      rw [symmEigenvalues_det hXMX, rev_prod_eq hℓk (symmEigenvalues hMs)]
      have hprod_mono : ∀ {m : ℕ} {a b : Fin m → ℝ}, (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) →
          (∏ j, a j) ≤ ∏ j, b j := by
        intro m a b ha hab
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          exact mul_le_mul (hab 0)
            (ih (fun j => ha j.succ) (fun j => hab j.succ))
            (Finset.prod_nonneg fun j _ => ha j.succ)
            ((ha 0).trans (hab 0))
      refine ⟨hprod_mono (fun j => hM_nn _) (fun j => (hpoinc j).1),
        hprod_mono (fun j => (hM_nn _).trans (hpoinc j).1) (fun j => (hpoinc j).2)⟩
    refine ⟨horth, fun X hrank => ?_⟩
    obtain ⟨hXTX, X₀, G, hX₀, hG_symm, hG_u, hGG, hX_eq⟩ :=
      exists_orthonormal_factor_of_full_rank hrank
    have hXTX_ne : (Xᵀ * X).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hXTX.isUnit).ne_zero
    have hratio : (Xᵀ * M * X).det / (Xᵀ * X).det = (X₀ᵀ * M * X₀).det := by
      rw [← hGG]
      conv_lhs => enter [1]; rw [hX_eq]
      rw [Matrix.transpose_mul, hG_symm.eq]
      have : G * X₀ᵀ * M * (X₀ * G) = G * (X₀ᵀ * M * X₀) * G := by simp only [Matrix.mul_assoc]
      rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul G G]
      have hGdet_ne : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hG_u).ne_zero
      field_simp [hGdet_ne]
    rw [hratio]
    exact horth X₀ hX₀
  obtain ⟨hXt1, hXt2, hXt3⟩ := top_eigenvector_block_props hℓk hA
  obtain ⟨hXb1, hXb2, hXb3⟩ := bot_eigenvector_block_props hℓk hA
  let X_top := H.submatrix id (Fin.castLE hℓk)
  let X_bot := Matrix.of fun r (j : Fin ℓ) => H r ⟨k - ℓ + j.1, by omega⟩
  have hdiag_one_sub : ∀ f : Fin ℓ → ℝ,
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) - Matrix.diagonal f = Matrix.diagonal (fun j => 1 - f j) := by
    intro f; ext a b; by_cases h : a = b <;> simp [h]
  have hXt_oneSub : (X_topᵀ * (1 - A) * X_top).det =
      ∏ j : Fin ℓ, (1 - lam (Fin.castLE hℓk j)) := by
    have : X_topᵀ * (1 - A) * X_top = 1 - X_topᵀ * A * X_top := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hXt1]
    rw [this, hXt3, hdiag_one_sub, Matrix.det_diagonal]
  have hXb_oneSub : (X_botᵀ * (1 - A) * X_bot).det =
      ∏ j : Fin ℓ, (1 - lam ⟨k - 1 - j.1, by omega⟩) := by
    have : X_botᵀ * (1 - A) * X_bot = 1 - X_botᵀ * A * X_bot := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hXb1]
    rw [this, hXb3, hdiag_one_sub, Matrix.det_diagonal, rev_prod_eq hℓk (fun i => 1 - lam i)]
  refine ⟨lam, H, hanti, hHTH, hspec, fun hApsd => hpsd_det hA hApsd,
    ⟨hXt1, hXt2, by rw [hXt3, Matrix.det_diagonal], hXt_oneSub⟩,
    ⟨hXb1, hXb2, by rw [hXb3, Matrix.det_diagonal, rev_prod_eq hℓk lam], hXb_oneSub⟩, ?_⟩
  intro hcond
  have hOneSub_symm : (1 - A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hA.eq]
  have hOneSub_eigs : symmEigenvalues hOneSub_symm =
      fun i : Fin k => 1 - lam ⟨k - 1 - i.1, by omega⟩ := by
    let revK : Fin k ≃ Fin k :=
      { toFun := fun i => ⟨k - 1 - i.1, by omega⟩
        invFun := fun i => ⟨k - 1 - i.1, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    let Q : Matrix (Fin k) (Fin k) ℝ := H.submatrix id revK
    have hQTQ : Qᵀ * Q = 1 := by
      ext r s
      have := congr_fun (congr_fun hHTH (revK r)) (revK s)
      simpa [Q, Matrix.mul_apply, Matrix.one_apply, revK.injective.eq_iff] using this
    have hd_anti : Antitone (fun i : Fin k => 1 - lam (revK i)) := by
      intro a b hab
      have hrev : revK b ≤ revK a := by change k - 1 - b.1 ≤ k - 1 - a.1; omega
      linarith [hanti hrev]
    have hMQ : 1 - A = Q * Matrix.diagonal (fun i => 1 - lam (revK i)) * Qᵀ := by
      have hQQT : Q * Qᵀ = 1 := mul_self_transpose_of_transpose_mul_self hQTQ
      have hAQ : A = Q * Matrix.diagonal (fun i => lam (revK i)) * Qᵀ := by
        conv_lhs => rw [hspec]
        ext r s
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp revK]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
        simp only [Q, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
      have hdiagK : (1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.diagonal (fun i => lam (revK i)) =
          Matrix.diagonal (fun i => 1 - lam (revK i)) := by
        ext a b; by_cases h : a = b <;> simp [h]
      calc 1 - A
        _ = Q * 1 * Qᵀ - Q * Matrix.diagonal (fun i => lam (revK i)) * Qᵀ := by
          rw [Matrix.mul_one, hQQT, ← hAQ]
        _ = Q * (1 - Matrix.diagonal (fun i => lam (revK i))) * Qᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = Q * Matrix.diagonal (fun i => 1 - lam (revK i)) * Qᵀ := by rw [hdiagK]
    exact symmEigenvalues_eq_of_orth_diag hOneSub_symm hQTQ hd_anti hMQ
  rcases hcond with hpsd1 | hℓ_eq1
  · obtain ⟨horth1, hrank1⟩ := hpsd_det hOneSub_symm hpsd1
    have htop1 : (∏ j : Fin ℓ, symmEigenvalues hOneSub_symm (Fin.castLE hℓk j)) =
        ∏ j : Fin ℓ, (1 - lam ⟨k - 1 - j.1, by omega⟩) := by
      rw [hOneSub_eigs]; rfl
    have hbot1 : (∏ j : Fin ℓ, symmEigenvalues hOneSub_symm ⟨k - 1 - j.1, by omega⟩) =
        ∏ j : Fin ℓ, (1 - lam (Fin.castLE hℓk j)) := by
      rw [hOneSub_eigs]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin k) = Fin.castLE hℓk j := by
        ext; dsimp [Fin.castLE]; omega
      dsimp only
      rw [hj]
    rw [htop1, hbot1] at horth1 hrank1
    exact ⟨horth1, hrank1⟩
  · subst hℓ_eq1
    have horth1 : ∀ X : Matrix (Fin k) (Fin 1) ℝ, Xᵀ * X = 1 →
        (∏ j : Fin 1, (1 - lam (Fin.castLE hℓk j))) ≤ (Xᵀ * (1 - A) * X).det ∧
          (Xᵀ * (1 - A) * X).det ≤ ∏ j : Fin 1, (1 - lam ⟨k - 1 - j.1, by omega⟩) := by
      intro X hX
      have hXMX : (Xᵀ * (1 - A) * X).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hOneSub_symm.eq, Matrix.mul_assoc]
      have hp := poincare_separation hℓk hOneSub_symm hX ⟨0, Nat.zero_lt_one⟩
      rw [symmEigenvalues_det hXMX, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
      rw [hOneSub_eigs] at hp
      dsimp [Fin.castLE] at hp ⊢
      have hidx : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at hp
      exact hp
    refine ⟨horth1, fun X hrank => ?_⟩
    obtain ⟨_, X₀, G, hX₀, hG_symm, hG_u, hGG, hX_eq⟩ :=
      exists_orthonormal_factor_of_full_rank hrank
    have hratio : (Xᵀ * (1 - A) * X).det / (Xᵀ * X).det = (X₀ᵀ * (1 - A) * X₀).det := by
      rw [← hGG]
      conv_lhs => enter [1]; rw [hX_eq]
      rw [Matrix.transpose_mul, hG_symm.eq]
      have : G * X₀ᵀ * (1 - A) * (X₀ * G) = G * (X₀ᵀ * (1 - A) * X₀) * G := by
        simp only [Matrix.mul_assoc]
      rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul G G]
      have hGdet_ne : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hG_u).ne_zero
      field_simp [hGdet_ne]
    rw [hratio]
    exact horth1 X₀ hX₀

/-- ECON Result (A.15 generalized extrema of quadratic forms).
Generalized Rayleigh-Ritz, Ky Fan trace, and determinant extrema for symmetric `A` relative to
positive definite `B` (`1 ≤ ℓ ≤ k`) in terms of the ordered generalized eigenvalues
`μ_1 ≥ ... ≥ μ_k` (`A * V = B * V * diag(μ)`, `Vᵀ * B * V = I_k`): vector Rayleigh bounds
with denominator `xᵀ B x`, trace bounds over `Xᵀ B X = I_ℓ` and `tr((Xᵀ B X)⁻¹ Xᵀ A X)` over
`rank X = ℓ`, determinant bounds under `A ≥ 0`, determinant bounds for `B - A` under
`B - A ≥ 0` or `ℓ = 1`, and exact attainment at `V_top` and `V_bot`. -/
theorem result_A_15_generalized_extrema_quadratic_forms {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ (mu : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ),
      Antitone mu ∧ IsUnit V ∧ Vᵀ * B * V = 1 ∧ A * V = B * V * Matrix.diagonal mu ∧
      (∀ x : Fin k → ℝ, x ⬝ᵥ (B *ᵥ x) = 1 →
        mu ⟨k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ mu ⟨0, by omega⟩) ∧
      (∀ x : Fin k → ℝ, x ≠ 0 →
        mu ⟨k - 1, by omega⟩ ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x)) ∧
          (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x)) ≤ mu ⟨0, by omega⟩) ∧
      ((fun r => V r ⟨0, by omega⟩) ⬝ᵥ (B *ᵥ fun r => V r ⟨0, by omega⟩) = 1 ∧
        (fun r => V r ⟨0, by omega⟩) ⬝ᵥ (A *ᵥ fun r => V r ⟨0, by omega⟩) = mu ⟨0, by omega⟩) ∧
      ((fun r => V r ⟨k - 1, by omega⟩) ⬝ᵥ (B *ᵥ fun r => V r ⟨k - 1, by omega⟩) = 1 ∧
        (fun r => V r ⟨k - 1, by omega⟩) ⬝ᵥ (A *ᵥ fun r => V r ⟨k - 1, by omega⟩) =
          mu ⟨k - 1, by omega⟩) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * B * X = 1 →
        (∑ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).trace ∧
          (Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, mu (Fin.castLE hℓk j)) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
        (∑ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ ((Xᵀ * B * X)⁻¹ * Xᵀ * A * X).trace ∧
          ((Xᵀ * B * X)⁻¹ * Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, mu (Fin.castLE hℓk j)) ∧
      (A.PosSemidef →
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * B * X = 1 →
          (∏ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).det ∧
            (Xᵀ * A * X).det ≤ ∏ j : Fin ℓ, mu (Fin.castLE hℓk j)) ∧
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
          (∏ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).det / (Xᵀ * B * X).det ∧
            (Xᵀ * A * X).det / (Xᵀ * B * X).det ≤ ∏ j : Fin ℓ, mu (Fin.castLE hℓk j))) ∧
      (((B - A).PosSemidef ∨ ℓ = 1) →
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * B * X = 1 →
          (∏ j : Fin ℓ, (1 - mu (Fin.castLE hℓk j))) ≤ (Xᵀ * (B - A) * X).det ∧
            (Xᵀ * (B - A) * X).det ≤ ∏ j : Fin ℓ, (1 - mu ⟨k - 1 - j.1, by omega⟩)) ∧
        (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
          (∏ j : Fin ℓ, (1 - mu (Fin.castLE hℓk j))) ≤
            (Xᵀ * (B - A) * X).det / (Xᵀ * B * X).det ∧
          (Xᵀ * (B - A) * X).det / (Xᵀ * B * X).det ≤
            ∏ j : Fin ℓ, (1 - mu ⟨k - 1 - j.1, by omega⟩))) ∧
      (let V_top := V.submatrix id (Fin.castLE hℓk);
        V_topᵀ * B * V_top = 1 ∧ V_top.rank = ℓ ∧
          (V_topᵀ * A * V_top).trace = ∑ j : Fin ℓ, mu (Fin.castLE hℓk j) ∧
          (V_topᵀ * A * V_top).det = ∏ j : Fin ℓ, mu (Fin.castLE hℓk j) ∧
          (V_topᵀ * (B - A) * V_top).det = ∏ j : Fin ℓ, (1 - mu (Fin.castLE hℓk j))) ∧
      (let V_bot := Matrix.of fun r (j : Fin ℓ) => V r ⟨k - ℓ + j.1, by omega⟩;
        V_botᵀ * B * V_bot = 1 ∧ V_bot.rank = ℓ ∧
          (V_botᵀ * A * V_bot).trace = ∑ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩ ∧
          (V_botᵀ * A * V_bot).det = ∏ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩ ∧
          (V_botᵀ * (B - A) * V_bot).det = ∏ j : Fin ℓ, (1 - mu ⟨k - 1 - j.1, by omega⟩)) := by
  let Bsqrt : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt B
  have hBsqrt_psd : Bsqrt.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hBsqrt_symm : Bsqrtᵀ = Bsqrt := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hBsqrt_psd.isHermitian
  have hBsqrt_sq : Bsqrt * Bsqrt = B := by simpa [Bsqrt, sq] using CFC.sq_sqrt B
  have hBsqrt_unit : IsUnit Bsqrt := by
    have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    rw [← hBsqrt_sq, Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det Bsqrt).mpr (isUnit_of_mul_isUnit_left hdet)
  have hBsqrt_det : IsUnit Bsqrt.det := (Matrix.isUnit_iff_isUnit_det Bsqrt).mp hBsqrt_unit
  let Binv : Matrix (Fin k) (Fin k) ℝ := Bsqrt⁻¹
  have hBinv_symm : Binvᵀ = Binv := by
    dsimp [Binv]; rw [Matrix.transpose_nonsing_inv, hBsqrt_symm]
  have hmul_inv : Bsqrt * Binv = 1 := Matrix.mul_nonsing_inv Bsqrt hBsqrt_det
  have hinv_mul : Binv * Bsqrt = 1 := Matrix.nonsing_inv_mul Bsqrt hBsqrt_det
  let S : Matrix (Fin k) (Fin k) ℝ := Binv * A * Binv
  have hS_symm : S.IsSymm := by
    dsimp [S]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hBinv_symm, hA.eq,
      Matrix.mul_assoc]
  have hA_eq : A = Bsqrt * S * Bsqrt := by
    dsimp [S]
    calc A
      _ = (Bsqrt * Binv) * A * (Binv * Bsqrt) := by rw [hmul_inv, hinv_mul]; simp
      _ = Bsqrt * (Binv * A * Binv) * Bsqrt := by simp only [Matrix.mul_assoc]
  let mu := symmEigenvalues hS_symm
  let H := symmEigenvectors hS_symm
  let V : Matrix (Fin k) (Fin k) ℝ := Binv * H
  have hanti : Antitone mu := symmEigenvalues_antitone hS_symm
  have hHTH : Hᵀ * H = 1 := symmEigenvectors_transpose_mul_self hS_symm
  have hHHT : H * Hᵀ = 1 := symmEigenvectors_mul_transpose_self hS_symm
  have hV_unit : IsUnit V :=
    (Matrix.isUnit_nonsing_inv_iff.mpr hBsqrt_unit).mul
      ((Matrix.isUnit_iff_isUnit_det H).mpr (by
        have hd : H.det * H.det = 1 := by
          calc H.det * H.det
            _ = Hᵀ.det * H.det := by rw [Matrix.det_transpose]
            _ = (Hᵀ * H).det := (Matrix.det_mul Hᵀ H).symm
            _ = 1 := by rw [hHTH, Matrix.det_one]
        exact IsUnit.mk0 H.det (fun h0 => by rw [h0, zero_mul] at hd; exact zero_ne_one hd)))
  have hVBV : Vᵀ * B * V = 1 := by
    dsimp [V]
    rw [Matrix.transpose_mul, hBinv_symm, ← hBsqrt_sq]
    calc Hᵀ * Binv * (Bsqrt * Bsqrt) * (Binv * H)
      _ = Hᵀ * (Binv * Bsqrt) * (Bsqrt * Binv) * H := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one, Matrix.mul_one, hHTH]
  have hAV : A * V = B * V * Matrix.diagonal mu := by
    dsimp [V]
    calc A * (Binv * H)
      _ = Bsqrt * S * (Bsqrt * Binv) * H := by
        rw [hA_eq]; simp only [Matrix.mul_assoc]
      _ = Bsqrt * (S * H) := by rw [hmul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = Bsqrt * (H * Matrix.diagonal mu) := by rw [symmEigenvectors_mul_diag hS_symm]
      _ = (Bsqrt * Bsqrt) * (Binv * H) * Matrix.diagonal mu := by
        symm
        calc (Bsqrt * Bsqrt) * (Binv * H) * Matrix.diagonal mu
          _ = Bsqrt * (Bsqrt * Binv) * H * Matrix.diagonal mu := by simp only [Matrix.mul_assoc]
          _ = Bsqrt * (H * Matrix.diagonal mu) := by rw [hmul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = B * (Binv * H) * Matrix.diagonal mu := by rw [hBsqrt_sq]
  have hvec_trans : ∀ x : Fin k → ℝ,
      let y := Bsqrt *ᵥ x
      x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ y ∧ x ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ (S *ᵥ y) := by
    intro x y
    refine ⟨?_, ?_⟩
    · dsimp [y]
      rw [← hBsqrt_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hBsqrt_symm]
    · dsimp [y]
      conv_lhs => rw [hA_eq]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsqrt_symm]
  have hmat_trans : ∀ X : Matrix (Fin k) (Fin ℓ) ℝ,
      let Y := Bsqrt * X
      Xᵀ * B * X = Yᵀ * Y ∧ Xᵀ * A * X = Yᵀ * S * Y ∧
        Xᵀ * (B - A) * X = Yᵀ * (1 - S) * Y ∧ Y.rank = X.rank := by
    intro X Y
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [Y]; rw [Matrix.transpose_mul, hBsqrt_symm, ← hBsqrt_sq]; simp only [Matrix.mul_assoc]
    · dsimp [Y]; conv_lhs => rw [hA_eq]
      rw [Matrix.transpose_mul, hBsqrt_symm]; simp only [Matrix.mul_assoc]
    · dsimp [Y]
      have hBA : B - A = Bsqrt * (1 - S) * Bsqrt := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBsqrt_sq, ← hA_eq]
      rw [hBA, Matrix.transpose_mul, hBsqrt_symm]; simp only [Matrix.mul_assoc]
    · dsimp [Y]; exact Matrix.rank_mul_eq_right_of_isUnit_det Bsqrt X hBsqrt_det
  obtain ⟨lamS, HS, hantiS, hHST, hspecS, hS_vu, hS_vr, _, _, hS_tro, hS_trr, _, _⟩ :=
    result_A_15_quadratic_form_trace_extrema hℓ1 hℓk hS_symm
  have hlamS_eq : mu = lamS := symmEigenvalues_eq_of_orth_diag hS_symm hHST hantiS hspecS
  rw [← hlamS_eq] at hS_vu hS_vr hS_tro hS_trr
  obtain ⟨lamD, HD, hantiD, hHDT, hspecD, hS_det_psd, _, _, hS_det_sub⟩ :=
    result_A_15_determinant_extrema_quadratic_forms hℓ1 hℓk hS_symm
  have hlamD_eq : mu = lamD := symmEigenvalues_eq_of_orth_diag hS_symm hHDT hantiD hspecD
  rw [← hlamD_eq] at hS_det_psd hS_det_sub
  have hgen_vu : ∀ x : Fin k → ℝ, x ⬝ᵥ (B *ᵥ x) = 1 →
      mu ⟨k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ mu ⟨0, by omega⟩ := by
    intro x hx1
    obtain ⟨hB_eq_y, hA_eq_y⟩ := hvec_trans x
    rw [hB_eq_y] at hx1
    rw [hA_eq_y]
    exact hS_vu (Bsqrt *ᵥ x) hx1
  have hgen_vr : ∀ x : Fin k → ℝ, x ≠ 0 →
      mu ⟨k - 1, by omega⟩ ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x)) ∧
        (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ (B *ᵥ x)) ≤ mu ⟨0, by omega⟩ := by
    intro x hx
    have hy_ne : Bsqrt *ᵥ x ≠ 0 := by
      intro hy0
      have : x = 0 := by
        calc x
          _ = (Binv * Bsqrt) *ᵥ x := by rw [hinv_mul, Matrix.one_mulVec]
          _ = Binv *ᵥ (Bsqrt *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]
      exact hx this
    obtain ⟨hB_eq_y, hA_eq_y⟩ := hvec_trans x
    rw [hB_eq_y, hA_eq_y]
    exact hS_vr (Bsqrt *ᵥ x) hy_ne
  have hVcol_attain : ∀ idx : Fin k,
      (fun r => V r idx) ⬝ᵥ (B *ᵥ fun r => V r idx) = 1 ∧
        (fun r => V r idx) ⬝ᵥ (A *ᵥ fun r => V r idx) = mu idx := by
    intro idx
    have hn1 : (fun r => V r idx) ⬝ᵥ (B *ᵥ fun r => V r idx) = 1 := by
      have hVBV' : Vᵀ * (B * V) = 1 := by rw [← Matrix.mul_assoc, hVBV]
      have h1 := congr_fun (congr_fun hVBV' idx) idx
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
    have hAv : A *ᵥ (fun r => V r idx) = mu idx • (B *ᵥ fun r => V r idx) := by
      ext r
      have h1 := congr_fun (congr_fun hAV r) idx
      rw [Matrix.mul_diagonal] at h1
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        mul_comm] using h1
    refine ⟨hn1, ?_⟩
    rw [hAv, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  have hgen_tro : ∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * B * X = 1 →
      (∑ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).trace ∧
        (Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, mu (Fin.castLE hℓk j) := by
    intro X hX
    obtain ⟨h1, h2, _, _⟩ := hmat_trans X
    rw [h1] at hX; rw [h2]
    exact hS_tro (Bsqrt * X) hX
  have hgen_trr : ∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
      (∑ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ ((Xᵀ * B * X)⁻¹ * Xᵀ * A * X).trace ∧
        ((Xᵀ * B * X)⁻¹ * Xᵀ * A * X).trace ≤ ∑ j : Fin ℓ, mu (Fin.castLE hℓk j) := by
    intro X hrank
    obtain ⟨h1, h2, _, h4⟩ := hmat_trans X
    have hprod_eq : (Xᵀ * B * X)⁻¹ * Xᵀ * A * X =
        ((Bsqrt * X)ᵀ * (Bsqrt * X))⁻¹ * (Bsqrt * X)ᵀ * S * (Bsqrt * X) := by
      rw [h1]
      calc ((Bsqrt * X)ᵀ * (Bsqrt * X))⁻¹ * Xᵀ * A * X
        _ = ((Bsqrt * X)ᵀ * (Bsqrt * X))⁻¹ * (Xᵀ * A * X) := by simp only [Matrix.mul_assoc]
        _ = ((Bsqrt * X)ᵀ * (Bsqrt * X))⁻¹ * ((Bsqrt * X)ᵀ * S * (Bsqrt * X)) := by rw [h2]
        _ = ((Bsqrt * X)ᵀ * (Bsqrt * X))⁻¹ * (Bsqrt * X)ᵀ * S * (Bsqrt * X) := by
          simp only [Matrix.mul_assoc]
    rw [hprod_eq]
    rw [← h4] at hrank
    exact hS_trr (Bsqrt * X) hrank
  have hgen_det_psd : A.PosSemidef →
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * B * X = 1 →
        (∏ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).det ∧
          (Xᵀ * A * X).det ≤ ∏ j : Fin ℓ, mu (Fin.castLE hℓk j)) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
        (∏ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩) ≤ (Xᵀ * A * X).det / (Xᵀ * B * X).det ∧
          (Xᵀ * A * X).det / (Xᵀ * B * X).det ≤ ∏ j : Fin ℓ, mu (Fin.castLE hℓk j)) := by
    intro hApsd
    have hSpsd : S.PosSemidef := by
      have := hApsd.conjTranspose_mul_mul_same Binv
      simpa [S, conjTranspose_eq_transpose_of_trivial, hBinv_symm, Matrix.mul_assoc] using this
    obtain ⟨hd_o, hd_r⟩ := hS_det_psd hSpsd
    refine ⟨fun X hX => ?_, fun X hrank => ?_⟩
    · obtain ⟨h1, h2, _, _⟩ := hmat_trans X
      rw [h1] at hX; rw [h2]; exact hd_o (Bsqrt * X) hX
    · obtain ⟨h1, h2, _, h4⟩ := hmat_trans X
      rw [h1, h2]; rw [← h4] at hrank; exact hd_r (Bsqrt * X) hrank
  have hgen_det_sub : ((B - A).PosSemidef ∨ ℓ = 1) →
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, Xᵀ * B * X = 1 →
        (∏ j : Fin ℓ, (1 - mu (Fin.castLE hℓk j))) ≤ (Xᵀ * (B - A) * X).det ∧
          (Xᵀ * (B - A) * X).det ≤ ∏ j : Fin ℓ, (1 - mu ⟨k - 1 - j.1, by omega⟩)) ∧
      (∀ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ →
        (∏ j : Fin ℓ, (1 - mu (Fin.castLE hℓk j))) ≤
          (Xᵀ * (B - A) * X).det / (Xᵀ * B * X).det ∧
        (Xᵀ * (B - A) * X).det / (Xᵀ * B * X).det ≤
          ∏ j : Fin ℓ, (1 - mu ⟨k - 1 - j.1, by omega⟩)) := by
    intro hcond
    have hcondS : (1 - S).PosSemidef ∨ ℓ = 1 := by
      rcases hcond with hBA_psd | h1
      · left
        have h1S : 1 - S = Binvᵀ * (B - A) * Binv := by
          rw [hBinv_symm, Matrix.mul_sub, Matrix.sub_mul, ← hBsqrt_sq]
          have hBB : Binv * (Bsqrt * Bsqrt) * Binv = 1 := by
            calc Binv * (Bsqrt * Bsqrt) * Binv
              _ = (Binv * Bsqrt) * (Bsqrt * Binv) := by simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one]
          rw [hBB]
        rw [h1S]
        simpa [conjTranspose_eq_transpose_of_trivial] using
          hBA_psd.conjTranspose_mul_mul_same Binv
      · exact Or.inr h1
    obtain ⟨hd_o, hd_r⟩ := hS_det_sub hcondS
    refine ⟨fun X hX => ?_, fun X hrank => ?_⟩
    · obtain ⟨h1, _, h3, _⟩ := hmat_trans X
      rw [h1] at hX; rw [h3]; exact hd_o (Bsqrt * X) hX
    · obtain ⟨h1, _, h3, h4⟩ := hmat_trans X
      rw [h1, h3]; rw [← h4] at hrank; exact hd_r (Bsqrt * X) hrank
  obtain ⟨hHt1, hHt2, hHt3⟩ := top_eigenvector_block_props hℓk hS_symm
  obtain ⟨hHb1, hHb2, hHb3⟩ := bot_eigenvector_block_props hℓk hS_symm
  let V_top := V.submatrix id (Fin.castLE hℓk)
  let H_top := H.submatrix id (Fin.castLE hℓk)
  have hBV_top : Bsqrt * V_top = H_top := by
    have hsub : V_top = Binv * H_top := by
      ext r j; simp [V_top, H_top, V, Matrix.mul_apply]
    rw [hsub, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]
  let V_bot := Matrix.of fun r (j : Fin ℓ) => V r ⟨k - ℓ + j.1, by omega⟩
  let H_bot := Matrix.of fun r (j : Fin ℓ) => H r ⟨k - ℓ + j.1, by omega⟩
  have hBV_bot : Bsqrt * V_bot = H_bot := by
    have hsub : V_bot = Binv * H_bot := by
      ext r j; simp [V_bot, H_bot, V, Matrix.mul_apply]
    rw [hsub, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]
  have hdiag_one_sub : ∀ f : Fin ℓ → ℝ,
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) - Matrix.diagonal f = Matrix.diagonal (fun j => 1 - f j) := by
    intro f; ext a b; by_cases h : a = b <;> simp [h]
  have hVt_all : V_topᵀ * B * V_top = 1 ∧ V_top.rank = ℓ ∧
      (V_topᵀ * A * V_top).trace = ∑ j : Fin ℓ, mu (Fin.castLE hℓk j) ∧
      (V_topᵀ * A * V_top).det = ∏ j : Fin ℓ, mu (Fin.castLE hℓk j) ∧
      (V_topᵀ * (B - A) * V_top).det = ∏ j : Fin ℓ, (1 - mu (Fin.castLE hℓk j)) := by
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hmat_trans V_top
    rw [hBV_top] at hm1 hm2 hm3 hm4
    have h1S : H_topᵀ * (1 - S) * H_top =
        Matrix.diagonal (fun j : Fin ℓ => 1 - mu (Fin.castLE hℓk j)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHt1, hHt3, hdiag_one_sub]
    exact ⟨hm1.trans hHt1, hm4.symm.trans hHt2,
      by rw [hm2, hHt3, Matrix.trace_diagonal],
      by rw [hm2, hHt3, Matrix.det_diagonal],
      by rw [hm3, h1S, Matrix.det_diagonal]⟩
  have hVb_all : V_botᵀ * B * V_bot = 1 ∧ V_bot.rank = ℓ ∧
      (V_botᵀ * A * V_bot).trace = ∑ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩ ∧
      (V_botᵀ * A * V_bot).det = ∏ j : Fin ℓ, mu ⟨k - 1 - j.1, by omega⟩ ∧
      (V_botᵀ * (B - A) * V_bot).det = ∏ j : Fin ℓ, (1 - mu ⟨k - 1 - j.1, by omega⟩) := by
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hmat_trans V_bot
    rw [hBV_bot] at hm1 hm2 hm3 hm4
    have h1S : H_botᵀ * (1 - S) * H_bot =
        Matrix.diagonal (fun j : Fin ℓ => 1 - mu ⟨k - ℓ + j.1, by omega⟩) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHb1, hHb3, hdiag_one_sub]
    exact ⟨hm1.trans hHb1, hm4.symm.trans hHb2,
      by rw [hm2, hHb3, Matrix.trace_diagonal, rev_sum_eq hℓk mu],
      by rw [hm2, hHb3, Matrix.det_diagonal, rev_prod_eq hℓk mu],
      by rw [hm3, h1S, Matrix.det_diagonal, rev_prod_eq hℓk (fun i => 1 - mu i)]⟩
  exact ⟨mu, V, hanti, hV_unit, hVBV, hAV, hgen_vu, hgen_vr,
    hVcol_attain ⟨0, by omega⟩, hVcol_attain ⟨k - 1, by omega⟩,
    hgen_tro, hgen_trr, hgen_det_psd, hgen_det_sub, hVt_all, hVb_all⟩

/-- ECON Result (A.15 change-of-variables invariance of generalized determinant extrema).
For any `k × k` matrices `A, B` and any invertible `k × k` matrix `C` (`IsUnit C`), the
change of variables `Y = C * X` is a rank-preserving bijection on `Matrix (Fin k) (Fin ℓ) ℝ`,
so `{det(Xᵀ Cᵀ A C X) / det(Xᵀ Cᵀ B C X) : rank X = ℓ}` equals
`{det(Yᵀ A Y) / det(Yᵀ B Y) : rank Y = ℓ}` (and hence their `sSup` and `sInf` agree, with
`Cᵀ = C` giving `{det(Xᵀ C A C X) / det(Xᵀ C B C X) : rank X = ℓ}` when `C` is symmetric). -/
theorem result_A_15_change_variables_invariance_generalized {k ℓ : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) {C : Matrix (Fin k) (Fin k) ℝ} (hC : IsUnit C) :
    let S₁ : Set ℝ :=
      {r | ∃ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ ∧
        r = (Xᵀ * Cᵀ * A * C * X).det / (Xᵀ * Cᵀ * B * C * X).det}
    let S₂ : Set ℝ :=
      {r | ∃ Y : Matrix (Fin k) (Fin ℓ) ℝ, Y.rank = ℓ ∧
        r = (Yᵀ * A * Y).det / (Yᵀ * B * Y).det}
    S₁ = S₂ ∧ sSup S₁ = sSup S₂ ∧ sInf S₁ = sInf S₂ ∧
      (C.IsSymm →
        {r | ∃ X : Matrix (Fin k) (Fin ℓ) ℝ, X.rank = ℓ ∧
          r = (Xᵀ * C * A * C * X).det / (Xᵀ * C * B * C * X).det} = S₂) := by
  intro S₁ S₂
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCinv_det : IsUnit C⁻¹.det :=
    (Matrix.isUnit_iff_isUnit_det C⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr hC)
  have hset : S₁ = S₂ := by
    ext r
    simp only [S₁, S₂, Set.mem_ofPred]
    constructor
    · rintro ⟨X, hrank, rfl⟩
      refine ⟨C * X, ?_, ?_⟩
      · rw [Matrix.rank_mul_eq_right_of_isUnit_det C X hCdet, hrank]
      · rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    · rintro ⟨Y, hrank, rfl⟩
      refine ⟨C⁻¹ * Y, ?_, ?_⟩
      · rw [Matrix.rank_mul_eq_right_of_isUnit_det C⁻¹ Y hCinv_det, hrank]
      · have hCY : C * (C⁻¹ * Y) = Y := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
        have hYTC : (C⁻¹ * Y)ᵀ * Cᵀ = Yᵀ := by
          rw [← Matrix.transpose_mul, hCY]
        have h1 : (C⁻¹ * Y)ᵀ * Cᵀ * A * C * (C⁻¹ * Y) = Yᵀ * A * Y := by
          rw [hYTC]; calc Yᵀ * A * C * (C⁻¹ * Y)
            _ = Yᵀ * A * (C * (C⁻¹ * Y)) := by simp only [Matrix.mul_assoc]
            _ = Yᵀ * A * Y := by rw [hCY]
        have h2 : (C⁻¹ * Y)ᵀ * Cᵀ * B * C * (C⁻¹ * Y) = Yᵀ * B * Y := by
          rw [hYTC]; calc Yᵀ * B * C * (C⁻¹ * Y)
            _ = Yᵀ * B * (C * (C⁻¹ * Y)) := by simp only [Matrix.mul_assoc]
            _ = Yᵀ * B * Y := by rw [hCY]
        rw [h1, h2]
  refine ⟨hset, by rw [hset], by rw [hset], fun hCsymm => ?_⟩
  rw [← hset]
  ext r; simp only [S₁, Set.mem_ofPred, hCsymm.eq]

end QuadraticFormExtrema

/-! ### Kronecker Products, `vec`, and Matrix Norms (`Theorem A.7`, `Result A.23` ×5) -/

section KroneckerAndNorms

open Matrix Finset
open scoped Kronecker

/-- ECON Theorem A.7.
Ten algebraic and spectral identities for the Kronecker product `⊗ₖ` and column-stacking `vec`
operator: (1) distributivity, (2) mixed-product property, (3) associativity up to
`Equiv.prodAssoc`, (4) transpose, (5) trace, (6) determinant, (7) inverse, (8) preservation of
positive definiteness, (9) `vec(A B C) = (Cᵀ ⊗ₖ A) *ᵥ vec B`, and
(10) `tr(A B C D) = vec(Dᵀ) ⬝ᵥ ((Cᵀ ⊗ₖ A) *ᵥ vec B)`. -/
theorem theorem_A_7
    {m n p q r s : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] :
    (∀ (A B : Matrix m n ℝ) (C : Matrix p q ℝ), (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C) ∧
    (∀ (A : Matrix m n ℝ) (B : Matrix p q ℝ) (C : Matrix n r ℝ) (D : Matrix q s ℝ),
      (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D)) ∧
    (∀ (A : Matrix m n ℝ) (B : Matrix p q ℝ) (C : Matrix r s ℝ),
      Matrix.reindex (Equiv.prodAssoc m p r) (Equiv.prodAssoc n q s) ((A ⊗ₖ B) ⊗ₖ C) =
        A ⊗ₖ (B ⊗ₖ C)) ∧
    (∀ (A : Matrix m n ℝ) (B : Matrix p q ℝ), (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ) ∧
    (∀ (A : Matrix m m ℝ) (B : Matrix n n ℝ), (A ⊗ₖ B).trace = A.trace * B.trace) ∧
    (∀ (A : Matrix m m ℝ) (B : Matrix n n ℝ),
      (A ⊗ₖ B).det = A.det ^ Fintype.card n * B.det ^ Fintype.card m) ∧
    (∀ (A : Matrix m m ℝ) (B : Matrix n n ℝ), (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹) ∧
    (∀ {A : Matrix m m ℝ} {B : Matrix n n ℝ}, A.PosDef → B.PosDef → (A ⊗ₖ B).PosDef) ∧
    (∀ (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p q ℝ),
      vec (A * B * C) = (Cᵀ ⊗ₖ A) *ᵥ vec B) ∧
    (∀ (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p q ℝ) (D : Matrix q m ℝ),
      (A * B * C * D).trace = vec Dᵀ ⬝ᵥ ((Cᵀ ⊗ₖ A) *ᵥ vec B)) := by
  refine ⟨fun A B C => Matrix.add_kronecker A B C,
    fun A B C D => (Matrix.mul_kronecker_mul A C B D).symm,
    fun A B C => Matrix.kronecker_assoc A B C,
    fun A B => (Matrix.kroneckerMap_transpose _ A B).symm,
    fun A B => Matrix.trace_kronecker A B,
    fun A B => Matrix.det_kronecker A B,
    fun A B => Matrix.inv_kronecker A B,
    fun hA hB => hA.kronecker hB,
    fun A B C => ?_,
    fun A B C D => ?_⟩
  · simpa using (Matrix.kronecker_mulVec_vec A B Cᵀ).symm
  · have h9 : (Cᵀ ⊗ₖ A) *ᵥ vec B = vec (A * B * C) := by
      simpa using Matrix.kronecker_mulVec_vec A B Cᵀ
    rw [h9, Matrix.vec_dotProduct_vec, Matrix.transpose_transpose,
      Matrix.trace_mul_comm D (A * B * C)]

/-- ECON Theorem A.7.
Companions to items (7) and (8): for nonempty square index types, `A ⊗ B` is invertible iff both
factors are, and positive semi-definiteness is preserved by the Kronecker product. -/
theorem theorem_A_7_isUnit_iff_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n] :
    (∀ (A : Matrix m m ℝ) (B : Matrix n n ℝ), IsUnit (A ⊗ₖ B) ↔ IsUnit A ∧ IsUnit B) ∧
    (∀ {A : Matrix m m ℝ} {B : Matrix n n ℝ}, A.PosSemidef → B.PosSemidef →
      (A ⊗ₖ B).PosSemidef) := by
  refine ⟨fun A B => ?_, fun hA hB => hA.kronecker hB⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det A,
    Matrix.isUnit_iff_isUnit_det B, Matrix.det_kronecker, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, mul_ne_zero_iff, pow_ne_zero_iff Fintype.card_ne_zero,
    pow_ne_zero_iff Fintype.card_ne_zero]

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

private lemma frob_sq_eq_trace {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- ECON Result (A.23 Frobenius norm of a symmetric matrix).
For any real symmetric matrix `A : Matrix m m ℝ`, its squared Frobenius norm equals the sum of
its squared eigenvalues: `‖A‖_F ^ 2 = ∑ i, λ_i ^ 2` and `‖A‖_F = √(∑ i, λ_i ^ 2)`. -/
theorem result_A_23_frobenius_norm_symmetric_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsSymm) :
    let hH : A.IsHermitian := by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ‖A‖ ^ 2 = ∑ i, (hH.eigenvalues i) ^ 2 ∧
      ‖A‖ = Real.sqrt (∑ i, (hH.eigenvalues i) ^ 2) := by
  intro hH
  have hsq : ‖A‖ ^ 2 = ∑ i, (hH.eigenvalues i) ^ 2 := by
    rw [frob_sq_eq_trace]
    have hU := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hU
    have hcast : (RCLike.ofReal ∘ hH.eigenvalues : m → ℝ) = hH.eigenvalues := rfl
    rw [hcast, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
    let U : Matrix m m ℝ := (hH.eigenvectorUnitary : Matrix m m ℝ)
    have hU' : A = U * diagonal hH.eigenvalues * Uᵀ := hU
    have hUU : Uᵀ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hprod : (U * diagonal hH.eigenvalues * Uᵀ) * (U * diagonal hH.eigenvalues * Uᵀ) =
        (U * diagonal hH.eigenvalues * diagonal hH.eigenvalues) * Uᵀ := by
      calc (U * diagonal hH.eigenvalues * Uᵀ) * (U * diagonal hH.eigenvalues * Uᵀ)
        _ = U * diagonal hH.eigenvalues * (Uᵀ * U) * diagonal hH.eigenvalues * Uᵀ := by
          simp only [Matrix.mul_assoc]
        _ = (U * diagonal hH.eigenvalues * diagonal hH.eigenvalues) * Uᵀ := by
          rw [hUU, Matrix.mul_one]
    calc (Aᵀ * A).trace
      _ = (A * A).trace := by rw [hA.eq]
      _ = ((U * diagonal hH.eigenvalues * Uᵀ) * (U * diagonal hH.eigenvalues * Uᵀ)).trace := by
        rw [← hU']
      _ = ((U * diagonal hH.eigenvalues * diagonal hH.eigenvalues) * Uᵀ).trace := by rw [hprod]
      _ = (Uᵀ * (U * diagonal hH.eigenvalues * diagonal hH.eigenvalues)).trace :=
        Matrix.trace_mul_comm _ _
      _ = (diagonal hH.eigenvalues * diagonal hH.eigenvalues).trace := by
        have : Uᵀ * (U * diagonal hH.eigenvalues * diagonal hH.eigenvalues) =
            (Uᵀ * U) * diagonal hH.eigenvalues * diagonal hH.eigenvalues := by
          simp only [Matrix.mul_assoc]
        rw [this, hUU, Matrix.one_mul]
      _ = ∑ i, (hH.eigenvalues i) ^ 2 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        simp_rw [sq]
  exact ⟨hsq, by rw [← hsq, Real.sqrt_sq (norm_nonneg A)]⟩

private lemma frob_outer_aux {p q : Type*} [Fintype p] [Fintype q] (u : p → ℝ) (v : q → ℝ) :
    ‖Matrix.vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖Matrix.vecMulVec u v‖ ^ 2 = (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [frob_sq_eq_trace, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]

/-- ECON Result (A.23 Frobenius norm of an outer product).
For any vectors `a : m → ℝ` and `b : k → ℝ`, the Frobenius norm of their outer product
`a bᵀ` (`Matrix.vecMulVec a b`) equals `‖a‖₂ * ‖b‖₂`, and `‖a aᵀ‖_F = ‖a‖₂ ^ 2`. -/
theorem result_A_23_frobenius_norm_outer_product {m k : Type*} [Fintype m] [Fintype k]
    (a : m → ℝ) (b : k → ℝ) :
    ‖Matrix.vecMulVec a b‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ ∧
      ‖Matrix.vecMulVec a a‖ = ‖WithLp.toLp 2 a‖ ^ 2 :=
  ⟨frob_outer_aux a b, by rw [frob_outer_aux a a, sq]⟩

end FrobeniusNorm

section SpectralNorm

open scoped Matrix.Norms.L2Operator

private lemma unitary_l2_opNorm_le_one {k : Type*} [Fintype k] [DecidableEq k]
    (U : Matrix.unitaryGroup k ℝ) : ‖(U : Matrix k k ℝ)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix k k ℝ)‖ * ‖(U : Matrix k k ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hUU : (U : Matrix k k ℝ)ᴴ * (U : Matrix k k ℝ) = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    rw [hUU, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ => by simp
  nlinarith [norm_nonneg (U : Matrix k k ℝ)]

private lemma isHermitian_l2_opNorm {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : M.IsHermitian) :
    ‖M‖ = ‖hM.eigenvalues‖ := by
  have hU := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hU
  have hcast : (RCLike.ofReal ∘ hM.eigenvalues : k → ℝ) = hM.eigenvalues := rfl
  rw [hcast] at hU
  let U := hM.eigenvectorUnitary
  have hU1 : ‖(U : Matrix k k ℝ)‖ ≤ 1 := unitary_l2_opNorm_le_one U
  have hUs1 : ‖(star U : Matrix k k ℝ)‖ ≤ 1 := unitary_l2_opNorm_le_one (star U)
  refine le_antisymm ?_ ?_
  · calc ‖M‖
      _ = ‖(U : Matrix k k ℝ) * diagonal hM.eigenvalues * (star U : Matrix k k ℝ)‖ :=
        congr_arg norm hU
      _ ≤ ‖(U : Matrix k k ℝ) * diagonal hM.eigenvalues‖ * ‖(star U : Matrix k k ℝ)‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix k k ℝ)‖ * ‖(diagonal hM.eigenvalues : Matrix k k ℝ)‖) *
          ‖(star U : Matrix k k ℝ)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖hM.eigenvalues‖) * 1 := by
        rw [Matrix.l2_opNorm_diagonal]
        gcongr
      _ = ‖hM.eigenvalues‖ := by ring
  · have hD := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, hcast] at hD
    calc ‖hM.eigenvalues‖
      _ = ‖(diagonal hM.eigenvalues : Matrix k k ℝ)‖ := (Matrix.l2_opNorm_diagonal _).symm
      _ = ‖(star U : Matrix k k ℝ) * M * (U : Matrix k k ℝ)‖ := congr_arg norm hD.symm
      _ ≤ ‖(star U : Matrix k k ℝ) * M‖ * ‖(U : Matrix k k ℝ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(star U : Matrix k k ℝ)‖ * ‖M‖) * ‖(U : Matrix k k ℝ)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖M‖) * 1 := by gcongr
      _ = ‖M‖ := by ring

private lemma posSemidef_l2_opNorm_eq_eigenvalues₀ {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {M : Matrix k k ℝ} (hM : M.PosSemidef) :
    ‖M‖ = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [isHermitian_l2_opNorm hM.isHermitian]
  let i₀ : Fin (Fintype.card k) := ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card k))
  have hi₀ : hM.isHermitian.eigenvalues (e i₀) = hM.isHermitian.eigenvalues₀ i₀ := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i => ?_
    · rw [← hi₀]; exact hM.eigenvalues_nonneg (e i₀)
    · rw [Real.norm_of_nonneg (hM.eigenvalues_nonneg i)]
      simpa [Matrix.IsHermitian.eigenvalues, i₀] using
        hM.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  · have hle := norm_le_pi_norm hM.isHermitian.eigenvalues (e i₀)
    rw [Real.norm_of_nonneg (hM.eigenvalues_nonneg (e i₀)), hi₀] at hle
    exact hle

/-- ECON Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms).
Triangle inequality, sub-multiplicativity, and vector operator-norm bound both for general
induced continuous-linear operator norms (`‖A + B‖ ≤ ‖A‖ + ‖B‖`, `‖A.comp C‖ ≤ ‖A‖ * ‖C‖`,
`‖A x‖ ≤ ‖A‖ * ‖x‖`) and for the Euclidean-induced matrix `L2Operator` norm. -/
theorem result_A_23_triangle_inequality_sub_multiplicativity :
    (∀ {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      [SeminormedAddCommGroup F] [NormedSpace ℝ F]
      [SeminormedAddCommGroup G] [NormedSpace ℝ G]
      (A B : F →L[ℝ] G) (C : E →L[ℝ] F) (x : F),
      ‖A + B‖ ≤ ‖A‖ + ‖B‖ ∧ ‖A.comp C‖ ≤ ‖A‖ * ‖C‖ ∧ ‖A x‖ ≤ ‖A‖ * ‖x‖) ∧
    (∀ {m k l : Type*} [Fintype m] [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
      (A B : Matrix m k ℝ) (C : Matrix k l ℝ) (x : EuclideanSpace ℝ k),
      ‖A + B‖ ≤ ‖A‖ + ‖B‖ ∧ ‖A * C‖ ≤ ‖A‖ * ‖C‖ ∧
        ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ ‖A‖ * ‖x‖) :=
  ⟨fun A B C x => ⟨norm_add_le A B, A.opNorm_comp_le C, A.le_opNorm x⟩,
   fun A B C x => ⟨norm_add_le A B, Matrix.l2_opNorm_mul A C, A.l2_opNorm_mulVec x⟩⟩

/-- ECON Result (A.23 spectral norm induced by the Euclidean norm).
The Euclidean-induced operator norm `‖A‖` (`Matrix.Norms.L2Operator`) equals both the square root
of the largest eigenvalue `λ_{\max}(Aᵀ A)` and the largest singular value
`(toEuclideanLin A).singularValues 0`, and satisfies `‖A *ᵥ x‖₂ ≤ ‖A‖ * ‖x‖₂` and
`‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem result_A_23_spectral_norm_induced_euclidean
    {m k l : Type*} [Fintype m] [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] [Nonempty k]
    (A : Matrix m k ℝ) (B : Matrix k l ℝ) (x : EuclideanSpace ℝ k) :
    let hATA : (Aᵀ * A).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
    ‖A‖ = Real.sqrt (hATA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ∧
      ‖A‖ = (toEuclideanLin A).singularValues 0 ∧
      ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ ‖A‖ * ‖x‖ ∧
      ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  intro hATA
  have hsq : ‖A‖ ^ 2 = hATA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_l2_opNorm_eq_eigenvalues₀ hATA
  have h1 : ‖A‖ = Real.sqrt (hATA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg A)]
  have h2 : ‖A‖ = (toEuclideanLin A).singularValues 0 := by
    classical
    rw [h1, (toEuclideanLin A).singularValues_of_lt finrank_euclideanSpace Fintype.card_pos]
    congr 1
    have hEq : (toEuclideanLin A).adjoint ∘ₗ toEuclideanLin A = toEuclideanLin (Aᵀ * A) := by
      rw [toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_eq_toLin_orthonormal,
        ← Matrix.toLin_conjTranspose, ← Matrix.toLin_mul, conjTranspose_eq_transpose_of_trivial]
    have hcongr : ∀ (T₁ T₂ : EuclideanSpace ℝ k →ₗ[ℝ] EuclideanSpace ℝ k)
        (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) (hT : T₁ = T₂),
        h₁.eigenvalues finrank_euclideanSpace ⟨0, Fintype.card_pos⟩ =
          h₂.eigenvalues finrank_euclideanSpace ⟨0, Fintype.card_pos⟩ := by
      rintro T₁ _ h₁ h₂ rfl; rfl
    exact hcongr _ _ _ _ hEq.symm
  exact ⟨h1, h2, A.l2_opNorm_mulVec x, Matrix.l2_opNorm_mul A B⟩

/-- ECON Result (A.23 equivalence of spectral and Frobenius norms).
Rank-one outer-product equality `‖a bᵀ‖₂ = ‖a‖₂ ‖b‖₂ = ‖a bᵀ‖_F` and sharp rank-dependent
norm equivalence `‖A‖₂ ≤ ‖A‖_F ≤ √(rank A) · ‖A‖₂` for every `m × k` real matrix `A`. -/
theorem result_A_23_equivalence_spectral_frobenius_norms
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (a : m → ℝ) (b : k → ℝ) (A : Matrix m k ℝ) :
    let frobNorm := fun M : Matrix m k ℝ =>
      (Matrix.frobeniusNormedAddCommGroup (m := m) (n := k) (α := ℝ)).norm M
    (‖Matrix.vecMulVec a b‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ ∧
      ‖Matrix.vecMulVec a b‖ = frobNorm (Matrix.vecMulVec a b)) ∧
    (‖A‖ ≤ frobNorm A ∧ frobNorm A ≤ Real.sqrt (A.rank : ℝ) * ‖A‖) := by
  intro frobNorm
  have hfrob_outer : frobNorm (Matrix.vecMulVec a b) = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ :=
    frob_outer_aux a b
  have hfrob_sq : ∀ M : Matrix m k ℝ, frobNorm M ^ 2 = (Mᵀ * M).trace := frob_sq_eq_trace
  have hfrob_nn : ∀ M : Matrix m k ℝ, 0 ≤ frobNorm M := fun M =>
    @norm_nonneg (Matrix m k ℝ)
      (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := k) (α := ℝ)).toSeminormedAddGroup M
  have hspec_outer : ‖Matrix.vecMulVec a b‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
    set M := Matrix.vecMulVec a b
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have hx : ((toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) x =
          (b ⬝ᵥ x.ofLp) • WithLp.toLp 2 a := by
        ext i
        simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply,
          PiLp.smul_apply, smul_eq_mul, M, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hx, norm_smul, Real.norm_eq_abs, mul_comm _ ‖WithLp.toLp 2 a‖, mul_assoc]
      gcongr
      have hinner : b ⬝ᵥ x.ofLp = @inner ℝ _ _ (WithLp.toLp 2 b) x := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      exact abs_real_inner_le_norm (WithLp.toLp 2 b) x
    · by_cases hb : WithLp.toLp 2 b = 0
      · have hb0 : ‖WithLp.toLp 2 b‖ = 0 := by simp [hb]
        rw [hb0, mul_zero]; exact norm_nonneg _
      · have hbpos : 0 < ‖WithLp.toLp 2 b‖ := norm_pos_iff.mpr hb
        let u : EuclideanSpace ℝ k := (‖WithLp.toLp 2 b‖⁻¹) • WithLp.toLp 2 b
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbpos), inv_mul_cancel₀ hbpos.ne']
        have hMu : (EuclideanSpace.equiv m ℝ).symm (M *ᵥ u) =
            ‖WithLp.toLp 2 b‖ • WithLp.toLp 2 a := by
          ext i
          have hbb : b ⬝ᵥ b = ‖WithLp.toLp 2 b‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          have hbu : b ⬝ᵥ u.ofLp = ‖WithLp.toLp 2 b‖ := by
            change b ⬝ᵥ ((‖WithLp.toLp 2 b‖⁻¹) • b) = _
            rw [dotProduct_smul, hbb, smul_eq_mul, sq, inv_mul_cancel_left₀ hbpos.ne']
          have hMi : (M *ᵥ u.ofLp) i = (b ⬝ᵥ u.ofLp) * a i := by
            simp only [M, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          change (M *ᵥ u.ofLp) i = ‖WithLp.toLp 2 b‖ * a i
          rw [hMi, hbu]
        have hle := M.l2_opNorm_mulVec u
        rw [hMu, hu, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos, mul_comm] at hle
        exact hle
  have hbounds : ‖A‖ ≤ frobNorm A ∧ frobNorm A ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ := by
    by_cases hk : Nonempty k
    · have hATA : (Aᵀ * A).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
      have hspec_sq : ‖A‖ ^ 2 = hATA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_l2_opNorm_eq_eigenvalues₀ hATA
      have htr : (Aᵀ * A).trace = ∑ i, hATA.isHermitian.eigenvalues i := by
        simpa using hATA.isHermitian.trace_eq_sum_eigenvalues
      let i₀ : Fin (Fintype.card k) := ⟨0, Fintype.card_pos⟩
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card k))
      have hlow_sq : ‖A‖ ^ 2 ≤ frobNorm A ^ 2 := by
        rw [hspec_sq, hfrob_sq A, htr]
        have hmem : e i₀ ∈ (Finset.univ : Finset k) := Finset.mem_univ _
        have hval : hATA.isHermitian.eigenvalues (e i₀) = hATA.isHermitian.eigenvalues₀ i₀ := by
          simp [Matrix.IsHermitian.eigenvalues, e]
        rw [← hval]
        exact Finset.single_le_sum (fun i _ => hATA.eigenvalues_nonneg i) hmem
      have hrank_eq : (Aᵀ * A).rank = A.rank := by
        simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.rank_conjTranspose_mul_self A
      have hcard : Fintype.card {i // hATA.isHermitian.eigenvalues i ≠ 0} = A.rank := by
        rw [← hATA.isHermitian.rank_eq_card_non_zero_eigs, hrank_eq]
      have hupp_sq : frobNorm A ^ 2 ≤ (Real.sqrt (A.rank : ℝ) * ‖A‖) ^ 2 := by
        rw [hfrob_sq A, htr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hspec_sq]
        let S := Finset.univ.filter (fun i : k => hATA.isHermitian.eigenvalues i ≠ 0)
        have hsum_S : ∑ i, hATA.isHermitian.eigenvalues i =
            ∑ i ∈ S, hATA.isHermitian.eigenvalues i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        have hcard_S : S.card = A.rank := by
          rw [← hcard]
          exact Fintype.card_of_subtype S (fun x => by simp [S]) |>.symm
        rw [hsum_S, ← hcard_S]
        calc ∑ i ∈ S, hATA.isHermitian.eigenvalues i
          _ ≤ ∑ _i ∈ S, hATA.isHermitian.eigenvalues₀ i₀ := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa [Matrix.IsHermitian.eigenvalues, i₀] using
              hATA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
          _ = (S.card : ℝ) * hATA.isHermitian.eigenvalues₀ i₀ := by simp
      refine ⟨?_, ?_⟩
      · rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_sq (hfrob_nn A)]
        exact Real.sqrt_le_sqrt hlow_sq
      · have hprod_nn : 0 ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ :=
          mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A)
        rw [← Real.sqrt_sq (hfrob_nn A), ← Real.sqrt_sq hprod_nn]
        exact Real.sqrt_le_sqrt hupp_sq
    · rw [not_nonempty_iff] at hk
      have hA0 : A = 0 := Subsingleton.elim _ _
      subst hA0
      have hf0 : frobNorm 0 = 0 := @norm_zero (Matrix m k ℝ)
        (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := k) (α := ℝ)).toSeminormedAddGroup
      simp [hf0]
  exact ⟨⟨hspec_outer, by rw [hspec_outer, hfrob_outer]⟩, hbounds⟩

/-- ECON Result (A.23 equivalence of spectral and Frobenius norms).
Equality cases of `‖A‖₂ ≤ ‖A‖_F ≤ √(rank A) ‖A‖₂`: the left bound is an equality iff
`rank A ≤ 1`, and the right bound is an equality iff every nonzero eigenvalue of `Aᵀ A` equals
`‖A‖₂ ^ 2` (that is, `σ_1(A) = ⋯ = σ_r(A)`). -/
theorem result_A_23_equivalence_spectral_frobenius_norms_equality_cases
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m k ℝ) :
    let frobNorm := fun M : Matrix m k ℝ =>
      (Matrix.frobeniusNormedAddCommGroup (m := m) (n := k) (α := ℝ)).norm M
    let hATA : (Aᵀ * A).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
    (‖A‖ = frobNorm A ↔ A.rank ≤ 1) ∧
    (frobNorm A = Real.sqrt (A.rank : ℝ) * ‖A‖ ↔
      ∀ i, hATA.isHermitian.eigenvalues i ≠ 0 → hATA.isHermitian.eigenvalues i = ‖A‖ ^ 2) := by
  intro frobNorm hATA
  have hfrob_nn : 0 ≤ frobNorm A := @norm_nonneg (Matrix m k ℝ)
    (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := k) (α := ℝ)).toSeminormedAddGroup A
  rcases isEmpty_or_nonempty k with hk | hk
  · have hA0 : A = 0 := Subsingleton.elim _ _
    have hf0 : frobNorm A = 0 := by
      rw [hA0]
      exact @norm_zero (Matrix m k ℝ)
        (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := k) (α := ℝ)).toSeminormedAddGroup
    have hr0 : A.rank = 0 := by rw [hA0, Matrix.rank_zero]
    have hn0 : ‖A‖ = 0 := by rw [hA0, norm_zero]
    refine ⟨?_, ?_⟩
    · rw [hf0, hr0, hn0]; simp
    · rw [hf0, hr0, hn0]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero,
        true_iff]
      intro i; exact isEmptyElim i
  · set hH := hATA.isHermitian with hH_def
    let i₀ : Fin (Fintype.card k) := ⟨0, Fintype.card_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card k))
    have hi₀ : hH.eigenvalues (e i₀) = hH.eigenvalues₀ i₀ := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hATA.eigenvalues_nonneg
    have hmax : ∀ i, hH.eigenvalues i ≤ hH.eigenvalues (e i₀) := by
      intro i; rw [hi₀]
      simpa [Matrix.IsHermitian.eigenvalues, i₀] using hH.eigenvalues₀_antitone (Fin.zero_le _)
    have hM0 : 0 ≤ hH.eigenvalues₀ i₀ := hi₀ ▸ hnn (e i₀)
    obtain ⟨h1, -, -, -⟩ :=
      result_A_23_spectral_norm_induced_euclidean A (1 : Matrix k k ℝ) (0 : EuclideanSpace ℝ k)
    have hspec_sq : ‖A‖ ^ 2 = hH.eigenvalues (e i₀) := by
      rw [h1, Real.sq_sqrt hM0, hi₀]
    have hfrob_sq : frobNorm A ^ 2 = ∑ i, hH.eigenvalues i := by
      have h2 : frobNorm A ^ 2 = (Aᵀ * A).trace := frob_sq_eq_trace A
      rw [h2]
      simpa using hH.trace_eq_sum_eigenvalues
    have hrank_eq : (Aᵀ * A).rank = A.rank := by
      simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.rank_conjTranspose_mul_self A
    have hcard : Fintype.card {i // hH.eigenvalues i ≠ 0} = A.rank := by
      rw [← hH.rank_eq_card_non_zero_eigs, hrank_eq]
    have hnormA : 0 ≤ ‖A‖ := norm_nonneg A
    refine ⟨?_, ?_⟩
    · rw [← pow_left_inj₀ hnormA hfrob_nn two_ne_zero, hspec_sq, hfrob_sq, ← hcard,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (e i₀))]
      have hrest_nn : ∀ i ∈ Finset.univ.erase (e i₀), 0 ≤ hH.eigenvalues i := fun i _ => hnn i
      constructor
      · intro h
        have h0 : ∑ i ∈ Finset.univ.erase (e i₀), hH.eigenvalues i = 0 := by linarith
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hrest_nn).mp h0
        rw [Fintype.card_subtype]
        calc (Finset.univ.filter fun i => hH.eigenvalues i ≠ 0).card
            ≤ ({e i₀} : Finset k).card := by
              apply Finset.card_le_card
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              by_contra hne
              rw [Finset.mem_singleton] at hne
              exact hi (hz i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
          _ = 1 := Finset.card_singleton _
      · intro hle
        have hz : ∀ i ∈ Finset.univ.erase (e i₀), hH.eigenvalues i = 0 := by
          intro i hi
          obtain ⟨hne, -⟩ := Finset.mem_erase.mp hi
          by_contra hi0
          have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hnn i) (Ne.symm hi0)
          have hpos0 : hH.eigenvalues (e i₀) ≠ 0 := (lt_of_lt_of_le hpos (hmax i)).ne'
          have h2 : 2 ≤ Fintype.card {i // hH.eigenvalues i ≠ 0} := by
            rw [Fintype.card_subtype]
            have hsub : ({i, e i₀} : Finset k) ⊆
                Finset.univ.filter (fun j => hH.eigenvalues j ≠ 0) := by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · simpa using hi0
              · simpa using hpos0
            calc 2 = ({i, e i₀} : Finset k).card := (Finset.card_pair hne).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
        rw [Finset.sum_eq_zero hz, add_zero]
    · have hprod_nn : 0 ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ :=
        mul_nonneg (Real.sqrt_nonneg _) hnormA
      rw [← pow_left_inj₀ hfrob_nn hprod_nn two_ne_zero, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), hfrob_sq, hspec_sq, ← hcard, Fintype.card_subtype]
      set S := Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0) with hS
      have hsumS : ∑ i, hH.eigenvalues i = ∑ i ∈ S, hH.eigenvalues i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      rw [hsumS]
      have hkey : (S.card : ℝ) * hH.eigenvalues (e i₀) - ∑ i ∈ S, hH.eigenvalues i =
          ∑ i ∈ S, (hH.eigenvalues (e i₀) - hH.eigenvalues i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hnn' : ∀ i ∈ S, 0 ≤ hH.eigenvalues (e i₀) - hH.eigenvalues i :=
        fun i _ => sub_nonneg.mpr (hmax i)
      constructor
      · intro h i hi
        have h0 : ∑ i ∈ S, (hH.eigenvalues (e i₀) - hH.eigenvalues i) = 0 := by
          rw [← hkey, h, sub_self]
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0 i (by simp [hS, hi])
        linarith
      · intro h
        have h0 : ∑ i ∈ S, (hH.eigenvalues (e i₀) - hH.eigenvalues i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi' : hH.eigenvalues i ≠ 0 := by simpa [hS] using hi
            rw [h i hi', sub_self]
        linarith [hkey]

end SpectralNorm

end KroneckerAndNorms

end

end Hansen_METRICS.AppA
