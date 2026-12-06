import Hansen_PSE.Ch09.Edgeworth.CoordinateCoefficientGrowth
import Hansen_PSE.Ch09.Edgeworth.PolynomialFamilyBounds
import Hansen_PSE.Ch09.Edgeworth.LowDegreeLineBounds
import Hansen_PSE.Ch09.Edgeworth.UniformCurvedCutoff

noncomputable section

open Set Filter Polynomial
open scoped ContDiff Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_window_offset_sum (a t : ℝ) : (a+1)*t+t = (a+2)*t := by ring

private theorem edgeworth_window_multiply_factors (a b c d : ℝ) :
    a*b*(c*d) = b*((a*c)*d) := by ring

private theorem edgeworth_window_cubic_factors {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) :
    c*t^3+2*t*(c*t^3)+3*t^2*(c*t^3) ≤ 6*c*t^5 := by
  have h3 := pow_le_pow_right₀ ht (show 3 ≤ 5 by decide)
  have h4 := pow_le_pow_right₀ ht (show 4 ≤ 5 by decide)
  nlinarith only [mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_left h4 hc]

private theorem edgeworth_window_numeric_cutoff
    {A B : Polynomial ℝ} {G : ℝ → ℝ} {h x M R : ℝ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hM : 1 ≤ M)
    (hAx : |A.eval x| ≤ M) (hDx : |A.derivative.eval x| ≤ M)
    (hBx : |B.eval x| ≤ M)
    (hNear : ∀ z, |z-x| ≤ 3*h*M^2 → |z| ≤ R+1)
    (hQuad : ∀ z, |z-x| ≤ 3*h*M^2 →
      |A.eval z-A.eval x-A.derivative.eval x*(z-x)| ≤ M*(z-x)^2)
    (hCubic : ∀ z, |z-x| ≤ 3*h*M^2 → |B.eval z-B.eval x| ≤ M*|z-x|)
    (hRem : ∀ z, |z-x| ≤ 3*h*M^2 →
      |G z-(z+h*A.eval z+h^2*B.eval z)| ≤ h^3*M) :
    let u := -A.eval x
    let v := A.derivative.eval x*A.eval x-B.eval x
    let c := x+h*u+h^2*v
    |u| ≤ M ∧ |v| ≤ 2*M^2 ∧ c ∈ Icc (-(R+1)) (R+1) ∧
      |G c-x| ≤ 15*h^3*M^5 := by
  intro u v c
  have hCut := edgeworth_curved_cutoff_uniform_numeric_bound
    (A := A.eval) (B := B.eval) (G := G) hh hh₁ hM hAx hDx hBx hQuad hCubic hRem
  have hc : c = x-h*A.eval x+h^2*v := by
    change x+h*(-A.eval x)+h^2*v = _
    rw [mul_neg, sub_eq_add_neg]
  have hcDist : |c-x| ≤ 3*h*M^2 := by rw [hc]; exact hCut.1
  have hcAbs : c ∈ Icc (-(R+1)) (R+1) := abs_le.1 (hNear c hcDist)
  refine ⟨by simpa only [u,abs_neg] using hAx,?_,hcAbs,?_⟩
  · dsimp [v]
    calc
      _ ≤ |A.derivative.eval x*A.eval x|+|B.eval x| := abs_sub _ _
      _ ≤ M*M+M := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hDx hAx (abs_nonneg _) (zero_le_one.trans hM)) hBx
      _ ≤ _ := by
        have hM' : M ≤ M*M := le_mul_of_one_le_right (zero_le_one.trans hM) hM
        rw [pow_two, two_mul]
        exact add_le_add le_rfl hM'
  · rw [hc]
    exact hCut.2

set_option maxHeartbeats 500000 in
/-- PSE Theorem 9.11. For the actual normalized smooth statistic, the explicit
second-order cutoff stays in the enlarged log window, and its
sublevel residual is uniformly cubic in the sample factor. -/
theorem edgeworth_actual_smooth_cutoff_log_window
    {d : ℕ} {F : EuclideanSpace ℝ (Fin (d+1)) → ℝ}
    (hF : ContDiffAt ℝ 4 F 0) (h₀ : F 0 = 0) (hLin : ∀ z, fderiv ℝ F 0 z = z 0)
    (C₀ : ℝ) (p₀ : ℕ) :
    let A := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
      ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    let B := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
      ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    let h := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ,
      ∀ᶠ n : ℕ in atTop,
        let M := C*(1+R n)^p
        0 < h n ∧ h n ≤ 1 ∧ 1 ≤ M ∧ C₀*(1+R n)^p₀ ≤ M ∧
        ∀ (y : Fin d → ℝ), ‖y‖ ≤ R n → ∀ x : ℝ, |x| ≤ R n →
          let u := -(A y).eval x
          let v := (A y).derivative.eval x*(A y).eval x-(B y).eval x
          let c := x+h n*u+(h n)^2*v
          let G := fun z => F (h n • edgeworthJoinCoordinates d (y,z))/(h n)
          |u| ≤ M ∧ |v| ≤ 2*M^2 ∧ c ∈ Icc (-(R n+1)) (R n+1) ∧
          |G c-x| ≤ 15*(h n)^3*M^5 ∧
          ∀ a ∈ Icc (-(R n+1)) (R n+1), ∀ b ∈ Icc (-(R n+1)) (R n+1),
            a ≤ b → (1/2 : ℝ)*(b-a) ≤ G b-G a := by
  intro A B R h
  obtain ⟨r,K,hr,hK,hA,hB,_,_,hTaylor⟩ :=
    edgeworth_actual_smooth_coordinate_taylor_explicit hF h₀ hLin
  let w := edgeworthJoinCoordinates d ((0 : Fin d → ℝ),(1 : ℝ))
  have hw : ‖w‖ = 1 := edgeworth_join_coordinates_normal_unit d
  have hLw : fderiv ℝ F 0 w = 1 := by rw [hLin]; simp [w]
  obtain ⟨r',hr',hSlope⟩ :=
    edgeworth_local_normalized_direction_slope (hF.of_le (by norm_num)) hw hLw
  obtain ⟨CA,hCA,hAcoeff⟩ := edgeworth_coordinate_line_coeff_growth ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
  obtain ⟨CB,hCB,hBcoeff⟩ := edgeworth_coordinate_line_coeff_growth ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
  have hCoA (j : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).coeff j) :=
    ⟨(hAcoeff j).1,CA,hCA,2,(hAcoeff j).2⟩
  have hCoAD (j : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).derivative.coeff j) := by
    simp only [Polynomial.coeff_derivative]
    exact edgeworth_coefficient_growth_mul (hCoA (j+1)) (edgeworth_coefficient_growth_const _)
  have hCoB (j : ℕ) : edgeworthCoefficientGrowth (fun y => (B y).coeff j) :=
    ⟨(hBcoeff j).1,CB,hCB,3,(hBcoeff j).2⟩
  obtain ⟨MA,hMA,pA,hAb⟩ := edgeworth_bounded_degree_eval_uniform_growth hA hCoA
  obtain ⟨MD,hMD,pD,hDb⟩ := edgeworth_bounded_degree_eval_uniform_growth
    (N := 2) (fun y => ((A y).natDegree_derivative_le.trans (Nat.sub_le _ _)).trans (hA y)) hCoAD
  obtain ⟨MB,hMB,pB,hBb⟩ := edgeworth_bounded_degree_eval_uniform_growth hB hCoB
  let D := (d : ℝ)+2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 1+|C₀|+CA+6*CB+MA+MD+MB+K*D^4
  let p := p₀+pA+pD+pB+5
  have hKD : 0 ≤ K*D^4 := mul_nonneg hK (pow_nonneg hD 4)
  have hC : 1 ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  have hCC₀ : |C₀| ≤ C := by dsimp [C]; linarith only [hCA,hCB,hMA,hMD,hMB,hKD]
  have hCCA : CA ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  have hCCB : 6*CB ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  have hCMA : MA ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  have hCMD : MD ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  have hCMB : MB ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  have hCK : K*D^4 ≤ C := by dsimp [C]; linarith only [abs_nonneg C₀,hCA,hCB,hMA,hMD,hMB,hKD]
  refine ⟨C,hC,p,?_⟩
  have hRate (q : ℕ) : Tendsto (fun n : ℕ => h n*(1+R n)^q) atTop (𝓝 0) := by
    have hT := edgeworth_logarithmic_window_rate
      (show (0 : ℝ) ≤ 8 by norm_num) (show 0 < (1/2 : ℝ) by norm_num) q
    simpa only [R,h,div_eq_mul_inv,Real.sqrt_eq_rpow,mul_comm] using hT
  have hSmall : Tendsto (fun n : ℕ => 3*h n*(C*(1+R n)^p)^2) atTop (𝓝 0) := by
    have hT := (hRate (p*2)).const_mul (3*C^2)
    convert hT using 1
    · funext n
      rw [mul_pow,pow_mul]
      ac_rfl
    · simp
  have hLocal : Tendsto (fun n : ℕ => h n*(D*(1+R n))) atTop (𝓝 0) := by
    simpa only [pow_one,mul_left_comm,mul_zero] using (hRate 1).const_mul D
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSmall.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hLocal.eventually_lt_const hr,hLocal.eventually_lt_const hr'] with n hn hSmallN hLocalN hLocalN'
  let T := 1+R n
  let M := C*T^p
  have hT : 1 ≤ T := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hM : 1 ≤ M := by
    have hTp : 1 ≤ T^p := one_le_pow₀ hT
    exact one_le_mul_of_one_le_of_one_le hC hTp
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h n := by dsimp [h]; positivity
  have hh₁ : h n ≤ 1 := inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hN)
  have hTo (c : ℝ) (q : ℕ) (hc₀ : 0 ≤ c) (hc : c ≤ C) (hq : q ≤ p) : c*T^q ≤ M :=
    mul_le_mul hc (pow_le_pow_right₀ hT hq) (by positivity) (by linarith)
  have hM₀ : C₀*T^p₀ ≤ M :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
      (hTo |C₀| p₀ (abs_nonneg _) hCC₀ (by dsimp [p]; omega))
  refine ⟨hh,hh₁,hM,hM₀,?_⟩
  intro y hy x hx u v c G
  have hyT : 1+‖y‖ ≤ T := add_le_add le_rfl hy
  have hxT : 1+|x| ≤ T := add_le_add le_rfl hx
  have hyPow (q : ℕ) : (1+‖y‖)^q ≤ T^q := pow_le_pow_left₀ (by positivity) hyT q
  have hxPow (q : ℕ) : (1+|x|)^q ≤ T^q := pow_le_pow_left₀ (by positivity) hxT q
  have hEval (a : ℝ) (q j : ℕ) (ha₀ : 0 ≤ a) (ha : a ≤ C) (hq : q+j ≤ p) :
      a*(1+‖y‖)^q*(1+|x|)^j ≤ M := by
    calc
      _ ≤ a*T^q*T^j := mul_le_mul (mul_le_mul_of_nonneg_left (hyPow q) ha₀)
        (hxPow j) (by positivity) (by positivity)
      _ = a*T^(q+j) := by rw [pow_add,mul_assoc]
      _ ≤ _ := hTo a (q+j) ha₀ ha hq
  have hAx : |(A y).eval x| ≤ M := (hAb y x).trans
    (hEval MA pA 2 (by linarith) hCMA (by dsimp [p]; omega))
  have hDx : |(A y).derivative.eval x| ≤ M := (hDb y x).trans
    (hEval MD pD 2 (by linarith) hCMD (by dsimp [p]; omega))
  have hBx : |(B y).eval x| ≤ M := (hBb y x).trans
    (hEval MB pB 3 (by linarith) hCMB (by dsimp [p]; omega))
  have hA2 : |(A y).coeff 2| ≤ M := ((hAcoeff 2).2 y).trans
    ((mul_le_mul_of_nonneg_left (hyPow 2) hCA).trans
      (hTo CA 2 hCA hCCA (by dsimp [p]; omega)))
  have hB3 (j : ℕ) : |(B y).coeff j| ≤ CB*T^3 :=
    ((hBcoeff j).2 y).trans (mul_le_mul_of_nonneg_left (hyPow 3) hCB)
  have hNear (z : ℝ) (hz : |z-x| ≤ 3*h n*M^2) : |z| ≤ T := by
    have hsmall : 3*h n*M^2 < 1 := hSmallN
    have h := abs_add_le (z-x) x
    rw [sub_add_cancel] at h
    change |z| ≤ 1+R n
    linarith only [h, hz, hsmall, hx]
  have hJoin (z : ℝ) (hz : |z| ≤ T) :
      ‖edgeworthJoinCoordinates d (y,z)‖ ≤ D*T := by
    rw [edgeworth_join_coordinates_affine]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,hw,mul_one,Real.norm_eq_abs]
    have hyt : ‖y‖ ≤ T := by dsimp [T]; linarith only [hy]
    calc
      _ ≤ ((d : ℝ)+1)*‖y‖+|z| := add_le_add (edgeworth_orthogonal_offset_norm_bound y) le_rfl
      _ ≤ ((d : ℝ)+1)*T+T := add_le_add (mul_le_mul_of_nonneg_left hyt (by positivity)) hz
      _ = _ := edgeworth_window_offset_sum (d : ℝ) T
  have hQuad (z : ℝ) (_ : |z-x| ≤ 3*h n*M^2) :
      |(A y).eval z-(A y).eval x-(A y).derivative.eval x*(z-x)| ≤ M*(z-x)^2 := by
    rw [edgeworth_quadratic_line_remainder (hA y),abs_mul,abs_of_nonneg (sq_nonneg (z-x))]
    exact mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
  have hCubic (z : ℝ) (hz : |z-x| ≤ 3*h n*M^2) :
      |(B y).eval z-(B y).eval x| ≤ M*|z-x| := by
    apply (edgeworth_cubic_line_window_lipschitz (hB y) (le_trans hx (le_add_of_nonneg_left zero_le_one)) (hNear z hz)).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _ ≤ CB*T^3+2*T*(CB*T^3)+3*T^2*(CB*T^3) :=
        add_le_add (add_le_add (hB3 1)
          (mul_le_mul_of_nonneg_left (hB3 2) (by positivity)))
          (mul_le_mul_of_nonneg_left (hB3 3) (by positivity))
      _ ≤ 6*CB*T^5 := edgeworth_window_cubic_factors hCB hT
      _ ≤ M := hTo (6*CB) 5 (by positivity) hCCB (by dsimp [p]; omega)
  have hRem (z : ℝ) (hz : |z-x| ≤ 3*h n*M^2) :
      |G z-(z+h n*(A y).eval z+(h n)^2*(B y).eval z)| ≤ (h n)^3*M := by
    have hN := hJoin z (hNear z hz)
    have htz : h n*‖edgeworthJoinCoordinates d (y,z)‖ < r :=
      (mul_le_mul_of_nonneg_left hN hh.le).trans_lt hLocalN
    refine (hTaylor (h n) y z hh htz).trans ?_
    calc
      _ ≤ K*(h n)^3*(D*T)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hN 4) (by positivity)
      _ = (h n)^3*((K*D^4)*T^4) := by
        rw [mul_pow]
        exact edgeworth_window_multiply_factors K ((h n)^3) (D^4) (T^4)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hTo (K*D^4) 4 hKD hCK (by dsimp [p]; omega)) (by positivity)
  obtain ⟨hu,hv,hBound,hResidual⟩ := edgeworth_window_numeric_cutoff
    (A := A y) (B := B y) (G := G) hh.le hh₁ hM hAx hDx hBx
    (fun z hz => by simpa only [T,add_comm 1 (R n)] using hNear z hz)
    hQuad hCubic hRem
  refine ⟨hu,hv,hBound,hResidual,?_⟩
  · intro a ha b hb hab
    have hAdm (z : ℝ) (hz : z ∈ Icc (-(R n+1)) (R n+1)) :
        ‖h n • edgeworthJoinCoordinates d (y,z)‖ < r' := by
      rw [norm_smul,Real.norm_of_nonneg hh.le]
      have hzT : |z| ≤ T := by
        simpa only [T,add_comm 1 (R n)] using (abs_le.2 hz)
      exact (mul_le_mul_of_nonneg_left (hJoin z hzT) hh.le).trans_lt hLocalN'
    have hA' : ‖h n • (edgeworthJoinCoordinates d (y,0)+a • w)‖ < r' := by
      change ‖h n • (edgeworthJoinCoordinates d (y,0)+a • edgeworthJoinCoordinates d (0,1))‖ < r'
      rw [← edgeworth_join_coordinates_affine y a]
      exact hAdm a ha
    have hB' : ‖h n • (edgeworthJoinCoordinates d (y,0)+b • w)‖ < r' := by
      change ‖h n • (edgeworthJoinCoordinates d (y,0)+b • edgeworthJoinCoordinates d (0,1))‖ < r'
      rw [← edgeworth_join_coordinates_affine y b]
      exact hAdm b hb
    rw [show (1/2 : ℝ)*(b-a) = (b-a)/2 by ring]
    dsimp only [G]
    rw [edgeworth_join_coordinates_affine y a,edgeworth_join_coordinates_affine y b]
    exact hSlope (edgeworthJoinCoordinates d (y,0)) (h n) a b hh hab hA' hB'

end Hansen_PSE.Ch09.SmoothEdgeworth
