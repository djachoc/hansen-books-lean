[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.14 wage on experience)

**Depends on:** Result (7.14 pointwise regression interval), Example (7.11 log wage transformations)

**Statement.**
Plots of the estimated regression line and confidence intervals are especially useful when the regression includes nonlinear terms. To illustrate consider the log wage regression (7.31) which includes experience and its square and covariance matrix estimate (7.32). We are interested in plotting the regression estimate and regression intervals as a function of *experience*. Since the regression also includes *education*, to plot the estimates in a simple graph we fix *education* at a specific value. We select *education*=12. This only affects the level of the estimated regression since *education* enters without an interaction. Define the points of evaluation

$$
    z(x)=\left(\begin{array}{c}
    12 \cr
    x \cr
    x^{2} / 100 \cr
    1
    \end{array}\right)
$$

where $x=\mathit{experience}$.

*[Figure 7.4: image not reproduced; see manuscript p. 183.]*
(a) Wage on Education     (b) Wage on Experience

Figure 7.4: Regression Intervals

The 95\% regression interval for $\mathit{education}=12$ as a function of $x=\mathit{experience}$ is

$$
    \begin{aligned}
    & 0.118 \times 12+0.016 x-0.022 x^{2} / 100+0.947 \cr
    & \pm 1.96 \sqrt{z(x)^{\prime}\left(\begin{array}{cccc}
    0.632 & 0.131 & -0.143 & -11.1 \cr
    0.131 & 0.390 & -0.731 & -6.25 \cr
    -0.143 & -0.731 & 1.48 & 9.43 \cr
    -11.1 & -6.25 & 9.43 & 246
    \end{array}\right) z(x) \times 10^{-4}} \cr
    & =0.016 x-.00022 x^{2}+2.36 \cr
    & \pm 0.0196 \sqrt{70.608-9.356 x+0.54428 x^{2}-0.01462 x^{3}+0.000148 x^{4}} .
    \end{aligned}
$$

The estimated regression and $95 {\char"25}$ intervals are shown in Figure 7.4(b). The regression interval widens greatly for small and large values of experience indicating considerable uncertainty about the effect of experience on mean wages for this population. The confidence bands take a more complicated shape than in Figure 7.4(a) due to the nonlinear specification.

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

$$
    \overline{𝑽} _ {\widehat{\beta}}=\left(\begin{array}{cccc}
    0.632 & 0.131 & -0.143 & -11.1 \cr
    0.131 & 0.390 & -0.731 & -6.25 \cr
    -0.143 & -0.731 & 1.48 & 9.43 \cr
    -11.1 & -6.25 & 9.43 & 246
    \end{array}\right) \times 10^{-4} . \qquad (7.32)
$$

**Note (addendum).** Mathematical completion: Expanding $z(x)'𝑴z(x)$ for $z(x) = (12, x, x^{2}/100, 1)'$ and the ${4 \times 4}$ matrix $𝑴 = 10^{4}\overline{𝑽} _ {\widehat{\beta}}$ in (7.32) verifies all five polynomial coefficients exactly: constant term $12^{2}(0.632) + 2(12)(-11.1) + 246 = 70.608$; $x$-coefficient ${2}[12(0.131) - 6.25] = -9.356$; $x^{2}$-coefficient ${0.390} + 0.02[12(-0.143) + 9.43] = 0.54428$; $x^{3}$-coefficient ${0.02}(-0.731) = -0.01462$; and $x^{4}$-coefficient $10^{-4}(1.48) = 0.000148$, with prefactor $1.96 \times 10^{-2} = 0.0196$ and intercept $0.118(12) + 0.947 = 2.363 \approx 2.36$. Because $z(x)$ traces a parabola in $ℝ^{4}$, the half-width grows quadratically like $0.0196\sqrt{0.000148}\thinspace x^{2}$ as $x$ increases.

**Note.** Section 7.14 Regression Intervals. Source passage: Ch_07/Ch_07.md, lines 1032-1066; manuscript p. 182-183.
