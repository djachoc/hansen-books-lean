[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.25 equivalence of linear approximation and prediction)

**Depends on:** Definition (2.25 best linear approximation), Definition 2.5, Theorem 2.9, Theorem 2.3, Exercise 2.19

**Regime.** Population linear projection and conditional mean, inherited: Assumption 2.1.

**Delivers.** Equality of the coefficients minimizing squared approximation error and squared prediction error.

**Statement.**
Despite the different definitions, it turns out that the best linear predictor and the best linear approximation are identical.

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b) \qquad (2.18)
$$

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} d(b) . \qquad (2.46)
$$

**Proof.**
By the same steps as in (2.18) plus an application of conditional expectations we can find that

$$
    \begin{aligned}
    \beta & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X m(X)]  \qquad (2.47)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \qquad (2.48)
    \end{aligned}
$$

(see Exercise 2.19). Thus (2.46) equals (2.18). We conclude that the definition (2.46) can be viewed as an alternative motivation for the linear projection coefficient.

**Note (addendum).** Mathematical completion (self-contained proof of (2.47)–(2.48) without relying on `Exercise 2.19`): Because `Exercise 2.19` is an unsolved exercise (`UNVERIFIED`), supply a complete proof under `Assumption 2.1` via two independent routes: (1) *Direct* $L^{2}$*-orthogonal decomposition*: Let $e _ {\mathrm{CEF}} := Y - m(X)$ be the CEF error. By `Theorem 2.5` and `Result (Conditional Expectation Inequality B.29)`, $e _ {\mathrm{CEF}} \in L^{2}(ℙ)$ and $m(X) - X^{\prime}b \in L^{2}(ℙ)$ for every $b \in ℝ^{k}$; hence `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\vert e _ {\mathrm{CEF}}(m(X) - X^{\prime}b)\vert \le (𝔼[e _ {\mathrm{CEF}}^{2}])^{1/2}(d(b))^{1/2} \lt \infty$, and `Theorem 2.4` part 4 yields $𝔼[e _ {\mathrm{CEF}}(m(X) - X^{\prime}b)] = 0$. Expanding $Y - X^{\prime}b = e _ {\mathrm{CEF}} + (m(X) - X^{\prime}b)$ therefore gives $S(b) = 𝔼[e _ {\mathrm{CEF}}^{2}] + d(b)$ for *every* $b \in ℝ^{k}$! Since $𝔼[e _ {\mathrm{CEF}}^{2}]$ is independent of $b$, $S(b)$ and $d(b)$ differ by an additive constant and share the exact same minimizer(s) on $ℝ^{k}$ (even if $𝑸 _ {X X}$ is singular!). (2) *Explicit normal-equation derivation of (2.47)–(2.48)*: Expanding $d(b) = 𝔼[m(X)^{2}] - 2b^{\prime}𝔼[Xm(X)] + b^{\prime}𝑸 _ {XX}b$ (where $\Vert 𝔼[Xm(X)]\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[m(X)^{2}])^{1/2} \lt \infty$) and applying `Result (2.18 minimization of a quadratic function)` with symmetric $𝑸 _ {XX} \gt 0$ yields the unique minimizer $\beta^{\ast} = (𝔼[XX^{\prime}])^{-1}𝔼[Xm(X)]$ (2.47). For each coordinate $j \in \lbrace1, \ldots, k\rbrace$, `Assumption 2.1` and `Result (Cauchy-Schwarz Inequality B.32)` give $𝔼\vert Y\vert \lt \infty$ and $𝔼\vert X _ {j}Y\vert \le (𝔼[X _ {j}^{2}])^{1/2}(𝔼[Y^{2}])^{1/2} \lt \infty$, so the Conditioning Theorem (`Theorem 2.3`) gives $𝔼[X _ {j}m(X)] = 𝔼[X _ {j}𝔼[Y \mid X]] = 𝔼[X _ {j}Y]$, proving $𝔼[X m(X)] = 𝔼[X Y]$ and $\beta^{\ast} = (𝔼[XX^{\prime}])^{-1}𝔼[XY] = \beta$ (2.48).

**Note.** The paragraph and equations (2.47) and (2.48) give the argument in outline and refer the calculation to Exercise 2.19. Exercise 2.19 is UNVERIFIED. It asks the reader to derive the two moment formulas and their equality. Section 2.25 Best Linear Approximation. Source passage: Ch_02/Ch_02.md, lines 1502-1502; proof lines 1503-1517; manuscript p. 44.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1317-L1418). Also: [`result_2_25_equivalence_linear_approximation_prediction_memLp`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1420-L1524)
