[Econometrics: records](../README.md) / [`ch25`](README.md)

### Theorem 25.3

**Depends on:** Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Definition (25.7 score variance matrices), Theorem 25.1, Exercise 25.5, Theorem 22.4

**Regime.** i.i.d. (Y_i, X_i) with Y_i in {0, 1}; E&#124;&#124;X&#124;&#124;^4 < infty; Q_logit > 0; beta^logit in interior of compact B; inherited: Theorem 25.1

**Delivers.** asymptotic normality sqrt(n)(hat_beta^logit - beta^logit) ->\_d N(0, V_logit) with V_logit = Q_logit^{-1} Omega_logit Q_logit^{-1}

**Statement.**
**Theorem 25.3** If the conditions of Theorem 25.1 hold plus $𝔼\Vert X\Vert^{4}\lt\infty$ and $\beta^{\text {logit }}$ is in the interior of $B$; then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta}^{\text {logit }}-\beta^{\text {logit }}\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\text {logit }}\right)
$$

where $𝑽 _ {\text {logit }}=𝑸 _ {\text {logit }}^{-1} \Omega _ {\text {logit }} 𝑸 _ {\text {logit }}^{-1}$.

**Referenced equations:**

$$
    𝑸 _ {\text {logit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} \Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\left(1-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)\right]\gt0 . \qquad (25.10)
$$

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right] \qquad (25.12)
$$

**Proof.**
Since $\widehat{\beta}^{\text {logit }}$ is an m-estimator we verify the five conditions for Theorem 22.4.

Conditions 2 and 5 hold by assumption.

Since $\left\vert h _ {\text {logit }}(t)\right\vert \leq 1$, we see that $𝔼\left[\left\Vert Z h _ {\text {logit }}\left(Z^{\prime} \beta^{\text {logit }}\right)\right\Vert^{2}\right] \leq 𝔼\Vert X\Vert^{2}\lt\infty$. Thus condition 1 holds.

The function $𝑸 _ {\text {logit }}(\beta)$ is bounded and $\Lambda(x)$ is continuous. $𝑸 _ {\text {logit }}(\beta)$ is thus continuous in $\beta$ and condition 3 holds.

As shown in Exercise 25.5(d), $\left\vert H _ {\text {logit }}(t)\right\vert \leq 1$. Then

$$
    𝔼\left[\sup _ {\beta}\left\Vert\frac{\partial}{\partial \beta} Z h _ {\text {logit }}\left(X^{\prime} \beta\right)\right\Vert^{2}\right] \leq 𝔼\Vert X\Vert^{4} \sup _ {t}\left\vert H _ {\text {logit }}(t)\right\vert\lt\infty
$$

which implies condition 4.

We have verified the five conditions for Theorem 22.4 as needed.

**Note (printed slip).** In the proof's envelope display for condition 4, the derivative prints $\frac{\partial}{\partial \beta} Z h _ {\text{logit}}(X'\beta)$; read $\frac{\partial}{\partial \beta} Z h _ {\text{logit}}(Z'\beta)$.

**Note (addendum).** Mathematical completion: Set $\rho(Y, X, \beta) := -\log\Lambda(Z^{\prime}\beta)$ and $\psi(Y, X, \beta) := -Zh _ {\mathrm{logit}}(Z^{\prime}\beta) = -X(Y - \Lambda(X^{\prime}\beta))$. By Jensen's inequality, $𝔼\Vert X\Vert^{4} \lt \infty$ implies $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$; since $\beta^{\mathrm{logit}} \in \mathop{\mathrm{int}}\nolimits(B)$ and $\widehat{\beta}^{\mathrm{logit}} \xrightarrow{p} \beta^{\mathrm{logit}}$ (`Theorem 25.1`), $ℙ(\widehat{\beta}^{\mathrm{logit}} \in \mathop{\mathrm{int}}\nolimits(B)) \to 1$ so the exact sample first-order condition $n^{-1}S _ {n}^{\mathrm{logit}}(\widehat{\beta}^{\mathrm{logit}}) = 0$ holds w.p.a. 1, and dominated differentiation under $\Vert X(Y - \Lambda(X^{\prime}\beta))\Vert \le \Vert X\Vert \in L^{1}$ and $\Vert XX^{\prime}H _ {\mathrm{logit}}(X^{\prime}\beta)\Vert \le \frac{1}{4}\Vert X\Vert^{2} \in L^{1}$ gives $𝔼[\psi(Y, X, \beta^{\mathrm{logit}})] = 0$ and $𝑸 _ {\mathrm{logit}}(\beta) = \nabla _ {\beta}^{2}𝔼[\rho(Y, X, \beta)] = 𝔼[XX^{\prime}H _ {\mathrm{logit}}(X^{\prime}\beta)]$. For condition 3 of `Theorem 22.4`, continuity of $𝑸 _ {\mathrm{logit}}(\beta)$ follows from continuity of $H _ {\mathrm{logit}}$ and the Dominated Convergence Theorem under the $L^{1}$ envelope $\frac{1}{4}\Vert X\Vert^{2}$. For condition 4 (eliminating any reliance on unverified `Exercise 25.5(d)` and correcting the missing square on $\sup _ {t}\vert H _ {\mathrm{logit}}(t)\vert^{2}$ in the display), $H _ {\mathrm{logit}}(t) = \Lambda(t)(1 - \Lambda(t)) = \frac{1}{4} - (\Lambda(t) - \frac{1}{2})^{2} \in (0, 1/4]$ for all $t \in ℝ$; hence for all $\beta _ {1}, \beta _ {2} \in ℝ^{k}$, the scalar Mean Value Theorem on $t \mapsto h _ {\mathrm{logit}}(t)$ gives $\Vert\psi(Y, X, \beta _ {1}) - \psi(Y, X, \beta _ {2})\Vert = \Vert Z\Vert\vert h _ {\mathrm{logit}}(Z^{\prime}\beta _ {1}) - h _ {\mathrm{logit}}(Z^{\prime}\beta _ {2})\vert \le \frac{1}{4}\Vert X\Vert\vert Z^{\prime}(\beta _ {1} - \beta _ {2})\vert \le \frac{1}{4}\Vert X\Vert^{2}\Vert\beta _ {1} - \beta _ {2}\Vert$, so $B(Y, X) := \frac{1}{4}\Vert X\Vert^{2}$ satisfies $𝔼[B(Y, X)^{2}] = \frac{1}{16}𝔼\Vert X\Vert^{4} \lt \infty$. Note that interiority $\beta^{\mathrm{logit}} \in \mathop{\mathrm{int}}\nolimits(B)$ is indispensable: if $\beta^{\mathrm{logit}} \in \partial B$, the limiting law is a non-Gaussian tangent-cone projection rather than $\mathrm{N}(0, 𝑽 _ {\mathrm{logit}})$.

**Note.** The proof invokes Exercise 25.5 (specifically part (d), $\vert H _ {\text{logit}}(t)\vert \leq 1$), which is marked UNVERIFIED (an unsolved source exercise). Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 364-370; proof lines 714-730; manuscript p. 819.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1817-L1843). Also: [`theorem_25_3`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1725-L1744)
