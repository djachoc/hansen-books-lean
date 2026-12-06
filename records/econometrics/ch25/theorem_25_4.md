[Econometrics: records](../README.md) / [`ch25`](README.md)

### Theorem 25.4

**Depends on:** Definition (25.3 probit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Definition (25.7 score variance matrices), Theorem 25.2, Theorem 25.3, Theorem 22.4, hansen_2022_probabilitystatistics :: Theorem 5.7

**Regime.** i.i.d. (Y_i, X_i) with Y_i in {0, 1}; E&#124;&#124;X&#124;&#124;^4 < infty; Q_probit > 0; beta^probit in interior of compact B; inherited: Theorem 25.2

**Delivers.** asymptotic normality sqrt(n)(hat_beta^probit - beta^probit) ->\_d N(0, V_probit) with V_probit = Q_probit^{-1} Omega_probit Q_probit^{-1}

**Statement.**
**Theorem 25.4** If the conditions of Theorem 25.2 hold plus $𝔼\Vert X\Vert^{4}\lt\infty$ and $\beta^{\text {probit }}$ is in the interior of $B$; then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta}^{\text {probit }}-\beta^{\text {probit }}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\text {probit }}\right)
$$

where $𝑽 _ {\text {probit }}=𝑸 _ {\text {probit }}^{-1} \Omega _ {\text {probit }} 𝑸 _ {\text {probit }}^{-1}$.

**Referenced equations:**

$$
    𝑸 _ {\text {probit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} H _ {\text {probit }}\left(Z^{\prime} \beta^{\text {probit }}\right)\right]\gt0 . \qquad (25.11)
$$

$$
    \Omega _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(Z^{\prime} \beta^{\text {probit }}\right)^{2}\right] . \qquad (25.13)
$$

$$
    \frac{d}{d t} \log \Phi(t)=\lambda(t)=\frac{\phi(t)}{\Phi(t)} \leq 1+\vert t\vert . \qquad (25.17)
$$

**Proof.**
The proof follows the same lines as Theorem 25.3, by verifying conditions 1, 3, and 4 of Theorem 22.4.

Using (25.17)

$$
    𝔼\left\Vert Z \lambda\left(Z^{\prime} \beta^{\text {probit }}\right)\right\Vert^{2} \leq 𝔼\left(\Vert X\Vert\left(1+\left\vert X^{\prime} \beta^{\text {probit }}\right\vert\right)\right)^{2} \leq 𝔼\Vert X\Vert^{2}+\left\Vert\beta^{\text {probit }}\right\Vert^{2} 𝔼\Vert X\Vert^{4}\lt\infty
$$

implying condition 1.

The function $𝑸 _ {\text {probit }}(\beta)$ is bounded and $H _ {\text {probit }}(x)$ is continuous. Thus $𝑸 _ {\text {probit }}(\beta)$ is continuous in $\beta$ and condition 3 holds.

Theorem 5.7.7 of *Probability and Statistics for Economists* states that $\left\vert H _ {\text {probit }}(t)\right\vert \leq 1$. Thus by the same argument as in the proof of Theorem 25.3 we can verify condition 4.

We have verified the conditions for Theorem 22.4 as needed.

**Note (printed slip).** In the proof's moment bound for condition 1, the second inequality prints $𝔼(\Vert X\Vert(1 + \vert X'\beta^{\text{probit}}\vert))^2 \leq 𝔼\Vert X\Vert^2 + \Vert\beta^{\text{probit}}\Vert^2 𝔼\Vert X\Vert^4$, omitting a factor of 2 from $(a+b)^2 \leq 2a^2 + 2b^2$; read $2𝔼\Vert X\Vert^2 + 2\Vert\beta^{\text{probit}}\Vert^2 𝔼\Vert X\Vert^4$ (finiteness under $𝔼\Vert X\Vert^4 \lt \infty$ is unaffected).

**Note (addendum).** Mathematical completion: Set $\rho(Y, X, \beta) := -\log\Phi(Z^{\prime}\beta)$ and $\psi(Y, X, \beta) := -Z\lambda(Z^{\prime}\beta)$. Because $\beta^{\mathrm{probit}} \in \mathop{\mathrm{int}}\nolimits(B)$ and $\widehat{\beta}^{\mathrm{probit}} \xrightarrow{p} \beta^{\mathrm{probit}}$ (`Theorem 25.2`), $\widehat{\beta}^{\mathrm{probit}} \in \mathop{\mathrm{int}}\nolimits(B)$ satisfies $n^{-1}S _ {n}^{\mathrm{probit}}(\widehat{\beta}^{\mathrm{probit}}) = 0$ w.p.a. 1. For condition 1 of `Theorem 22.4`, (25.17) and $(a + b)^{2} \le 2a^{2} + 2b^{2}$ give $\Vert Z\lambda(Z^{\prime}\beta^{\mathrm{probit}})\Vert^{2} \le \Vert X\Vert^{2}(1 + \Vert X\Vert\Vert\beta^{\mathrm{probit}}\Vert)^{2} \le 2\Vert X\Vert^{2} + 2\Vert\beta^{\mathrm{probit}}\Vert^{2}\Vert X\Vert^{4} \in L^{1}$ under $𝔼\Vert X\Vert^{4} \lt \infty$ (unlike correct specification, under misspecification $𝔼\Vert X\Vert^{4} \lt \infty$ is sharp for $\Omega _ {\mathrm{probit}} \lt \infty$: if $X \sim t _ {4}$ has $𝔼[X^{2}] \lt \infty$ and $𝔼[X^{4}] = +\infty$ with $P(X) = 0.9\mathbb{1}\lbrace X \gt 0\rbrace + 0.5\mathbb{1}\lbrace X \le 0\rbrace$, then $\beta^{\mathrm{probit}} \gt 0$ and $\lambda(-X\beta^{\mathrm{probit}}) \ge X\beta^{\mathrm{probit}}$ on $\lbrace X \gt 0, Y = 0\rbrace$ force $𝔼[X^{2}\lambda(Z\beta^{\mathrm{probit}})^{2}] = +\infty$). To make `hansen_2022_probabilitystatistics :: Theorem 5.7` part 7 ($\vert H _ {\mathrm{probit}}(t)\vert \le 1$) self-contained: for $U \sim \mathrm{N}(0, 1)$ truncated to $U \lt t$, integration by parts gives $𝔼[U \mid U \lt t] = -\lambda(t) \lt t$ and $\mathop{\mathrm{var}}\nolimits[U \mid U \lt t] = 1 - t\lambda(t) - \lambda(t)^{2} = 1 - H _ {\mathrm{probit}}(t) \gt 0$, proving $0 \lt H _ {\mathrm{probit}}(t) \lt 1$ on $ℝ$. Consequently, $\Vert XX^{\prime}H _ {\mathrm{probit}}(Z^{\prime}\beta)\Vert \le \Vert X\Vert^{2} \in L^{1}$ yields continuity of $𝑸 _ {\mathrm{probit}}(\beta) = 𝔼[XX^{\prime}H _ {\mathrm{probit}}(Z^{\prime}\beta)]$ via Dominated Convergence (condition 3), and the Mean Value Theorem on $t \mapsto \lambda(t)$ gives $\Vert\psi(Y, X, \beta _ {1}) - \psi(Y, X, \beta _ {2})\Vert = \Vert Z\Vert\vert\lambda(Z^{\prime}\beta _ {1}) - \lambda(Z^{\prime}\beta _ {2})\vert \le \Vert X\Vert\vert Z^{\prime}(\beta _ {1} - \beta _ {2})\vert \le \Vert X\Vert^{2}\Vert\beta _ {1} - \beta _ {2}\Vert$, verifying condition 4 with $B(Y, X) = \Vert X\Vert^{2} \in L^{2}$.

**Note.** The proof follows the structure of Theorem 25.3 (whose own proof uses Exercise 25.5, marked UNVERIFIED), replacing Exercise 25.5(d) with Theorem 5.7.7 of Probability and Statistics for Economists. Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 372-378; proof lines 732-746; manuscript p. 819.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1845-L1871). Also: [`theorem_25_4`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1746-L1765)
