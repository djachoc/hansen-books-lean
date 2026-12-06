[Econometrics: records](../README.md) / [`ch25`](README.md)

### Theorem 25.2

**Depends on:** Definition (25.3 probit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Theorem 25.1, Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value), Theorem 22.3, Result (Schwarz Inequality B.12), hansen_2022_probabilitystatistics :: Theorem 5.7

**Regime.** i.i.d. (Y_i, X_i) with Y_i in {0, 1}; E&#124;&#124;X&#124;&#124;^2 < infty; Q_probit > 0; parameter space B compact (misspecification allowed)

**Delivers.** consistency in probability of the probit MLE hat_beta^probit for the pseudo-true parameter beta^probit

**Statement.**
**Theorem 25.2 Consistency of Probit Estimation**. If (1) $\left(Y _ {i}, X _ {i}\right)$ are i.i.d.; (2) $𝔼\Vert X\Vert^{2}\lt\infty$; (3) $𝑸 _ {\text {probit }}\gt0$; and (4) $B$ is compact; then $\widehat{\beta}^{\text {probit }} \xrightarrow[p]{ } \beta^{\text {probit }}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    𝑸 _ {\text {probit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} H _ {\text {probit }}\left(Z^{\prime} \beta^{\text {probit }}\right)\right]\gt0 . \qquad (25.11)
$$

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Proof.**
Following the proof of Theorem 25.1, we need to show that $\left\vert\log \Phi\left(Z^{\prime} \beta\right)\right\vert \leq G(Z)$ with $𝔼\vert G(Z)\vert\lt\infty$.

Theorem 5.7.6 of *Probability and Statistics for Economists* states that

$$
    \frac{d}{d t} \log \Phi(t)=\lambda(t)=\frac{\phi(t)}{\Phi(t)} \leq 1+\vert t\vert . \qquad (25.17)
$$

This implies

$$
    \vert\log \Phi(t)\vert=-\log \Phi(t) \leq \log (\sqrt{2 \pi})+\frac{t^{2}}{2}+\log (1+\vert t\vert) \leq \log (\sqrt{2 \pi})+\frac{t^{2}}{2}+\vert t\vert .
$$

Using the Schwarz (B.12) inequality

$$
    \left\vert\log \Phi\left(Z^{\prime} \beta\right)\right\vert \leq \log (\sqrt{2 \pi})+\frac{1}{2}\left\vert X^{\prime} \beta\right\vert^{2}+\left\vert X^{\prime} \beta\right\vert \leq 2 \log (\sqrt{2 \pi})+\frac{1}{2} \bar{\beta}^{2}\Vert X\Vert^{2}+\bar{\beta}\Vert X\Vert
$$

where $\bar{\beta}=\sup _ {\beta \in B}\Vert\beta\Vert$. The right side has finite expectation because $𝔼\Vert X\Vert^{2}\lt\infty$.

**Note (addendum).** Mathematical completion: Assume $\beta^{\mathrm{probit}} \in B$ and set $\rho(Y, X, \beta) := -\log\Phi(Z^{\prime}\beta)$ (with measurable selection on compact $B$ by Jennrich (1969, Lemma 2), and condition 5 of `Theorem 22.3` holding under $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 _ {\mathrm{probit}} \gt 0$ by `Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value)`). To supply the skipped step between (25.17) and the envelope display: `hansen_2022_probabilitystatistics :: Theorem 5.7` part 6 gives $\phi(t)/\Phi(t) = \lambda(t) \le 1 + \vert t\vert$ for all $t \in ℝ$; since $\phi(t), \Phi(t) \gt 0$, rearranging gives $1/\Phi(t) \le (1 + \vert t\vert)/\phi(t) = \sqrt{2\pi}\exp(t^{2}/2)(1 + \vert t\vert)$, and taking natural logarithms together with $\log(1 + u) \le u$ for $u = \vert t\vert \ge 0$ yields $\vert\log\Phi(t)\vert = -\log\Phi(t) \le \log(\sqrt{2\pi}) + \frac{1}{2}t^{2} + \log(1 + \vert t\vert) \le \log(\sqrt{2\pi}) + \frac{1}{2}t^{2} + \vert t\vert$ (and $\log(\sqrt{2\pi}) = \frac{1}{2}\log(2\pi) \gt 0$ gives $\log(\sqrt{2\pi}) \le 2\log(\sqrt{2\pi})$ in the final display). Unlike logit (`Theorem 25.1`), this proof route needs the second-moment condition $𝔼\Vert X\Vert^{2} \lt \infty$, not just $𝔼\Vert X\Vert \lt \infty$: because $-\log\Phi(-u) \sim u^{2}/2$ as $u \to +\infty$, taking $X \sim t _ {2}$ ($𝔼\vert X\vert \lt \infty, 𝔼[X^{2}] = +\infty$) and $Y \equiv 1$ gives $\ell^{\mathrm{probit}}(\beta) = -\infty$ for all ${\beta \ne 0}$ while $\ell^{\mathrm{probit}}(0) = -\log 2$, breaking continuity of $\ell^{\mathrm{probit}}$ and the `Theorem 22.2` route (consistency itself still holds in this example, since concavity of $\ell _ {n}^{\mathrm{probit}}$ and $n^{-1}\ell _ {n}^{\mathrm{probit}}(\pm\varepsilon) \to -\infty$ a.s. force $\widehat{\beta}^{\mathrm{probit}} \to 0 = \beta^{\mathrm{probit}}$). As in `Theorem 25.1`, global concavity of $n^{-1}\ell _ {n}^{\mathrm{probit}}$ allows replacing compact $B$ with $B = ℝ^{k}$ via Newey and McFadden (1994, Theorem 2.7) whenever $\beta^{\mathrm{probit}} \in ℝ^{k}$ exists uniquely.

**Note.** Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 335-335; proof lines 692-712; manuscript p. 818.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L664-L682). Also: [`theorem_25_2`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L627-L642)
