[Econometrics: records](../README.md) / [`ch25`](../ch25.md) / part 2 of 3

### Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value)

**Depends on:** Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Result (25.5 global concavity of probit and logit log-likelihoods)

**Regime.** random pair (Y, X) with Y in {0, 1}; log-concave link G(x) and positive-definite population Hessian condition

**Delivers.** global concavity of the population expected log-likelihood ell(beta) and uniqueness of the pseudo-true parameter beta_0 (including beta^probit and beta^logit)

**Statement.**
When the distribution function $G(x)$ is log concave (as it is for the probit and logit models) then $\ell(\beta)$ is globally concave.

Furthermore, the minimizer (25.8) is unique under the full rank condition

$$
    𝔼\left[X X^{\prime} H\left(X^{\prime} \beta _ {0}\right)\right]\gt0 . \qquad (25.9)
$$

It is important to note that the concavity of $\ell(\beta)$ and uniqueness of the maximizer $\beta _ {0}$ are properties of the model $G\left(X^{\prime} \beta\right)$ not the true distribution.

When (25.10) and/or (25.11) hold the population minimizers $\beta^{\text {probit }}$ and/or $\beta^{\text {logit }}$ are unique.

**Referenced equations:**

$$
    \beta _ {0}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\beta) . \qquad (25.8)
$$

$$
    𝑸 _ {\text {logit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} \Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\left(1-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)\right]\gt0 . \qquad (25.10)
$$

$$
    𝑸 _ {\text {probit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} H _ {\text {probit }}\left(Z^{\prime} \beta^{\text {probit }}\right)\right]\gt0 . \qquad (25.11)
$$

**Proof.**
To see this define

$$
    𝑸(\beta)=-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell(\beta)=𝔼\left[X X^{\prime} H\left(Z^{\prime} \beta\right)\right]
$$

and observe that $H(x)\gt0$ (by log concavity), which implies $𝑸(\beta) \geq 0$, which implies that $\ell(\beta)$ is globally concave.

**Note (printed slip).** The statement refers to 'the minimizer (25.8)' and 'the population minimizers $\beta^{\text{probit}}$ and/or $\beta^{\text{logit}}$'; read 'maximizer' and 'maximizers', since (25.8) defines an argmax of the concave expected log-likelihood.

**Note (printed slip).** Equation (25.9) prints $𝔼[X X' H(X'\beta _ 0)] \gt 0$; when $H(x) = -\frac{d^2}{dx^2}\log G(x)$ is not symmetric about zero (as in the probit model), read $𝔼[X X' H(Z'\beta _ 0)] \gt 0$ to match $𝑸(\beta) = 𝔼[X X' H(Z'\beta)]$ and (25.11).

**Note (addendum).** Mathematical completion: Global weak concavity of $\ell(\beta) = 𝔼[\log G(Z^{\prime}\beta)]$ on $\lbrace \beta \in ℝ^{k} : \ell(\beta) \gt -\infty \rbrace$ holds directly by linearity and monotonicity of $𝔼[\cdot]$ whenever $u \mapsto \log G(u)$ is concave, even before differentiating under the integral sign. To justify the twice-differentiated Hessian representation $𝑸(\beta) = -\nabla _ {\beta}^{2}\ell(\beta) = 𝔼[XX^{\prime}H(Z^{\prime}\beta)]$ (`hansen_2022_probabilitystatistics :: Result (10.7 expected single-observation Hessian)`), assume $G \in C^{2}(ℝ)$ with $0 \lt H(u) \le \bar{H} \lt \infty$ ($\bar{H} = 1/4$ for logit, $\bar{H} = 1$ for probit) and $𝔼\Vert X\Vert^{2} \lt \infty$: on any ball $B(\beta, r)$, $\Vert Zh(Z^{\prime}\tilde{\beta})\Vert \le \Vert Zh(0)\Vert + \bar{H}(\Vert\beta\Vert + r)\Vert X\Vert^{2} \in L^{1}$ and $\Vert XX^{\prime}H(Z^{\prime}\tilde{\beta})\Vert \le \bar{H}\Vert X\Vert^{2} \in L^{1}$, so the Mean Value Theorem and Dominated Convergence Theorem yield $\ell \in C^{2}(ℝ^{k})$ with $𝑸(\beta) = 𝔼[XX^{\prime}H(Z^{\prime}\beta)] \ge 0$ and continuous $𝑸(\cdot)$. If a maximizer $\beta _ {0} \in B$ on convex $B \subset ℝ^{k}$ satisfies $\nabla\ell(\beta _ {0})^{\prime}(\beta - \beta _ {0}) \le 0$ for all $\beta \in B$ (${0}$ when $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B){}$) and $𝑸(\beta _ {0}) = 𝔼[XX^{\prime}H(Z^{\prime}\beta _ {0})] \gt 0$, Taylor expansion along $\beta _ {t} = \beta _ {0} + t(\beta - \beta _ {0})$ for $\beta \ne \beta _ {0}$ gives $\ell(\beta _ {t}) \le \ell(\beta _ {0}) - \frac{t^{2}}{2}(\beta - \beta _ {0})^{\prime}𝑸(\tilde{\beta} _ {t})(\beta - \beta _ {0}) \lt \ell(\beta _ {0})$ for small $t \in (0, 1)$, and concavity $\ell(\beta _ {t}) \ge (1 - t)\ell(\beta _ {0}) + t\ell(\beta)$ forces $\ell(\beta) \lt \ell(\beta _ {0})$, proving global uniqueness of $\beta _ {0}$.

**Note.** The concavity argument via the negative population Hessian $𝑸(\beta) = 𝔼[X X' H(Z'\beta)]$ immediately follows the opening claim. Section 25.6 Pseudo-True Values. Source passage: Ch_25/Ch_25.md, lines 281-281, 289-295, 327-327; proof lines 282-288; manuscript p. 817-818.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1769-L1815). Also: [`result_25_6_concavity_expected_log_likelihood_strict`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L521-L535), [`result_25_6_concavity_expected_log_likelihood`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L500-L519)

---

### Definition (25.6 population Hessian matrices)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value)

**Statement.**
We now describe the full rank condition (25.9) for the logit and probit models. For the probit model $H _ {\text {logit }}(-x)=H _ {\text {logit }}(x)$ is symmetric about zero, so $H _ {\text {logit }}\left(Z^{\prime} \beta\right)=H _ {\text {logit }}\left(X^{\prime} \beta\right)=\Lambda\left(X^{\prime} \beta\right)\left(1-\Lambda\left(X^{\prime} \beta\right)\right)$. We deduce that (25.9) is the same as

$$
    𝑸 _ {\text {logit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} \Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\left(1-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)\right]\gt0 . \qquad (25.10)
$$

For the probit model the condition (25.9) is

$$
    𝑸 _ {\text {probit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} H _ {\text {probit }}\left(Z^{\prime} \beta^{\text {probit }}\right)\right]\gt0 . \qquad (25.11)
$$

**Referenced equations:**

$$
    𝔼\left[X X^{\prime} H\left(X^{\prime} \beta _ {0}\right)\right]\gt0 . \qquad (25.9)
$$

**Note (printed slip).** The second sentence prints 'For the probit model $H _ {\text{logit}}(-x) = H _ {\text{logit}}(x)$ is symmetric about zero'; read 'For the logit model $H _ {\text{logit}}(-x) = H _ {\text{logit}}(x)$ is symmetric about zero'.

**Note (printed slip).** Referenced equation (25.9) prints $𝔼[X X' H(X'\beta _ 0)] \gt 0$; for a general link without symmetry of $H$, read $𝔼[X X' H(Z'\beta _ 0)] \gt 0$ as in (25.11).

**Note (addendum).** Mathematical completion: Under $𝔼\Vert X\Vert^{2} \lt \infty$, both $𝑸 _ {\mathrm{logit}}$ and $𝑸 _ {\mathrm{probit}}$ are finite symmetric $k \times k$ matrices (since $0 \lt \Lambda(u)(1 - \Lambda(u)) \le 1/4$ and $0 \lt H _ {\mathrm{probit}}(u) \lt 1$), and because both scalar weights are strictly positive everywhere on $ℝ$, for any $c \in ℝ^{k} \setminus \lbrace0\rbrace$ we have $𝔼[(X^{\prime}c)^{2}H(Z^{\prime}\beta _ {0})] \gt 0 \iff ℙ[X^{\prime}c \ne 0] \gt 0 \iff c^{\prime}𝔼[XX^{\prime}]c \gt 0$; thus under $𝔼\Vert X\Vert^{2} \lt \infty$, both (25.10) and (25.11) are equivalent to the model-free regressor full-rank condition $𝔼[XX^{\prime}] \gt 0$. Note also a crucial structural contrast under misspecification: $𝑸 _ {\mathrm{logit}}$ depends only on the marginal distribution of $X$ and $\beta^{\mathrm{logit}}$, whereas conditioning (25.11) on $X$ gives $𝑸 _ {\mathrm{probit}} = 𝔼[XX^{\prime}(P(X)H _ {\mathrm{probit}}(X^{\prime}\beta^{\mathrm{probit}}) + (1 - P(X))H _ {\mathrm{probit}}(-X^{\prime}\beta^{\mathrm{probit}}))]$, which depends explicitly on $P(X) = 𝔼[Y \mid X]$ because $H _ {\mathrm{probit}}(-u) \ne H _ {\mathrm{probit}}(u)$ for $u \ne 0$.

**Note.** In general Section 25.6 defines $𝑸(\beta) = -\frac{\partial^2}{\partial \beta \partial \beta'}\ell(\beta) = 𝔼[X X' H(Z'\beta)]$, written $𝑸 _ {\text{logit}}(\beta)$ and $𝑸 _ {\text{probit}}(\beta)$ for the logit and probit models in Section 25.14. Section 25.6 Pseudo-True Values. Source passage: Ch_25/Ch_25.md, lines 315-325; manuscript p. 818.

---

### Theorem 25.1

**Depends on:** Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value), Theorem 22.3

**Regime.** i.i.d. (Y_i, X_i) with Y_i in {0, 1}; E&#124;&#124;X&#124;&#124; < infty; Q_logit > 0; parameter space B compact (misspecification allowed)

**Delivers.** consistency in probability of the logit MLE hat_beta^logit for the pseudo-true parameter beta^logit

**Statement.**
**Theorem 25.1 Consistency of Logit Estimation**. If (1) ( $Y _ {i}, X _ {i}$ ) are i.i.d.; (2) $𝔼\Vert X\Vert\lt\infty$; (3) $𝑸 _ {\text {logit }}\gt0$; and (4) $B$ is compact; then $\widehat{\beta}^{\text {logit }} \underset{p}{\longrightarrow} \beta^{\text {logit }}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    𝑸 _ {\text {logit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} \Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\left(1-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)\right]\gt0 . \qquad (25.10)
$$

**Proof.**
The MLE $\widehat{\beta}^{\text {logit }}$ is an m-estimator so we appeal to Theorem 22.3, which shows that $\widehat{\beta}^{\text {logit }}$ is consistent under five conditions. Conditions 1 and 4 hold by assumption. Condition 5 ( $\beta^{\text {logit }}$ uniquely minimizes $\ell^{\text {logit }}(\beta)$ ) holds under the assumption $𝑸 _ {\text {logit }}\gt0$. The log-likelihood components $\log \Lambda\left(Z^{\prime} \beta\right)$ are continuous over any compact set $B$ so condition 2 holds. Finally,

$$
    \vert\log \Lambda(t)\vert=-\log \Lambda(t)=\log (1+\exp (-t)) \leq \log (1+\exp (\vert t\vert)) \leq \log (2)+\vert t\vert .
$$

Thus

$$
    \left\vert\log \Lambda\left(Z^{\prime} \beta\right)\right\vert \leq \log (2)+\left\vert X^{\prime} \beta\right\vert \leq \log (2)+\Vert\beta\Vert\Vert X\Vert \leq \log (2)+\bar{\beta}\Vert X\Vert
$$

where $\bar{\beta}=\sup _ {\beta \in B}\Vert\beta\Vert$. The right side has finite expectation because $𝔼\Vert X\Vert\lt\infty$ by assumption. This establishes condition 3. Together, the conditions of Theorem 22.3 are satisfied.

**Note (printed slip).** In the proof, Condition 5 is parenthetically stated as $\text{'}\beta^{\text{logit}}$ uniquely minimizes $\ell^{\text{logit}}(\beta)$'; read 'uniquely maximizes $\ell^{\text{logit}}(\beta)$' (equivalently, uniquely minimizes $-\ell^{\text{logit}}(\beta){}$).

**Note (addendum).** Mathematical completion: Three points complete the formalization via `Theorem 22.3`: (1) *Implicit hypotheses and `argmin` reduction*: Set $\rho(Y, X, \beta) := -\log\Lambda(Z^{\prime}\beta) = \log(1 + \exp(-Z^{\prime}\beta))$, so $\widehat{\beta}^{\mathrm{logit}} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta \in B} n^{-1}\sum _ {i=1}^{n}\rho(Y _ {i}, X _ {i}, \beta)$ (`hansen_2022_probabilitystatistics :: Theorem 10.1`, measurable on compact $B$ by Jennrich (1969, Lemma 2)), and assume the unconstrained pseudo-true parameter satisfies $\beta^{\mathrm{logit}} \in B$ (otherwise $\widehat{\beta}^{\mathrm{logit}}$ converges to the constrained maximizer on $B$). Note also that writing $𝑸 _ {\mathrm{logit}} \gt 0$ in condition 3 implicitly requires $𝑸 _ {\mathrm{logit}}$ to be finite (for example $𝔼\Vert X\Vert^{2} \lt \infty$, since at $\beta^{\mathrm{logit}} = 0$, $𝑸 _ {\mathrm{logit}} = \frac{1}{4}𝔼[XX^{\prime}]$ diverges if $𝔼\Vert X\Vert^{2} = \infty$); under $𝔼\Vert X\Vert \lt \infty$ alone, replacing $𝑸 _ {\mathrm{logit}} \gt 0$ by support non-collinearity $\forall c \in ℝ^{k} \setminus \lbrace0\rbrace,\thinspace ℙ[X^{\prime}c \ne 0] \gt 0$ directly gives strict concavity of $\ell^{\mathrm{logit}}$ ($\log\Lambda$ is strictly concave on $ℝ$ and $Z^{\prime}(\beta _ {1} - \beta _ {2}) \ne 0$ on $\lbrace X^{\prime}(\beta _ {1} - \beta _ {2}) \ne 0\rbrace$) and hence unique maximization at $\beta^{\mathrm{logit}}$. (2) *Envelope algebra*: In the proof's display, $1 + e^{-t} \le 1 + e^{\vert t\vert} \le 2e^{\vert t\vert}$ (as $1 \le e^{\vert t\vert}$) gives $\vert\log\Lambda(t)\vert \le \log 2 + \vert t\vert$, and $\vert Z^{\prime}\beta\vert = \vert(2Y - 1)X^{\prime}\beta\vert = \vert X^{\prime}\beta\vert \le \Vert X\Vert\Vert\beta\Vert$ (`Result (Schwarz Inequality B.12)`). (3) *Dropping compactness via concavity*: Because $n^{-1}\ell _ {n}^{\mathrm{logit}}(\beta)$ is globally concave on $ℝ^{k}$ (`Result (25.5 global concavity of probit and logit log-likelihoods)`) and converges pointwise in probability to $\ell^{\mathrm{logit}}(\beta)$ by `Theorem 6.1`, Newey and McFadden (1994, Theorem 2.7) shows that condition 4 ($B$ compact) is unnecessary when a unique finite maximizer $\beta^{\mathrm{logit}} \in ℝ^{k}$ exists: on $B = ℝ^{k}$, $\widehat{\beta}^{\mathrm{logit}}$ exists w.p.a. 1 and satisfies $\widehat{\beta}^{\mathrm{logit}} \xrightarrow{p} \beta^{\mathrm{logit}}$ (whereas under population separation such as $Y = \mathbb{1}\lbrace X \gt 0\rbrace$, no finite maximizer exists in $ℝ^{k}$ and on compact $B = [-M, M]$ the estimator diverges to the boundary $M$).

**Note.** Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 333-333; proof lines 678-690; manuscript p. 818.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L644-L662). Also: [`theorem_25_1`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L610-L625)

---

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

---

### Definition (25.7 score variance matrices)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian), Definition (25.6 expected log-likelihood and pseudo-true value)

**Statement.**
The variance of the score is $\Omega=𝔼\left[X X^{\prime} h\left(Z^{\prime} \beta\right)^{2}\right]$. In the logit model we have the simplification

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right] \qquad (25.12)
$$

(explained below). We do not have a similar simplification for the probit model (except under correct specification, discussed below) and thus define

$$
    \Omega _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(Z^{\prime} \beta^{\text {probit }}\right)^{2}\right] . \qquad (25.13)
$$

**Note (addendum).** Mathematical completion: For a single observation, the score vector is $s(Y, X, \beta) = Z h(Z^{\prime}\beta)$, whose outer product satisfies $s(Y, X, \beta)s(Y, X, \beta)^{\prime} = ZZ^{\prime}h(Z^{\prime}\beta)^{2} = XX^{\prime}h(Z^{\prime}\beta)^{2}$ since $Z = (2Y - 1)X$ and $(2Y - 1)^{2} = 1$ for $Y \in \lbrace0, 1\rbrace$. Interpreting $\Omega = 𝔼[XX^{\prime}h(Z^{\prime}\beta _ {0})^{2}]$ as the covariance matrix $\mathop{\mathrm{var}}\nolimits[s(Y, X, \beta _ {0})]$ requires $𝔼[s(Y, X, \beta _ {0})] = 0$, which holds when $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ maximizes $\ell(\beta)$ and local integrable domination justifies $\nabla _ {\beta}\ell(\beta _ {0}) = 𝔼[Zh(Z^{\prime}\beta _ {0})] = 0$. Entrywise finiteness (and symmetry/positive semidefiniteness ${\Omega \ge 0}$) holds under $𝔼\Vert X\Vert^{2} \lt \infty$ for $\Omega _ {\mathrm{logit}}$ (since $\vert Y - \Lambda(X^{\prime}\beta^{\mathrm{logit}})\vert \le 1$) and under $𝔼\Vert X\Vert^{4} \lt \infty$ for $\Omega _ {\mathrm{probit}}$ under general misspecification (since $\lambda(Z^{\prime}\beta)^{2} \le 2 + 2\Vert\beta\Vert^{2}\Vert X\Vert^{2}$; under correct specification, (25.15) is bounded by $𝔼[XX^{\prime}]$ since $\lambda(u)\lambda(-u) \lt 1$, so $𝔼\Vert X\Vert^{2} \lt \infty$ suffices).

**Note.** Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 338-348; manuscript p. 818-819.

---

### Result (25.7 score square identity and logit variance formula)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.7 score variance matrices)

**Regime.** binary outcome Y in {0, 1} with symmetric differentiable link G(x) and logit specialization G = Lambda

**Delivers.** algebraic identity for h(Z'beta)^2 and simplified logit score variance Omega_logit = E[X X' (Y - Lambda(X'beta^logit))^2]

**Statement.**
To see (25.12), with some algebra you can show that

$$
    h\left(Z^{\prime} \beta\right)^{2}=\frac{g\left(X^{\prime} \beta\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}} Y+\frac{g\left(X^{\prime} \beta\right)^{2}}{\left(1-G\left(X^{\prime} \beta\right)\right)^{2}}(1-Y)=\frac{g\left(X^{\prime} \beta\right)^{2}\left(Y-G\left(X^{\prime} \beta\right)\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}\left(1-G\left(X^{\prime} \beta\right)\right)^{2}} . \qquad (25.14)
$$

In the logit model the right side simplifies to $\left(Y-\Lambda\left(X^{\prime} \beta\right)\right)^{2}$. This implies

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime} h _ {\text {logit }}\left(Z^{\prime} \beta\right)^{2}\right]=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right]
$$

as claimed.

**Referenced equations:**

$$
    \Omega _ {\text {logit }}=𝔼\left[X X^{\prime}\left(Y-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)^{2}\right] \qquad (25.12)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (25.14) and (25.12)): Assume $Y \in \lbrace0, 1\rbrace$, $Z = X\mathbb{1}\lbrace Y = 1\rbrace - X\mathbb{1}\lbrace Y = 0\rbrace$, and $G : ℝ \to (0, 1)$ is differentiable with $g = G^{\prime}$ and symmetric $G(-u) = 1 - G(u)$ (so differentiating gives $g(-u) = g(u){}$). Set $u := X^{\prime}\beta$ and $p := G(u) \in (0, 1)$, so $h(t) = g(t)/G(t)$ satisfies $h(u) = g(u)/p$ and $h(-u) = g(-u)/G(-u) = g(u)/(1 - p)$. Because $Y \in \lbrace0, 1\rbrace$ implies $\psi(Y) = \psi(1)Y + \psi(0)(1 - Y)$ for any real function $\psi$, evaluating $h(Z^{\prime}\beta)^{2}$ on $\lbrace Y = 1\rbrace$ ($Z^{\prime}\beta = u$) and $\lbrace Y = 0\rbrace$ ($Z^{\prime}\beta = -u$) yields the first equality in (25.14): $h(Z^{\prime}\beta)^{2} = \frac{g(u)^{2}}{p^{2}}Y + \frac{g(u)^{2}}{(1 - p)^{2}}(1 - Y)$. Next, using $Y^{2} = Y$, $(1 - Y)^{2} = 1 - Y$, and $Y(1 - Y) = 0$ on ${\lbrace0, 1\rbrace}$, expand $(Y - p)^{2} = ((1 - p)Y - p(1 - Y))^{2} = (1 - p)^{2}Y + p^{2}(1 - Y)$; dividing both sides by $p^{2}(1 - p)^{2} \gt 0$ and multiplying by $g(u)^{2}$ yields $\frac{g(u)^{2}}{p^{2}}Y + \frac{g(u)^{2}}{(1 - p)^{2}}(1 - Y) = \frac{g(u)^{2}(Y - p)^{2}}{p^{2}(1 - p)^{2}}$, proving the second equality in (25.14). Specializing to the logit model $G = \Lambda$, `Definition (25.5 log-link derivatives and inverse Mills ratio)` gives $g(u) = \Lambda^{\prime}(u) = \Lambda(u)(1 - \Lambda(u)) = p(1 - p)$, so $g(u)^{2}/(p^{2}(1 - p)^{2}) = 1$ identically and $h _ {\mathrm{logit}}(Z^{\prime}\beta)^{2} = (Y - \Lambda(X^{\prime}\beta))^{2}$; multiplying by $XX^{\prime}$ and taking expectations at $\beta = \beta^{\mathrm{logit}}$ (assuming $𝔼\Vert X\Vert^{2} \lt \infty$) yields (25.12).

**Note.** Verification of (25.14) and its specialization to the logit model is posed in Exercise 25.11 (marked UNVERIFIED). Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 350-362; manuscript p. 819.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L910-L932)

---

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

---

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

---

### Result (25.7 asymptotic covariance simplification under correct specification)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Definition (25.7 score variance matrices), Result (25.7 score square identity and logit variance formula), Theorem 25.3, Theorem 25.4

**Regime.** correctly specified logit or probit model; regularity conditions of Theorem 25.3 or Theorem 25.4

**Delivers.** information matrix equality simplifications V_logit = Q_logit^{-1}, V_probit = Q_probit^{-1}, and Omega_probit = Q_probit = E[X X' lambda(X'beta^probit) lambda(-X'beta^probit)]

**Statement.**
Under correct specification the information matrix equality implies the simplifications $𝑽 _ {\text {logit }}=𝑸 _ {\text {logit }}^{-1}$ and $𝑽 _ {\text {probit }}=𝑸 _ {\text {probit }}^{-1}$. We also have the simplification

$$
    \Omega _ {\text {probit }}=𝑸 _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(X^{\prime} \beta^{\text {probit }}\right) \lambda\left(-X^{\prime} \beta^{\text {probit }}\right)\right] . \qquad (25.15)
$$

**Referenced equations:**

$$
    \Omega _ {\text {probit }}=𝔼\left[X X^{\prime} \lambda\left(Z^{\prime} \beta^{\text {probit }}\right)^{2}\right] . \qquad (25.13)
$$

$$
    h\left(Z^{\prime} \beta\right)^{2}=\frac{g\left(X^{\prime} \beta\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}} Y+\frac{g\left(X^{\prime} \beta\right)^{2}}{\left(1-G\left(X^{\prime} \beta\right)\right)^{2}}(1-Y)=\frac{g\left(X^{\prime} \beta\right)^{2}\left(Y-G\left(X^{\prime} \beta\right)\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}\left(1-G\left(X^{\prime} \beta\right)\right)^{2}} . \qquad (25.14)
$$

**Proof.**
This follows from (25.14), which for the probit model can be written as

$$
    \lambda\left(Z^{\prime} \beta\right)^{2}=\lambda\left(X^{\prime} \beta\right) \lambda\left(-X^{\prime} \beta\right) \frac{\left(Y-\Phi\left(X^{\prime} \beta\right)\right)^{2}}{\Phi\left(X^{\prime} \beta\right)\left(1-\Phi\left(X^{\prime} \beta\right)\right)} .
$$

Under correct specification $𝔼[Y \mid X]=\Phi\left(X^{\prime} \beta\right)$ and $𝔼\left[\left(Y-\Phi\left(X^{\prime} \beta\right)\right)^{2} \mid X\right]=\Phi\left(X^{\prime} \beta\right)\left(1-\Phi\left(X^{\prime} \beta\right)\right)$. Taking expectations given $X$ the above expression simplifies to $\lambda\left(X^{\prime} \beta\right) \lambda\left(-X^{\prime} \beta\right)$. Inserted into (25.13) yields (25.15).

**Note (addendum).** Mathematical completion: Under correct specification $ℙ[Y = 1 \mid X] = G(X^{\prime}\beta _ {0})$ a.s. for any $C^{2}$ symmetric link $G : ℝ \to (0, 1)$ ($G(-u) = 1 - G(u)$, $g = G^{\prime}$ even, $g^{\prime}$ odd via $g^{\prime}(-u) = -g^{\prime}(u){}$) with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 \gt 0$, we can prove $\Omega = 𝑸$ directly without invoking unverified smoothness hypotheses of `hansen_2022_probabilitystatistics :: Theorem 10.5`: first, taking $𝔼[\cdot \mid X]$ in (25.14) and using $𝔼[(Y - G(X^{\prime}\beta _ {0}))^{2} \mid X] = G(X^{\prime}\beta _ {0})(1 - G(X^{\prime}\beta _ {0}))$ a.s. (`Result (25.2 regression representation of binary choice)`) cancels one factor of $G(X^{\prime}\beta _ {0})(1 - G(X^{\prime}\beta _ {0}))$ in the denominator, giving $\Omega = 𝔼\bigl[\frac{g(X^{\prime}\beta _ {0})^{2}}{G(X^{\prime}\beta _ {0})(1 - G(X^{\prime}\beta _ {0}))}XX^{\prime}\bigr]$; second, setting $u = X^{\prime}\beta _ {0}$ and using $H(t) = (g(t)^{2} - G(t)g^{\prime}(t))/G(t)^{2}$ gives $𝔼[H(Z^{\prime}\beta _ {0}) \mid X] = G(u)H(u) + G(-u)H(-u) = \bigl(\frac{g(u)^{2}}{G(u)} - g^{\prime}(u)\bigr) + \bigl(\frac{g(u)^{2}}{1 - G(u)} - g^{\prime}(-u)\bigr) = \frac{g(u)^{2}}{G(u)(1 - G(u))}$ since $-g^{\prime}(-u) = +g^{\prime}(u)$ cancels $-g^{\prime}(u)$, proving $𝑸 = \Omega \gt 0$ and $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1} = 𝑸^{-1}$ (for probit, $\phi(u)^{2}/(\Phi(u)\Phi(-u)) = \lambda(u)\lambda(-u)$ yields (25.15), requiring only $𝔼\Vert X\Vert^{2} \lt \infty$). Under misspecification ($P(X) \ne G(X^{\prime}\beta _ {0}){}$), $\Omega \ne 𝑸$ so the QMLE sandwich variance $𝑸^{-1}\Omega 𝑸^{-1}$ (Gourieroux, Monfort, and Trognon (1984)) is mandatory; moreover, unlike OLS, latent conditional heteroskedasticity $Y^{\ast} = X^{\prime}\beta _ {0} + e$ with $e \mid X \sim \mathrm{N}(0, \sigma^{2}(X))$ makes homoskedastic probit/logit inconsistent for $\beta _ {0}$ even up to scale—for example, if $Y^{\ast} = 1 + X + e$ with $X \in \lbrace0, 1\rbrace$, $ℙ[X = 1] = 1/2$, $\sigma(0) = 1$, and $\sigma(1) = 4$, then $P(0) = \Phi(1)$ and $P(1) = \Phi(1/2)$, so $\beta _ {1}^{\mathrm{probit}} = -1/2 \lt 0$ reverses the sign of the true slope $+1$.

**Note.** The derivation of (25.15) from (25.14) and conditional moments of $Y$ given $X$ immediately follows display (25.15). Through Theorem 25.3, the asymptotic covariance matrix $𝑽 _ {\text{logit}}$ sits downstream of Exercise 25.5 (marked UNVERIFIED). Section 25.7 Asymptotic Distribution. Source passage: Ch_25/Ch_25.md, lines 382-386; proof lines 388-394; manuscript p. 819.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1275-L1347)

---

[Previous part](part_01.md) · [Next part](part_03.md)
