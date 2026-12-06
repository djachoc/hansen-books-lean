[Econometrics: records](../README.md) / [`ch25`](README.md)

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
