[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.6 expected log-likelihood and pseudo-true value)

**Depends on:** Definition (25.2 response probability), Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE)

**Statement.**
The expected log mass function is

$$
    \ell(\beta)=𝔼\left[\log G\left(Z^{\prime} \beta\right)\right] .
$$

The model is **correctly specified** if there is a coefficient $\beta _ {0}$ such that $ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta _ {0}\right)$. When this holds then $\beta _ {0}$ has the property that it maximizes $\ell(\beta)$ and thus satisfies

$$
    \beta _ {0}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\beta) . \qquad (25.8)
$$

We say that the model is **misspecified** if there is no $\beta$ such that $ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta\right)$. In this case we view the model $G\left(X^{\prime} \beta\right)$ as an approximation to the response probability and define the pseudo-true coefficient $\beta _ {0}$ as the value which satisfies (25.8). By construction, (25.8) equals the true coefficient when the model is correctly specified and otherwise produces the best-fitting model with respect to the expected log mass function.

For specificity, for the probit and logit models define the population criterions

$$
    \begin{aligned}
    \ell^{\text {probit }}(\beta) & =𝔼\left[\log \Phi\left(Z^{\prime} \beta\right)\right] \cr
    \ell^{\mathop{\mathrm{logit}}\nolimits}(\beta) & =𝔼\left[\log \Lambda\left(Z^{\prime} \beta\right)\right]
    \end{aligned}
$$

and the pseudo-true values

$$
    \begin{aligned}
    \beta^{\text {probit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell^{\text {probit }}(\beta) \cr
    \beta^{\text {logit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell^{\text {logit }}(\beta) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $\log G(Z^{\prime}\beta) \lt 0$ everywhere for $0 \lt G \lt 1$, $\ell(\beta) = 𝔼[\log G(Z^{\prime}\beta)] \in [-\infty, 0)$ is always well-defined in extended reals, and is finite for all $\beta \in ℝ^{k}$ when $𝔼\Vert X\Vert \lt \infty$ in the logit model (`Theorem 25.1`) and when $𝔼\Vert X\Vert^{2} \lt \infty$ in the probit model (`Theorem 25.2`). Conditioning on $X$ with $P(X) = ℙ[Y = 1 \mid X]$ and $G(-u) = 1 - G(u)$ yields $\ell(\beta) = 𝔼[P(X)\log G(X^{\prime}\beta) + (1 - P(X))\log(1 - G(X^{\prime}\beta))] = 𝔼[P(X)\log P(X) + (1 - P(X))\log(1 - P(X))] - 𝔼[D _ {\mathrm{KL}}(P(X) \Vert G(X^{\prime}\beta))]$, where the binary Kullback–Leibler divergence $D _ {\mathrm{KL}}(p \Vert q) := p\log(p/q) + (1 - p)\log((1 - p)/(1 - q))$ ($0\log 0 := 0$) satisfies $D _ {\mathrm{KL}}(p \Vert q) \ge 0$ with equality iff $q = p$ (since $\log u \le u - 1$ with equality iff $u = 1$). Thus under correct specification $P(X) = G(X^{\prime}\beta _ {0})$ a.s., $\ell(\beta) \le \ell(\beta _ {0})$ for all $\beta \in ℝ^{k}$ (`hansen_2022_probabilitystatistics :: Theorem 10.2`), while under misspecification $\beta _ {0}$ minimizes expected conditional KL divergence; in either regime, existence of a finite unconstrained maximizer $\beta _ {0} \in ℝ^{k}$ requires absence of population separation ($\nexists \gamma \in ℝ^{k} \setminus \lbrace0\rbrace$ with $ℙ[Z^{\prime}\gamma \ge 0] = 1$, assuming $ℙ[X^{\prime}\gamma \ne 0] \gt 0$).

**Note.** Section 25.6 Pseudo-True Values. Source passage: Ch_25/Ch_25.md, lines 267-279, 297-313; manuscript p. 817-818.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
