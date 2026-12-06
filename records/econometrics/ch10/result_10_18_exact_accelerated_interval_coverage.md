[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.18 exact accelerated interval coverage)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval)

**Regime.** Increasing transformation satisfying (10.28) with known acceleration and admissible quantiles.

**Delivers.** Exact coverage of the accelerated bias-corrected interval.

**Statement.**
This shows that the $\mathrm{BC} _ {a}$ interval $C^{\text {bca }}$ has exact coverage under the assumption (10.28) with $a$ known.

**Referenced equations:**

$$
    Z=\frac{\psi(\widehat{\theta})-\psi(\theta)}{1+a \psi(\theta)}+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.28)
$$

$$
    z _ {0}=\Phi^{-1}\left(ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \widehat{\theta}\right]\right) \qquad (10.27)
$$

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

**Proof.**
We now give a justification for the $\mathrm{BC} _ {a}$ interval. The most difficult feature to understand is the estimator $\widehat{a}$ for $a$. This involves higher-order approximations which are too advanced for our treatment, so we instead refer readers to Chapter 4.1.4 of Shao and Tu (1995) and simply assume that $a$ is known.

We now show that assumption (10.28) with $a$ known implies that $C^{\text {bca }}$ has exact coverage. The argument is essentially the same as that given in the previous section. Assumption (10.28) implies that the bootstrap distribution satisfies

$$
    ℙ^{\ast}\left[\frac{\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})}{1+a \psi(\widehat{\theta})}+z _ {0} \leq x\right]=\Phi(x) . \qquad (10.29)
$$

Evaluating at $x=z _ {0}$ and inverting we obtain (10.27) which is the same as for the BC interval. Thus the estimator (10.23) is consistent as $B \rightarrow \infty$ and we can treat $z _ {0}$ as if it were known.

From (10.29) we deduce that

$$
    \begin{aligned}
    x(\alpha) & =ℙ^{\ast}\left[\frac{\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})}{1+a \psi(\widehat{\theta})} \leq \frac{z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right] \cr
    & =ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right)\right] .
    \end{aligned}
$$

This shows that $\psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right)$ equals the $x(\alpha)^{th}$ bootstrap quantile. Hence we can write $C^{\text {bca }}$ as

$$
    C^{\mathrm{bca}}=\left[\psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha / 2}+z _ {0}}{1-a\left(z _ {\alpha / 2}+z _ {0}\right)}\right), \quad \psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {1-\alpha / 2}+z _ {0}}{1-a\left(z _ {1-\alpha / 2}+z _ {0}\right)}\right)\right] .
$$

It has coverage probability

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{bca}}\right] & =ℙ\left[\psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha / 2}+z _ {0}}{1-a\left(z _ {\alpha / 2}+z _ {0}\right)}\right) \leq \theta \leq \psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {1-\alpha / 2}+z _ {0}}{1-a\left(z _ {1-\alpha / 2}+z _ {0}\right)}\right)\right] \cr
    & =ℙ\left[\frac{\psi(\widehat{\theta})+z _ {\alpha / 2}+z _ {0}}{1-a\left(z _ {\alpha / 2}+z _ {0}\right)} \leq \psi(\theta) \leq \frac{\psi(\widehat{\theta})+z _ {1-\alpha / 2}+z _ {0}}{1-a\left(z _ {1-\alpha / 2}+z _ {0}\right)}\right] \cr
    & =ℙ\left[-z _ {\alpha / 2} \geq \frac{\psi(\widehat{\theta})-\psi(\theta)}{1+a \psi(\theta)}+z _ {0} \geq-z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[z _ {1-\alpha / 2} \geq Z \geq z _ {\alpha / 2}\right] \cr
    & =1-\alpha .
    \end{aligned}
$$

The second equality applies the transformation $\psi(\theta)$. The fourth equality uses the model (10.28) and the fact $z _ {\alpha}=-z _ {1-\alpha}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.18 exact accelerated interval coverage)`): Beyond parametric-bootstrap exactness (`Result (10.17 exact BC coverage)`) and the stated inequality $a(z _ \beta + z _ 0) \lt 1$ for $\beta \in \lbrace\alpha/2, 1 - \alpha/2\rbrace$, two **omitted domain/positivity hypotheses** are essential for the proof steps in (10.29) and the subsequent displays to be valid (Efron (1987, Lemma 1)): (i) the scale factor in (10.28) must be **strictly positive across the parameter space**, i.e. $1 + a\psi(\theta) \gt 0$ for all $\theta \in \Theta$ and $1 + a\psi(\widehat{\theta}) \gt 0$ almost surely—otherwise multiplying $\frac{\psi(\widehat{\theta}^\ast) - \psi(\widehat{\theta})}{1 + a\psi(\widehat{\theta})} \le \frac{z _ \alpha + z _ 0}{1 - a(z _ \alpha + z _ 0)}$ by $1 + a\psi(\widehat{\theta})$ or dividing $\psi(\widehat{\theta}) - \psi(\theta) \le -(1 + a\psi(\theta))(z _ {\alpha/2} + z _ 0)$ by $1 + a\psi(\theta)$ reverses the inequality!—and (ii) the image $\psi(\Theta)$ must equal the open half-line $J _ a = \lbrace u \in ℝ : 1 + a u \gt 0\rbrace$ (which is $ℝ$ when $a = 0$, $(-1/a, \infty)$ when $a \gt 0$, and $(-\infty, -1/a)$ when $a \lt 0$). Check that under (i)–(ii) and $1 - a(z _ \beta + z _ 0) \gt 0$, the argument of $\psi^{-1}$ automatically lies in $J _ a = \psi(\Theta)$: indeed $1 + a \frac{\psi(\widehat{\theta}) + z _ \beta + z _ 0}{1 - a(z _ \beta + z _ 0)} = \frac{1 + a\psi(\widehat{\theta})}{1 - a(z _ \beta + z _ 0)} \gt 0$! Moreover, writing $1 + a\psi(\widehat{\theta}) = (1 + a\psi(\theta))(1 + a(Z - z _ 0))$, exact finite-sample positivity $1 + a\psi(\widehat{\theta}) \gt 0$ a.s. holds iff $Z$ is supported on $\lbrace z \in ℝ : 1 + a(z - z _ 0) \gt 0\rbrace$ (so for $a \neq 0$ the hypotheses contradict $Z \sim \mathrm{N}(0, 1)$: under (ii), $\widehat{\theta} \in \Theta$ gives $1 + a\psi(\widehat{\theta}) \gt 0$ surely, hence $1 + a(Z - z _ 0) \gt 0$ surely, while $ℙ(1 + a(Z - z _ 0) \le 0)$ equals $\Phi(z _ 0 - a^{-1}) \gt 0$ for $a \gt 0$ and $1 - \Phi(z _ 0 - a^{-1}) \gt 0$ for $a \lt 0$; with $\mathrm{N}(0, 1)$ the exact result holds only for $a = 0$, which is `Result (10.17 exact BC coverage)`. For $a \neq 0$ it holds when $\mathrm{N}(0, 1)$ is replaced throughout, in $z _ \beta$, $x(\alpha)$ and (10.23), by a continuous law $H$ symmetric about ${0}$ with support inside $\lbrace z : 1 + a(z - z _ 0) \gt 0\rbrace$ and strictly increasing at $z _ 0$ and at $z _ 0 + (z _ \beta + z _ 0)/(1 - a(z _ \beta + z _ 0))$, for example $H = \mathrm{Uniform}[-1, 1]$ with $a = 1/4$, $z _ 0 = 0$, $\alpha = 1/2$; truncating $\mathrm{N}(0, 1)$ to the half-line alone does not work, because that law is not symmetric about ${0}$. Condition (ii) is not needed for the coverage identity: the endpoints are bootstrap quantiles, so they lie in $\Theta$).

**Note.** The argument is in the running text on working-copy lines 975–1012. Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 1013-1013; proof lines 975-1012; manuscript p. 283.

**Note (references).** (1) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410) (2) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L335-L450). Added: the reference law is a continuous symmetric law, with conditions that keep the pivot inside its range. Under the book's assumptions the pivot is bounded on one side, so it cannot be normal unless the acceleration constant is zero. Also: [`result_10_18_exact_accelerated_interval_coverage_gaussian_a_eq_zero`](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L475-L540)
