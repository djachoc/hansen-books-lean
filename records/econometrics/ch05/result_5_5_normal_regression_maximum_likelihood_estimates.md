[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.5 normal regression maximum likelihood estimates)

**Depends on:** Definition (5.5 maximum likelihood estimator)

**Regime.** Independent observations in the normal regression model with an invertible regressor cross-product and positive variance. Inherited: Definition (5.5 normal regression model).

**Delivers.** MLEs equal the OLS coefficient and mean squared residual estimators.

**Statement.**
That is, the MLE for $\beta$ is algebraically identical to the OLS estimator.

Thus the MLE for $\sigma^{2}$ is identical to the OLS/moment estimator from (3.26).

**Referenced equations:**

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (3.26)
$$

$$
    \left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=\underset{\beta \in ℝ^{k}, \sigma^{2}\gt0}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}\left(\beta, \sigma^{2}\right) . \qquad (5.3)
$$

**Proof.**
The maximizers ( $\widehat{\beta} _ {\text {mle }}, \widehat{\sigma} _ {\text {mle }}^{2}$ ) of (5.3) jointly solve the first-order conditions (FOC)

$$
    \begin{aligned}
    & 0=\left.\frac{\partial}{\partial \beta} \ell _ {n}\left(\beta, \sigma^{2}\right)\right\vert _ {\beta=\widehat{\beta} _ {\mathrm{mle}}, \sigma^{2}=\widehat{\sigma} _ {\mathrm{mle}}^{2}}=\frac{1}{\widehat{\sigma} _ {\mathrm{mle}}^{2}} \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{mle}}\right)  \qquad (5.4)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 0=\left.\frac{\partial}{\partial \sigma^{2}} \ell _ {n}\left(\beta, \sigma^{2}\right)\right\vert _ {\beta=\widehat{\beta} _ {\mathrm{mle}}, \sigma^{2}=\widehat{\sigma} _ {\mathrm{mle}}^{2}}=-\frac{n}{2 \widehat{\sigma} _ {\mathrm{mle}}^{2}}+\frac{1}{2 \widehat{\sigma} _ {\mathrm{mle}}^{4}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{mle}}\right)^{2} . \qquad (5.5)
    \end{aligned}
$$

The first FOC (5.4) is proportional to the first-order conditions for the least squares minimization problem of Section 3.6. It follows that the MLE satisfies

$$
    \widehat{\beta} _ {\mathrm{mle}}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{\beta} _ {\mathrm{ols}} .
$$

Solving the second FOC (5.5) for $\widehat{\sigma} _ {\text {mle }}^{2}$ we find

$$
    \widehat{\sigma} _ {\mathrm{mle}}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{mle}}\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{ols}}\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}=\widehat{\sigma} _ {\mathrm{ols}}^{2} .
$$

**Note (addendum).** Mathematical completion (global maximization of the concentrated log-likelihood): Solving the first-order conditions (5.4)–(5.5) alone does not certify a unique global maximum on the non-compact domain $ℝ^{k} \times (0, \infty)$—especially since $(\beta, \sigma^{2}) \mapsto \ell _ {n}(\beta, \sigma^{2})$ is *not* jointly concave on $ℝ^{k} \times (0, \infty)$ ($\partial^{2}\ell _ {n}/\partial(\sigma^{2})^{2} = \frac{n}{2\sigma^{4}} - \frac{\sum _ {i=1}^{n}(Y _ {i}-X _ {i}'\beta)^{2}}{\sigma^{6}} \gt 0$ for $\sigma^{2} \gt \frac{2}{n}\sum _ {i=1}^{n}(Y _ {i}-X _ {i}'\beta)^{2}$). Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $𝑿'𝑿 \gt 0$) and $\widehat{𝒆}'\widehat{𝒆} \gt 0$ (which holds almost surely under `Definition (5.5 normal regression model)` when $n \gt k$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$). First, for *every* fixed $\sigma^{2} \gt 0$, orthogonality $𝑿'\widehat{𝒆} = 𝟎$ yields $\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2} = \widehat{𝒆}'\widehat{𝒆} + (\beta - \widehat{\beta} _ {\mathrm{ols}})'(𝑿'𝑿)(\beta - \widehat{\beta} _ {\mathrm{ols}}) \ge \widehat{𝒆}'\widehat{𝒆}$, with strict inequality for all $\beta \ne \widehat{\beta} _ {\mathrm{ols}}$ because $𝑿'𝑿 \gt 0$; multiplying by $-(2\sigma^{2})^{-1} \lt 0$ gives $\ell _ {n}(\beta, \sigma^{2}) \le \ell _ {n}(\widehat{\beta} _ {\mathrm{ols}}, \sigma^{2})$ for all $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$, with equality iff $\beta = \widehat{\beta} _ {\mathrm{ols}}$. Second, setting $\widehat{\sigma} _ {\mathrm{ols}}^{2} = n^{-1}\widehat{𝒆}'\widehat{𝒆} \gt 0$ in the concentrated (profile) log-likelihood $\ell _ {n}^{c}(\sigma^{2}) := \ell _ {n}(\widehat{\beta} _ {\mathrm{ols}}, \sigma^{2}) = -\frac{n}{2}\log(2\pi\sigma^{2}) - \frac{n\widehat{\sigma} _ {\mathrm{ols}}^{2}}{2\sigma^{2}}$ and applying the strict concavity inequality $\log u \le u - 1$ (valid for all $u \gt 0$, with equality iff $u = 1$) at $u = \widehat{\sigma} _ {\mathrm{ols}}^{2}/\sigma^{2} \gt 0$ gives $\ell _ {n}^{c}(\sigma^{2}) - \ell _ {n}^{c}(\widehat{\sigma} _ {\mathrm{ols}}^{2}) = \frac{n}{2}\bigl[\log\bigl(\frac{\widehat{\sigma} _ {\mathrm{ols}}^{2}}{\sigma^{2}}\bigr) - \frac{\widehat{\sigma} _ {\mathrm{ols}}^{2}}{\sigma^{2}} + 1\bigr] \le 0$, with equality iff $\sigma^{2} = \widehat{\sigma} _ {\mathrm{ols}}^{2}$. Hence $(\widehat{\beta} _ {\mathrm{ols}}, \widehat{\sigma} _ {\mathrm{ols}}^{2})$ is the unique strict global maximizer of $\ell _ {n}$ over $ℝ^{k} \times (0, \infty)$.

**Note.** Section 5.5 solves the two score equations. The two statement sentences follow their respective estimates. The coefficient normal equations are developed in Section 3.6. Equation (3.26) defines the OLS variance estimator. Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 244-244, 252-252; proof lines 224-242, 246-250; manuscript p. 143.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L583-L716)
