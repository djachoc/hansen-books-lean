[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.14 Cramér-Rao lower bound)

**Depends on:** Result (5.14 normal regression information matrix), hansen_2022_probabilitystatistics :: Theorem 10.6

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Unbiased estimation under the Cramér-Rao conditions referenced in Section 5.14.

**Delivers.** Covariance lower bounds for the coefficients and the error variance.

**Statement.**
The Cramér-Rao Lower Bound is

$$
    ℐ^{-1}=\left(\begin{array}{cc}
    \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} & 0 \cr
    0 & \frac{2 \sigma^{4}}{n}
    \end{array}\right) .
$$

This shows that the lower bound for estimation of $\beta$ is $\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}$ and the lower bound for $\sigma^{2}$ is $2 \sigma^{4} / n$.

**Proof.** Not proved in source. Section 5.14 points to the general theory: “See Chapter 10 of Probability and Statistics for Economists.”

**Note (printed slip).** The information matrix (5.20), of which this display is the inverse, is printed with $\frac{2 \sigma^{4}}{n}$ as its lower-right entry; that entry should read $\frac{n}{2 \sigma^{4}}$. The bound displayed here, with lower-right entry $\frac{2 \sigma^{4}}{n}$, is the correct inverse.

**Note (addendum).** Mathematical completion (omitted proof of conditional Cramér–Rao bound and $\widehat{\beta}$ attainment): Work conditionally on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ ($n \ge k \ge 1$), with $\theta = (\beta', \sigma^{2})'$ in the open parameter space $\Theta = ℝ^{k} \times (0, \infty)$. Here the conditional normal density $f(𝒚 \mid 𝑿; \theta) = (2\pi\sigma^{2})^{-n/2}\exp\bigl(-\frac{1}{2\sigma^{2}}\Vert 𝒚 - 𝑿\beta\Vert^{2}\bigr)$ has parameter-independent support $ℝ^{n}$, is $C^{\infty}$ in $\theta \in \Theta$, and has strictly positive definite conditional Fisher information $ℐ = \mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{-2}𝑿'𝑿,\thinspace \frac{n}{2\sigma^{4}}\bigr) \gt 0$ (`Result (5.14 normal regression information matrix)`). Let $\widetilde{\theta}(𝒀, 𝑿)$ be any Borel-measurable estimator satisfying $𝔼 _ {\theta}[\Vert\widetilde{\theta}\Vert^{2} \mid 𝑿] \lt \infty$ and conditional unbiasedness $\int _ {ℝ^{n}}\widetilde{\theta}(𝒚, 𝑿)f(𝒚 \mid 𝑿; \vartheta)\thinspace d𝒚 = \vartheta$ for all $\vartheta$ in an open neighborhood $U \subset \Theta$ of $\theta$. Because $f(𝒚 \mid 𝑿; \vartheta)$ forms a regular exponential family on $\Theta$, local dominated convergence justifies differentiating under the integral sign (Lehmann and Romano (2005, Theorem 2.7.1)), giving $𝑰 _ {k+1} = \int _ {ℝ^{n}}\widetilde{\theta}(𝒚, 𝑿)\nabla _ {\theta}'f(𝒚 \mid 𝑿; \theta)\thinspace d𝒚 = 𝔼 _ {\theta}[\widetilde{\theta}\thinspace S _ {n}(\theta)' \mid 𝑿] = \mathop{\mathrm{cov}}\nolimits _ {\theta}(\widetilde{\theta}, S _ {n}(\theta) \mid 𝑿)$ since $𝔼 _ {\theta}[S _ {n}(\theta) \mid 𝑿] = 𝟎$. Positive semidefiniteness of $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta} - \theta - ℐ^{-1}S _ {n}(\theta) \mid 𝑿] = \mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta} \mid 𝑿] - ℐ^{-1} \ge 𝟎$ then yields $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta} \mid 𝑿] \ge ℐ^{-1} = \mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{2}(𝑿'𝑿)^{-1},\thinspace \frac{2\sigma^{4}}{n}\bigr)$, with equality iff $\widetilde{\theta} - \theta = ℐ^{-1}S _ {n}(\theta)$ almost surely. The book's two separate bounds need no jointly unbiased estimator: if $\widetilde{\beta}$ alone is unbiased for $\beta$ on $U$, the same differentiation gives $\mathop{\mathrm{cov}}\nolimits _ {\theta}(\widetilde{\beta}, S _ {n}(\theta) \mid 𝑿) = [𝑰 _ {k}, 𝟎]$, and positive semidefiniteness of $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\beta} - [𝑰 _ {k}, 𝟎]ℐ^{-1}S _ {n}(\theta) \mid 𝑿]$ gives $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\beta} \mid 𝑿] \ge \sigma^{2}(𝑿'𝑿)^{-1}$; likewise $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\sigma}^{2} \mid 𝑿] \ge 2\sigma^{4}/n$ for any $\widetilde{\sigma}^{2}$ unbiased for $\sigma^{2}$ alone. This matters when $n = k$: then no estimator is unbiased for $\sigma^{2}$ even locally, because $u(\boldsymbol{\mu}, v) = 𝔼 _ {\boldsymbol{\mu}, v}[T(𝒀)]$ under $𝒀 \sim \mathrm{N}(\boldsymbol{\mu}, v𝑰 _ {n})$ solves the heat equation $\partial _ {v}u = \frac{1}{2}\Delta _ {\boldsymbol{\mu}}u$, which $u = v$ violates; so the joint bound is vacuous at $n = k$ while the $\beta$ bound still holds. For the OLS estimator, $\widehat{\beta} - \beta = (𝑿'𝑿)^{-1}𝑿'𝒆 = (\sigma^{-2}𝑿'𝑿)^{-1}S _ {\beta}$ is an exact linear function of $S _ {\beta}$ with $𝔼[\widehat{\beta} \mid 𝑿] = \beta$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] = \sigma^{2}(𝑿'𝑿)^{-1}$ (`Theorem 5.4`), so $\widehat{\beta}$ attains the conditional Cramér–Rao lower bound (whereas *unconditionally* for nondegenerate random $𝑿$ with $n \gt k + 1$ and $𝔼[(𝑿'𝑿)^{-1}] \lt \infty$, matrix strict convexity of $𝑨 \mapsto 𝑨^{-1}$ on symmetric positive definite matrices gives $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}] = \sigma^{2}𝔼[(𝑿'𝑿)^{-1}] \ge \sigma^{2}(𝔼[𝑿'𝑿])^{-1}$, with a nonzero but possibly singular difference unless $𝑿'𝑿$ is almost surely constant, the unconditional Cramér–Rao bound).

**Note.** The bound is the inverse of the conditional information matrix (5.20). Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 693-702; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/MarginalCramerRao.lean#L10-L99). Also: [`result_5_14_cram_r_rao_lower_beta`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3686-L3795), [`result_5_14_cram_r_rao_lower_joint`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3545-L3573), [`result_5_14_cram_r_rao_lower_sigma_sq`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3575-L3684), [`result_5_14_cram_r_rao_lower`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3457-L3543)
