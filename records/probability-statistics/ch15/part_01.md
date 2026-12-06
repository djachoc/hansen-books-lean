[Probability and Statistics: records](../README.md) / [`ch15`](../ch15.md) / part 1 of 2

### Assumption (15.1 initial estimator)

**Depends on:** none

**Regime.** K-dimensional parameter with an unbiased initial estimator of covariance V.

**Statement.**
Throughout this chapter, assume that we have a parameter of interest $\theta \in ℝ^{K}$ and an initial estimator $\widehat{\theta}$ for $\theta$. For example, the estimator $\widehat{\theta}$ could be a vector of sample means or a MLE. Assume that $\widehat{\theta}$ is unbiased for $\theta$ and has covariance matrix $𝑽$.

**Note (addendum).** Mathematical completion: Formalize Chapter 15 on a statistical model $(\Omega, ℱ, \lbrace ℙ _ {\theta} : \theta \in ℝ^{K}\rbrace)$ with integer dimension $K \ge 1$ ($K \gt 2$ from Section 15.4 onward), a Borel-measurable initial estimator $\widehat{\theta} : \Omega \to ℝ^{K}$ satisfying $𝔼 _ {\theta}\Vert\widehat{\theta}\Vert^{2} \lt \infty$ and $𝔼 _ {\theta}[\widehat{\theta}] = \theta$ for all $\theta \in ℝ^{K}$, and covariance matrix $𝑽 = \mathop{\mathrm{var}}\nolimits _ {\theta}[\widehat{\theta}] = 𝔼 _ {\theta}[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]$ assumed symmetric positive definite ($𝑽 \gt 0$, hence nonsingular by Horn and Johnson (2012, Corollary 7.1.7) so $𝑽^{-1} \gt 0$ exists; `Definition (A.11 matrix inverse)`), since Section 15.2 onward forms $𝑽^{-1}$ in the weighted MSE, $\lambda = \theta^{\prime}𝑽^{-1}\theta$, and $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}$ (companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)`). In Sections 15.4–15.7, $𝑽$ is also treated as known and free of $\theta$ so that the Stein-Rule estimators are feasible statistics (cf. Tsybakov (2009, Section 3.4) Model 1 and Model 2). Finally, note that the motivating example of an MLE is unbiased in finite samples only in special models (such as the normal location model $\bar{X} _ {n} \sim \mathrm{N}(\theta, n^{-1}\boldsymbol{\Sigma}){}$); in general parametric models an MLE is only asymptotically unbiased (`Result (10.13 classical MLE normal approximation)`).

**Note.** Section 15.1 Introduction. Source passage: Ch_15/Ch_15.md, lines 9-9; manuscript p. 305.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L141-L151)

---

### Definition (15.2 weighted mean squared error)

**Depends on:** Assumption (15.1 initial estimator)

**Statement.**
For a scalar estimator $\widetilde{\theta}$ of a parameter $\theta$ a common measure of efficiency is mean squared error

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]=𝔼\left[(\widetilde{\theta}-\theta)^{2}\right] .
$$

For vector-valued $(K \times 1)$ estimators $\widetilde{\theta}$ there is not a simple extension. Unweighted mean squared error is

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] & =\sum _ {j=1}^{K} 𝔼\left[\left(\widehat{\theta} _ {j}-\theta _ {j}\right)^{2}\right] \cr
    & =𝔼\left[(\widetilde{\theta}-\theta)^{\prime}(\widetilde{\theta}-\theta)\right] .
    \end{aligned}
$$

This is generally unsatisfactory as it is not invariant to re-scalings of individual parameters. It is therefore useful to define weighted **mean squared error (MSE)**

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]=𝔼\left[(\tilde{\theta}-\theta)^{\prime} 𝑾(\widetilde{\theta}-\theta)\right]
$$

where $𝑾$ is a weight matrix.

A particularly convenient choice for the weight matrix is $𝑾=𝑽^{-1}$ where $𝑽$ is the covariance matrix for the initial estimator $\widehat{\theta}$. By setting the weight matrix equal to this choice the weighted MSE is invariant to linear rotations of the parameters. This MSE is

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]=𝔼\left[(\widetilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\widetilde{\theta}-\theta)\right] .
$$

For simplicity we focus on this definition in this chapter.

**Note (printed slip).** In the display for the unweighted mean squared error the summand is printed with a hat, $\left(\widehat{\theta} _ {j}-\theta _ {j}\right)^{2}$, while the left side and the second line of the same display are written for $\widetilde{\theta}$. Read $\left(\widetilde{\theta} _ {j}-\theta _ {j}\right)^{2}$; the hat denotes the initial estimator throughout the chapter.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` terms, finite nondegenerate weighted MSE for a Borel-measurable estimator $\widetilde{\theta} : \Omega \to ℝ^{K}$ requires $𝔼\Vert\widetilde{\theta}\Vert^{2} \lt \infty$ (`Definition 6.10` for $K = 1$), $𝑾 \in ℝ^{K \times K}$ symmetric positive semidefinite ($𝑾 \ge 0$, so $0 \le (\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta) \le \lambda _ {\max}(𝑾)\Vert\widetilde{\theta} - \theta\Vert^{2}$ by Horn and Johnson (2012, Theorem 4.2.2), with $𝑾 \gt 0$ required so $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = 0 \iff \widetilde{\theta} = \theta$ almost surely by Horn and Johnson (2012, Observation 7.1.6) and Horn and Johnson (2012, Corollary 7.1.7)), and $𝑽 \gt 0$ so $𝑽^{-1} \gt 0$ exists (`Definition (A.11 matrix inverse)`). Moreover, setting $𝑾 = 𝑽^{-1}$ yields invariance not merely under orthogonal rotations $𝑸^{\prime}𝑸 = 𝑰 _ {K}$ (under which unweighted MSE with $𝑾 = 𝑰 _ {K}$ is already invariant), but under every nonsingular linear reparameterization $\theta^{\ast} = 𝑨\theta$, $\widehat{\theta}^{\ast} = 𝑨\widehat{\theta}$, $\widetilde{\theta}^{\ast} = 𝑨\widetilde{\theta}$ ($𝑨 \in \mathrm{GL} _ {K}(ℝ)$, $\det 𝑨 \ne 0$): by `Theorem 4.22`, Horn and Johnson (2012, Observation 7.1.8), and `Result (A.11 matrix inverse properties)`, $𝑽^{\ast} = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}^{\ast}] = 𝑨𝑽𝑨^{\prime} \gt 0$ has inverse $(𝑽^{\ast})^{-1} = (𝑨^{\prime})^{-1}𝑽^{-1}𝑨^{-1}$, giving $(\widetilde{\theta}^{\ast} - \theta^{\ast})^{\prime}(𝑽^{\ast})^{-1}(\widetilde{\theta}^{\ast} - \theta^{\ast}) = (\widetilde{\theta} - \theta)^{\prime}𝑨^{\prime}(𝑨^{\prime})^{-1}𝑽^{-1}𝑨^{-1}𝑨(\widetilde{\theta} - \theta) = (\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta)$ (companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)`).

**Note.** Section 15.2 Mean Squared Error. Source passage: Ch_15/Ch_15.md, lines 17-46; manuscript p. 305-306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (15.2 weighted bias-variance decomposition)

**Depends on:** Definition (15.2 weighted mean squared error)

**Regime.** Vector estimator with bias and covariance, weighted by the inverse covariance of the initial estimator.

**Delivers.** A decomposition of weighted MSE into squared weighted bias and a covariance trace.

**Statement.**
We can write the MSE as

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left((\tilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\tilde{\theta}-\theta)\right)\right] \cr
    & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1}(\tilde{\theta}-\theta)(\tilde{\theta}-\theta)^{\prime}\right)\right] \cr
    & =\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝔼\left[(\tilde{\theta}-\theta)(\tilde{\theta}-\theta)^{\prime}\right]\right) \cr
    & =\mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]^{\prime} 𝑽^{-1} \mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]\right) .
    \end{aligned}
$$

**Proof.**
The first equality uses the fact that a scalar is a 1 × 1 matrix and thus equals the trace of that matrix. The second equality uses the property $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)$. The third equality uses the fact that the trace is a linear operator, so we can exchange expectation with the trace. (For more information on the trace operator see Appendix A.11.) The final line sets bias $[\widetilde{\theta}]=𝔼[\widetilde{\theta}-\theta]$.

**Note (addendum).** Mathematical completion: Requires $𝔼\Vert\widetilde{\theta}\Vert^{2} \lt \infty$ and $𝑽 \gt 0$ (the identical trace algebra holds for any symmetric weight matrix $𝑾 \ge 0$, generalizing scalar `Theorem 6.5`; companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)`). Since $2\vert(\widetilde{\theta} _ {j} - \theta _ {j})(\widetilde{\theta} _ {k} - \theta _ {k})\vert \le \Vert\widetilde{\theta} - \theta\Vert^{2} \le 2\Vert\widetilde{\theta}\Vert^{2} + 2\Vert\theta\Vert^{2} \in L^{1}$, every entry of $(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime}$ is integrable, so $𝔼[\mathop{\mathrm{tr}}\nolimits(𝑽^{-1}(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime})] = \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}𝔼[(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime}])$ holds by finite-sum linearity of expectation (`Theorem A.17`; Bass (2024, Theorem 7.4)). For the omitted final step, set $m = 𝔼[\widetilde{\theta}]$ and $b = m - \theta = \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]$, write $\widetilde{\theta} - \theta = (\widetilde{\theta} - m) + b$, and expand the outer product: since $𝔼[\widetilde{\theta} - m] = 0$, the cross terms $𝔼[\widetilde{\theta} - m]b^{\prime}$ and $b𝔼[\widetilde{\theta} - m]^{\prime}$ vanish, giving $𝔼[(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime}] = \mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] + bb^{\prime}$. Linearity and cyclic invariance of trace (`Result (A.11 cyclic property of trace)`) then yield $\mathop{\mathrm{tr}}\nolimits(𝑽^{-1}(\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] + bb^{\prime})) = \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]) + \mathop{\mathrm{tr}}\nolimits(b^{\prime}𝑽^{-1}b) = b^{\prime}𝑽^{-1}b + \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}])$.

**Note.** The display gives the algebra. The next paragraph explains the trace equalities and specifies the bias. Section 15.2 Mean Squared Error. Source passage: Ch_15/Ch_15.md, lines 48-57; proof lines 59-59; manuscript p. 306.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L265-L279). Also: [`result_15_2_weighted_bias_variance_weight`](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L176-L263)

---

### Theorem 15.1

**Depends on:** Assumption (15.1 initial estimator), Definition (15.2 weighted mean squared error), Result (15.2 weighted bias-variance decomposition)

**Regime.** K-dimensional unbiased initial estimator with covariance V, under inverse-covariance weighting.

**Delivers.** Weighted MSE of the initial estimator equals K.

**Statement.**
**Theorem 15.1** mse $[\widehat{\theta}]=K$.

**Proof.**
Now consider the MSE of the initial estimator $\widehat{\theta}$ which is assumed to be unbiased and has variance $𝑽$. We find that its weighted MSE is mse $[\widehat{\theta}]=\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\widehat{\theta}]\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝑽\right)=K$.

**Note (addendum).** Mathematical completion: Requires $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, and $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (`Assumption (15.1 initial estimator)`). By unbiasedness, $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] = 𝔼[\widehat{\theta}] - \theta = 0$, so the quadratic bias term in `Result (15.2 weighted bias-variance decomposition)` vanishes and `Definition (A.11 matrix inverse)` gives $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] = \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}𝑽) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$ (companion `hansen_2022_econometrics :: Result (28.2 WMSE under exclusion restriction)`). In the normal location model $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$, this constant risk $K$ also equals the exact minimax risk $\inf _ {\check{\theta}}\sup _ {\theta \in ℝ^{K}}\mathop{\mathrm{mse}}\nolimits[\check{\theta}] = K$ over $ℝ^{K}$ (Lehmann and Casella (1998, Theorem 5.3.4)).

**Note.** The paragraph immediately before the theorem evaluates the trace at the covariance of the initial estimator. Section 15.2 Mean Squared Error. Source passage: Ch_15/Ch_15.md, lines 63-63; proof lines 61-61; manuscript p. 306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L283-L297)

---

### Definition (15.3 fixed-weight shrinkage estimator)

**Depends on:** Assumption (15.1 initial estimator)

**Statement.**
We focus on shrinkage estimators which shrink the initial estimator towards the zero vector. The simplest shrinkage estimator takes the form $\widetilde{\theta}=(1-w) \widehat{\theta}$ for some shrinkage weight $w \in[0,1]$. Setting $w=0$ we obtain $\widetilde{\theta}=\widehat{\theta}$ (no shrinkage) and setting $w=1$ we obtain $\widetilde{\theta}=0$ (full shrinkage).

**Note.** Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 69-69; manuscript p. 306.

---

### Result (15.3 fixed-weight shrinkage risk)

**Depends on:** Definition (15.3 fixed-weight shrinkage estimator), Result (15.2 weighted bias-variance decomposition)

**Regime.** Unbiased initial estimator with covariance V and fixed shrinkage weight between zero and one.

**Delivers.** Weighted MSE as a quadratic function of the shrinkage weight.

**Statement.**
Its MSE equals

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] & =\mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]^{\prime} 𝑽^{-1} \mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]\right) \cr
    & =w \theta^{\prime} 𝑽^{-1} w \theta+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝑽(1-w)^{2}\right) \cr
    & =w^{2} \theta^{\prime} 𝑽^{-1} \theta+(1-w)^{2} \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\right) \cr
    & =w^{2} \lambda+(1-w)^{2} K \qquad (15.3)
    \end{aligned}
$$

where $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Proof.**
It is straightforward to calculate the MSE of this estimator. Recall that $\widehat{\theta} \sim(\theta, 𝑽)$. The shrinkage estimator $\widetilde{\theta}$ has bias

$$
    \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]=𝔼[\widetilde{\theta}]-\theta=𝔼[(1-w) \widehat{\theta}]-\theta=-w \theta, \qquad (15.1)
$$

and variance

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]=\mathop{\mathrm{var}}\nolimits[(1-w) \widehat{\theta}]=(1-w)^{2} 𝑽 . \qquad (15.2)
$$

**Note (addendum).** Mathematical completion: Requires $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (so $𝑽^{-1} \gt 0$ exists and $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$, with $\lambda = 0 \iff \theta = 0$ by Horn and Johnson (2012, Observation 7.1.6)), and deterministic scalar $w \in ℝ$ (companion `hansen_2022_econometrics :: Result (28.19 bias variance and WMSE of linear shrinkage estimator)`). Here (15.1) follows from $𝔼[(1 - w)\widehat{\theta}] - \theta = (1 - w)\theta - \theta = -w\theta$, (15.2) follows from `Theorem 4.22` applied to $((1 - w)𝑰 _ {K})\widehat{\theta}$, and in the second line of the MSE display substituting $\mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}] = -w\theta$ cancels both minus signs simultaneously since $(-w\theta)^{\prime}𝑽^{-1}(-w\theta) = w^{2}\theta^{\prime}𝑽^{-1}\theta = w^{2}\lambda$. The quadratic formula (15.3) holds identically for every $w \in ℝ$, not only $w \in [0, 1]$ (compare Tikhonov / ridge shrinkage in `hansen_2022_econometrics :: Definition (29.5 ridge regression estimator)`).

**Note.** The book first computes the bias and variance. The display in the statement substitutes both into the MSE decomposition. Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 82-93; proof lines 70-80; manuscript p. 306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L301-L333)

---

### Theorem 15.2

**Depends on:** Definition (15.3 fixed-weight shrinkage estimator), Result (15.3 fixed-weight shrinkage risk), Theorem 15.1

**Regime.** Unbiased initial estimator with covariance V and fixed shrinkage weight between zero and one.

**Delivers.** The MSE-improving weight interval, the minimizing weight and its attained MSE.

**Statement.**
**Theorem 15.2** If $\widehat{\theta} \sim(\theta, 𝑽)$ and $\widetilde{\theta}=(1-w) \widehat{\theta}$ then

1. $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$ if $0\lt w\lt2 K /(K+\lambda)$.
2. mse $[\widetilde{\theta}]$ is minimized by the shrinkage weight $w _ {0}=K /(K+\lambda)$.
3. The minimized MSE is mse $[\tilde{\theta}]=K \lambda /(K+\lambda)$.

**Proof.**
Its MSE equals

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] & =\mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]^{\prime} 𝑽^{-1} \mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]\right) \cr
    & =w \theta^{\prime} 𝑽^{-1} w \theta+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝑽(1-w)^{2}\right) \cr
    & =w^{2} \theta^{\prime} 𝑽^{-1} \theta+(1-w)^{2} \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\right) \cr
    & =w^{2} \lambda+(1-w)^{2} K \qquad (15.3)
    \end{aligned}
$$

where $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Note (addendum).** Mathematical completion (omitted proof of parts 1–3): The printed proof stops at (15.3) without deriving parts 1–3, and requires $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $𝑽 \gt 0$ so $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$ and $K + \lambda \ge K \ge 1 \gt 0$ (companion `hansen_2022_econometrics :: Theorem 28.11`; compare the constant-weight linear oracle (3.67) in Tsybakov (2009, Section 3.5)). Combining (15.3) with `Theorem 15.1` ($\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] = K$): (1) Over $w \in ℝ$, $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] - \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] = w^{2}\lambda + (1 - w)^{2}K - K = w((K + \lambda)w - 2K) \lt 0$ if and only if $0 \lt w \lt 2K/(K + \lambda)$. Note that when $0 \le \lambda \lt K$, the upper endpoint $2K/(K + \lambda)$ exceeds ${1}$, so if $w$ is restricted to $[0, 1]$ as in `Definition (15.3 fixed-weight shrinkage estimator)`, the MSE-improving set within $[0, 1]$ is $(0, 1]$ for $\lambda \lt K$ and $(0, 2K/(K + \lambda))$ for $\lambda \ge K$. (2) Completing the square gives $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = (K + \lambda)(w - w _ {0})^{2} + K\lambda/(K + \lambda)$ where $w _ {0} = K/(K + \lambda) \in (0, 1]$; since $K + \lambda \gt 0$, $w _ {0}$ is the unique global minimizer both on $ℝ$ and on $[0, 1]$. (3) Evaluating at $w = w _ {0}$ yields the infeasible linear-oracle MSE $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = K\lambda/(K + \lambda) \lt K$.

**Note.** The source deduces the three parts from the preceding risk calculation. The proof range includes that calculation and its definition of λ. Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 96-100; proof lines 82-93; manuscript p. 306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L396-L414). Also: [`theorem_15_2_part1_iff`](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L416-L451), [`theorem_15_2_part2_unique`](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L453-L476)

---

### Definition (15.3 plug-in shrinkage weight)

**Depends on:** Assumption (15.1 initial estimator), Definition (15.3 fixed-weight shrinkage estimator)

**Statement.**
Let’s consider a feasible version of the shrinkage estimator. A plug-in estimator for $\lambda$ is $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}$. This is biased for $\lambda$ as it has expectation $\lambda+K$. An unbiased estimator is $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}-K$. If this is plugged into the formula for the optimal weight we obtain

$$
    \widehat{w}=\frac{K}{K+\widehat{\lambda}}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (15.4)
$$

**Note (addendum).** Mathematical completion: (1) Assuming $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (normality is not required), the asserted expectation $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}] = \lambda + K$ follows by writing $\widehat{\theta} = \theta + (\widehat{\theta} - \theta)$ with $𝔼[\widehat{\theta} - \theta] = 0$: expanding gives $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}] = \theta^{\prime}𝑽^{-1}\theta + \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]) = \lambda + \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = \lambda + K$ (`Result (15.2 weighted bias-variance decomposition)` at $\theta = 0$). (2) Consecutive sentences reuse the symbol $\widehat{\lambda}$ first for the biased statistic $\widehat{\lambda} _ {\mathrm{plug}} := \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}$ and then for the unbiased statistic $\widehat{\lambda} _ {\mathrm{unb}} := \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} - K$ (companion `hansen_2022_econometrics :: Definition (28.19 Stein-Rule estimator)`); equation (15.4) substitutes $\widehat{\lambda} _ {\mathrm{unb}}$, requires $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt 0$ (which holds almost surely when $\widehat{\theta}$ has a density on $ℝ^{K}$), and yields $\widehat{w} \gt 1$ whenever $\widehat{\lambda} _ {\mathrm{unb}} \lt 0 \iff \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K$.

**Note.** Section 15.3 defines λ = θ′V⁻¹θ immediately after (15.3). The optimal weight used in the substitution appears in part 2 of Theorem 15.2. Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 106-110; manuscript p. 307.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (15.3 Stein-Rule estimators)

**Depends on:** Definition (15.3 plug-in shrinkage weight)

**Statement.**
Replacing the numerator $K$ with a free parameter $c$ (which we call the **shrinkage coefficient**) we obtain a feasible shrinkage estimator

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.5)
$$

This class of estimators are known as **Stein-Rule estimators**.

**Note (addendum).** Mathematical completion: Requires $𝑽 \gt 0$ and $\widehat{\theta} \ne 0$ so that $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt 0$ (Horn and Johnson (2012, Observation 7.1.6)); whenever $\widehat{\theta}$ has an absolutely continuous law on $ℝ^{K}$ (in particular under $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, `Theorem 5.11`), $ℙ[\widehat{\theta} = 0] = 0$, so (15.5) is defined almost everywhere and in total-function formalizations may be set to ${0}$ at $\widehat{\theta} = 0$ without affecting Borel measurability or any moment (Stein (1956); James and Stein (1961); Tsybakov (2009, Section 3.4.1); companion `hansen_2022_econometrics :: Definition (28.19 Stein-Rule estimator)`). Shrinking towards a non-zero prior target $\theta _ {0} \in ℝ^{K}$ replaces $\widehat{\theta}$ by $\widehat{\theta} - \theta _ {0}$ in the shrinkage term, and shrinking towards linear restrictions $𝑹^{\prime}\theta = 𝒓$ is developed in `hansen_2022_econometrics :: Definition (28.23 restricted James-Stein shrinkage estimator)`.

**Note.** Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 112-118; manuscript p. 307.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (4) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Theorem 15.3

**Depends on:** Definition (15.3 Stein-Rule estimators), Theorem 15.1, Theorem 15.4

**Regime.** K > 2 and a normal initial estimator with mean θ and covariance V, using the Stein-Rule estimator with coefficient c.

**Delivers.** An exact MSE formula, the range for strict uniform improvement and the optimal coefficient K−2.

**Statement.**
**Theorem 15.3** Assume $K\gt2$. For $\widetilde{\theta}$ defined in (15.5) and $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$

1. $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]=\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]-c(2(K-2)-c) J _ {K}$ where

$$
    J _ {K}=𝔼\left[\frac{1}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right]\gt0 .
$$

2. $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$ if $0\lt c\lt2(K-2)$.
3. mse $[\widetilde{\theta}]$ is minimized by $c=K-2$ and equals mse $[\widetilde{\theta}]=K-(K-2)^{2} J _ {K}$.

**Referenced equations:**

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.5)
$$

**Proof.**
**Proof of Theorem 15.3.1** Using the definition of $\widetilde{\theta}$ and expanding the quadratic

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] & =𝔼\left[(\tilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\tilde{\theta}-\theta)\right] \cr
    & =𝔼\left[\left(\widehat{\theta}-\theta-\widehat{\theta} \frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right)^{\prime} 𝑽^{-1}\left(\widehat{\theta}-\theta-\widehat{\theta} \frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right)\right] \cr
    & =𝔼\left[(\widehat{\theta}-\theta)^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right]+c^{2} 𝔼\left[\frac{1}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right]-2 c 𝔼\left[\frac{\widehat{\theta}^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right] . \qquad (15.9)
    \end{aligned}
$$

Take the first term in (15.9). It equals mse $[\widehat{\theta}]=K$. Take the second term in (15.9). It is $c^{2} J _ {K}$. Now take the third term. It equals $-2 c$ multiplied by $𝔼\left[g(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right]$ where we define $g(x)=x\left(x^{\prime} 𝑽^{-1} x\right)^{-1}$. Using the rules of matrix differentiation

$$
    \mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(x)^{\prime}\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\left(x^{\prime} 𝑽^{-1} x\right)^{-1}-2 𝑽^{-1} x x^{\prime}\left(x^{\prime} 𝑽^{-1} x\right)^{-2}\right)=\frac{K-2}{x^{\prime} 𝑽^{-1} x} . \qquad (15.10)
$$

Applying Stein’s Lemma we find

$$
    \begin{aligned}
    𝔼\left[g(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right] & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(\widehat{\theta})^{\prime}\right)\right] \cr
    & =𝔼\left[\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right] \cr
    & =(K-2) J _ {K} .
    \end{aligned}
$$

The second line is (15.10) and the final line uses the definition of $J _ {K}$. We have shown that the third term in (15.9) is $-2 c(K-2) J _ {K}$. Summing the three terms we find that (15.9) equals

$$
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}]=\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]+c^{2} J _ {K}-2 c(K-2) J _ {K}=\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]-c(2(K-2)-c) J _ {K}
$$

which is part 1 of the theorem. $\blacksquare$

Part 2 follows from part 1, the fact mse $[\widehat{\theta}]=K$, and $J _ {K}\gt0$.

The Stein Rule estimator depends on the choice of shrinkage parameter $c$. Part 3 shows that the MSE-minimizing choice is $c=K-2$. This follows from part 1 and minimizing over $c$.

**Note (addendum).** Mathematical completion: Making the proof of James and Stein (1961) (cf. Stein (1956); Tsybakov (2009, Lemma 3.7), Tsybakov (2009, Lemma 3.8), and Tsybakov (2009, Theorem 3.3); companion `hansen_2022_econometrics :: Theorem 28.12`) completely rigorous under $𝑽 \gt 0$ requires four steps: (1) *Finiteness of* $J _ {K}$*, sharpness of* $K \gt 2$*, and integrability in (15.9)*: Using the symmetric square root $𝑽^{1/2} \gt 0$ (Horn and Johnson (2012, Theorem 7.2.6)), set $Z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$, `Theorem 5.15`) and $Q _ {K} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = \Vert Z\Vert^{2} \sim \chi^{2} _ {K}(\lambda)$ ($\lambda = \Vert\mu\Vert^{2}$, `Theorem 5.23`). Because the Gaussian density of $Z$ is bounded and strictly positive at ${0}$, in spherical coordinates ($dz = r^{K-1}\thinspace d\sigma\thinspace dr$) $J _ {K} = 𝔼[\Vert Z\Vert^{-2}]$ is finite if and only if $\int _ {0}^{1} r^{K-3}\thinspace dr \lt \infty$, i.e. $K \gt 2$ (Tsybakov (2009, Lemma 3.7) gives only the direction $K \gt 2 \Rightarrow J _ {K} \lt \infty$; for $K \in \lbrace1, 2\rbrace$ and $c \ne 0$, $J _ {K} = +\infty$ and $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = +\infty$, while $\widehat{\theta}$ is admissible for $K \in \lbrace1, 2\rbrace$ by Stein (1956) and Lehmann and Casella (1998, Theorem 5.3.6); for $K \gt 2$, `Theorem 15.5` gives $0 \lt J _ {K} \le 1/(K - 2) \lt \infty$). By `Theorem 4.11` (Cauchy–Schwarz), $𝔼[\vert\widehat{\theta}^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)\vert/Q _ {K}] \le 𝔼[\Vert Z\Vert^{-1}\Vert Z - \mu\Vert] \le (J _ {K}K)^{1/2} \lt \infty$, justifying linearity of expectation (`Theorem A.17`; Bass (2024, Theorem 7.4)) in (15.9). (2) *Justifying Stein's Lemma (`Theorem 15.4`) despite the pole of* $g(x) = x(x^{\prime}𝑽^{-1}x)^{-1}$ *at* $x = 0$: Although for $K \ge 3$ almost every coordinate line in $ℝ^{K}$ misses ${\lbrace0\rbrace}$, smooth regularization bypasses weak-derivative checks at the pole directly: for ${\epsilon \gt 0}$, define $g _ {\epsilon}(x) = x(x^{\prime}𝑽^{-1}x + \epsilon)^{-1} \in C^{\infty}(ℝ^{K})$. Because $g _ {\epsilon}$ and its Jacobian $\frac{\partial}{\partial x}g _ {\epsilon}(x)^{\prime} = (x^{\prime}𝑽^{-1}x + \epsilon)^{-1}𝑰 _ {K} - 2(x^{\prime}𝑽^{-1}x + \epsilon)^{-2}𝑽^{-1}xx^{\prime}$ (`Definition A.14`, `Theorem A.10`) are bounded on $ℝ^{K}$, `Theorem 15.4` applies to $g _ {\epsilon}$: $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)/(Q _ {K} + \epsilon)] = 𝔼[(K(Q _ {K} + \epsilon) - 2Q _ {K})/(Q _ {K} + \epsilon)^{2}]$. Since the left integrand is dominated by $\Vert Z\Vert^{-1}\Vert Z - \mu\Vert \in L^{1}$ and the right by $(K + 2)/Q _ {K} \in L^{1}$ for $K \gt 2$, the Dominated Convergence Theorem (`Theorem A.26`; Bass (2024, Theorem 7.9)) as ${\epsilon \downarrow 0}$ yields $𝔼[g(\widehat{\theta})^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)] = (K - 2)J _ {K}$. (3) *Trace, optimization, and Cramér–Rao reconciliation*: In (15.10), `Result (A.11 cyclic property of trace)` gives $\mathop{\mathrm{tr}}\nolimits(𝑽^{-1}xx^{\prime}) = x^{\prime}𝑽^{-1}x$ so $K/(x^{\prime}𝑽^{-1}x) - 2/(x^{\prime}𝑽^{-1}x) = (K - 2)/(x^{\prime}𝑽^{-1}x)$; in parts 2–3, $c(2(K - 2) - c) = (K - 2)^{2} - (c - (K - 2))^{2}$ is strictly positive iff $0 \lt c \lt 2(K - 2)$ and uniquely maximized at $c = K - 2$ since $J _ {K} \gt 0$, establishing inadmissibility of $\widehat{\theta}$ on $ℝ^{K}$ (Tsybakov (2009, Definition 3.2)) without conflicting with `Theorem 10.6` (`Definition 10.9`), which restricts to unbiased estimators. (4) *General weight matrix* $𝑾 \gt 0$: Under quadratic loss $(\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta)$, applying `Theorem 15.4` and Horn and Johnson (2012, Theorem 4.2.2) ($z^{\prime}𝑽^{1/2}𝑾𝑽^{1/2}z \le \lambda _ {\max}(𝑽𝑾)\Vert z\Vert^{2}$) shows $\widetilde{\theta}$ uniformly dominates $\widehat{\theta}$ whenever $d _ {\mathrm{eff}}(𝑽𝑾) := \mathop{\mathrm{tr}}\nolimits(𝑽𝑾)/\lambda _ {\max}(𝑽𝑾) \gt 2$ and $0 \lt c \lt 2(d _ {\mathrm{eff}}(𝑽𝑾) - 2)$ (Bock (1975, Theorem 2); `hansen_2022_econometrics :: Theorem 28.12`).

**Note.** The book prints the argument in two places. Section 15.9 proves part 1 under the run-in label “Proof of Theorem 15.3.1”. Parts 2 and 3 are each deduced from part 1 in one sentence of the commentary that follows the statement in Section 15.4; those two passages are placed here after the proof of part 1, on which they rest, although the book prints them first. Part 1 defines J_K as the expected reciprocal quadratic form. Section 15.6 explains that the comparison includes biased estimators, while the Cramér-Rao variance comparison discussed there assumes unbiasedness. Section 15.4 James-Stein Shrinkage Estimator. Source passage: Ch_15/Ch_15.md, lines 126-135; proof lines 266-298, 142-142, 144-144; manuscript p. 307.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (5) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (6) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (7) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018) (8) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L482-L575). Also: [`theorem_15_3_part2_iff`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L577-L602), [`theorem_15_3_part3_unique`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L604-L621), [`theorem_15_3_invQuad_not_integrable_of_le_two`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L623-L665), [`theorem_15_3_wloss_not_integrable_of_le_two`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L667-L737)

---

### Definition (15.4 James-Stein estimator)

**Depends on:** Definition (15.3 Stein-Rule estimators)

**Statement.**
This leads to the explicit feasible estimator

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.6)
$$

This is called the **James-Stein estimator**.

In practice $𝑽$ is unknown so we substitute an estimator $\widehat{𝑽}$. This leads to

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \widehat{𝑽}^{-1} \widehat{\theta}}\right) \widehat{\theta} .
$$

The substitution of $\widehat{𝑽}$ for $𝑽$ can be justified by finite sample or asymptotic arguments but we do not do so here.

**Note (addendum).** Mathematical completion: Well-posedness of the feasible plug-in estimator requires $\widehat{𝑽} \gt 0$ ($ℙ$-a.s. or w.p.a. 1) and $\widehat{\theta} \ne 0$. The omitted finite-sample and asymptotic justifications for substituting $\widehat{𝑽}$ take two concrete forms (companion `hansen_2022_econometrics :: Definition (28.20 James-Stein estimator)`): (1) *Exact finite-sample case* (James and Stein (1961); Lehmann and Casella (1998, Section 5.5)): Suppose $\widehat{\theta} \sim \mathrm{N}(\theta, \sigma^{2}𝑽 _ {0})$ with known $𝑽 _ {0} \gt 0$, $K \gt 2$, and an independent scalar variance estimator $S^{2}$ satisfying $mS^{2}/\sigma^{2} \sim \chi^{2} _ {m}$ ($m \ge 1$, e.g. $m = n - 1$ in `Theorem 6.12`), so $\widehat{𝑽} = S^{2}𝑽 _ {0}$. For $\widetilde{\theta} _ {a} = (1 - aS^{2}/(\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta}))\widehat{\theta}$, conditioning on $\widehat{\theta}$ (`Theorem 4.13`) with $𝔼[S^{2}] = \sigma^{2}$ and $𝔼[S^{4}] = \sigma^{4}(m + 2)/m$ (`Result (3.16 chi-square moments)`) and applying `Theorem 15.3` gives $\sigma^{-2}𝔼[(\widetilde{\theta} _ {a} - \theta)^{\prime}𝑽 _ {0}^{-1}(\widetilde{\theta} _ {a} - \theta)] = K - a(2(K - 2) - \frac{m + 2}{m}a)J _ {K}$, where $J _ {K} = 𝔼[\sigma^{2}/(\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta})]$. Thus the exact MSE-minimizing constant is $a _ {\mathrm{opt}} = \frac{m}{m + 2}(K - 2)$, while the unadjusted plug-in constant $a = K - 2$ still strictly dominates $\widehat{\theta}$ for all $\theta$ whenever $m \gt 2$ (since $0 \lt K - 2 \lt \frac{2m}{m + 2}(K - 2) \iff m \gt 2$). (2) *Asymptotic local-to-zero (Pitman drift) case* (Hansen (2016, Theorem 1)): Under $\theta _ {n} = h/\sqrt{n}$, $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Omega})$ with $\boldsymbol{\Omega} \gt 0$, and $n\widehat{𝑽} _ {n} \xrightarrow{p} \boldsymbol{\Omega}$, we have $\sqrt{n}\widehat{\theta} _ {n} \xrightarrow{d} Z \sim \mathrm{N}(h, \boldsymbol{\Omega})$ with $ℙ[Z = 0] = 0$, so `Theorem 8.7` and `Theorem 8.6` yield $\sqrt{n}\widetilde{\theta} _ {\mathrm{JS},n} \xrightarrow{d} (1 - (K - 2)/(Z^{\prime}\boldsymbol{\Omega}^{-1}Z))Z$ (extended to subspace restrictions and parameter blocks in `hansen_2022_econometrics :: Theorem 28.14` and `hansen_2022_econometrics :: Theorem 28.15`).

**Note.** The second passage gives the book’s implementation when V is unknown and identifies the justification it omits. Section 15.4 James-Stein Shrinkage Estimator. Source passage: Ch_15/Ch_15.md, lines 145-151, 157-163; manuscript p. 308.

**Note (references).** (1) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (4) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854)

---

[Next part](part_02.md)
