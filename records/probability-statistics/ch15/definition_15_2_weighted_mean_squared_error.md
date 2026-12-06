[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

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
