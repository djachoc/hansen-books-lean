[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.2 weighted mean-squared error)

**Depends on:** none

**Statement.**
To gain some basic understanding it may be helpful to start with a stylzed example. Suppose that we have a $K \times 1$ estimator $\widehat{\theta}$ which has expectation $\theta$ and known covariance matrix $𝑽$. An alternative feasible estimator is $\widetilde{\theta}=0$. The latter may seem like a silly estimator but it captures the feature that model selection typically concerns exclusion restrictions. In this context we can compare the accuracy of the two estimators by their **weighted mean-squared error (WMSE)**. For a given weight matrix $𝑾$ define

$$
    \text { wmse }[\widehat{\theta}]=\mathop{\mathrm{tr}}\nolimits\left(𝔼\left[(\widehat{\theta}-\theta)(\widehat{\theta}-\theta)^{\prime}\right] 𝑾\right)=𝔼\left[(\widehat{\theta}-\theta)^{\prime} 𝑾(\widehat{\theta}-\theta)\right] .
$$

The calculations simplify by setting $𝑾=𝑽^{-1}$ which we do for our remaining calculations.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` terms, finite well-posedness of $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ requires $\widehat{\theta} \in L^{2}(ℙ; ℝ^{K})$ ($𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$) and a symmetric positive semidefinite weight matrix $𝑾 \in ℝ^{K \times K}$ ($𝑾 \ge 0$, with $𝑾 \gt 0$ required so $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = 0 \iff \widehat{\theta} = \theta$ $ℙ$-a.s.). Equality of the two displayed expressions follows from cyclic invariance of the trace on the rank-one product $(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}𝑾$, namely $\mathop{\mathrm{tr}}\nolimits((\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}𝑾) = (\widehat{\theta} - \theta)^{\prime}𝑾(\widehat{\theta} - \theta)$, combined with entrywise linearity of expectation over the $K^{2}$ integrable coordinates of $(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}$. Setting $𝑾 = 𝑽^{-1}$ additionally requires $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (symmetric positive definite, hence nonsingular with $(𝑽^{-1})^{\prime} = 𝑽^{-1} \gt 0$), and renders $\mathop{\mathrm{wmse}}\nolimits$ invariant under every nonsingular linear reparameterization $\theta^{\ast} = 𝑨\theta$, $\widehat{\theta}^{\ast} = 𝑨\widehat{\theta}$ ($\det 𝑨 \ne 0$) since $(\mathop{\mathrm{var}}\nolimits[\widehat{\theta}^{\ast}])^{-1} = (𝑨^{\prime})^{-1}𝑽^{-1}𝑨^{-1}$ (`hansen_2022_probabilitystatistics :: Definition (15.2 weighted mean squared error)`).

**Note.** Defines weighted mean-squared error (WMSE) for a general weight matrix $𝑾$ and sets the chapter's default normalization $𝑾=𝑽^{-1}$ when $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]=𝑽$. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 25-31; manuscript p. 871.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
