[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Assumption (15.1 initial estimator)

**Depends on:** none

**Regime.** K-dimensional parameter with an unbiased initial estimator of covariance V.

**Statement.**
Throughout this chapter, assume that we have a parameter of interest $\theta \in ℝ^{K}$ and an initial estimator $\widehat{\theta}$ for $\theta$. For example, the estimator $\widehat{\theta}$ could be a vector of sample means or a MLE. Assume that $\widehat{\theta}$ is unbiased for $\theta$ and has covariance matrix $𝑽$.

**Note (addendum).** Mathematical completion: Formalize Chapter 15 on a statistical model $(\Omega, ℱ, \lbrace ℙ _ {\theta} : \theta \in ℝ^{K}\rbrace)$ with integer dimension $K \ge 1$ ($K \gt 2$ from Section 15.4 onward), a Borel-measurable initial estimator $\widehat{\theta} : \Omega \to ℝ^{K}$ satisfying $𝔼 _ {\theta}\Vert\widehat{\theta}\Vert^{2} \lt \infty$ and $𝔼 _ {\theta}[\widehat{\theta}] = \theta$ for all $\theta \in ℝ^{K}$, and covariance matrix $𝑽 = \mathop{\mathrm{var}}\nolimits _ {\theta}[\widehat{\theta}] = 𝔼 _ {\theta}[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]$ assumed symmetric positive definite ($𝑽 \gt 0$, hence nonsingular by Horn and Johnson (2012, Corollary 7.1.7) so $𝑽^{-1} \gt 0$ exists; `Definition (A.11 matrix inverse)`), since Section 15.2 onward forms $𝑽^{-1}$ in the weighted MSE, $\lambda = \theta^{\prime}𝑽^{-1}\theta$, and $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}$ (companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)`). In Sections 15.4–15.7, $𝑽$ is also treated as known and free of $\theta$ so that the Stein-Rule estimators are feasible statistics (cf. Tsybakov (2009, Section 3.4) Model 1 and Model 2). Finally, note that the motivating example of an MLE is unbiased in finite samples only in special models (such as the normal location model $\bar{X} _ {n} \sim \mathrm{N}(\theta, n^{-1}\boldsymbol{\Sigma}){}$); in general parametric models an MLE is only asymptotically unbiased (`Result (10.13 classical MLE normal approximation)`).

**Note.** Section 15.1 Introduction. Source passage: Ch_15/Ch_15.md, lines 9-9; manuscript p. 305.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L141-L151)
