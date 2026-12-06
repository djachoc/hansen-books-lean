[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.8 efficiency among unbiased estimators)

**Depends on:** Definition 4.1

**Statement.**
Theorem 4.4 provides a lower bound on the covariance matrix of unbiased estimators under the assumption of homoskedasticity. It says that no unbiased estimator can have a variance matrix smaller (in the positive definite sense) than $\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}$. Since the variance of the OLS estimator is exactly equal to this bound this means that no unbiased estimator has a lower variance than OLS. Consequently we describe OLS as **efficient** in the class of unbiased estimators.

**Note (addendum).** Mathematical completion: For $k \times k$ covariance matrices, the matrix inequality $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] \ge \sigma^{2}(𝑿'𝑿)^{-1}$ denotes the **Loewner partial order** (`Matrix.PosSemidef` of the difference $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - \sigma^{2}(𝑿'𝑿)^{-1} \ge 𝟎$; Horn and Johnson (2012, Definition 7.7.1)), meaning $c'\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]c \ge \sigma^{2}c'(𝑿'𝑿)^{-1}c$ simultaneously for **every** contrast $c \in ℝ^{k}$ (which implies $\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]) \ge \sigma^{2}\mathop{\mathrm{tr}}\nolimits((𝑿'𝑿)^{-1})$ and $\det(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]) \ge \sigma^{2k}\det(𝑿'𝑿)^{-1}$ by Horn and Johnson (2012, Corollary 7.7.4)).

**Note.** Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 373-373; manuscript p. 105.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
