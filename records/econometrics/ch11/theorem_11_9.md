[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.9

**Depends on:** Definition (11.14 approximate factor model and least squares estimator)

**Regime.** Centered sample (X_1, ..., X_n) in R^k minimizing the joint least squares factor criterion subject to n^{-1} sum\_{i=1}^n F_hat_i F_hat_i' = I_r with positive first r eigenvalues of Sigma_hat; no moment condition.

**Delivers.** Closed-form eigendecomposition solution Lambda_hat = H_hat D_hat^{1/2} and F_hat_i = D_hat^{-1/2} H_hat' X_i for the principal-components factor estimator.

**Statement.**
**Theorem 11.9** The least squares estimator of the factor model (11.23) under the normalization $n^{-1} \sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}=𝑰 _ {r}$ has the following solution:

1. Let $\widehat{𝑫}=\mathop{\mathrm{diag}}\nolimits\left[\widehat{d} _ {1}, \ldots, \widehat{d} _ {r}\right]$ and $\widehat{𝑯}=\left[\widehat{h} _ {1}, \ldots, \widehat{h} _ {r}\right]$ be the first $r$ eigenvalues and eigenvectors of the sample covariance matrix $\widehat{\Sigma}$.
2. $\widehat{\Lambda}=\widehat{𝑯} \widehat{𝑫}^{1 / 2}$.
3. $\widehat{F} _ {i}=\widehat{𝑫}^{-1 / 2} \widehat{𝑯}^{\prime} X _ {i}$.

**Referenced equations:**

$$
    X=\Lambda F+u \qquad (11.23)
$$

**Proof.**
We use a concentration argument to find the solution. As described in the previous section, each observation satisfies the multivariate equation $X _ {i}=\Lambda F _ {i}+u _ {i}$. For fixed $\Lambda$ this is a set of $k$ equations with $r$ unknowns $F _ {i}$. The least squares solution is $\widehat{F} _ {i}(\Lambda)=\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}$. Substituting this expression into the least squares criterion the concentrated least squares criterion for $\Lambda$ is

$$
    \begin{aligned}
    \frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\Lambda \widehat{F} _ {i}(\Lambda)\right)^{\prime}\left(X _ {i}-\Lambda \widehat{F} _ {i}(\Lambda)\right) & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\Lambda\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}\right)^{\prime}\left(X _ {i}-\Lambda\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}\right) \cr
    & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}^{\prime} X _ {i}-X _ {i}^{\prime} \Lambda\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}\right) \cr
    & =\mathop{\mathrm{tr}}\nolimits[\widehat{\Sigma}]-\mathop{\mathrm{tr}}\nolimits\left[\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} \widehat{\Sigma} \Lambda\right]
    \end{aligned}
$$

where $\widehat{\Sigma}=n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ is the sample covariance matrix. The least squares estimator $\widehat{\Lambda}$ minimizes this criterion. Let $\widehat{𝑫}$ and $\widehat{𝑯}$ be first $r$ eigenvalues and eigenvectors of $\widehat{\Sigma}$. Using the normalization $\Lambda^{\prime} \Lambda=𝑰 _ {r}$, from the extrema results of Section A.15 the minimizer of the least squares criterion is $\widehat{\Lambda}=\widehat{𝑯}$. More broadly any rotation of $\widehat{𝑯}$ is valid. Consider $\widehat{\Lambda}=\widehat{𝑯} \widehat{𝑫}^{1 / 2}$. Recall the expression for the factors $\widehat{F} _ {i}(\Lambda)=$ $\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}$. We find that the estimated factors are

$$
    \widehat{F} _ {i}=\left(\widehat{𝑫}^{1 / 2} \widehat{𝑯}^{\prime} \widehat{𝑯} \widehat{𝑫}^{1 / 2}\right)^{-1} \widehat{𝑫}^{1 / 2} \widehat{𝑯}^{\prime} X _ {i}=\widehat{𝑫}^{-1 / 2} \widehat{𝑯}^{\prime} X _ {i} .
$$

We calculate that

$$
    n^{-1} \sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}=\widehat{𝑫}^{-1 / 2} \widehat{𝑯}^{\prime} \widehat{\Sigma} \widehat{𝑯} \widehat{𝑫}^{-1 / 2 \prime}=\widehat{𝑫}^{-1 / 2} \widehat{𝑫} \widehat{𝑫}^{-1 / 2 \prime}=𝑰 _ {r}
$$

which is the desired normalization. This shows that the rotation $\widehat{\Lambda}=\widehat{𝑯} \widehat{𝑫}^{1 / 2}$ produces factor estimates satisfying this normalization.

We have proven the following result.

**Note (addendum).** Mathematical completion (rank/uniqueness hypotheses and complete Ky Fan trace proof): Assume $n \ge r \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \ge r$, so the ordered eigenvalues $\widehat{d} _ {1} \ge \dots \ge \widehat{d} _ {k} \ge 0$ of $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}$ satisfy $\widehat{d} _ {r} \gt 0$ (required for $\widehat{𝑫}^{-1/2}$ in part 3 to exist; if $\widehat{d} _ {r} = 0$, $\widehat{𝑫}$ is singular). Also note that for any $𝑮 \in O(r)$, $(\widehat{\Lambda}𝑮, 𝑮^{\prime}\widehat{F} _ {i})$ attains the identical minimum objective value $\sum _ {j=r+1}^{k}\widehat{d} _ {j}$ while still satisfying $n^{-1}\sum _ {i=1}^{n}(𝑮^{\prime}\widehat{F} _ {i})(𝑮^{\prime}\widehat{F} _ {i})^{\prime} = 𝑰 _ {r}$; parts 1–3 select the canonical representative satisfying the additional diagonal-loading normalization $\widehat{\Lambda}^{\prime}\widehat{\Lambda} = \widehat{𝑫}$ (unique up to $r$ column sign flips ${\pm 1}$ iff $\widehat{d} _ {1} \gt \dots \gt \widehat{d} _ {r} \gt \widehat{d} _ {r+1}$). *Complete global-optimality proof* (covering rank-deficient candidates $\Lambda$ without assuming $\Lambda^{\prime}\Lambda$ invertible; cf. Magnus and Neudecker (2019, Theorem 11.13) and Magnus and Neudecker (2019, Theorem 17.7)): For *any* $\Lambda \in ℝ^{k \times r}$ and $(F _ {1}, \dots, F _ {n})$ with $n^{-1}\sum _ {i=1}^{n}F _ {i}F _ {i}^{\prime} = 𝑰 _ {r}$, choose an $r$-dimensional subspace $𝒮 \supseteq \mathop{\mathrm{col}}\nolimits(\Lambda)$ spanned by $𝑼 \in ℝ^{k \times r}$ with $𝑼^{\prime}𝑼 = 𝑰 _ {r}$. Orthogonal projection onto $𝒮$ gives $\Vert X _ {i} - \Lambda F _ {i}\Vert^{2} \ge \Vert X _ {i} - 𝑼𝑼^{\prime}X _ {i}\Vert^{2} = X _ {i}^{\prime}X _ {i} - X _ {i}^{\prime}𝑼𝑼^{\prime}X _ {i}$ for each $i$, so $\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i} - \Lambda F _ {i}\Vert^{2} \ge \mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}) - \mathop{\mathrm{tr}}\nolimits(𝑼^{\prime}\widehat{\Sigma}𝑼)$. Expanding $\widehat{\Sigma} = \sum _ {j=1}^{k}\widehat{d} _ {j}\widehat{h} _ {j}\widehat{h} _ {j}^{\prime}$ (`Theorem A.3`) and setting $p _ {j} := \Vert 𝑼^{\prime}\widehat{h} _ {j}\Vert^{2} \in [0, 1]$ gives $\sum _ {j=1}^{k}p _ {j} = \mathop{\mathrm{tr}}\nolimits(𝑼^{\prime}(\sum _ {j=1}^{k}\widehat{h} _ {j}\widehat{h} _ {j}^{\prime})𝑼) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {r}) = r$ and $\mathop{\mathrm{tr}}\nolimits(𝑼^{\prime}\widehat{\Sigma}𝑼) = \sum _ {j=1}^{k}\widehat{d} _ {j}p _ {j} = \sum _ {j=1}^{r}\widehat{d} _ {j} - \sum _ {j=1}^{r}(\widehat{d} _ {j} - \widehat{d} _ {r})(1 - p _ {j}) - \sum _ {j=r+1}^{k}(\widehat{d} _ {r} - \widehat{d} _ {j})p _ {j} \le \sum _ {j=1}^{r}\widehat{d} _ {j}$ (`Result (A.15 quadratic form and trace extrema)`). Evaluating at $\widehat{\Lambda} = \widehat{𝑯}\widehat{𝑫}^{1/2}$ and $\widehat{F} _ {i} = \widehat{𝑫}^{-1/2}\widehat{𝑯}^{\prime}X _ {i}$ gives $\widehat{\Lambda}\widehat{F} _ {i} = \widehat{𝑯}\widehat{𝑯}^{\prime}X _ {i}$, achieving the lower bound $\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}) - \sum _ {j=1}^{r}\widehat{d} _ {j} = \sum _ {j=r+1}^{k}\widehat{d} _ {j}$ while satisfying $n^{-1}\sum _ {i=1}^{n}\widehat{F} _ {i}\widehat{F} _ {i}^{\prime} = 𝑰 _ {r}$.

**Note.** Section 11.14 proves Theorem 11.9 in the text immediately preceding the box by concentrating out F_i(Lambda), applying the trace-maximization result of Appendix A.15 to Sigma_hat, and verifying the normalization. In the commentary following Theorem 11.9, the scalar formula for the j-th factor score prints X without its observation subscript i (F_hat\_{ji} = d_hat_j^{-1/2} h_hat_j' X_i). In Stata, this estimator is computed with `factor, pcf factors(r)` followed by `predict`. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 971-975; proof lines 945-969; manuscript p. 325.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L2371-L3047)
