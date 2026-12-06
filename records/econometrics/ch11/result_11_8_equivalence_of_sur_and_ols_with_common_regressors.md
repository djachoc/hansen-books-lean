[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.8 equivalence of SUR and OLS with common regressors)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.3 matrix representation of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Theorem A.7

**Regime.** Deterministic sample algebra with common regressors X_j = X across equations and invertible Sigma_hat and sum\_{i=1}^n X_bar_i' X_bar_i; no moment condition.

**Delivers.** Exact finite-sample equality beta_hat_sur = beta_hat_ols when regressors are common across equations.

**Statement.**
When the regressors are common across equations $X _ {j}=X$ it turns out that the SUR estimator simplifies to least squares.

**Proof.**
To see this, recall that when regressors are common this implies that $\bar{X}=𝑰 _ {m} \otimes X^{\prime}$. Then

$$
    \begin{aligned}
    \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} & =\left(𝑰 _ {m} \otimes X _ {i}\right) \widehat{\Sigma}^{-1} \cr
    & =\widehat{\Sigma}^{-1} \otimes X _ {i} \cr
    & =\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right)\left(𝑰 _ {m} \otimes X _ {i}\right) \cr
    & =\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right) \bar{X} _ {i}^{\prime} .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {sur }} & =\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} Y _ {i}\right) \cr
    & =\left(\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right) \sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\left(\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}\right) \sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right)=\widehat{\beta} _ {\mathrm{ols}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume deterministically that $\widehat{\Sigma} \in ℝ^{m \times m}$ and $𝑿^{\prime}𝑿 = \sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \in ℝ^{k \times k}$ are nonsingular (so both $\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}$ and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)$ are nonsingular by `Theorem A.7` part 7; Magnus and Neudecker (2019, Theorem 2.1)). Each step of the proof invokes `Theorem A.7` part 2: $(𝑰 _ {m} \otimes X _ {i})\widehat{\Sigma}^{-1} = (𝑰 _ {m} \otimes X _ {i})(\widehat{\Sigma}^{-1} \otimes 1) = \widehat{\Sigma}^{-1} \otimes X _ {i} = (\widehat{\Sigma}^{-1} \otimes 𝑰 _ {k})(𝑰 _ {m} \otimes X _ {i})$, and the penultimate step uses $(𝑪𝑫)^{-1}𝑪 = 𝑫^{-1}𝑪^{-1}𝑪 = 𝑫^{-1}$ (`Result (A.6 basic properties of matrix inverses)`) with $𝑪 = \widehat{\Sigma}^{-1} \otimes 𝑰 _ {k}$ and $𝑫 = \sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i}$ (Zellner (1962)). More generally, by the necessary and sufficient invariant-subspace theorem of Zyskind (1967, Theorem 1) and Zyskind (1967, Theorem 2) (see also Kruskal (1968)), for any $\widehat{\Sigma} \gt 0$ and full-column-rank $\overline{𝑿}$, $\widehat{\beta} _ {\mathrm{sur}} = \widehat{\beta} _ {\mathrm{ols}}$ holds identically for all $𝒀 \in ℝ^{nm}$ if and only if $\mathop{\mathrm{col}}\nolimits(\overline{𝑿})$ is an $(𝑰 _ {n} \otimes \widehat{\Sigma})$-invariant subspace, i.e., $(𝑰 _ {n} \otimes \widehat{\Sigma})\overline{𝑿} = \overline{𝑿}𝑭$ for some $\bar{k} \times \bar{k}$ matrix $𝑭$—so exact finite-sample equality $\widehat{\beta} _ {\mathrm{sur}} = \widehat{\beta} _ {\mathrm{ols}}$ also holds whenever $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) = \dots = \mathop{\mathrm{col}}\nolimits(𝑿 _ {m})$ (each $𝑿 _ {j} = 𝑿𝑻 _ {j}$ for nonsingular $k \times k$ matrices $𝑻 _ {j}$).

**Note.** Section 11.8 proves the reduction immediately after stating it using the Kronecker-product factorization X_bar = I_m otimes X'. Section 11.8 Equivalence of SUR and Least Squares. Source passage: Ch_11/Ch_11.md, lines 550-550; proof lines 552-571; manuscript p. 315.

**Note (references).** (1) Kruskal, William (1968): “When are Gauss-Markov and least squares estimators identical? A coordinate-free approach,” *The Annals of Mathematical Statistics*, 39, 70-75. · [DOI 10.1214/aoms/1177698505](https://doi.org/10.1214/aoms/1177698505) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Zellner, Arnold (1962): “An efficient method of estimating seemingly unrelated regressions, and tests for aggregation bias,” *Journal of the American Statistical Association*, 57, 348-368. · [DOI 10.1080/01621459.1962.10480664](https://doi.org/10.1080/01621459.1962.10480664) (4) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4275-L4335)
