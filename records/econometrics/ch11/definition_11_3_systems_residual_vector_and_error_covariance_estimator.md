[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.3 systems residual vector and error covariance estimator)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator)

**Statement.**
The $m \times 1$ residual vector for the $i^{t h}$ observation is $\widehat{e} _ {i}=Y _ {i}-\overline{𝑿} _ {i}^{\prime} \widehat{\beta}$. The least squares estimator of the $m \times m$ error covariance matrix is

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} . \qquad (11.5)
$$

**Note (printed slip).** The observation-level residual vector is printed as $\widehat{e} _ {i}=Y _ {i}-\overline{𝑿} _ {i}^{\prime}\widehat{\beta}$; read $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}\widehat{\beta}$ since $\bar{X} _ {i}$ is $m\times\bar{k}$ and $\widehat{\beta}$ is $\bar{k}\times 1$.

**Note (addendum).** Mathematical completion: Writing $\widehat{e} _ {i} = Y _ {i} - \bar{X} _ {i}\widehat{\beta}$ (per the printed-slip correction) and stacking $\widehat{𝑬} := [\widehat{e} _ {1}, \dots, \widehat{e} _ {n}]^{\prime} \in ℝ^{n \times m}$ whose $j$-th column is $𝑴 _ {𝑿 _ {j}}𝒚 _ {(j)}$ ($𝑴 _ {𝑿 _ {j}} = 𝑰 _ {n} - 𝑿 _ {j}(𝑿 _ {j}^{\prime}𝑿 _ {j})^{-1}𝑿 _ {j}^{\prime}$), the covariance estimator $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime} = \frac{1}{n}\widehat{𝑬}^{\prime}\widehat{𝑬} \ge 0$ is always symmetric positive semidefinite for every sample realization (unlike $\text{unequal-}k _ {j}$ degrees-of-freedom-adjusted estimators $\widetilde{\sigma} _ {j\ell} = ((n - k _ {j})(n - k _ {\ell}))^{-1/2}\sum _ {i=1}^{n}\widehat{e} _ {ji}\widehat{e} _ {\ell i}$ considered in Zellner (1962), which can fail to be positive semidefinite when $k _ {j} \ne k _ {\ell}$). Moreover, since each residual column $\widehat{𝒆} _ {(j)}$ is orthogonal to $\mathop{\mathrm{col}}\nolimits(𝑿 _ {j}) \supseteq 𝒞 := \bigcap _ {\ell=1}^{m}\mathop{\mathrm{col}}\nolimits(𝑿 _ {\ell})$, $\mathop{\mathrm{dim}}\nolimits(\mathop{\mathrm{col}}\nolimits(\widehat{𝑬})) \le \min(m, n - \mathop{\mathrm{dim}}\nolimits 𝒞)$ (so $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le \min(m, n - k)$ under common regressors), and strict positive definiteness $\widehat{\Sigma} \gt 0$—required for SUR inversion in (11.18)—necessitates $n \ge m + \mathop{\mathrm{dim}}\nolimits 𝒞$ (so $n \ge m + k$ under common regressors, whereas with different regressors $n \lt m + \min _ {j}k _ {j}$ is possible: $n = m = 2$, $𝑿 _ {1} = (1, 0)'$ and $𝑿 _ {2} = (0, 1)'$ give nonzero orthogonal residual columns $\widehat{𝒆} _ {(1)} \propto (0, 1)'$ and $\widehat{𝒆} _ {(2)} \propto (1, 0)'$, so $\widehat{\Sigma} \gt 0$ a.s. for continuously distributed outcomes).

**Note.** Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 208-212; manuscript p. 310.

**Note (references).** (1) Zellner, Arnold (1962): “An efficient method of estimating seemingly unrelated regressions, and tests for aggregation bias,” *Journal of the American Statistical Association*, 57, 348-368. · [DOI 10.1080/01621459.1962.10480664](https://doi.org/10.1080/01621459.1962.10480664)
