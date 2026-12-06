[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.7 SUR and iterated SUR estimators)

**Depends on:** Definition (11.3 systems residual vector and error covariance estimator), Definition (11.7 systems GLS estimator)

**Statement.**
Since $\Sigma$ is unknown it must be replaced by an estimator. Using $\widehat{\Sigma}$ from (11.5) we obtain a feasible GLS estimator.

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {sur }} & =\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} Y _ {i}\right) \cr
    & =\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \widehat{\Sigma}^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \widehat{\Sigma}^{-1}\right) 𝒀\right) . \qquad (11.18)
    \end{aligned}
$$

This is the **Seemingly Unrelated Regression (SUR)** estimator as introduced by Zellner (1962).

The estimator $\widehat{\Sigma}$ can be updated by calculating the SUR residuals $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\text {sur }}$ and the covariance matrix estimator $\widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime}$. Substituted into (11.18) we obtain an iterated SUR estimator. This can be iterated until convergence.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} . \qquad (11.5)
$$

**Note (printed slip).** In the iterated SUR update, the residual vector is printed as $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}^{\prime}\widehat{\beta} _ {\text{sur}}$; read $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}\widehat{\beta} _ {\text{sur}}$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of (11.18) requires both $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime} \gt 0$ (which requires $n \ge m + \mathop{\mathrm{dim}}\nolimits\bigcap _ {j=1}^{m}\mathop{\mathrm{col}}\nolimits(𝑿 _ {j})$, hence $n \ge m + k$ under common regressors, and linearly independent OLS residual columns across the $m$ equations) and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ (which then ensures $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i} \gt 0$); in `Mathlib` / `StatLean`, Borel-measurable total-inverse conventions define $\widehat{\beta} _ {\mathrm{sur}}$ everywhere on $\Omega$ while agreeing with (11.18) on $\lbrace\widehat{\Sigma} \gt 0\rbrace \cap \lbrace\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}\rbrace$ (whose probability approaches ${1}$ whenever $\widehat{\Sigma} \xrightarrow{p} \Sigma \gt 0$ and $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$). For iterated SUR ($\beta^{(0)} = \widehat{\beta} _ {\mathrm{ols}}$, $\Sigma^{(t)} = \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i} - \bar{X} _ {i}\beta^{(t-1)})(Y _ {i} - \bar{X} _ {i}\beta^{(t-1)})^{\prime}$, $\beta^{(t)} = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\Sigma^{(t)})^{-1}\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\Sigma^{(t)})^{-1}Y _ {i}){}$), every $\text{fixed-}T$ iterate $\beta^{(T)}$ satisfies $\sqrt{n}(\beta^{(T)} - \widehat{\beta} _ {\mathrm{gls}}) = o _ {p}(1)$ under the conditions of `Theorem 11.4`, and when $\inf _ {\beta}\det\widehat{\Sigma}(\beta) \gt 0$ each step monotonically increases the Gaussian log-likelihood (Oberhofer and Kmenta (1974, Theorem 1)).

**Note.** In Stata, the seemingly unrelated regressions estimator is implemented using the sureg command. Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 495-506; manuscript p. 314.

**Note (references).** (1) Oberhofer, Walter and Jan Kmenta (1974): “A general procedure for obtaining maximum likelihood estimates in generalized regression models,” *Econometrica*, 42, 579-590. · [DOI 10.2307/1911792](https://doi.org/10.2307/1911792) (2) Zellner, Arnold (1962): “An efficient method of estimating seemingly unrelated regressions, and tests for aggregation bias,” *Journal of the American Statistical Association*, 57, 348-368. · [DOI 10.1080/01621459.1962.10480664](https://doi.org/10.1080/01621459.1962.10480664)
