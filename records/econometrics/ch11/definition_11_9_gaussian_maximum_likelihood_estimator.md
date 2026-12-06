[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.9 Gaussian maximum likelihood estimator)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
Take the linear model under the assumption that the error is independent of the regressors and multivariate normally distributed. Thus $Y=\bar{X} \beta+e$ with $e \sim \mathrm{\nobreakspace N}(0, \Sigma)$. In this case we can consider the maximum likelihood estimator (MLE) of the coefficients.

It is convenient to reparameterize the covariance matrix in terms of its inverse $𝑺=\Sigma^{-1}$. With this reparameterization the conditional density of $Y$ given $X=x$ equals

$$
    f(y \mid x)=\frac{\mathop{\mathrm{det}}\nolimits(𝑺)^{1 / 2}}{(2 \pi)^{m / 2}} \exp \left(-\frac{1}{2}(y-x \beta)^{\prime} 𝑺(y-x \beta)\right) .
$$

The log-likelihood function for the sample is

$$
    \ell _ {n}(\beta, 𝑺)=-\frac{n m}{2} \log (2 \pi)+\frac{n}{2} \log (\mathop{\mathrm{det}}\nolimits(𝑺))-\frac{1}{2} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i} \beta\right)^{\prime} 𝑺\left(Y _ {i}-\bar{X} _ {i} \beta\right) .
$$

The maximum likelihood estimator ( $\widehat{\beta} _ {\mathrm{mle}}, \widehat{𝑺} _ {\mathrm{mle}}$ ) maximizes the log-likelihood function.

**Note (addendum).** Mathematical completion: The natural parameter domain of $\ell _ {n}(\beta, 𝑺)$ is $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$, where $𝒮 _ {++}^{m} := \lbrace 𝑺 \in ℝ^{m \times m} : 𝑺^{\prime} = 𝑺,\thinspace 𝑺 \gt 0\rbrace$ is the open cone of symmetric positive definite precision matrices, under mutually independent observations $(Y _ {i}, X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ with $e _ {i} \mid X _ {i} \sim \mathrm{N} _ {m}(0, 𝑺^{-1})$. Crucially, a global maximizer of $\ell _ {n}(\beta, 𝑺)$ over $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$ fails to exist whenever $\widehat{\Sigma}(\beta) := \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i} - \bar{X} _ {i}\beta)(Y _ {i} - \bar{X} _ {i}\beta)^{\prime}$ is singular for some $\beta \in ℝ^{\bar{k}}$ (for instance whenever $n \le \max _ {1 \le j \le m} k _ {j}$ so equation $j$ can be fit with zero residuals, or whenever $n \lt m$): if $v \in \ker\widehat{\Sigma}(\beta)$ with $\Vert v\Vert = 1$, setting $𝑺 _ {t} := 𝑰 _ {m} + tvv^{\prime} \in 𝒮 _ {++}^{m}$ yields $\ell _ {n}(\beta, 𝑺 _ {t}) = -\frac{nm}{2}\log(2\pi) + \frac{n}{2}\log(1 + t) - \frac{n}{2}\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}(\beta)) \to +\infty$ as $t \to +\infty$! Conversely, when $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ and $\inf _ {\beta \in ℝ^{\bar{k}}}\det\widehat{\Sigma}(\beta) \gt 0$ (which holds with probability ${1}$ under continuous error densities when $n \ge m + \bar{k}$, or when $n \ge m + k$ under common regressors with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; Magnus and Neudecker (2019, Theorem 15.4)), $\ell _ {n}$ is bounded above and attains its global maximum in $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$.

**Note.** In the conditional density f(y &#124; x), x denotes the m x k_bar regressor array corresponding to X_bar_i in the sample log-likelihood. Section 11.9 Maximum Likelihood Estimator. Source passage: Ch_11/Ch_11.md, lines 580-594; manuscript p. 316.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
