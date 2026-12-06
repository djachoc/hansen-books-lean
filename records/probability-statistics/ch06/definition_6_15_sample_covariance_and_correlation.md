[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.15 sample covariance and correlation)

**Depends on:** Definition (6.15 multivariate sample mean), Definition (6.13 bias-corrected variance estimator)

**Statement.**
Recall that the covariances between random variables are the off-diagonal elements of the covariance matrix. Therefore an unbiased sample covariance estimator is an off-diagonal element of $\widehat{\Sigma}$.
We can write this as

$$
    s _ {X Y}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(Y _ {i}-\bar{Y} _ {n}\right) .
$$

The sample correlation between $X$ and $Y$ is

$$
    \widehat{\rho} _ {X Y}=\frac{s _ {X Y}}{s _ {X} s _ {Y}}=\frac{\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(Y _ {i}-\bar{Y} _ {n}\right)}{\sqrt{\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}} \sqrt{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y} _ {n}\right)^{2}}} .
$$

**Note (addendum).** Mathematical completion: Defining $s _ {X Y}$ requires $n \ge 2$ (with unbiasedness $𝔼[s _ {XY}] = \mathop{\mathrm{cov}}\nolimits(X, Y)$ under i.i.d. sampling of $(X _ {i}, Y _ {i}) \in ℝ^{2}$ when $𝔼[X^{2}] \lt \infty$ and $𝔼[Y^{2}] \lt \infty$, as the off-diagonal $(1, 2)$ entry of $\widehat{\Sigma}$ in `Result (6.15 properties of multivariate sample means)`). Defining $\widehat{\rho} _ {XY}$ additionally requires strictly positive sample standard deviations $s _ {X} \gt 0$ and $s _ {Y} \gt 0$ (neither sample coordinate is constant), under which cancelling $(n - 1)^{-1}$ from numerator and denominator proves equality of the two displayed expressions for $\widehat{\rho} _ {XY}$, and the finite-sum Cauchy-Schwarz inequality in $ℝ^{n}$ (Davidson (1994, Corollary 9.25)) guarantees $\widehat{\rho} _ {XY} \in [-1, 1]$ (note that as a nonlinear ratio, $\widehat{\rho} _ {XY}$ is generally biased for $\rho _ {XY}$ in finite samples when $\rho _ {XY} \notin \lbrace-1, 0, 1\rbrace$).

**Note.** The off-diagonal sample covariance comes from the bias-corrected covariance matrix in item 8 of the preceding list. Section 6.15 Multivariate Means. Source passage: Ch_06/Ch_06.md, lines 577-588; manuscript p. 141.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
