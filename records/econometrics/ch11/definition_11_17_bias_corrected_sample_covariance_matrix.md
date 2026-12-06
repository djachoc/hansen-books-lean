[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.17 bias-corrected sample covariance matrix)

**Depends on:** none

**Statement.**
The Wishart arises as the exact distribution of a sample covariance matrix in the normal sampling model. The bias-corrected estimator of $\Sigma$ is

$$
    \widehat{\Sigma}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)\left(Y _ {i}-\bar{Y}\right)^{\prime} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 2$ so $n - 1 \ge 1$. For *any* i.i.d. (or uncorrelated, common-mean, common-covariance) random vectors $Y _ {1}, \dots, Y _ {n} \in ℝ^{m}$ ($n \ge 2$) with $𝔼\Vert Y _ {i}\Vert^{2} \lt \infty$, $\mu := 𝔼[Y _ {i}]$, and $\Sigma := \mathop{\mathrm{var}}\nolimits[Y _ {i}]$ (without requiring normality), the algebraic identity $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})(Y _ {i} - \bar{Y})^{\prime} = \sum _ {i=1}^{n}(Y _ {i} - \mu)(Y _ {i} - \mu)^{\prime} - n(\bar{Y} - \mu)(\bar{Y} - \mu)^{\prime} = 𝒀^{\prime}(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime})𝒀$ implies $𝔼[\widehat{\Sigma}] = \frac{1}{n-1}(n\Sigma - n(\frac{1}{n}\Sigma)) = \Sigma$, and $\widehat{\Sigma} \ge 0$ satisfies $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le \min(m, n - 1)$ (so $\widehat{\Sigma}^{-1}$ exists only if $n \gt m$).

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1105-1109; manuscript p. 329.
