[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Definition (8.12 plug-in covariance matrix estimator)

**Depends on:** none

**Statement.**
To use the asymptotic distribution in Theorem 8.9 we need an estimator of the asymptotic covariance matrix $𝑽 _ {\beta}=𝑯^{\prime} 𝑽 𝑯$. The natural plug-in estimator is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\beta} & =\widehat{𝑯}^{\prime} \widehat{𝑽} \widehat{𝑯} \cr
    \widehat{𝑯} & =𝑯(\widehat{\theta}) \cr
    \widehat{𝑽} & =\frac{1}{n-1} \sum _ {i=1}^{n}\left(g\left(X _ {i}\right)-\widehat{\theta}\right)\left(g\left(X _ {i}\right)-\widehat{\theta}\right)^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Defining $\widehat{𝑽}$ with denominator $n - 1$ requires sample size $n \ge 2$ (replacing $(n - 1)^{-1}$ by $n^{-1}$ yields an asymptotically equivalent estimator since $n/(n - 1) \to 1$). If $𝑯(u)$ is defined only on an open neighborhood $U \subseteq ℝ^\ell$ of $\theta$, extend $𝑯$ Borel-measurably outside $U$ (e.g., by ${0}$) so $\widehat{𝑯} = 𝑯(\widehat{\theta})$ is well-defined for every $n \ge 2$, with $ℙ(\widehat{\theta} \in U) \to 1$ under `Theorem 8.9` (cf. `hansen_2022_econometrics :: Definition (7.10 plug-in derivative matrix)` and `hansen_2022_econometrics :: Definition (7.10 asymptotic covariance matrix estimator)`). For every $n \ge 2$ and every sample realization, $v^{\prime}\widehat{𝑽}v = \frac{1}{n-1}\sum _ {i=1}^n (v^{\prime}(g(X _ i) - \widehat{\theta}))^2 \ge 0$ for all $v \in ℝ^\ell$, so $\widehat{𝑽} \ge 0$ and $\widehat{𝑽} _ \beta = \widehat{𝑯}^{\prime}\widehat{𝑽}\widehat{𝑯} \ge 0$ are symmetric positive semidefinite (with $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽}) \le \min(\ell, n - 1)$ since $\sum _ {i=1}^n(g(X _ i) - \widehat{\theta}) = 0$, so nonsingularity of $\widehat{𝑽} _ \beta$ requires $n \ge k + 1$).

**Note.** The notation is specified in Theorem 8.9. The hatted θ averages g over the sample and H is the Jacobian of the transposed transformation h. Section 8.12 Covariance Matrix Estimation. Source passage: Ch_08/Ch_08.md, lines 284-292; manuscript p. 172.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
