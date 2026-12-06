[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.3 jackknife for transformed OLS)

**Depends on:** Result (10.3 jackknife and HC3)

**Regime.** Least squares, differentiable function of the coefficient vector and the displayed mean-value approximation.

**Delivers.** Delta-method approximation to the jackknife covariance.

**Statement.**
This shows that the jackknife estimator of variance for $\widehat{\theta}$ is approximately an asymptotic delta-method estimator. While this is an asymptotic approximation, it again shows that the jackknife produces an estimator which is asymptotically similar to one produced by asymptotic methods. This is despite the fact that the jackknife estimator is calculated without reference to asymptotic theory and does not require calculation of the derivatives of $r(\beta)$.

**Referenced equations:**

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (10.4)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

**Proof.**
Third, we examine the jackknife estimator for a function $\widehat{\theta}=r(\widehat{\beta})$ of a least squares estimator. The leave-one-out estimator of $\theta$ is

$$
    \begin{aligned}
    \widehat{\theta} _ {(-i)} & =r\left(\widehat{\beta} _ {(-i)}\right) \cr
    & =r\left(\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}\right) \cr
    & \simeq \widehat{\theta}-\widehat{𝑹}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} .
    \end{aligned}
$$

The second equality is (10.4). The final approximation is obtained by a mean-value expansion, using $r(\widehat{\beta})=\widehat{\theta}$ and setting $\widehat{𝑹}=(\partial / \partial \beta) r(\widehat{\beta})^{\prime}$. This approximation holds in large samples because $\widehat{\beta} _ {(-i)}$ are uniformly consistent for $\beta$. The jackknife variance estimator for $\widehat{\theta}$ thus equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \cr
    & \simeq \frac{n-1}{n} \widehat{𝑹}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}-n \widetilde{\mu} \widetilde{\mu}^{\prime}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{𝑹} \cr
    & =\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} \widehat{𝑹} \cr
    & \simeq \widehat{𝑹}^{\prime} \widetilde{𝑽} _ {\widehat{\beta}} \widehat{𝑹}.
    \end{aligned}
$$

The final line equals a delta-method estimator for the variance of $\widehat{\theta}$ constructed with the covariance estimator (4.39).

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 jackknife for transformed OLS)`): Rigorous justification of the uniform remainder in $\widehat{\theta} _ {(-i)} \simeq \widehat{\theta} + 𝑹'(\widehat{\beta} _ {(-i)} - \widehat{\beta})$ across all $i = 1, \dots, n$ simultaneously under `Assumption 7.2` and `Assumption 7.3` (strengthened slightly so $r : ℝ^k \to ℝ^q$ is $C^1$ on an open neighborhood $U$ of the true $\beta$) proceeds as follows: first, $\max _ {1 \le i \le n} \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert \le \Vert(n^{-1}𝑿'𝑿)^{-1}\Vert (1 - \max _ i h _ {ii})^{-1} n^{-1} \max _ {1 \le i \le n} (\Vert X _ i\Vert \vert\widehat{e} _ i\vert)$; since $𝔼[\Vert X _ i\Vert^4] \lt \infty$ and $𝔼[e _ i^4] \lt \infty$, Cauchy–Schwarz gives $𝔼[\Vert X _ i\Vert^2 e _ i^2] \lt \infty$, so `Theorem 6.15` yields $n^{-1/2}\max _ i (\Vert X _ i\Vert \vert e _ i\vert) \xrightarrow{p} 0$ and $n^{-1/2}\max _ i \Vert X _ i\Vert^2 \xrightarrow{p} 0$, whence $\max _ {1 \le i \le n}\Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert = o _ p(n^{-1/2})$. Consequently, with probability approaching ${1}$, $\widehat{\beta}$ and all $\widehat{\beta} _ {(-i)}$ lie in a compact ball $B(\beta, \delta) \subset U$ on which $𝑹(b) = \frac{\partial}{\partial b} r(b)'$ is uniformly continuous. Applying the componentwise Mean Value Theorem to $r _ j(\widehat{\beta} _ {(-i)}) - r _ j(\widehat{\beta}) = \nabla r _ j(\zeta _ {ij})'(\widehat{\beta} _ {(-i)} - \widehat{\beta})$ gives $\widehat{\theta} _ {(-i)} - \widehat{\theta} = \widehat{𝑹}'(\widehat{\beta} _ {(-i)} - \widehat{\beta}) + d _ i$ where $\widehat{𝑹} = 𝑹(\widehat{\beta})$ and $\Vert d _ i\Vert \le \Delta _ n \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert$ with $\Delta _ n = \max _ {1 \le i \le n} \sup _ {\zeta \in [\widehat{\beta}, \widehat{\beta} _ {(-i)}]} \Vert 𝑹(\zeta) - 𝑹(\widehat{\beta})\Vert = o _ p(1)$. Letting $u _ i = \widehat{\beta} _ {(-i)} - \bar{\beta}$ and $\bar{d} = n^{-1}\sum _ {i=1}^n d _ i$, we have $\sum _ {i=1}^n \Vert d _ i - \bar{d}\Vert^2 \le \sum _ {i=1}^n \Vert d _ i\Vert^2 \le \Delta _ n^2 \sum _ {i=1}^n \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert^2$; since $\frac{n-1}{n}\sum _ {i=1}^n \Vert\widehat{\beta} _ {(-i)} - \widehat{\beta}\Vert^2 = \mathop{\mathrm{tr}}\nolimits(\frac{n-1}{n}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}) = O _ p(n^{-1})$, it follows that $n\frac{n-1}{n}\sum _ {i=1}^n \Vert d _ i - \bar{d}\Vert^2 = o _ p(1) O _ p(1) = o _ p(1)$, and Cauchy–Schwarz on the cross-terms proves $n\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} = \widehat{𝑹}'(n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}})\widehat{𝑹} + o _ p(1) \xrightarrow{p} 𝑹'𝑽 _ \beta 𝑹 = 𝑽 _ \theta$ (Shao and Tu (1995, Theorem 2.3)).

**Note.** The argument is in the running text on working-copy lines 126–147. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 148-148; proof lines 126-147; manuscript p. 260.

**Note (references).** (1) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L1095-L1473)
