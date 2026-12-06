[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.13 normalized bootstrap variance estimator)

**Depends on:** Definition (10.7 bootstrap estimator of variance), Definition 10.2

**Statement.**
To do so it is useful to focus on a normalized version of the estimator so that the asymptotic variance is not degenerate. Suppose that for some sequence $a _ {n}$ we have

$$
    Z _ {n}=a _ {n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \xi \qquad (10.15)
$$

and

$$
    Z _ {n}^{\ast}=a _ {n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.16)
$$

for some limit distribution $\xi$. That is, for some normalization, both $\widehat{\theta}$ and $\widehat{\theta}^{\ast}$ have the same asymptotic distribution. This is quite general as it includes the smooth function model. The conventional bootstrap estimator of the variance of $Z _ {n}$ is the sample variance of the bootstrap draws $\left\lbrace Z _ {n}^{\ast}(b): b=1, \ldots, B\right\rbrace$. This equals the estimator (10.7) multiplied by $a _ {n}^{2}$. Thus it is equivalent (up to scale) whether we discuss estimating the variance of $\widehat{\theta}$ or $Z _ {n}$.

The bootstrap estimator of variance of $Z _ {n}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta}^{\mathrm{boot}, \mathrm{\nobreakspace B}} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(Z _ {n}^{\ast}(b)-Z _ {n}^{\ast}\right)\left(Z _ {n}^{\ast}(b)-Z _ {n}^{\ast}\right)^{\prime} \cr
    \bar{Z} _ {n}^{\ast} & =\frac{1}{B} \sum _ {b=1}^{B} Z _ {n}^{\ast}(b) .
    \end{aligned}
$$

Notice that we index the estimator by the number of bootstrap replications $B$.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)\left(\widehat{\theta}^{\ast}(b)-\bar{\theta}^{\ast}\right)^{\prime}  \qquad (10.7)\cr
    \bar{\theta}^{\ast} & =\frac{1}{B} \sum _ {b=1}^{B} \widehat{\theta}^{\ast}(b) .
    \end{aligned}
$$

**Note (printed slip).** In the display defining the bootstrap estimator of variance of $Z _ {n}$, the term subtracted in both factors is printed $Z _ {n}^{\ast}$, without a bar. It is the average of the $B$ draws defined in the second line: read $\bar{Z} _ {n}^{\ast}$.

**Note (addendum).** Mathematical completion: Because $a _ n \gt 0$ is deterministic and $\widehat{\theta}$ is fixed conditional on $𝒳 _ n$, centering cancels $\widehat{\theta}$: $Z _ n^\ast(b) - \bar{Z} _ n^\ast = a _ n(\widehat{\theta} _ b^\ast - \bar{\theta}^\ast)$ where $\bar{\theta}^\ast = \frac{1}{B}\sum _ {b=1}^B \widehat{\theta} _ b^\ast$, so $\widehat{𝑽} _ \theta^{\mathrm{boot},B} = a _ n^2 \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}}$ identically for every $B \ge 2$; its ideal infinite-replication counterpart is the $\sigma(𝒳 _ n)$-measurable conditional covariance matrix $\widehat{𝑽} _ \theta^{\mathrm{boot}} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] = 𝔼^\ast[(Z _ n^\ast - 𝔼^\ast[Z _ n^\ast])(Z _ n^\ast - 𝔼^\ast[Z _ n^\ast])']$, which is finite $ℙ$-a.s. iff $𝔼^\ast[\Vert Z _ n^\ast\Vert^2] \lt \infty$ $ℙ$-a.s.

**Note.** Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 638-661; manuscript p. 274.
