[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.16 bagging estimator)

**Depends on:** none

**Statement.**
Bagging (**b**ootstrap **agg**regat**ing**) was introduced by Breiman (1996) as a method to reduce the variance of a predictor. We focus here on its use for estimation of a conditional expectation. The basic idea is simple. You generate a large number $B$ of bootstrap samples, estimate your regression model on each bootstrap sample, and take the average of the bootstrap regression estimates. The average of the bootstrap estimates is the bagging estimator of the CEF.

We first describe the estimation algorithm. Let $m(x)=𝔼[Y \mid X=x]$ be the CEF and $\widehat{m}(x)$ an estimator such as a regression tree. Let $\widehat{m} _ {b}^{\ast}(x)$ be the same estimator constructed on a bootstrap sample. The bagging estimator of $m(x)$ is

$$
    \widehat{m} _ {\mathrm{bag}}(x)=\frac{1}{B} \sum _ {B=1}^{b} \widehat{m} _ {b}^{\ast}(x) .
$$

As $B$ increases this converges in bootstrap probability to the ideal bagging estimator $𝔼^{\ast}\left[\hat{m}^{\ast}(x)\right]$.

**Note (printed slip).** The display for $\widehat{m} _ {\mathrm{bag}}(x)$ prints the summation limits reversed as $\sum _ {B=1}^{b}$; read $\sum _ {b=1}^{B}$.

**Note (addendum).** Mathematical completion: Correcting $\sum _ {B=1}^{b}$ to $\sum _ {b=1}^{B}$, conditional on the observed sample $𝒟 _ {n} = \lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$, the bootstrap estimators $(\widehat{m} _ {1}^{\ast}(x), \dots, \widehat{m} _ {B}^{\ast}(x))$ are i.i.d. under the bootstrap measure $ℙ^{\ast}$; assuming $𝔼^{\ast}\vert\widehat{m} _ {1}^{\ast}(x)\vert \lt \infty$ (automatic on a finite discrete bootstrap support whenever each $\widehat{m} _ {b}^{\ast}(x)$ is finite), Kolmogorov's SLLN (`hansen_2022_probabilitystatistics :: Theorem 7.12`, applied under $ℙ^{\ast}$ given $𝒟 _ {n}$) gives $\widehat{m} _ {\mathrm{bag}}(x) \to \widehat{m} _ {\infty}(x) := 𝔼^{\ast}[\widehat{m} _ {1}^{\ast}(x)]$ $ℙ^{\ast}$-a.s. (and in $L^{2}(ℙ^{\ast}){}$) as $B \to \infty$. Unconditionally across both $𝒟 _ {n}$ and the $B$ conditionally i.i.d. draws, assume $\sigma^{2} := \mathop{\mathrm{var}}\nolimits[\widehat{m} _ {1}^{\ast}(x)] \in (0, \infty)$ and define the pairwise inter-tree correlation $\rho := \mathop{\mathrm{corr}}\nolimits(\widehat{m} _ {1}^{\ast}(x), \widehat{m} _ {2}^{\ast}(x))$; by the law of total covariance and conditional independence given $𝒟 _ {n}$, $\mathop{\mathrm{cov}}\nolimits(\widehat{m} _ {1}^{\ast}(x), \widehat{m} _ {2}^{\ast}(x)) = 𝔼[\mathop{\mathrm{cov}}\nolimits^{\ast}(\widehat{m} _ {1}^{\ast}(x), \widehat{m} _ {2}^{\ast}(x))] + \mathop{\mathrm{var}}\nolimits[𝔼^{\ast}[\widehat{m} _ {1}^{\ast}(x)]] = \mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\infty}(x)] \ge 0$, so $\rho = \mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\infty}(x)]/\sigma^{2} \in [0, 1]$ and $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{bag}}(x)] = B^{-2}(B\sigma^{2} + B(B - 1)\rho\sigma^{2}) = \rho\sigma^{2} + \frac{1 - \rho}{B}\sigma^{2} \to \rho\sigma^{2} \le \sigma^{2}$ as $B \to \infty$ (Breiman (1996, Section 4); Breiman (2001)). Note that if $\widehat{m}(x) = n^{-1}\sum _ {i=1}^{n}\psi(Y _ {i}, X _ {i}; x)$ is symmetric and linear in the empirical measure, $𝔼^{\ast}[\widehat{m} _ {1}^{\ast}(x)] = \widehat{m}(x)$, so $\widehat{m} _ {\infty}(x) = \widehat{m}(x)$ and bagging gives no variance reduction relative to $\widehat{m}(x)$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 616-616, 620-626; manuscript p. 940.

**Note (references).** (1) Breiman, Leo (1996): “Bagging predictors,” *Machine Learning*, 24, 123-140. · [DOI 10.1023/a:1018054314350](https://doi.org/10.1023/a:1018054314350) (2) Breiman, Leo (2001): “Random forests,” *Machine Learning*, 45, 5-32. · [DOI 10.1023/a:1010933404324](https://doi.org/10.1023/a:1010933404324) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
