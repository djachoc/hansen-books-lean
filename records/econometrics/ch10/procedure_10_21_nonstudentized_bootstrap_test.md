[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.21 nonstudentized bootstrap test)

**Depends on:** Definition (10.21 bootstrap p-value)

**Statement.**
Bootstrap tests can also be conducted with other statistics. When standard errors are not available or are not reliable we can use the non-studentized statistic $T=\widehat{\theta}-\theta _ {0}$. The bootstrap version is $T^{\ast}=\widehat{\theta}^{\ast}-\widehat{\theta}$. Let $q _ {\alpha}^{\ast}$ be the $\alpha^{th}$ quantile of the bootstrap statistics $\left\vert\widehat{\theta}^{\ast}(b)-\widehat{\theta}\right\vert$. A bootstrap $100 \alpha {\char"25}$ test rejects $ℍ _ {0}: \theta=\theta _ {0}$ if $\left\vert\widehat{\theta}-\theta _ {0}\right\vert\gt q _ {1-\alpha}^{\ast}$. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\left\vert\widehat{\theta}^{\ast}(b)-\widehat{\theta}\right\vert\gt\left\vert\widehat{\theta}-\theta _ {0}\right\vert\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Notice that rejecting $ℍ _ 0 : \theta = \theta _ 0$ against $ℍ _ 1 : \theta \gt \theta _ 0$ when $\widehat{\theta} - \theta _ 0 \gt q _ {1-\alpha}^\ast(\widehat{\theta}^\ast - \widehat{\theta})$ is dual to $\theta _ 0 \notin [2\widehat{\theta} - q _ {1-\alpha}^\ast(\widehat{\theta}^\ast), \infty)$—that is, **Hall's basic (reverse) percentile interval**, *not* Efron's percentile interval $[q _ \alpha^\ast(\widehat{\theta}^\ast), \infty)$ (Hall (1992, Section 3.2))! Because $\widehat{\theta} - \theta _ 0$ is not studentized, its limiting $\mathrm{N}(0, V _ \theta)$ distribution depends on the nuisance variance $V _ \theta \gt 0$ (not asymptotically pivotal), so the test is first-order valid (`Theorem 10.16`) but achieves no higher-order Edgeworth size refinement over asymptotic normal tests.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1193-1197; manuscript p. 287.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)
