[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.9 sample reference bandwidth rules)

**Depends on:** Definition 17.3, Definition 17.2, Definition (11.14 robust standard deviation estimator)

**Statement.**
The unknown standard deviation $\sigma$ needs to be replaced with a sample estimator. Using the sample standard deviation $s$ we obtain a classical reference rule for the Gaussian kernel, sometimes referred to as the optimal bandwidth under the assumption of normality:

$$
    h _ {r}=s 1.06 n^{-1 / 5} . \qquad (17.15)
$$

Silverman (1986, Section 3.4.2) recommended the robust estimator $\widetilde{\sigma}$ of Section 11.14. This gives rise to a second form of the reference rule

$$
    h _ {r}=\widetilde{\sigma} 1.06 n^{-1 / 5} . \qquad (17.16)
$$

Silverman (1986) observed that the constant $C _ {K}=1.06$ produces a bandwidth which is a bit too large when the density $f(x)$ is thick-tailed or bimodal. He therefore recommended using a slightly smaller bandwidth in practice, and based on simulation evidence specifically recommended $C _ {K}=0.9$. This leads to a third form of the reference rule

$$
    h _ {r}=0.9 \widetilde{\sigma} n^{-1 / 5} . \qquad (17.17)
$$

This rule (17.17) is popular in package implementations and is commonly known as **Silverman's Rule of Thumb**.

**Note (addendum).** Mathematical completion: Well-posedness as a bandwidth satisfying `Definition 17.3` ($h _ r \gt 0$) requires $n \ge 2$ and $s \gt 0$ in (17.15) (respectively $\widetilde{\sigma} = \min(s, \widehat{R}/1.35) \gt 0$ in (17.16)–(17.17), from `Definition (11.14 interquartile range)` and `Definition (11.14 robust standard deviation estimator)`, where $2\Phi^{-1}(0.75) \approx 1.34898$ is rounded to ${1.35}$; Silverman (1986, Section 3.4.2)). Under `Condition (17.1 density estimation setting)` (i.i.d. draws from a continuous density), $ℙ(s = 0) = 0$ for $n \ge 2$ and $ℙ(\widehat{R} = 0) = 0$ once the sample quartiles use distinct order statistics; on discrete or heavily tied data, however, $\widehat{R} = 0$ can occur even when $s \gt 0$, making $\widetilde{\sigma} = 0$ and causing division by zero in (17.2) unless one falls back to $s$. Crucially for formalization, (17.15)–(17.17) produce *random* data-dependent bandwidths $\widehat{h} _ n$, whereas `Theorem 17.1` through `Theorem 17.8` assume deterministic sequences $h _ n$: when ${0 \lt \sigma \lt \infty}$ and $f$ is continuous and strictly positive at its ${0.25}$ and ${0.75}$ quantiles (`Theorem 7.5` and `Theorem 11.7`), $\widehat{h} _ n / h _ n^\ast \xrightarrow{p} 1$ for a deterministic target $h _ n^\ast = c _ \ast n^{-1/5}$ ($c _ \ast \gt 0$). By the uniform-in-bandwidth empirical-process theory of Einmahl and Mason (2005, Theorem 1) and Einmahl and Mason (2005, Corollary 1), consistency of $\widehat{f} _ {h _ n^\ast}(x)$ transfers to $\widehat{f} _ {\widehat{h} _ n}(x)$; by a direct mean-value expansion for $K \in C^1(ℝ)$ with $u K'(u) \in L^1 \cap L^\infty$, since $\widehat{h} _ n / h _ n^\ast - 1 = O _ p(n^{-1/2})$ when $𝔼[X^4] \lt \infty$ gives $\sqrt{n h _ n^\ast}(\widehat{f} _ {\widehat{h} _ n}(x) - \widehat{f} _ {h _ n^\ast}(x)) = O _ p(n^{-1/2} + \sqrt{n h _ n^\ast} h _ n^{\ast2} n^{-1/2}) = o _ p(1)$, the asymptotic normal distribution of $\widehat{f} _ {h _ n^\ast}(x)$ transfers directly to $\widehat{f} _ {\widehat{h} _ n}(x)$.

**Note.** These feasible versions of the reference bandwidth use the sample standard deviation or the robust scale estimate. The population reference calculation appears in (17.12)–(17.14). Section 17.9 Reference Bandwidth. Source passage: Ch_17/Ch_17.md, lines 382-400; manuscript p. 346.

**Note (references).** (1) Einmahl, U. and Mason, D.M. (2005). "Uniform in bandwidth consistency of kernel-type function estimators." The Annals of Statistics, 33(3), 1380-1403. · [DOI 10.1214/009053605000000129](https://doi.org/10.1214/009053605000000129) (2) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201)
