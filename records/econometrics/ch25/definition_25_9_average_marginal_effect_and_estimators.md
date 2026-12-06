[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.9 average marginal effect and estimators)

**Depends on:** Definition (25.2 marginal effect), Definition (25.3 binary choice index model), Definition (25.5 binary choice log-likelihood and MLE)

**Statement.**
Take the index model $ℙ[Y=1 \mid X=x]=G\left(x^{\prime} \beta\right)$ when $x$ does not include nonlinear transformations. In this case the marginal effects are

$$
    \delta(x)=\frac{\partial}{\partial x} P(x)=\beta g\left(x^{\prime} \beta\right) .
$$

This varies with $x$. For example, in Figure 25.1 we see that the marginal effect of age on marriage probability is about 0.06 per year for ages between 20 and 30, but is close to zero for ages above 40.

For reporting it is typical to calculate an "average" value. There are more than one way to do so. The most common is the **average marginal effect**

$$
    \mathrm{AME}=𝔼[\delta(X)]=\beta 𝔼\left[g\left(X^{\prime} \beta\right)\right] .
$$

An estimator of $\delta(x)$ is $\widehat{\delta}(x)=\widehat{\beta} g\left(x^{\prime} \widehat{\beta}\right)$. An estimator of the AME is

$$
    \widehat{\mathrm{AME}}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\delta}\left(X _ {i}\right)=\widehat{\beta} \frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}^{\prime} \widehat{\beta}\right) .
$$

When the vector $X$ includes nonlinear transformations the marginal effects need to be carefully defined. For example, in the model $ℙ[Y=1 \mid X=x]=G\left(\beta _ {0}+\beta _ {1} x+\cdots+\beta _ {p} x^{p}\right)$ the marginal effect is

$$
    \delta(x)=\left(\beta _ {1}+\cdots+p \beta _ {p} x^{p-1}\right) g\left(\beta _ {0}+\beta _ {1} x+\cdots+\beta _ {p} x^{p}\right) .
$$

An estimator of $\delta(x)$ is

$$
    \widehat{\delta}(x)=\left(\widehat{\beta} _ {1}+\cdots+p \widehat{\beta} _ {p} x^{p-1}\right) g\left(\widehat{\beta} _ {0}+\widehat{\beta} _ {1} x+\cdots+\widehat{\beta} _ {p} x^{p}\right) .
$$

An estimator of the AME is $\widehat{\mathrm{AME}}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\delta}\left(X _ {i}\right)$.

**Note (addendum).** Mathematical completion: Assume $G \in C^{2}(ℝ)$ with bounded derivatives $\Vert g\Vert _ {\infty} + \Vert g^{\prime}\Vert _ {\infty} \lt \infty$ (for logit, $g \le 1/4$ and $\vert g^{\prime}\vert \le 1/(6\sqrt{3})$; for probit, $\phi \le (2\pi)^{-1/2}$ and $\vert u\phi(u)\vert \le (2\pi e)^{-1/2}$) and the conditions of `Theorem 25.3` or `Theorem 25.4` with $\sqrt{n}(\widehat{\beta} - \beta _ {0}) = n^{-1/2}\sum _ {i=1}^{n}\psi _ {\beta, i} + o _ {p}(1)$, where $\psi _ {\beta, i} := 𝑸^{-1}Z _ {i}h(Z _ {i}^{\prime}\beta _ {0})$. At a fixed covariate point $x \in ℝ^{k}$, $\delta(x, \beta) = \beta g(x^{\prime}\beta)$ has $k \times k$ Jacobian $D _ {\beta}\delta(x, \beta) = g(x^{\prime}\beta)𝑰 _ {k} + g^{\prime}(x^{\prime}\beta)\beta x^{\prime}$, so `Theorem 6.8` (delta method) gives $\sqrt{n}(\widehat{\delta}(x) - \delta(x, \beta _ {0})) \xrightarrow{d} \mathrm{N}(0, D _ {\beta}\delta(x, \beta _ {0})𝑽D _ {\beta}\delta(x, \beta _ {0})^{\prime})$. By contrast, $\widehat{\mathrm{AME}} = n^{-1}\sum _ {i=1}^{n}\delta(X _ {i}, \widehat{\beta})$ is a two-step estimator whose asymptotic variance reflects both first-step $\widehat{\beta}$ estimation error and empirical-measure variation across $X _ {1}, \dots, X _ {n}$ (Newey and McFadden (1994, Theorem 6.1)): a row-wise mean-value expansion gives $\sqrt{n}(\widehat{\mathrm{AME}} - \mathrm{AME}) = n^{-1/2}\sum _ {i=1}^{n}(\delta(X _ {i}, \beta _ {0}) - \mathrm{AME}) + \bigl(n^{-1}\sum _ {i=1}^{n}D _ {\beta}\delta(X _ {i}, \widetilde{\beta} _ {n})\bigr)\sqrt{n}(\widehat{\beta} - \beta _ {0})$; since $\Vert D _ {\beta}\delta(X, \beta)\Vert \le \sqrt{k}\Vert g\Vert _ {\infty} + \Vert g^{\prime}\Vert _ {\infty}\Vert\beta\Vert\Vert X\Vert \in L^{1}$, `Theorem 22.2` gives $n^{-1}\sum _ {i=1}^{n}D _ {\beta}\delta(X _ {i}, \widetilde{\beta} _ {n}) \xrightarrow{p} 𝑱 := 𝔼[g(X^{\prime}\beta _ {0})]𝑰 _ {k} + \beta _ {0}𝔼[g^{\prime}(X^{\prime}\beta _ {0})X^{\prime}]$, whence $\sqrt{n}(\widehat{\mathrm{AME}} - \mathrm{AME}) = n^{-1/2}\sum _ {i=1}^{n}[(\delta(X _ {i}, \beta _ {0}) - \mathrm{AME}) + 𝑱\psi _ {\beta, i}] + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\mathrm{AME}})$ with $𝑽 _ {\mathrm{AME}} = \mathop{\mathrm{var}}\nolimits[\delta(X, \beta _ {0}) + 𝑱\psi _ {\beta}]$ (finite under $𝔼\Vert X\Vert^{2} \lt \infty$). Under correct specification $𝔼[Y \mid X] = G(X^{\prime}\beta _ {0})$, $𝔼[\psi _ {\beta} \mid X] = 0$ implies $\mathop{\mathrm{cov}}\nolimits(\delta(X, \beta _ {0}), 𝑱\psi _ {\beta}) = 0$ by `Theorem 2.3`, so $𝑽 _ {\mathrm{AME}} = \mathop{\mathrm{var}}\nolimits[\delta(X, \beta _ {0})] + 𝑱𝑽𝑱^{\prime} \ge 𝑱𝑽𝑱^{\prime}$, showing that naive $\text{conditional-on-}X$ delta-method standard errors $(𝑱\widehat{𝑽}𝑱^{\prime}/n)^{1/2}$ omit $\mathop{\mathrm{var}}\nolimits[\delta(X, \beta _ {0})]$ (and under misspecification also omit the nonzero cross-covariance).

**Note.** Section 25.9 Marginal Effects. Source passage: Ch_25/Ch_25.md, lines 432-464; manuscript p. 820-821.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
