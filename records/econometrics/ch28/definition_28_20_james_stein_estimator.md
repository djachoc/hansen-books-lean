[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.20 James-Stein estimator)

**Depends on:** Definition (28.19 Stein-Rule estimator)

**Statement.**
The minimizing choice for the shrinkage coefficient $c=K-2$ leads to what is commonly known as the **James-Stein estimator**

$$
    \widetilde{\theta}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} .
$$

In practice $𝑽$ is unknown so we substitute an estimator $\widehat{𝑽}$. This leads to

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \widehat{𝑽}^{-1} \widehat{\theta}}\right) \widehat{\theta}
$$

which is fully feasible as it does not depend on unknowns or tuning parameters. The substitution of $\widehat{𝑽}$ for $𝑽$ can be justified by finite sample or asymptotic arguments.

**Referenced equations:**

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (28.25)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{\theta} _ {\mathrm{JS}}$ requires $\widehat{𝑽} \gt 0$ ($ℙ$-a.s. or w.p.a. 1) and $\widehat{\theta} \ne 0$. The two justifications for substituting $\widehat{𝑽}$ omitted in the text are (`hansen_2022_probabilitystatistics :: Definition (15.4 James-Stein estimator)`): (1) *Exact finite-sample normal regression*: if $\widehat{\theta} \sim \mathrm{N}(\theta, \sigma^{2}𝑽 _ {0})$ ($𝑽 _ {0} \gt 0$, $K \gt 2$) is independent of $ms^{2}/\sigma^{2} \sim \chi _ {m}^{2}$ ($m \gt 2$, e.g. $m = n - K$) with $\widehat{𝑽} = s^{2}𝑽 _ {0}$, conditioning on $\widehat{\theta}$ using $𝔼[s^{2}] = \sigma^{2}$ and $𝔼[s^{4}] = \frac{m + 2}{m}\sigma^{4}$ gives $\sigma^{-2}𝔼[(\widetilde{\theta} _ {a} - \theta)^{\prime}𝑽 _ {0}^{-1}(\widetilde{\theta} _ {a} - \theta)] = K - a(2(K - 2) - \frac{m + 2}{m}a)𝔼[\frac{\sigma^{2}}{\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta}}]$ for $\widetilde{\theta} _ {a} = (1 - \frac{as^{2}}{\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta}})\widehat{\theta}$, so $a _ {\mathrm{opt}} = \frac{m}{m + 2}(K - 2)$ is optimal and the plug-in $a = K - 2$ still strictly dominates $\widehat{\theta}$ whenever $m \gt 2$; and (2) *Asymptotic Pitman local drift*: under $\theta _ {n} = n^{-1/2}h$, $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Omega})$ ($\boldsymbol{\Omega} \gt 0$), and $n\widehat{𝑽} _ {n} \xrightarrow{p} \boldsymbol{\Omega}$, `Theorem 6.7` gives $\sqrt{n}\widetilde{\theta} _ {\mathrm{JS},n} \xrightarrow{d} (1 - \frac{K - 2}{Z^{\prime}\boldsymbol{\Omega}^{-1}Z})Z$ where $Z \sim \mathrm{N}(h, \boldsymbol{\Omega})$ satisfies $ℙ[Z = 0] = 0$.

**Note.** Defines the James-Stein estimator ($c=K-2$) for known $𝑽$ and its feasible counterpart $\widetilde{\theta} _ {\mathrm{JS}}$ using an estimated covariance matrix $\widehat{𝑽}$. Section 28.20 James-Stein Shrinkage Estimator. Source passage: Ch_28/Ch_28.md, lines 1025-1037; manuscript p. 897.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
