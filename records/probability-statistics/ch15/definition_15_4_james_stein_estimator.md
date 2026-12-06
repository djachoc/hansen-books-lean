[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Definition (15.4 James-Stein estimator)

**Depends on:** Definition (15.3 Stein-Rule estimators)

**Statement.**
This leads to the explicit feasible estimator

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.6)
$$

This is called the **James-Stein estimator**.

In practice $𝑽$ is unknown so we substitute an estimator $\widehat{𝑽}$. This leads to

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \widehat{𝑽}^{-1} \widehat{\theta}}\right) \widehat{\theta} .
$$

The substitution of $\widehat{𝑽}$ for $𝑽$ can be justified by finite sample or asymptotic arguments but we do not do so here.

**Note (addendum).** Mathematical completion: Well-posedness of the feasible plug-in estimator requires $\widehat{𝑽} \gt 0$ ($ℙ$-a.s. or w.p.a. 1) and $\widehat{\theta} \ne 0$. The omitted finite-sample and asymptotic justifications for substituting $\widehat{𝑽}$ take two concrete forms (companion `hansen_2022_econometrics :: Definition (28.20 James-Stein estimator)`): (1) *Exact finite-sample case* (James and Stein (1961); Lehmann and Casella (1998, Section 5.5)): Suppose $\widehat{\theta} \sim \mathrm{N}(\theta, \sigma^{2}𝑽 _ {0})$ with known $𝑽 _ {0} \gt 0$, $K \gt 2$, and an independent scalar variance estimator $S^{2}$ satisfying $mS^{2}/\sigma^{2} \sim \chi^{2} _ {m}$ ($m \ge 1$, e.g. $m = n - 1$ in `Theorem 6.12`), so $\widehat{𝑽} = S^{2}𝑽 _ {0}$. For $\widetilde{\theta} _ {a} = (1 - aS^{2}/(\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta}))\widehat{\theta}$, conditioning on $\widehat{\theta}$ (`Theorem 4.13`) with $𝔼[S^{2}] = \sigma^{2}$ and $𝔼[S^{4}] = \sigma^{4}(m + 2)/m$ (`Result (3.16 chi-square moments)`) and applying `Theorem 15.3` gives $\sigma^{-2}𝔼[(\widetilde{\theta} _ {a} - \theta)^{\prime}𝑽 _ {0}^{-1}(\widetilde{\theta} _ {a} - \theta)] = K - a(2(K - 2) - \frac{m + 2}{m}a)J _ {K}$, where $J _ {K} = 𝔼[\sigma^{2}/(\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta})]$. Thus the exact MSE-minimizing constant is $a _ {\mathrm{opt}} = \frac{m}{m + 2}(K - 2)$, while the unadjusted plug-in constant $a = K - 2$ still strictly dominates $\widehat{\theta}$ for all $\theta$ whenever $m \gt 2$ (since $0 \lt K - 2 \lt \frac{2m}{m + 2}(K - 2) \iff m \gt 2$). (2) *Asymptotic local-to-zero (Pitman drift) case* (Hansen (2016, Theorem 1)): Under $\theta _ {n} = h/\sqrt{n}$, $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Omega})$ with $\boldsymbol{\Omega} \gt 0$, and $n\widehat{𝑽} _ {n} \xrightarrow{p} \boldsymbol{\Omega}$, we have $\sqrt{n}\widehat{\theta} _ {n} \xrightarrow{d} Z \sim \mathrm{N}(h, \boldsymbol{\Omega})$ with $ℙ[Z = 0] = 0$, so `Theorem 8.7` and `Theorem 8.6` yield $\sqrt{n}\widetilde{\theta} _ {\mathrm{JS},n} \xrightarrow{d} (1 - (K - 2)/(Z^{\prime}\boldsymbol{\Omega}^{-1}Z))Z$ (extended to subspace restrictions and parameter blocks in `hansen_2022_econometrics :: Theorem 28.14` and `hansen_2022_econometrics :: Theorem 28.15`).

**Note.** The second passage gives the book’s implementation when V is unknown and identifies the justification it omits. Section 15.4 James-Stein Shrinkage Estimator. Source passage: Ch_15/Ch_15.md, lines 145-151, 157-163; manuscript p. 308.

**Note (references).** (1) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (4) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854)
