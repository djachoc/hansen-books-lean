[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.3 jackknife and HC3)

**Depends on:** Definition (10.3 jackknife variance estimator)

**Regime.** Least squares with the indicated leave-one-out fits and leverages.

**Delivers.** Algebraic relation between the jackknife and HC3 covariance estimators.

**Statement.**
The jackknife estimate of variance for $\widehat{\beta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)^{\prime} \cr
    & =\frac{n-1}{n}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}-n \widetilde{\mu} \widetilde{\mu}^{\prime}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\frac{n-1}{n} \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}-(n-1)\left(𝑿^{\prime} 𝑿\right)^{-1} \widetilde{\mu} \widetilde{\mu}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (10.5)
    \end{aligned}
$$

where $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}$ is the HC3 covariance estimator (4.39) based on prediction errors. The second term in (10.5) is typically quite small since $\widetilde{\mu}$ is typically small in magnitude. Thus $\widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} \simeq \widehat{𝑽} _ {\widehat{\beta}}^{\text {HC3 }}$. Indeed the HC3 estimator was originally motivated as a simplification of the jackknife estimator. This shows that for regression coefficients the jackknife estimator of variance is similar to a conventional robust estimator. This is accomplished without the user "knowing" the form of the asymptotic covariance matrix. This is further confirmation that the jackknife is making a reasonable calculation.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (3.43)
$$

**Proof.**
We next examine the case of least squares regression coefficient estimator. Recall from (3.43) that the leave-one-out OLS estimator equals

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (10.4)
$$

where $\widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}$ and $h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i}$. The sample mean of the leave-one-out estimators is $\bar{\beta}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} \widetilde{\mu}$ where $\widetilde{\mu}=n^{-1} \sum _ {i=1}^{n} X _ {i} \widetilde{e} _ {i}$. Thus $\widehat{\beta} _ {(-i)}-\bar{\beta}=-\left(𝑿^{\prime} 𝑿\right)^{-1}\left(X _ {i} \widetilde{e} _ {i}-\widetilde{\mu}\right)$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 jackknife and HC3)`): Existence of every leave-one-out OLS estimator $\widehat{\beta} _ {(-i)} = (𝑿 _ {(-i)}'𝑿 _ {(-i)})^{-1}𝑿 _ {(-i)}'𝒀 _ {(-i)}$ requires both $𝑿'𝑿 \gt 0$ and $h _ {ii} = X _ i'(𝑿'𝑿)^{-1}X _ i \lt 1$ for all $i = 1, \dots, n$ (by the Sherman–Morrison determinant identity $\det(𝑿 _ {(-i)}'𝑿 _ {(-i)}) = \det(𝑿'𝑿)(1 - h _ {ii})$ in `Theorem 3.7`; counterexample: if $X _ i = (0, \dots, 0, 1)'$ is a singleton dummy equal to ${1}$ only for observation $i$, then $h _ {i i} = 1$, $𝑿 _ {(-i)}'𝑿 _ {(-i)}$ is singular, and $\widehat{\beta} _ {(-i)}$ does not exist). Under $𝑿'𝑿 \gt 0$ and $\max _ {1 \le i \le n} h _ {ii} \lt 1$, substituting $\widehat{\beta} _ {(-i)} - \widehat{\beta} = -(𝑿'𝑿)^{-1}X _ i \widetilde{e} _ i$ with $\widetilde{e} _ i = (1 - h _ {ii})^{-1}\widehat{e} _ i$ (`Theorem 3.7`) and $\bar{\beta} - \widehat{\beta} = \frac{1}{n}\sum _ {j=1}^n (\widehat{\beta} _ {(-j)} - \widehat{\beta}) = -(𝑿'𝑿)^{-1}\widetilde{\mu}$ where $\widetilde{\mu} = \frac{1}{n}\sum _ {j=1}^n X _ j\widetilde{e} _ j$ gives $\widehat{\beta} _ {(-i)} - \bar{\beta} = -(𝑿'𝑿)^{-1}(X _ i\widetilde{e} _ i - \widetilde{\mu})$; expanding $\sum _ {i=1}^n (X _ i\widetilde{e} _ i - \widetilde{\mu})(X _ i\widetilde{e} _ i - \widetilde{\mu})' = \sum _ {i=1}^n X _ i X _ i' \widetilde{e} _ i^2 - n\widetilde{\mu}\widetilde{\mu}'$ and multiplying by $\frac{n-1}{n}$ establishes (10.5) identically (MacKinnon and White (1985)), showing in particular the finite-sample Loewner ordering $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} \le \frac{n-1}{n}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} \le \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$. To prove asymptotic equivalence $n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} - n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} \xrightarrow{p} 0$ under `Assumption 7.2` (i.i.d. $(Y _ i, X _ i)$ with $𝔼[Y^4] \lt \infty$, $𝔼[\Vert X\Vert^4] \lt \infty$, $𝑸 _ {XX} = 𝔼[XX'] \gt 0$), apply `Theorem 6.15` to $\Vert X _ i\Vert^4$ to obtain $n^{-1/2}\max _ {1 \le i \le n}\Vert X _ i\Vert^2 \xrightarrow{p} 0$, whence $\max _ {1 \le i \le n} h _ {ii} \le \lambda _ {\min}(n^{-1}𝑿'𝑿)^{-1}(n^{-1}\max _ {1 \le i \le n}\Vert X _ i\Vert^2) = o _ p(n^{-1/2})$; using the OLS normal equations $\sum _ {i=1}^n X _ i\widehat{e} _ i = 0$, rewrite $\widetilde{\mu} = \frac{1}{n}\sum _ {i=1}^n \frac{1}{1-h _ {ii}}X _ i\widehat{e} _ i - \frac{1}{n}\sum _ {i=1}^n X _ i\widehat{e} _ i = \frac{1}{n}\sum _ {i=1}^n \frac{h _ {ii}}{1-h _ {ii}}X _ i\widehat{e} _ i$, so on $\lbrace\max _ i h _ {ii} \le 1/2\rbrace$ we have $\Vert\widetilde{\mu}\Vert \le 2(\max _ {1 \le i \le n} h _ {ii})\frac{1}{n}\sum _ {i=1}^n \Vert X _ i\Vert \vert\widehat{e} _ i\vert = o _ p(n^{-1/2}) O _ p(1) = o _ p(n^{-1/2})$, implying $n(n-1)(𝑿'𝑿)^{-1}\widetilde{\mu}\widetilde{\mu}'(𝑿'𝑿)^{-1} = (1 - n^{-1})(n^{-1}𝑿'𝑿)^{-1}\widetilde{\mu}\widetilde{\mu}'(n^{-1}𝑿'𝑿)^{-1} = O _ p(1) o _ p(1) O _ p(1) = o _ p(1)$, while $n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} - n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \xrightarrow{p} 0$ since $\max _ i \vert(1 - h _ {ii})^{-2} - 1\vert = o _ p(1)$ and `Theorem 7.6` gives $n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \xrightarrow{p} 𝑽 _ \beta$.

**Note.** The argument is in the running text on working-copy lines 107–113. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 114-124; proof lines 107-113; manuscript p. 259-260.

**Note (references).** (1) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L476-L864). Also: [`result_10_3_jackknife_hc3_le_scaled`](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L866-L884)
