[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.16 variance estimators and standard errors for kernel regression)

**Depends on:** Definition 19.1, Definition (19.5 local polynomial estimator), Definition (19.11 nonparametric residuals and leave-one-out prediction errors), Definition (19.15 Nadaraya-Watson conditional variance estimator)

**Statement.**
A White-type estimator can be formed by replacing $\sigma^{2}\left(X _ {i}\right)$ with the squared residuals $\widehat{e} _ {i}^{2}$ or prediction errors $\widetilde{e} _ {i}^{2}$

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} Z _ {i}(x) Z _ {i}(x)^{\prime} \widetilde{e} _ {i}^{2}\right)\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} . \qquad (19.18)
$$

Alternatively, $\sigma^{2}\left(X _ {i}\right)$ could be replaced with an estimator such as (19.17) evaluated at $\widehat{\sigma}^{2}\left(X _ {i}\right)$ or $\widehat{\sigma}^{2}(x)$.

A simple option is the asymptotic formula

$$
    \widehat{V} _ {\widehat{m}(x)}=\frac{R _ {K} \widehat{\sigma}^{2}(x)}{n h \widehat{f}(x)}
$$

with $\widehat{\sigma}^{2}(x)$ from (19.17) and $\widehat{f}(x)$ a density estimator such as

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

where $b$ is a bandwidth. (See Chapter 17 of *Probability and Statistics for Economists*.)

In general we recommend (19.18) calculated with prediction errors as this is the closest analog of the finite sample covariance matrix.

For local linear and local polynomial estimators the estimator $\widehat{V} _ {\widehat{m}(x)}$ is the first diagonal element of the matrix $\widehat{𝑽} _ {\widehat{\beta}}(x)$. For any of the variance estimators a standard error for $\widehat{m}(x)$ is the square root of $\widehat{V} _ {\widehat{m}(x)}$.

**Referenced equations:**

$$
    \widehat{\sigma}^{2}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) \widetilde{e} _ {i}^{2}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.17)
$$

**Note (addendum).** Mathematical completion: Whenever $\det(𝒁^{\prime}𝑲𝒁) \gt 0$ and $\widetilde{e} _ {i}$ are finite, the middle matrix $\sum _ {i=1}^{n} K((X _ {i} - x)/h)^{2}\widetilde{e} _ {i}^{2}Z _ {i}(x)Z _ {i}(x)^{\prime}$ in (19.18) is a sum of symmetric positive semidefinite outer products, guaranteeing $\widehat{𝑽} _ {\widehat{\beta}}(x) \ge 0$ and $\widehat{V} _ {\widehat{m}(x)} = e _ {1}^{\prime}\widehat{𝑽} _ {\widehat{\beta}}(x)e _ {1} \ge 0$ so $\sqrt{\widehat{V} _ {\widehat{m}(x)}}$ is real and nonnegative on every such sample. Under the hypotheses of `Theorem 19.9` with $nh/\log n \to \infty$ (so $\max _ {\vert X _ {i}-x\vert\le ah}\vert m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i})\vert = o _ {p}(1){}$), expanding $\widetilde{e} _ {i}^{2} = e _ {i}^{2} + 2e _ {i}(m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i})) + (m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i}))^{2}$ inside (19.18) gives $(nh)^{-1}𝑨 _ {h}^{-1}\bigl(\sum _ {i=1}^{n} K(U _ {i})^{2}\widetilde{e} _ {i}^{2}Z _ {i}(x)Z _ {i}(x)^{\prime}\bigr)𝑨 _ {h}^{-1} = (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})^{2}e _ {i}^{2}(Z _ {i}^{\ast}(U _ {i})Z _ {i}^{\ast}(U _ {i})^{\prime}) + o _ {p}(1) \xrightarrow{p} \sigma^{2}(x)f(x)\mathop{\mathrm{diag}}\nolimits(R _ {K}, \int u^{2}K(u)^{2}\thinspace du)$ (for $p = 1$, since $𝔼[e^{2} \mid X = v] = \sigma^{2}(v)$ and $\sup _ {v\in 𝒩}𝔼[\vert e\vert^{r} \mid X = v] \lt \infty$, $r \gt 2$, yields a truncated WLLN for $e _ {i}^{2}$), proving ratio-consistency $nh\widehat{V} _ {\widehat{m}(x)} \xrightarrow{p} R _ {K}\sigma^{2}(x)/f(x)$. Crucially, the sandwich estimator (19.18) is also **automatically boundary-consistent** for local linear regression (`Theorem 19.6`), satisfying $nh\widehat{V} _ {\widehat{m} _ {\mathrm{LL}}(\underline{x})} \xrightarrow{p} R _ {K}^{\ast}\sigma^{2}(\underline{x}+)/f(\underline{x}+)$, whereas the naive asymptotic plug-in formula $R _ {K}\widehat{\sigma}^{2}(x)/(nh\widehat{f}(x))$ is *inconsistent* for $\widehat{m} _ {\mathrm{LL}}$ at a boundary point $\underline{x}$ because $\widehat{f}(\underline{x}) \xrightarrow{p} \frac{1}{2}f(\underline{x}+)$ produces $2R _ {K}\sigma^{2}(\underline{x}+)/f(\underline{x}+) \ne R _ {K}^{\ast}\sigma^{2}(\underline{x}+)/f(\underline{x}+)$ (for the Rectangular kernel at $\underline{x}$, $R _ {K}^{\ast} = 8R _ {K}$ is four times $2R _ {K}$; Ruppert and Wand (1994, Remark 4)).

**Note.** Section 19.16 Variance Estimation and Standard Errors. Source passage: Ch_19/Ch_19.md, lines 654-678; manuscript p. 690-691.

**Note (references).** (1) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)
