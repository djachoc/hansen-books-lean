[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.18 conditional variance and HC3 standard error)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.16 fitted residuals and leave-one-out prediction errors)

**Statement.**
The exact conditional variance of the least squares estimator $\widehat{\beta} _ {K}$ under independent sampling is

$$
    𝑽 _ {\widehat{\beta}}=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \sigma^{2}\left(X _ {i}\right)\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} . \qquad (20.31)
$$

The exact conditional variance for the conditional mean estimator $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$ is

$$
    V _ {K}(x)=X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \sigma^{2}\left(X _ {i}\right)\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K}(x) .
$$

The estimator of (20.31) recommended by Andrews (1991a) is the HC3 estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \mkern0mu \tilde{e} _ {K i}^{2}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} \qquad (20.32)
$$

where $\widetilde{e} _ {K i}$ is the leave-one-out prediction error (20.29). Alternatives include the HC1 or HC2 estimators.

Given (20.32) a variance estimator for $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$ is

$$
    \widehat{V} _ {K}(x)=X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \mkern0mu \tilde{e} _ {K i}^{2}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K}(x) . \qquad (20.33)
$$

A standard error for $\widehat{m}(x)$ is the square root of $\widehat{V} _ {K}(x)$.

**Referenced equations:**

$$
    \tilde{e} _ {K i}=\widehat{e} _ {K i}\left(1-X _ {K i}^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K i}\right)^{-1} . \qquad (20.29)
$$

**Note (addendum).** Mathematical completion: Note the chapter-internal scaling shift in $V _ {K}(x)$: in Sections 20.14–20.15 and 20.21 (`Theorem 20.9`–`Theorem 20.10`, `Result (20.21 Gaussian strong approximation for series process)`), $V _ {K}(x) = X _ {K}(x)^{\prime}𝑸 _ {K}^{-1}𝔼[X _ {K}X _ {K}^{\prime}\sigma^{2}(X)]𝑸 _ {K}^{-1}X _ {K}(x) \asymp \zeta _ {K}(x)^{2}$ denotes the $\sqrt{n}$-scaled asymptotic variance, whereas here in Section 20.18 and in `Definition (20.20 pointwise confidence interval)`, $V _ {K}(x) = X _ {K}(x)^{\prime}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}(\sum _ {i=1}^{n}X _ {Ki}X _ {Ki}^{\prime}\sigma _ {i}^{2})(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}X _ {K}(x) \asymp n^{-1}\zeta _ {K}(x)^{2}$ and its HC3 estimator $\widehat{V} _ {K}(x)$ in (20.33) already incorporate the ${1}/n$ factor (so $\widehat{s} _ {K}(x) = \sqrt{\widehat{V} _ {K}(x)}$ requires no extra $n^{-1/2}$). Well-posedness of (20.33) requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ and $h _ {Kii} \lt 1$ for all $i$, both holding w.p.a. 1 since $\max _ {i} h _ {Kii} \le 2\zeta _ {K}^{2}/n \to 0$ on $E _ {n}$ (`Definition (20.16 fitted residuals and leave-one-out prediction errors)`), and $\widehat{V} _ {K}(x) \ge 0$ always holds as a symmetric outer-product sandwich. Ratio consistency $n\widehat{V} _ {K}(x)/V _ {K}^{\text{asymp}}(x) \xrightarrow{p} 1$ (permitting valid studentization in `Theorem 20.10` via Slutsky's `Theorem 6.7`) follows under `Assumption 20.1` and `Assumption 20.2` whenever $\sup _ {x \in S}\vert\widehat{m} _ {K}(x) - m(x)\vert = o _ {p}(1)$ (e.g., $\zeta _ {K}(\sqrt{K/n} + \delta _ {K}^{\ast}) \to 0$): writing $\tilde{e} _ {Ki} = (1 - h _ {Kii})^{-1}(e _ {i} + m(X _ {i}) - \widehat{m} _ {K}(X _ {i}))$, uniform leverage decay $(1 - h _ {Kii})^{-2} = 1 + O _ {p}(\zeta _ {K}^{2}/n)$ makes HC0, HC2, and HC3 first-order equivalent, $\sup _ {i}\vert\tilde{e} _ {Ki} - e _ {i}\vert = o _ {p}(1) + O _ {p}(\zeta _ {K}^{2}/n)\vert e _ {i}\vert$ makes $\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}(\tilde{e} _ {Ki}^{2} - e _ {i}^{2})\Vert = o _ {p}(1)$, and truncation + Matrix Bernstein under `Assumption 20.2` gives $\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}(e _ {i}^{2} - \sigma^{2}(X _ {i}))\Vert \xrightarrow{p} 0$ (Andrews (1991a); Newey (1997, Theorem 2); Belloni, Chernozhukov, Chetverikov, and Kato (2015, Theorem 4.3)).

**Note.** Defines the exact finite-sample conditional variances $𝑽 _ {\widehat{\beta}}$ in (20.31) and $V _ K(x)$ under independent sampling, together with the Andrews (1991a) HC3 covariance estimator $\widehat{𝑽} _ {\widehat{\beta}}$ in (20.32), pointwise variance estimator $\widehat{V} _ K(x)$ in (20.33), and pointwise standard error $\widehat{V} _ K(x)^{1/2}$. Intervening narrative derives the local approximation $V _ K(x) \simeq n^{-1} \zeta _ K(x)^2 \sigma^2(x)$. Section 20.18 Variance and Standard Error Estimation. Source passage: Ch_20/Ch_20.md, lines 638-648, 676-690; manuscript p. 726-727.

**Note (references).** (1) Andrews, Donald W. K. (1991a): “Asymptotic normality of series estimators for nonparametric and semiparametric regression models,” *Econometrica*, 59, 307-345. · [DOI 10.2307/2938259](https://doi.org/10.2307/2938259) (2) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)
