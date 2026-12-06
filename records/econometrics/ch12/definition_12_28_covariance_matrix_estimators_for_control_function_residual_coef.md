[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.28 covariance matrix estimators for control function residual coefficient)

**Depends on:** Definition (12.28 control function regression)

**Statement.**
Under conditional homoskedasticity we have the important simplifications

$$
    \begin{aligned}
    𝑽 _ {22} & =\left[\left(\bar{\Gamma}^{\prime} 𝔼\left[Z Z^{\prime}\right] \bar{\Gamma}\right)^{-1}\right] _ {22} 𝔼\left[e^{2}\right] \cr
    𝑽 _ {\gamma \gamma} & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[\nu^{2}\right] \cr
    𝑽 _ {\gamma 2} & =0 \cr
    𝑽 _ {\alpha} & =𝑽 _ {22}+𝑽 _ {\gamma \gamma} .
    \end{aligned}
$$

An estimator for $𝑽 _ {\alpha}$ in the general case is

$$
    \widehat{𝑽} _ {\alpha}=\widehat{𝑽} _ {22}+\widehat{𝑽} _ {\gamma \gamma}-\widehat{𝑽} _ {\gamma 2}-\widehat{𝑽} _ {\gamma 2}^{\prime} \qquad (12.62)
$$

where

$$
    \begin{aligned}
    \widehat{𝑽} _ {22} & =\left[\frac{1}{n}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\right] _ {22} \cr
    \widehat{𝑽} _ {\gamma 2} & =\left[\frac{1}{n}\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{u} _ {i} \widehat{W} _ {i}^{\prime} \widehat{e} _ {i} \widehat{\nu} _ {i}\right)\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\right] _ {\cdot 2} \cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} \cr
    \widehat{\nu} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta}-\widehat{u} _ {2 i}^{\prime} \widehat{\gamma} .
    \end{aligned}
$$

Under the assumption of conditional homoskedasticity we have the estimator

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\alpha}^{0}=\widehat{𝑽} _ {\beta \beta}^{0}+\widehat{𝑽} _ {\gamma \gamma}^{0} \cr
    & \widehat{𝑽} _ {\beta \beta}=\left[\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\right] _ {22}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}\right) \cr
    & \widehat{𝑽} _ {\gamma \gamma}=\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{\nu} _ {i}^{2}\right) .
    \end{aligned}
$$

**Note (printed slip).** Below (12.62), $\widehat{𝑽} _ {22}$ and $\widehat{𝑽} _ {\gamma 2}$ are printed with leading factor $\frac{1}{n}$ instead of $n$ (making them $O _ p(n^{-2})$ rather than $O _ p(1)$ estimators of $𝑽 _ {22}$ and $𝑽 _ {\gamma 2}$), $\widehat{𝑽} _ {\gamma 2}$ omits the subscript ${2}$ on $\widehat{𝑼} _ 2$ and $\widehat{u} _ {2i}$, and $\widehat{\nu} _ i$ prints $Y _ i - X _ i'\widehat{\beta} - \widehat{u} _ {2i}'\widehat{\gamma}$ with $\widehat{\gamma}$ in place of $\widehat{\alpha}$ (compare (12.60)).

**Note (printed slip).** In the homoskedastic display, $\widehat{𝑽} _ {\beta\beta}$ and $\widehat{𝑽} _ {\gamma\gamma}$ omit the superscript ${0}$ printed in $\widehat{𝑽} _ \alpha^0 = \widehat{𝑽} _ {\beta\beta}^0 + \widehat{𝑽} _ {\gamma\gamma}^0$, and $\widehat{𝑽} _ {\gamma\gamma}$ omits the subscript ${2}$ on $\widehat{𝑼} _ 2$.

**Note (addendum).** Mathematical completion: For `Mathlib` implementation, record the exact dimensionally and asymptotically consistent ($O _ {p}(1){}$) estimators correcting the scaling and subscript slips noted above: $\widehat{𝑽} _ {22} = \big[n(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}\widehat{e} _ {i}^{2})(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}\big] _ {22}$ (which is simply the $(2, 2)$ block $[\widehat{𝑽} _ {\beta}] _ {22}$ of the robust 2SLS covariance matrix (12.40)!), $\widehat{𝑽} _ {\gamma\gamma} = (n^{-1}\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}\big(n^{-1}\sum _ {i=1}^{n}\widehat{u} _ {2i}\widehat{u} _ {2i}^{\prime}\widehat{\nu} _ {i}^{2}\big)(n^{-1}\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}$, and $\widehat{𝑽} _ {\gamma 2} = \big[n(\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}(\sum _ {i=1}^{n}\widehat{u} _ {2i}\widehat{W} _ {i}^{\prime}\widehat{e} _ {i}\widehat{\nu} _ {i})(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}\big] _ {\cdot 2}$ with $\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta}$ and $\widehat{\nu} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} - \widehat{u} _ {2i}^{\prime}\widehat{\alpha} = Y _ {i} - \widehat{W} _ {i}^{\prime}\widehat{\beta} - \widehat{u} _ {2i}^{\prime}\widehat{\gamma}$. Likewise, in the homoskedastic display (valid under $𝔼[\nu _ {i} \mid X _ {i}, Z _ {i}] = 0$, $𝔼[\nu _ {i}^{2} \mid X _ {i}, Z _ {i}] = \sigma _ {\nu}^{2}$, and $𝔼[u _ {2i}u _ {2i}^{\prime} \mid Z _ {i}] = \Sigma _ {22}$, see `Definition (12.27 covariance matrix estimators for expectation-error regression)`), both summands in $\widehat{𝑽} _ {\alpha}^{0}$ equal $O _ {p}(1)$ because $(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1} = O _ {p}(n^{-1})$ and $(\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1} = O _ {p}(n^{-1})$ cancel $\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} = O _ {p}(n)$ and $\sum _ {i=1}^{n}\widehat{\nu} _ {i}^{2} = O _ {p}(n)$. Crucially, observe what happens under the exogeneity null $ℍ _ {0} : \alpha = 0$: then $e _ {i} = \nu _ {i}$, and a direct matrix calculation shows that $𝑽 _ {\alpha} = 𝑽 _ {22} + 𝑽 _ {\gamma\gamma} - 𝑽 _ {\gamma 2} - 𝑽 _ {\gamma 2}^{\prime}$ coincides *identically*—even under arbitrary conditional heteroskedasticity!—with the $(3, 3)$ block of the unadjusted Eicker–Huber–White OLS sandwich covariance of regressing $Y$ on $(X _ {1}, X _ {2}, \widehat{u} _ {2})$ (`Theorem 12.14`; Wooldridge (2015, Section 2)).

**Note.** Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1980-2016; manuscript p. 372.

**Note (references).** (1) Wooldridge, Jeffrey M. (2015): “Control function methods in applied econometrics,” *Journal of Human Resources*, 50, 420-445. · [DOI 10.3368/jhr.50.2.420](https://doi.org/10.3368/jhr.50.2.420)
