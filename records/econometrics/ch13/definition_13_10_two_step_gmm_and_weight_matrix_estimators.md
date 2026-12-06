[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.10 two-step GMM and weight matrix estimators)

**Depends on:** Definition 13.1, Definition (13.6 one-step GMM estimator), Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Statement.**
To construct the efficient GMM estimator we need a consistent estimator $\widehat{𝑾}$ of $𝑾 _ {0}=\Omega^{-1}$. The convention is to form an estimator $\widehat{\Omega}$ of $\Omega$ and then set $\widehat{𝑾}=\widehat{\Omega}^{-1}$.

The **two-step GMM estimator** proceeds by using a one-step consistent estimator of $\beta$ to construct the weight matrix estimator $\widehat{𝑾}$. In the linear model the natural one-step estimator for $\beta$ is 2SLS. Set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}}, \widetilde{g} _ {i}=g _ {i}(\widetilde{\beta})=Z _ {i} \widetilde{e} _ {i}$, and $\bar{g} _ {n}=n^{-1} \sum _ {i=1}^{n} \widetilde{g} _ {i}$. Two moment estimators of $\Omega$ are

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \tilde{g} _ {i} \tilde{g} _ {i}^{\prime} \qquad (13.8)
$$

and

$$
    \widehat{\Omega}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)^{\prime} . \qquad (13.9)
$$

The estimator (13.8) is an uncentered covariance matrix estimator while the estimator (13.9) is a centered version. Either is consistent when $𝔼[Z e]=0$ which holds under correct specification. However under misspecification we may have $𝔼[Z e] \neq 0$. In the latter context $\widehat{\Omega}^{\ast}$ remains an estimator of $\mathop{\mathrm{var}}\nolimits[Z e]$ while $\widehat{\Omega}$ is an estimator of $𝔼\left[Z Z^{\prime} e^{2}\right]$. In this sense $\widehat{\Omega}^{\ast}$ is a robust variance estimator. For some testing problems it turns out to be preferable to use a covariance matrix estimator which is robust to the alternative hypothesis. For these reasons estimator (13.9) is generally preferred. The uncentered estimator (13.8) is more commonly seen in practice since it is the default choice by most packages. It is also worth observing that when the model is just identified then $\bar{g} _ {n}=0$ so the two are algebraically identical. The choice of weight matrix may also impact covariance matrix estimation as discussed in Section 13.12.

Given the choice of covariance matrix estimator we set $\widehat{𝑾}=\widehat{\Omega}^{-1}$ or $\widehat{𝑾}=\widehat{\Omega}^{\ast-1}$. Given this weight matrix we construct the **two-step GMM estimator** as (13.6) using the weight matrix $\widehat{𝑾}$.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) . \qquad (13.6)
$$

**Note (addendum).** Mathematical completion: In the narrative preceding (13.8), $\widetilde{\beta}$ denotes the preliminary consistent estimator (such as $\widehat{\beta} _ {2\mathrm{sls}}$). Algebraically, $\widehat{\Omega}^{\ast} = \widehat{\Omega} - \bar{g} _ {n}\bar{g} _ {n}^{\prime} \ge 0$ satisfies the exact finite-sample Loewner ordering $0 \le \widehat{\Omega}^{\ast} \le \widehat{\Omega}$ (with equality iff $\bar{g} _ {n} = 0$, as holds w.p.a. 1 when $\ell = k$); nonsingularity $\widehat{\Omega} \gt 0$ requires $n \ge \ell$, while $\widehat{\Omega}^{\ast} \gt 0$ requires $n \ge \ell + 1$ since $\sum _ {i=1}^{n}(\widetilde{g} _ {i} - \bar{g} _ {n}) = 0$ constrains the span of the $n$ centered summands. Under correct specification $𝔼[Z e] = 0$ and $\widetilde{\beta} - \beta = O _ {p}(n^{-1/2})$, $\bar{g} _ {n} = O _ {p}(n^{-1/2})$ makes $\widehat{\Omega} - \widehat{\Omega}^{\ast} = \bar{g} _ {n}\bar{g} _ {n}^{\prime} = O _ {p}(n^{-1}) = o _ {p}(1)$, leaving first-order null asymptotics unchanged; however, under fixed or local misspecification $𝔼[Ze] = \mu _ {g} \ne 0$, uncentered $\widehat{\Omega} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[Ze] + \mu _ {g}\mu _ {g}^{\prime} \gt \mathop{\mathrm{var}}\nolimits[Ze]$ inflates the covariance estimate along $\mu _ {g}$ and strictly reduces the power of overidentification tests relative to centered $\widehat{\Omega}^{\ast} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[Ze]$ (Hall (2000, Theorem 1); Hall (2000, Theorem 2)).

**Note.** Section 13.10 Estimation of the Efficient Weight Matrix. Source passage: Ch_13/Ch_13.md, lines 265-281; manuscript p. 420-421.

**Note (references).** (1) Hall, Alastair R. (2000): “Covariance matrix estimation and the power of the overidentifying restrictions test,” *Econometrica*, 68, 1517-1527. · [DOI 10.1111/1468-0262.00171](https://doi.org/10.1111/1468-0262.00171)
