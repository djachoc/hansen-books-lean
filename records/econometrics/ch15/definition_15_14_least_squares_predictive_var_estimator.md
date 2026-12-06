[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.14 least squares predictive VAR estimator)

**Depends on:** Definition (15.11 VAR covariance matrix estimators), Definition (15.14 h-step predictive VAR)

**Statement.**
The predictive regression (15.12) can be estimated by least squares. We can write the estimates as

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

For a distribution theory we need to apply Theorem 15.11 since the innovations $u _ {t}$ are a moving average and thus violate the MDS assumption. It follows as well that the covariance matrix for the estimators should be estimated by the Newey-West (15.11) estimator. There is a difference, however. Since $u _ {t}$ is known to be a MA(h-1) a reasonable choice is to set $M=h-1$ and use the simple weights $w _ {\ell}=1$. Indeed, this was the original suggestion by L. Hansen and Hodrick (1980).

For a distributional theory we can apply Theorem 15.11. Let $b$ be the vector of coefficients in (15.12) and $\widehat{b}$ the corresponding least squares estimator. Let $X _ {t}$ be the vector of regressors in (15.12).

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{a}} & =\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \widehat{\Omega} _ {M}\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    \widehat{\Omega} _ {M} & =\sum _ {\ell=-M}^{M} w _ {\ell} \sum _ {1 \leq t-\ell \leq n}\left(\widehat{e} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{e} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right) \cr
    w _ {\ell} & =1-\frac{\vert\ell\vert}{M+1} .
    \end{aligned}
    \qquad (15.11)
$$

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

**Note (addendum).** Mathematical completion: Given $N$ raw observations $(Y _ 1, \dots, Y _ N)$, estimating (15.13) at horizon $h \ge 1$ and lag order $p \ge 1$ uses $n = N - p - h + 1$ effective pairs $(Y _ {t+h}, X _ t)$ with $X _ t = (1, Y _ t^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime}$ ($p \le t \le N - h$), requiring $\sum _ {t=p}^{N-h} X _ t X _ t^{\prime} \gt 0$ ($n \ge mp + 1$). Regarding covariance estimation, the unweighted Hansen-Hodrick choice ($w _ {\ell} = 1$ for $\vert\ell\vert \le h - 1$) mentioned in the text is consistent when $Y _ t$ is a correctly specified $\mathop{\mathrm{VAR}}\nolimits(p)$ with MDS innovations $e _ t$ (so $u _ t \otimes X _ t$ has zero autocovariance for $\vert\ell\vert \ge h$), but is *not* guaranteed positive semidefinite in finite samples for $h \ge 2$ and can produce negative variance estimates; using Bartlett weights $w _ {\ell} = 1 - \vert\ell\vert/(M + 1)$ with $M \ge h - 1$ guarantees $\widehat{\Omega} _ M \ge 0$ (`Definition (15.11 VAR covariance matrix estimators)`), or alternatively, augmenting (15.13) with one extra lag $Y _ {t-p}$ (Montiel Olea and Plagborg-Møller (2021, Proposition 1)) makes the residualized score for $\widehat{𝑩} _ 1$ serially uncorrelated under MDS innovations, allowing heteroskedasticity-robust inference without HAC truncation.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 487-495; manuscript p. 522.

**Note (references).** (1) Hansen, Lars Peter and Robert J. Hodrick (1980): “Forward exchange rates as optimal predictors of future spot rates: An econometric analysis,” *Journal of Political Economy*, 88, 829-853. · [DOI 10.1086/260910](https://doi.org/10.1086/260910) (2) Montiel Olea, José Luis and Mikkel Plagborg-Møller (2021): “Local projection inference is simpler and more robust than you think,” *Econometrica*, 89, 1789-1823. · [DOI 10.3982/ecta18756](https://doi.org/10.3982/ecta18756)
