[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.14 local level model and KPSS statistics)

**Depends on:** none

**Statement.**
The test is derived from what is known as a **local level model**. This is

$$
    \begin{aligned}
    & Y _ {t}=\mu+\theta S _ {t}+e _ {t} \cr
    & S _ {t}=S _ {t-1}+u _ {t}
    \end{aligned}
$$

where $e _ {t}$ is a mean zero stationary process and $u _ {t}$ is i.i.d. $\left(0, \sigma _ {u}^{2}\right)$. When $\sigma _ {u}^{2}=0$ then $Y _ {t}$ is stationary. When $\sigma _ {u}^{2}\gt0$ then $Y _ {t}$ is a unit root process. Thus a test of the null of stationarity against the alternative of a unit root is a test of $ℍ _ {0}: \sigma _ {u}^{2}=0$ against $ℍ _ {1}: \sigma _ {u}^{2}\gt0$. Add the auxillary assumption that ( $e _ {t}, u _ {t}$ ) are i.i.d normal. The Lagrange multiplier test can be shown to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large values of

$$
    \frac{1}{n^{2} \widehat{\sigma}^{2}} \sum _ {i=1}^{n}\left(\sum _ {t=1}^{i} \widehat{e} _ {t}\right)^{2}
$$

where $\widehat{e} _ {t}=Y _ {t}-\bar{Y}$ are the residuals under the null and $\widehat{\sigma}^{2}$ is its sample variance. To generalize to the context of serially correlated $e _ {t}$ KPSS proposed the statistic

$$
    \mathrm{KPSS} _ {1}=\frac{1}{n^{2} \widehat{\omega}^{2}} \sum _ {i=1}^{n}\left(\sum _ {t=1}^{i} \widehat{e} _ {t}\right)^{2}
$$

where

$$
    \widehat{\omega}^{2}=\sum _ {\ell=-M}^{M}\left(1-\frac{\vert\ell\vert}{M+1}\right) \frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t-\ell}
$$

is the Newey-West estimator of the long-run variance $\omega^{2}$ of $Y _ {t}$.

For contexts allowing for a linear time trend the local level model takes the form

$$
    Y _ {t}=\mu+\beta t+\theta S _ {t}+e _ {t}
$$

which has null least squares estimator

$$
    Y _ {t}=\tilde{\mu}+\tilde{\beta} t+\tilde{e} _ {t} .
$$

Notice that $\widetilde{e} _ {t}$ is linearly detrended $Y _ {t}$. The KPSS test for $ℍ _ {0}$ against $ℍ _ {1}$ rejects for large values of

$$
    \mathrm{KPSS} _ {2}=\frac{1}{n^{2} \widetilde{\omega}^{2}} \sum _ {i=1}^{n}\left(\sum _ {t=1}^{i} \widetilde{e} _ {t}\right)^{2}
$$

where $\widetilde{\omega}^{2}$ is defined as $\widehat{\omega}^{2}$ but with the detrended residuals $\widetilde{e} _ {t}$.

**Note (addendum).** Mathematical completion: Two mathematical justifications underpin `Definition (16.14 local level model and KPSS statistics)`: (1) *Exact Gaussian LM score derivation* (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Section 2)): Normalizing $\theta = 1$ with $S _ {0} = 0$ (since only $\theta^{2}\sigma _ {u}^{2}$ is identified) and stacking $Y = X\delta + 𝑪u + e$ where $X$ is $n \times k _ {d}$ ($𝟏 _ {n}$ or $[𝟏 _ {n}, (1, \dots, n)^{\prime}]$) and $𝑪 _ {ti} := \mathbb{1}\lbrace1 \le i \le t\rbrace$ is the $n \times n$ lower-triangular summation matrix, independent Gaussianity $e \sim \mathrm{N}(0, \sigma _ {e}^{2}𝑰 _ {n})$, $u \sim \mathrm{N}(0, \lambda\sigma _ {e}^{2}𝑰 _ {n})$ ($\lambda := \sigma _ {u}^{2}/\sigma _ {e}^{2} \ge 0$) gives $\mathop{\mathrm{var}}\nolimits(Y) = \sigma _ {e}^{2}(𝑰 _ {n} + \lambda 𝑪𝑪^{\prime})$ and log-likelihood $\ell(\delta, \sigma _ {e}^{2}, \lambda) = -\frac{n}{2}\log(2\pi\sigma _ {e}^{2}) - \frac{1}{2}\log\det(𝑰 _ {n} + \lambda 𝑪𝑪^{\prime}) - \frac{1}{2\sigma _ {e}^{2}}(Y - X\delta)^{\prime}(𝑰 _ {n} + \lambda 𝑪𝑪^{\prime})^{-1}(Y - X\delta)$. Using $\frac{\partial}{\partial\lambda}\log\det(𝑰 _ {n} + \lambda 𝑨)\big\vert _ {\lambda=0} = \mathop{\mathrm{tr}}\nolimits(𝑨)$ (`Theorem A.6`) and $\frac{\partial}{\partial\lambda}(𝑰 _ {n} + \lambda 𝑨)^{-1}\big\vert _ {\lambda=0} = -𝑨$ evaluated at the null MLE $(\widehat{\delta}, \widehat{\sigma}^{2}) = ((X^{\prime}X)^{-1}X^{\prime}Y,\thinspace n^{-1}\Vert\widehat{e}\Vert^{2})$ ($\widehat{e} = Y - X\widehat{\delta}$) gives the one-sided score $\frac{\partial\ell}{\partial\lambda}(\widehat{\delta}, \widehat{\sigma}^{2}, 0) = -\frac{1}{2}\mathop{\mathrm{tr}}\nolimits(𝑪𝑪^{\prime}) + \frac{1}{2\widehat{\sigma}^{2}}\widehat{e}^{\prime}𝑪𝑪^{\prime}\widehat{e}$. Because $𝟏 _ {n}$ lies in $\mathop{\mathrm{col}}\nolimits(X)$, orthogonality $\sum _ {t=1}^{n}\widehat{e} _ {t} = 0$ implies the $i$-th backward sum $(𝑪^{\prime}\widehat{e}) _ {i} = \sum _ {t=i}^{n}\widehat{e} _ {t}$ equals $-\sum _ {t=1}^{i-1}\widehat{e} _ {t}$ for $2 \le i \le n$ and $0 = \sum _ {t=1}^{n}\widehat{e} _ {t}$ for $i = 1$, hence $\widehat{e}^{\prime}𝑪𝑪^{\prime}\widehat{e} = \sum _ {j=1}^{n}(\sum _ {t=1}^{j}\widehat{e} _ {t})^{2}$, yielding the exact LM test statistic! (2) *Index bounds and positiveness of* $\widehat{\omega}^{2}$: In the Newey–West sum (`Definition (14.35 HAC and Newey-West covariance matrix estimators)`), for lag $\ell$ the inner sum runs over $\max(1, 1 + \ell) \le t \le \min(n, n + \ell)$, and the Fejér-Bartlett kernel ensures $\widehat{\omega}^{2} = \int _ {-\pi}^{\pi}\frac{1}{2\pi(M+1)}\bigl\vert\frac{\sin((M+1)\lambda/2)}{\sin(\lambda/2)}\bigr\vert^{2}\bigl\vert n^{-1/2}\sum _ {t=1}^{n}\widehat{e} _ {t}e^{-i\lambda t}\bigr\vert^{2}\thinspace d\lambda \ge 0$, with $\widehat{\omega}^{2} \gt 0$ whenever $\widehat{e} \ne 0$ and $M \lt n - 1$.

**Note.** Defines the local level model $Y _ t = \mu + \theta S _ t + e _ t$ (and linear-trend extension $Y _ t = \mu + \beta t + \theta S _ t + e _ t$) with random walk $S _ t = S _ {t-1} + u _ t$, the stationarity null $ℍ _ 0: \sigma _ u^2 = 0$ against $ℍ _ 1: \sigma _ u^2 \gt 0$, the Newey-West long-run variance estimators $\widehat{\omega}^2$ and $\widetilde{\omega}^2$ with lag truncation $M$, and the upper-tailed statistics $\mathrm{KPSS} _ 1$ (demeaned residuals) and $\mathrm{KPSS} _ 2$ (linearly detrended residuals). Section 16.14 KPSS Stationarity Test. Source passage: Ch_16/Ch_16.md, lines 738-785; manuscript p. 570-571.

**Note (references).** (1) Kwiatkowski, Denis, Peter C. B. Phillips, Peter Schmidt, and Yongcheol Shin (1992): “Testing the null hypothesis of stationarity against the alternative of a unit root,” *Journal of Econometrics*, 54, 159-178. · [DOI 10.1016/0304-4076(92)90104-y](https://doi.org/10.1016/0304-4076%2892%2990104-y)
