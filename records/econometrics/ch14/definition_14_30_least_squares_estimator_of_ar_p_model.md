[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.30 least squares estimator of AR(p) model)

**Depends on:** Definition (14.29 AR(p) linear projection form)

**Statement.**
We consider estimation of an AR(p) model for stationary, ergodic, and non-deterministic $Y _ {t}$. The model is (14.45) where $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$. The coefficient $\alpha$ is defined by projection in (14.46). The error is defined by (14.45) and has variance $\sigma^{2}=𝔼\left[e _ {t}^{2}\right]$. This allows $Y _ {t}$ to follow a true AR(p) process but it is not necessary.

The least squares estimator is

$$
    \widehat{\alpha}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}\right) .
$$

This notation presumes that there are $n+p$ total observations on $Y _ {t}$ from which the first $p$ are used as initial conditions so that $X _ {1}=\left(1, Y _ {0}, Y _ {-1}, \ldots, Y _ {-p+1}\right)$ is defined. Effectively, this redefines the sample period. (An alternative notational choice is to define the periods so the sums range from observations $p+1$ to $n$.)

The least squares residuals are $\widehat{e} _ {t}=Y _ {t}-X _ {t}^{\prime} \widehat{\alpha}$. The error variance can be estimated by $\widehat{\sigma}^{2}=n^{-1} \sum _ {t=1}^{n} \widehat{e} _ {t}^{2}$ or $s^{2}=(n-p-1)^{-1} \sum _ {t=1}^{n} \widehat{e} _ {t}^{2}$.

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Note (addendum).** Mathematical completion: Two exact finite-sample facts are fundamental in Lean 4: (1) *Effective sample size and invertibility*: Summing over $t = p, \dots, n$ uses $N := n - p + 1$ observations $(Y _ t, X _ t)$ (requires $n \ge 2p$ so $N \ge p + 1$; note $\big(\frac{1}{N}\sum _ {t=p}^n X _ t X _ t'\big)^{-1}\big(\frac{1}{N}\sum _ {t=p}^n X _ t Y _ t\big) = \big(\sum _ {t=p}^n X _ t X _ t'\big)^{-1}\big(\sum _ {t=p}^n X _ t Y _ t\big)$ cancels $N^{-1}$ vs $n^{-1}$ identically, while $\widehat{\sigma}^2 = n^{-1}\sum _ {t=p}^n \widehat{e} _ t^2$ and $N^{-1}\sum _ {t=p}^n \widehat{e} _ t^2$ differ by $\frac{N}{n} = 1 - \frac{p-1}{n} = 1 + O(n^{-1}){}$), and $\widehat{\alpha}$ is uniquely defined on the event $\lbrace\det(\sum _ {t=p}^n X _ t X _ t') \gt 0\rbrace$, whose probability converges to ${1}$ as $n \to \infty$ whenever $𝑸 \gt 0$ (`Theorem 14.29`). (2) *Finite-sample bias due to failure of strict exogeneity* (Kendall (1954), Marriott and Pope (1954)): Even when $(Y _ t)$ is a true causal $\mathop{\mathrm{AR}}\nolimits(p)$ with i.i.d. $\mathrm{N}(0, \sigma^2)$ innovations $e _ t$ (so $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ holds!), *strict exogeneity* $𝔼[e _ t \mid X _ p, \dots, X _ n] = 0$ FAILS because $e _ t$ enters $Y _ t$, which is a component of future regressor vectors $X _ {t+1}, \dots, X _ n$! Consequently, $\widehat{\alpha}$ is **biased in finite samples**: for a stationary Gaussian $\mathop{\mathrm{AR}}\nolimits(1)$ with intercept ($Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$, $\vert\alpha _ 1\vert \lt 1$), Kendall (1954) proved $𝔼[\widehat{\alpha} _ 1 - \alpha _ 1] = -\frac{1 + 3\alpha _ 1}{n} + O(n^{-2})$ (downward bias approaching $-4/n$ as $\alpha _ 1 \uparrow 1$, vs $-\frac{2\alpha _ 1}{n} + O(n^{-2})$ without intercept; see also Shaman and Stine (1988) and Pope (1990) for general $\mathop{\mathrm{AR}}\nolimits(p)/\mathop{\mathrm{VAR}}\nolimits(p){}$).

**Note.** Section 14.30 Estimation of Autoregressive Models. Source passage: Ch_14/Ch_14.md, lines 1376-1386; manuscript p. 480.

**Note (references).** (1) Kendall, Maurice G. (1954): “Note on bias in the estimation of autocorrelation,” *Biometrika*, 41, 403-404. · [DOI 10.1093/biomet/41.3-4.403](https://doi.org/10.1093/biomet/41.3-4.403) (2) Marriott, F. H. C. and J. A. Pope (1954): “Bias in the estimation of autocorrelations,” *Biometrika*, 41, 390-402. · [DOI 10.1093/biomet/41.3-4.390](https://doi.org/10.1093/biomet/41.3-4.390) (3) Pope, A. L. (1990). "Biases of estimators in multivariate non-Gaussian autoregressions." Journal of Time Series Analysis 11(3), 249–258. · [DOI 10.1111/j.1467-9892.1990.tb00056.x](https://doi.org/10.1111/j.1467-9892.1990.tb00056.x) (4) Shaman, Paul and Robert A. Stine (1988): “The bias of autoregressive coefficient estimators,” *Journal of the American Statistical Association*, 83, 842-848. · [DOI 10.1080/01621459.1988.10478672](https://doi.org/10.1080/01621459.1988.10478672)
