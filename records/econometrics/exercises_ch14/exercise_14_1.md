[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.1

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition 14.2, Definition (14.7 ergodicity), Theorem 14.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.1** For a scalar time series $Y _ {t}$ define the sample autocovariance and autocorrelation

$$
    \begin{aligned}
    & \widehat{\gamma}(k)=n^{-1} \sum _ {t=k+1}^{n}\left(Y _ {t}-\bar{Y}\right)\left(Y _ {t-k}-\bar{Y}\right) \cr
    & \widehat{\rho}(k)=\frac{\widehat{\gamma}(k)}{\widehat{\gamma}(0)}=\frac{\sum _ {t=k+1}^{n}\left(Y _ {t}-\bar{Y}\right)\left(Y _ {t-k}-\bar{Y}\right)}{\sum _ {t=1}^{n}\left(Y _ {t}-\bar{Y}\right)^{2}} .
    \end{aligned}
$$

Assume the series is strictly stationary, ergodic, strictly stationary, and $𝔼\left[Y _ {t}^{2}\right]\lt\infty$.

Show that $\widehat{\gamma}(k) \underset{p}{\longrightarrow} \gamma(k)$ and $\widehat{\rho}(k) \underset{p}{\longrightarrow} \gamma(k)$ as $n \rightarrow \infty$. (Use the Ergodic Theorem.)

**Note (printed slip).** The exercise asks to show $\widehat{\rho}(k) \xrightarrow{p} \gamma(k)$ as $n \rightarrow \infty$; read $\widehat{\rho}(k) \xrightarrow{p} \rho(k) = \gamma(k)/\gamma(0)$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to strict stationarity (printed twice in the source line), ergodicity, and $𝔼[Y _ t^2] \lt \infty$, well-posedness of the population autocorrelation $\rho(k) = \gamma(k)/\gamma(0)$ (`Definition (14.4 autocorrelations)`) and division by $\widehat{\gamma}(0)$ w.p.a. 1 requires non-degeneracy $\gamma(0) = \mathop{\mathrm{var}}\nolimits[Y _ t] \gt 0$ (and, as noted in the slip note, the second target limit is $\rho(k)$ rather than $\gamma(k)$, with sample size $n \gt k \ge 0$).

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2646-2657; manuscript p. 508.
