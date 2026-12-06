[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.4 autocorrelations)

**Depends on:** Definition 14.1

**Statement.**
The autocovariances summarize the linear dependence between $Y _ {t}$ and its lags. A scale-free measure of linear dependence in the univariate case are the **autocorrelations**

$$
    \rho(k)=\mathop{\mathrm{corr}}\nolimits\left(Y _ {t}, Y _ {t-k}\right)=\frac{\mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t-k}\right)}{\sqrt{\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] \mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]}}=\frac{\gamma(k)}{\sigma^{2}}=\frac{\gamma(k)}{\gamma(0)} .
$$

Notice by symmetry that $\rho(-k)=\rho(k)$.

**Note (printed slip).** The autocorrelation display prints $\mathop{\mathrm{var}}\nolimits[Y _ {t-1}]$ under the square root in $\mathop{\mathrm{corr}}\nolimits(Y _ {t}, Y _ {t-k})$; read $\mathop{\mathrm{var}}\nolimits[Y _ {t-k}]$ (both equal $\sigma^{2}$ under covariance stationarity).

**Note (addendum).** Mathematical completion: Well-posedness of $\rho(k) = \gamma(k)/\gamma(0)$ requires both covariance stationarity ($𝔼[Y _ t^2] \lt \infty$) and non-degeneracy $\gamma(0) = \sigma^2 = \mathop{\mathrm{var}}\nolimits[Y _ t] \gt 0$ (excluding constant processes $Y _ t = \mu$ $ℙ$-a.s., for which $\gamma(0) = 0$ leaves ${0}/0$ undefined). Under $0 \lt \gamma(0) \lt \infty$, `Definition 14.1` and Cauchy-Schwarz immediately yield $\rho(0) = 1$, evenness $\rho(-k) = \rho(k)$, $\vert\rho(k)\vert \le 1$ for all $k \in ℤ$ (with $\rho(k) = \pm 1$ iff $Y _ t - \mu = \pm(Y _ {t-k} - \mu)$ $ℙ$-a.s.), and positive semidefiniteness of every finite Toeplitz correlation matrix $[\rho(i - j)] _ {i,j=1}^n = \gamma(0)^{-1}[\gamma(i - j)] _ {i,j=1}^n \ge 0$ (Brockwell and Davis (1991, Proposition 1.5.1)).

**Note.** Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 111-117; manuscript p. 448.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
