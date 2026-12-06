[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.13 long-run variance)

**Depends on:** Definition 14.1

**Statement.**
The matrix $\Omega$ plays a special role in the inference theory for tme series. It is often called the **long-run variance** of $u _ {t}$ as it is the variance of sample means in large samples.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right] \rightarrow \sum _ {\ell=-\infty}^{\infty} \Gamma(\ell) \stackrel{\text { def }}{=} \Omega . \qquad (14.17)
$$

**Note (addendum).** Mathematical completion: Under covariance stationarity (`Definition 14.1`) and absolute summability $\sum _ {\ell=-\infty}^\infty \Vert\Gamma(\ell)\Vert _ F \lt \infty$, the series $\Omega = \sum _ {\ell=-\infty}^\infty \Gamma(\ell)$ converges absolutely in $ℝ^{m \times m}$ (`hansen_2022_probabilitystatistics :: Theorem A.3`). Because $\Gamma(-\ell) = \Gamma(\ell)'$ for every $\ell \in ℤ$, we can write $\Omega = \Gamma(0) + \sum _ {\ell=1}^\infty (\Gamma(\ell) + \Gamma(\ell)')$, so $\Omega' = \Omega$ is symmetric; moreover, by `Result (14.13 convergence of normalized sample mean variance)`, for every $v \in ℝ^m$, $v'\Omega v = \lim _ {n \to \infty} v'\mathop{\mathrm{var}}\nolimits[Z _ n]v = \lim _ {n \to \infty} 𝔼[(v'Z _ n)^2] \ge 0$, proving $\Omega$ is positive semidefinite (${\Omega \ge 0}$; note $\Omega$ can be singular or zero even when $\Gamma(0) \gt 0$, e.g., the overdifferenced $\mathop{\mathrm{MA}}\nolimits(1)$ $Y _ t = e _ t - e _ {t-1}$ has $\gamma(0) = 2\sigma^2 \gt 0$, $\gamma(\pm 1) = -\sigma^2$, and $\Omega = 2\sigma^2 - 2\sigma^2 = 0$!). In spectral analysis (Brockwell and Davis (1991, Theorem 4.3.2)), $\Omega = 2\pi f _ Y(0)$, where $f _ Y(\lambda) = \frac{1}{2\pi}\sum _ {\ell=-\infty}^\infty \Gamma(\ell)e^{-i\ell\lambda}$ is the continuous spectral density matrix at frequency $\lambda = 0$.

**Note.** Section 14.13 CLT for Correlated Observations. Source passage: Ch_14/Ch_14.md, lines 540-540; manuscript p. 460.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
