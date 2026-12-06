[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.1

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
**Definition 14.1** $\left\lbrace Y _ {t}\right\rbrace$ is **covariance or weakly stationary** if the expectation $\mu=$ $𝔼\left[Y _ {t}\right]$ and covariance matrix $\Sigma=\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=𝔼\left[\left(Y _ {t}-\mu\right)\left(Y _ {t}-\mu\right)^{\prime}\right]$ are finite and are independent of $t$, and the **autocovariances**

$$
    \Gamma(k)=\mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t-k}\right)=𝔼\left[\left(Y _ {t}-\mu\right)\left(Y _ {t-k}-\mu\right)^{\prime}\right]
$$

are independent of $t$ for all $k$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, well-posedness of covariance stationarity (weak stationarity) for $Y _ t \in ℝ^m$ requires finite second moments $𝔼\Vert Y _ t\Vert^2 \lt \infty$ for all $t \in ℤ$ (`MemLp Y_t 2 P`), which implies $𝔼\Vert Y _ t\Vert \le (𝔼\Vert Y _ t\Vert^2)^{1/2} \lt \infty$ so $\mu = 𝔼[Y _ t] \in ℝ^m$ is well-defined, and by the Cauchy-Schwarz inequality (`Result (Cauchy-Schwarz Inequality B.32)`) guarantees every cross-entry of $\Gamma(k) = 𝔼[(Y _ t - \mu)(Y _ {t-k} - \mu)'] \in ℝ^{m \times m}$ is automatically finite without an extra hypothesis: for any $u, v \in ℝ^m$, $\vert u'\Gamma(k)v\vert = \vert 𝔼[(u'(Y _ t - \mu))(v'(Y _ {t-k} - \mu))]\vert \le (u'\Gamma(0)u)^{1/2}(v'\Gamma(0)v)^{1/2}$ (giving $\vert\gamma(k)\vert \le \gamma(0)$ and $\gamma(-k) = \gamma(k)$ in the scalar case $m = 1$, and transpose symmetry $\Gamma(-k) = \Gamma(k)'$ since $\Gamma(-k) = 𝔼[(Y _ t - \mu)(Y _ {t+k} - \mu)'] = (𝔼[(Y _ {s} - \mu)(Y _ {s-k} - \mu)'])' = \Gamma(k)'$ with $s = t + k$). Furthermore, any covariance-stationary autocovariance sequence is necessarily Hermitian/block-Toeplitz positive semidefinite: for every $n \ge 1$ and $c _ 1, \dots, c _ n \in ℝ^m$, $\sum _ {i=1}^n \sum _ {j=1}^n c _ i'\Gamma(i - j)c _ j = 𝔼\big[\big(\sum _ {i=1}^n c _ i'(Y _ i - \mu)\big)^2\big] \ge 0$; conversely, by Brockwell and Davis (1991, Theorem 1.5.1) (for $m = 1$) and, for general $m$, the Gaussian construction (Kolmogorov extension of the consistent zero-mean normal finite-dimensional laws with covariances $\Gamma(i - j){}$), any sequence $\Gamma : ℤ \to ℝ^{m \times m}$ satisfying $\Gamma(-k) = \Gamma(k)'$ and this block-Toeplitz positive-semidefiniteness condition is the autocovariance function of a Gaussian strictly and covariance stationary process.

**Note.** In the univariate case the variance is written sigma^2 and the autocovariances gamma(k), with symmetry Gamma(-k) = Gamma(k)' and gamma(-k) = gamma(k). Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 97-103; manuscript p. 448.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
