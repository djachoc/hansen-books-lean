[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.6

**Depends on:** none

**Statement.**
**Definition 14.6** The process $e _ {t}$ is **white noise** if $𝔼\left[e _ {t}\right]=0, 𝔼\left[e _ {t}^{2}\right]=\sigma^{2}\lt\infty$, and $\mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-k}\right)=0$ for $k \neq 0$.

**Note (addendum).** Mathematical completion: In standard time-series terminology (Brockwell and Davis (1991, Definition 3.1.1)), `Definition 14.6` defines *weak white noise* $e _ t \sim \mathrm{WN}(0, \sigma^2)$: $𝔼[e _ t^2] \lt \infty$, $𝔼[e _ t] = 0$, $\mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \in [0, \infty)$ independent of $t$, and $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 0$ for all $k \in ℤ \setminus \lbrace0\rbrace$ (so every weak white noise is covariance stationary with $\gamma(0) = \sigma^2$ and $\gamma(k) = 0$ for $k \ne 0$). Note the strict inclusion hierarchy: $\text{i.i.d. }(0, \sigma^2) \subsetneq \text{homoskedastic MDS }(0, \sigma^2) \subsetneq \text{stationary } L^2\text{-MDS }(0, \sigma^2) \subsetneq \mathrm{WN}(0, \sigma^2)$, witnessed by `Example (14.10 MDS that is not iid)` and `Example (14.10 serially uncorrelated non-MDS)`.

**Note.** Section 14.15 White Noise. Source passage: Ch_14/Ch_14.md, lines 599-599; manuscript p. 461.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
