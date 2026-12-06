[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.29 identification from autocorrelation function)

**Depends on:** Definition (14.4 autocorrelations)

**Statement.**
The parameters of a model are identified if the parameters are uniquely determined by the probability distribution of the observations. In the case of linear time series analysis we typically focus on the first two moments of the observations (means, variances, covariances). We therefore say that the coefficients of a stationary MA, AR, or ARMA model are **identified** if they are uniquely determined by the autocorrelation function. That is, given the autocorrelation function $\rho(k)$, are the coefficients unique?

**Note (addendum).** Mathematical completion: Formally, let $𝒫$ be a statistical model of non-degenerate covariance-stationary processes ($\gamma _ \vartheta(0) \gt 0$) indexed by a parameter $\vartheta \in \Theta$, inducing the autocorrelation map $\Phi : \Theta \to ℝ^{ℕ}$, $\Phi(\vartheta) := (\rho _ \vartheta(k)) _ {k \ge 1}$. A parameter functional $g(\vartheta)$ is *identified from the autocorrelation function* on $\Theta$ iff $\Phi(\vartheta _ 1) = \Phi(\vartheta _ 2) \implies g(\vartheta _ 1) = g(\vartheta _ 2)$ for all $\vartheta _ 1, \vartheta _ 2 \in \Theta$ (Brockwell and Davis (1991, Section 3.5)). Note that $(\rho(k)) _ {k \ge 1}$ is scale-invariant ($\widetilde{Y} _ t = c Y _ t$ for $c \gt 0$ has identical $\rho(k){}$), so identifying the innovation variance $\sigma^2$ and mean $\mu$ additionally requires the unconditional mean $𝔼[Y _ t] = \mu$ and variance $\gamma(0)$ (together $(\gamma(k)) _ {k \in ℤ}$ determines the entire second-order structure and, for zero-mean Gaussian processes, the entire finite-dimensional probability law!).

**Note.** Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1260-1260; manuscript p. 477.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
