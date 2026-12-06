[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.7 linear GMM population matrices)

**Depends on:** Definition (13.5 overidentified linear IV moment model)

**Statement.**
Let $𝑸=𝔼\left[Z X^{\prime}\right]$ and $\Omega=𝔼\left[Z Z^{\prime} e^{2}\right]$.

**Note (addendum).** Mathematical completion: Entrywise finiteness of $𝑸 = 𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$ holds whenever $𝔼[\Vert Z\Vert\Vert X\Vert] \lt \infty$ (implied by $𝔼\Vert Z\Vert^{2} \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$ in `Assumption 12.1`), while entrywise finiteness of $\Omega = 𝔼[ZZ^{\prime}e^{2}] \in ℝ^{\ell \times \ell}$ holds whenever $𝔼[\Vert Z\Vert^{2}e^{2}] \lt \infty$ (implied under `Assumption 12.2` by Minkowski's inequality $(𝔼[e^{4}])^{1/4} \le (𝔼[Y^{4}])^{1/4} + \Vert\beta\Vert(𝔼\Vert X\Vert^{4})^{1/4} \lt \infty$ and Cauchy–Schwarz $𝔼[\Vert Z\Vert^{2}e^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$). Because $v^{\prime}\Omega v = 𝔼[(v^{\prime}Ze)^{2}] \ge 0$ for all $v \in ℝ^{\ell}$, $\Omega$ is symmetric positive semidefinite, and under $𝔼[Z e] = 0$ (`Assumption 12.1`) it equals the score covariance $\mathop{\mathrm{var}}\nolimits[Ze]$.

**Note.** Section 13.7 Distribution of GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 186-186; manuscript p. 418.
