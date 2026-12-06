[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.12

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.19 Stein-Rule estimator), hansen_2022_probabilitystatistics :: Theorem 15.3

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ of dimension $K\gt2$, Stein-Rule estimator $\widetilde{\theta}$ in (28.25), and $𝑾=𝑽^{-1}$.

**Delivers.** Uniform WMSE dominance $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ for $0\lt c\lt2(K-2)$, optimal constant $c=K-2$, and exact WMSE $K-(K-2)^2𝔼[Q _ K^{-1}]$ with $Q _ K\sim\chi _ K^2(\lambda)$.

**Statement.**
**Theorem 28.12** Assume that $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽), \widetilde{\theta}$ is defined in (28.25), and $K\gt2$.

1. If $0\lt c\lt2(K-2)$ then wmse $[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$.
2. The WMSE is minimized by setting $c=K-2$ and equals

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K-(K-2)^{2} 𝔼\left[Q _ {K}^{-1}\right]
$$

where $Q _ {K} \sim \chi _ {K}^{2}(\lambda)$.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (28.25)
$$

**Proof.** Not proved in source. The book says: "See Theorem 15.3 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (complete regularized Stein's Lemma proof of James and Stein (1961) and general weight-matrix $𝑾$ extension): Assume $𝑽 \gt 0$ and $K \gt 2$ ($K \ge 3$), and set $Z := 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$, $\lambda = \Vert\mu\Vert^{2} = \theta^{\prime}𝑽^{-1}\theta$) so $Q _ {K} := \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = \Vert Z\Vert^{2} \sim \chi _ {K}^{2}(\lambda)$ (`hansen_2022_probabilitystatistics :: Theorem 15.3`; Tsybakov (2009, Theorem 3.3)). (1) *Sharpness of* $K \gt 2$: Since the Gaussian density $\phi(z - \mu)$ is bounded and strictly positive at $z = 0$, in spherical coordinates ($dz = r^{K-1}\thinspace d\sigma\thinspace dr$) $𝔼[Q _ {K}^{-1}] = 𝔼[\Vert Z\Vert^{-2}]$ is finite if and only if $\int _ {0}^{1}r^{K-3}\thinspace dr \lt \infty$, i.e. $K \gt 2$ (for $K \in \lbrace1, 2\rbrace$ and $c \ne 0$, $𝔼[Q _ {K}^{-1}] = +\infty$ and $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = +\infty$; for $K \gt 2$, Poisson-mixture integration `hansen_2022_probabilitystatistics :: Theorem 15.5` gives $0 \lt \frac{e^{-\lambda/2}}{K - 2} \le 𝔼[Q _ {K}^{-1}] = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!(K + 2i - 2)} \le \frac{1}{K - 2} \lt \infty$). (2) *Regularized Stein's Lemma derivation*: Expanding $(\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta) = \Vert Z - \mu - cZ/\Vert Z\Vert^{2}\Vert^{2} = \Vert Z - \mu\Vert^{2} + c^{2}\Vert Z\Vert^{-2} - 2c\frac{Z^{\prime}(Z - \mu)}{\Vert Z\Vert^{2}}$, Cauchy–Schwarz gives $𝔼[\Vert Z\Vert^{-1}\Vert Z - \mu\Vert] \le (𝔼[Q _ {K}^{-1}]K)^{1/2} \lt \infty$. To bypass the origin pole of $z/\Vert z\Vert^{2}$, define $g _ {\epsilon}(z) := z/(\Vert z\Vert^{2} + \epsilon) \in C^{\infty}(ℝ^{K})$ (${\epsilon \gt 0}$), which is bounded with bounded Jacobian $Dg _ {\epsilon}(z) = (\Vert z\Vert^{2} + \epsilon)^{-1}𝑰 _ {K} - 2(\Vert z\Vert^{2} + \epsilon)^{-2}zz^{\prime}$. Coordinatewise integration by parts against $\phi(z - \mu)$ (Stein (1981, Lemma 1); `hansen_2022_probabilitystatistics :: Theorem 15.4`) gives $𝔼[g _ {\epsilon}(Z)^{\prime}(Z - \mu)] = 𝔼[\mathop{\mathrm{tr}}\nolimits(Dg _ {\epsilon}(Z))] = 𝔼[\frac{K(\Vert Z\Vert^{2} + \epsilon) - 2\Vert Z\Vert^{2}}{(\Vert Z\Vert^{2} + \epsilon)^{2}}]$. Since $\vert g _ {\epsilon}(Z)^{\prime}(Z - \mu)\vert \le \Vert Z\Vert^{-1}\Vert Z - \mu\Vert \in L^{1}$ and $\vert\mathop{\mathrm{tr}}\nolimits(Dg _ {\epsilon}(Z))\vert \le (K + 2)\Vert Z\Vert^{-2} \in L^{1}$, Dominated Convergence as ${\epsilon \downarrow 0}$ yields $𝔼[\frac{Z^{\prime}(Z - \mu)}{\Vert Z\Vert^{2}}] = (K - 2)𝔼[Q _ {K}^{-1}]$. Hence $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = K - c(2(K - 2) - c)𝔼[Q _ {K}^{-1}]$, which is strictly $\lt K$ iff $0 \lt c \lt 2(K - 2)$ and uniquely minimized at $c = K - 2$ with minimum $K - (K - 2)^{2}𝔼[Q _ {K}^{-1}]$. (3) *General weight matrix* $𝑾 \gt 0$ (Bock (1975, Theorem 2); Hansen (2016, Theorem 1)): Under arbitrary quadratic loss $(\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta)$, applying Stein's Lemma to $g _ {\epsilon}(z) = 𝑽^{1/2}𝑾𝑽^{1/2}z/(\Vert z\Vert^{2} + \epsilon)$ and `Result (Quadratic Inequality B.18)` ($z^{\prime}𝑽^{1/2}𝑾𝑽^{1/2}z \le \lambda _ {\max}(𝑽𝑾)\Vert z\Vert^{2}$) yields $\mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widetilde{\theta}] - \mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta}] = 𝔼[\frac{(c^{2} + 4c)Z^{\prime}𝑽^{1/2}𝑾𝑽^{1/2}Z - 2c\mathop{\mathrm{tr}}\nolimits(𝑽𝑾)\Vert Z\Vert^{2}}{\Vert Z\Vert^{4}}] \le c[(c + 4)\lambda _ {\max}(𝑽𝑾) - 2\mathop{\mathrm{tr}}\nolimits(𝑽𝑾)]𝔼[Q _ {K}^{-1}] \lt 0$ whenever the effective dimension satisfies $d _ {\mathrm{eff}}(𝑽𝑾) := \mathop{\mathrm{tr}}\nolimits(𝑽𝑾)/\lambda _ {\max}(𝑽𝑾) \gt 2$ and $0 \lt c \lt 2(d _ {\mathrm{eff}}(𝑽𝑾) - 2)$.

**Note.** Section 28.20 James-Stein Shrinkage Estimator. Source passage: Ch_28/Ch_28.md, lines 1010-1017; manuscript p. 896.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) James, William and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (5) Stein, Charles M. (1981): “Estimation of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 9, 1135-1151. · [DOI 10.1214/aos/1176345632](https://doi.org/10.1214/aos/1176345632) (6) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L193-L211). Also: [`theorem_28_12`](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L156-L191)
