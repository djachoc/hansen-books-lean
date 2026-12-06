[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.13

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.20 James-Stein estimator), Definition (28.22 positive-part James-Stein estimator), Theorem 28.12, hansen_2022_probabilitystatistics :: Theorem 15.6

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ with $K\gt2$ and $𝑾=𝑽^{-1}$; inherited: Theorem 28.12.

**Delivers.** Strict uniform WMSE dominance $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]$ of the positive-part James-Stein estimator over the unadjusted James-Stein estimator.

**Statement.**
**Theorem 28.13** Under the assumptions of Theorem 28.12

$$
    \text { wmse }\left[\widetilde{\theta}^{+}\right]\lt\text {wmse }[\widetilde{\theta}] . \qquad (28.26)
$$

**Proof.** Not proved in source. The book says: "For a proof see Theorem 15.6 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (valid reflection-symmetry proof of Baranchik (1964)): Note that the printed proof in `hansen_2022_probabilitystatistics :: Theorem 15.6` asserts a realisation-by-realisation inequality that fails whenever $\theta^{\prime}𝑽^{-1}\widehat{\theta} \lt -(K - 2 - \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta})/2$ on $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K - 2\rbrace$. A valid proof (Baranchik (1964); Lehmann and Casella (1998, Theorem 5.5.4); Tsybakov (2009, Lemma 3.9)) sets $𝑽 \gt 0$, $K \gt 2$, $z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$), and $Q _ {K} = \Vert z\Vert^{2}$. On $\lbrace Q _ {K} \ge K - 2\rbrace$, $\widetilde{\theta}^{+} = \widetilde{\theta}$, so the weighted loss difference $\Delta(z) := (\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta) - (\widetilde{\theta}^{+} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta}^{+} - \theta)$ vanishes; on the symmetric open ball $B := \lbrace z \in ℝ^{K} : 0 \lt \Vert z\Vert^{2} \lt K - 2\rbrace$, $\widetilde{\theta}^{+} = 0$ and $𝑽^{-1/2}\widetilde{\theta} = -(\frac{K - 2}{\Vert z\Vert^{2}} - 1)z$, so $\Delta(z) = \Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} + 2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)$. For $K \gt 2$, both terms lie in $L^{1}$ since $\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} \le (K - 2)^{2}\Vert z\Vert^{-2}$, $2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)\vert\mu^{\prime}z\vert \le 2(K - 2)\Vert\mu\Vert\thinspace\Vert z\Vert^{-1}$, and $𝔼[\Vert z\Vert^{-2}] \lt \infty$. Because $K \gt 2$, $B$ has positive Gaussian probability and $\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} \gt 0$ throughout $B$, giving $𝔼[\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2}\mathbb{1} _ {B}(z)] \gt 0$. For the second term, since $B = -B$, substituting $z \mapsto -z$ and averaging against $\phi(z - \mu) = (2\pi)^{-K/2}e^{-(\Vert z\Vert^{2} + \Vert\mu\Vert^{2})/2}e^{\mu^{\prime}z}$ yields $𝔼[2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)\mathbb{1} _ {B}(z)] = 2(2\pi)^{-K/2}e^{-\Vert\mu\Vert^{2}/2}\int _ {B}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)e^{-\Vert z\Vert^{2}/2}(\mu^{\prime}z)\sinh(\mu^{\prime}z)\thinspace dz \ge 0$ since $\frac{K - 2}{\Vert z\Vert^{2}} - 1 \gt 0$ on $B$ and $u\sinh u \ge 0$ for all $u \in ℝ$. Adding the two expectations proves $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^{+}] \lt \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]$ for all $\theta \in ℝ^{K}$ (with exact closed-form chi-square CDF representation proved via Lipschitz regularization across $\lbrace Q _ {K} = K - 2\rbrace$ in `hansen_2022_probabilitystatistics :: Theorem 15.7`).

**Note.** Section 28.22 Positive Part Estimator. Source passage: Ch_28/Ch_28.md, lines 1073-1077; manuscript p. 898.

**Note (references).** (1) Baranchik, Alvin J. (1964): “Multiple regression and estimation of the mean of a multivariate normal distribution,” Technical Report 51, Department of Statistics, Stanford University. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/PositivePartRisk.lean#L42-L387)
