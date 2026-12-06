[Probability and Statistics: records](../README.md) / [`examples_ch15`](README.md)

### Example (Section 15.5 Numerical Calculation)

**Depends on:** Definition (15.4 James-Stein estimator), Theorem 15.3, Theorem 15.5, Theorem 5.23

**Statement.**
We numerically calculate the MSE of $\widetilde{\theta} _ {\mathrm{JS}}$ (15.6) and plot the results in Figure 15.1. As we show below, $J _ {K}$ is a function of $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

We plot mse $[\widetilde{\theta}] / K$ as a function of $\lambda / K$ for $K=4,6,12$, and 48. The plots are uniformly below 1 (the normalized MSE of the MLE) and substantially so for small and moderate values of $\lambda$. The MSE falls as $K$ increases, demonstrating that the MSE reductions are more substantial when $K$ is large. The MSE increases with $\lambda$, appearing to asymptote to $K$ which is the MSE of $\widehat{\theta}$.

The plots require numerical evaluation of $J _ {K}$. A computational formula requires a technical calculation.

From Theorem 5.23 the random variable $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}$ is distributed $\chi _ {K}^{2}(\lambda)$, a non-central chi-square random variable with degree of freedom $K$ and non-centrality parameter $\lambda$, with density defined in (3.4). Using this definition we can calculate an explicit formula for $J _ {K}$.

This sum is a convergent series. For the computations reported in Figure 15.1 we compute $J _ {K}$ by evaluating the first 200 terms in the series.

*[Figure 15.1: image not reproduced; see manuscript p. 309.]*

Figure 15.1: MSE of James-Stein Estimator

**Referenced equations:**

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.6)
$$

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

**Note (addendum).** Mathematical completion: Three analytical facts clarify and prove the qualitative and numerical claims for Figure 15.1 ($K \gt 2$): (1) *Strict* $\lambda$*-monotonicity and* $\lambda \to \infty$ *asymptote*: Writing $p _ {i}(\lambda) = \frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!}$ ($p _ {-1} := 0$), $\partial _ {\lambda}p _ {i}(\lambda) = \frac{1}{2}(p _ {i-1}(\lambda) - p _ {i}(\lambda))$ satisfies $\sum _ {i=0}^{\infty}\vert\partial _ {\lambda}p _ {i}(\lambda)\vert/(K + 2i - 2) \le \frac{1}{K - 2}$, justifying termwise differentiation of (15.7) (`Theorem A.22`; Bass (2024, Theorem 7.9)) and re-indexing to $J _ {K}^{\prime}(\lambda) = \frac{1}{2}\sum _ {j=0}^{\infty}p _ {j}(\lambda)(\frac{1}{K + 2j} - \frac{1}{K + 2j - 2}) = -\sum _ {j=0}^{\infty}\frac{p _ {j}(\lambda)}{(K + 2j)(K + 2j - 2)} \lt 0$, so $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}] = K - (K - 2)^{2}J _ {K}(\lambda)$ is strictly increasing in $\lambda$. Writing $J _ {K}(\lambda) = 𝔼[(K - 2 + 2N _ {\lambda})^{-1}]$ for $N _ {\lambda} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ (`Result (3.6 Poisson moments)`), Chebyshev's inequality on $\lbrace N _ {\lambda} \le \lambda/4\rbrace$ gives $0 \lt J _ {K}(\lambda) \le \frac{8}{(K - 2)\lambda} + \frac{1}{K - 2 + \lambda/2} \to 0$ as $\lambda \to \infty$ (with $\lambda J _ {K}(\lambda) \to 1$; Lehmann and Casella (1998, p. 407); Tsybakov (2009, Proposition 3.1)), proving $\lim _ {\lambda \to \infty}\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}] = K$. (2) *Normalized vs. raw MSE as* $K$ *increases*: Raw $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}]$ does *not* fall as $K$ increases (at $\lambda = 0$ it equals ${2}$ for all $K \gt 2$, and for ${\lambda \gt 0}$ it increases with $K$); what falls with $K$ is the plotted *normalized* ratio $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}]/K$. At any fixed horizontal-axis ratio $\tau := \lambda/K \ge 0$, $2N _ {\tau K}/K \xrightarrow{p} \tau$ and $(1 - 2/K + 2N _ {\tau K}/K)^{-1} \le 3$ ($K \ge 3$), so Bass (2024, Theorem 7.9) gives $\lim _ {K \to \infty}\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}] (\tau K)/K = 1 - (1 + \tau)^{-1} = \frac{\tau}{1 + \tau}$, attaining the infeasible oracle ratio $K\lambda/[K(K + \lambda)]$ of `Theorem 15.2` (Efron and Morris (1973); Tsybakov (2009, Lemma 3.10)). (3) *Series truncation*: Truncating (15.7) to $0 \le i \le 199$ incurs a nonnegative tail bounded by $\frac{1}{K + 398}ℙ[N _ {\lambda} \ge 200]$, which is negligible when $\lambda/2 \ll 200$ (for $K = 48$, if $\lambda/K \gt 400/48 \approx 8.33$ then $\lambda/2 \gt 200$ and more than ${200}$ terms are required).

**Note.** Theorem 15.5 gives the series used between the two passages. Figure 15.1 plots MSE divided by K against λ divided by K. The plotted ratio approaches one, corresponding to raw MSE approaching K. Section 15.5 Numerical Calculation. Source passage: Ch_15/Ch_15.md, lines 177-183, 193-197; manuscript p. 308-309.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Efron, Bradley and Carl Morris (1973): “Stein's estimation rule and its competitors: An empirical Bayes approach,” *Journal of the American Statistical Association*, 68, 117-130. · [DOI 10.1080/01621459.1973.10481350](https://doi.org/10.1080/01621459.1973.10481350) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
