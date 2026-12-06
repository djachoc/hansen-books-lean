<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch15.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 2 entries (2 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 15.5 Numerical Calculation)

**Depends on:** Definition (15.4 James-Stein estimator), Theorem 15.3, Theorem 15.5, Theorem 5.23

**Statement.**
We numerically calculate the MSE of $\widetilde{\theta}_{\mathrm{JS}}$ (15.6) and plot the results in Figure 15.1. As we show below, $J_{K}$ is a function of $\lambda=\theta^{\prime} \boldsymbol{V}^{-1} \theta$.

We plot mse $[\widetilde{\theta}] / K$ as a function of $\lambda / K$ for $K=4,6,12$, and 48. The plots are uniformly below 1 (the normalized MSE of the MLE) and substantially so for small and moderate values of $\lambda$. The MSE falls as $K$ increases, demonstrating that the MSE reductions are more substantial when $K$ is large. The MSE increases with $\lambda$, appearing to asymptote to $K$ which is the MSE of $\widehat{\theta}$.

The plots require numerical evaluation of $J_{K}$. A computational formula requires a technical calculation.

From Theorem 5.23 the random variable $\widehat{\theta}^{\prime} \boldsymbol{V}^{-1} \widehat{\theta}$ is distributed $\chi_{K}^{2}(\lambda)$, a non-central chi-square random variable with degree of freedom $K$ and non-centrality parameter $\lambda$, with density defined in (3.4). Using this definition we can calculate an explicit formula for $J_{K}$.

This sum is a convergent series. For the computations reported in Figure 15.1 we compute $J_{K}$ by evaluating the first 200 terms in the series.

*[Figure 15.1: image not reproduced; see manuscript p. 309.]*

Figure 15.1: MSE of James-Stein Estimator

**Referenced equations:**

$$
\widetilde{\theta}_{\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \boldsymbol{V}^{-1} \widehat{\theta}}\right) \widehat{\theta} . \tag{15.6}
$$

$$
f(x)=\sum_{i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f_{r+2 i}(x), \quad x>0 \tag{3.4}
$$

**Note (addendum).** Mathematical completion: Three analytical facts clarify and prove the qualitative and numerical claims for Figure 15.1 ($K > 2$): (1) *Strict $\lambda$-monotonicity and $\lambda \to \infty$ asymptote*: Writing $p_{i}(\lambda) = \frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!}$ ($p_{-1} := 0$), $\partial_{\lambda}p_{i}(\lambda) = \frac{1}{2}(p_{i-1}(\lambda) - p_{i}(\lambda))$ satisfies $\sum_{i=0}^{\infty}|\partial_{\lambda}p_{i}(\lambda)|/(K + 2i - 2) \le \frac{1}{K - 2}$, justifying termwise differentiation of (15.7) (`Theorem A.22`; Bass (2024, Theorem 7.9)) and re-indexing to $J_{K}^{\prime}(\lambda) = \frac{1}{2}\sum_{j=0}^{\infty}p_{j}(\lambda)(\frac{1}{K + 2j} - \frac{1}{K + 2j - 2}) = -\sum_{j=0}^{\infty}\frac{p_{j}(\lambda)}{(K + 2j)(K + 2j - 2)} < 0$, so $\operatorname{mse}[\widetilde{\theta}_{\mathrm{JS}}] = K - (K - 2)^{2}J_{K}(\lambda)$ is strictly increasing in $\lambda$. Writing $J_{K}(\lambda) = \mathbb{E}[(K - 2 + 2N_{\lambda})^{-1}]$ for $N_{\lambda} \sim \operatorname{Poisson}(\lambda/2)$ (`Result (3.6 Poisson moments)`), Chebyshev's inequality on $\{N_{\lambda} \le \lambda/4\}$ gives $0 < J_{K}(\lambda) \le \frac{8}{(K - 2)\lambda} + \frac{1}{K - 2 + \lambda/2} \to 0$ as $\lambda \to \infty$ (with $\lambda J_{K}(\lambda) \to 1$; Lehmann and Casella (1998, p. 407); Tsybakov (2009, Proposition 3.1)), proving $\lim_{\lambda \to \infty}\operatorname{mse}[\widetilde{\theta}_{\mathrm{JS}}] = K$. (2) *Normalized vs. raw MSE as $K$ increases*: Raw $\operatorname{mse}[\widetilde{\theta}_{\mathrm{JS}}]$ does *not* fall as $K$ increases (at $\lambda = 0$ it equals $2$ for all $K > 2$, and for $\lambda > 0$ it increases with $K$); what falls with $K$ is the plotted *normalized* ratio $\operatorname{mse}[\widetilde{\theta}_{\mathrm{JS}}]/K$. At any fixed horizontal-axis ratio $\tau := \lambda/K \ge 0$, $2N_{\tau K}/K \xrightarrow{p} \tau$ and $(1 - 2/K + 2N_{\tau K}/K)^{-1} \le 3$ ($K \ge 3$), so Bass (2024, Theorem 7.9) gives $\lim_{K \to \infty}\operatorname{mse}[\widetilde{\theta}_{\mathrm{JS}}](\tau K)/K = 1 - (1 + \tau)^{-1} = \frac{\tau}{1 + \tau}$, attaining the infeasible oracle ratio $K\lambda/[K(K + \lambda)]$ of `Theorem 15.2` (Efron and Morris (1973); Tsybakov (2009, Lemma 3.10)). (3) *Series truncation*: Truncating (15.7) to $0 \le i \le 199$ incurs a nonnegative tail bounded by $\frac{1}{K + 398}\mathbb{P}[N_{\lambda} \ge 200]$, which is negligible when $\lambda/2 \ll 200$ (for $K = 48$, if $\lambda/K > 400/48 \approx 8.33$ then $\lambda/2 > 200$ and more than $200$ terms are required).

**Note.** Theorem 15.5 gives the series used between the two passages. Figure 15.1 plots MSE divided by K against λ divided by K. The plotted ratio approaches one, corresponding to raw MSE approaching K. Section 15.5 Numerical Calculation. Source passage: Ch_15/Ch_15.md, lines 177-183, 193-197; manuscript p. 308-309.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Efron, Bradley and Carl Morris (1973): “Stein's estimation rule and its competitors: An empirical Bayes approach,” *Journal of the American Statistical Association*, 68, 117-130. · [DOI 10.1080/01621459.1973.10481350](https://doi.org/10.1080/01621459.1973.10481350) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Example (15.7 positive-part MSE comparison)

**Depends on:** Definition (15.4 James-Stein estimator), Definition (15.7 positive-part James-Stein estimator), Theorem 15.3, Theorem 15.7

**Statement.**
To illustrate the improvement in MSE, Figure 15.2 plots the MSE of the unadjusted and positive-part James-Stein estimators for $K=4$ and $K=12$. For $K=4$ the positive-part estimator has meaningfully reduced MSE relative to the unadjusted estimator, especially for small values of $\lambda$. For $K=12$ the difference between the estimators is smaller.

*[Figure 15.2: image not reproduced; see manuscript p. 311.]*

Figure 15.2: MSE of Positive-Part James-Stein Estimator

**Note (addendum).** Mathematical completion: At $\lambda = 0$ ($\theta = 0$), `Theorem 15.3` and `Theorem 15.5` give $\operatorname{mse}[\widetilde{\theta}_{\mathrm{JS}}] = 2$, while only the $i = 0$ term survives in `Theorem 15.7` ($0^{0} = 1$), giving $\operatorname{mse}[\widetilde{\theta}^{+}] = 2 - 2KF_{K}(K - 2) + KF_{K+2}(K - 2) + (K - 2)F_{K-2}(K - 2)$. For every $r > 0$ and $t > 0$, differentiating $f_{r+2}(t)$ and applying $\frac{r}{t}f_{r+2}(t) = f_{r}(t)$ (`Result (15.9 noncentral chi-square density recurrence)` at $\lambda = 0$) gives $2f_{r+2}^{\prime}(t) = f_{r}(t) - f_{r+2}(t)$; integrating over $(0, x]$ via `Theorem A.20` (since $\lim_{t \downarrow 0}f_{r+2}(t) = 0$) yields $F_{r}(x) - F_{r+2}(x) = 2f_{r+2}(x)$. Substituting $F_{K+2}(K - 2) = F_{K}(K - 2) - 2f_{K+2}(K - 2)$ and $F_{K-2}(K - 2) = F_{K}(K - 2) + 2f_{K}(K - 2)$ together with $Kf_{K+2}(K - 2) = (K - 2)f_{K}(K - 2)$ cancels all density terms identically, leaving $\operatorname{mse}[\widetilde{\theta}^{+}] = 2(1 - F_{K}(K - 2)) = 2\,\mathbb{P}[\chi^{2}_{K} > K - 2]$. Thus in normalized units $\operatorname{mse}/K$ at $\lambda = 0$, $K = 4$ drops from $0.500$ to $e^{-1} \approx 0.368$ (vertical gap $0.132$), whereas $K = 12$ drops from $0.167$ to $\approx 0.103$ (vertical gap $0.064$); the vertical gap $2F_{K}(K - 2)/K \sim 1/K$ shrinks with $K$ because $(\chi^{2}_{K} - K)/\sqrt{2K} \xrightarrow{d} \mathrm{N}(0, 1)$ implies $F_{K}(K - 2) \to 1/2$, even though the relative risk reduction at $\lambda = 0$ approaches $50\%$ as $K \to \infty$.

**Note.** Figure 15.2 compares normalized MSE curves for K = 4 and K = 12. Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 252-252, 256-258; manuscript p. 310-311.
