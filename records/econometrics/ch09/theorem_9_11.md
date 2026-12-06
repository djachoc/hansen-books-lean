[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.11

**Depends on:** Definition (9.23 vector local alternatives), Definition (9.9 Wald statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4, Theorem 5.3

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, vector local alternatives at the inverse-square-root sample-size rate, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** A noncentral chi-square limit for the Wald statistic and the corresponding local rejection probability.

**Statement.**
**Theorem 9.11** Under Assumptions 7.2, 7.3, 7.4, and $\theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h$, then $W \underset{d}{\longrightarrow} \chi _ {q}^{2}(\lambda)$ where $\lambda=h^{\prime} 𝑽 _ {\theta}^{-1} h$. Furthermore, for $c$ such that $ℙ\left[\chi _ {q}^{2}\gt c\right]=$ $\alpha, ℙ[W\gt c] \longrightarrow ℙ\left[\chi _ {q}^{2}(\lambda)\gt c\right]$.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.19)
$$

**Proof.**
Under (9.19),

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right)=\sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right)+h \underset{d}{\longrightarrow} Z _ {h} \sim \mathrm{\nobreakspace N}\left(h, 𝑽 _ {\theta}\right),
$$

a normal random vector with mean $h$ and covariance matrix $𝑽 _ {\theta}$.

Applied to the Wald statistic we find

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)\underset{d}{\longrightarrow} Z _ {h}^{\prime} 𝑽 _ {\theta}^{-1} Z _ {h} \sim \chi _ {q}^{2}(\lambda) \qquad (9.20)
$$

where $\lambda=h^{\prime} 𝑽^{-1} h$. $\chi _ {q}^{2}(\lambda)$ is a non-central chi-square random variable with non-centrality parameter $\lambda$. (Theorem 5.3.6.)

The convergence (9.20) shows that under the local alternatives (9.19), $W \xrightarrow[d]{ } \chi _ {q}^{2}(\lambda)$. This generalizes the null asymptotic distribution which obtains as the special case $\lambda=0$. We can use this result to obtain a continuous asymptotic approximation to the power function. For any significance level ${\alpha\gt0}$ set the asymptotic critical value $c$ so that $ℙ\left[\chi _ {q}^{2}\gt c\right]=\alpha$. Then as $n \rightarrow \infty$,

$$
    ℙ[W\gt c] \longrightarrow ℙ\left[\chi _ {q}^{2}(\lambda)\gt c\right] \stackrel{\text { def }}{=} \pi(\lambda) .
$$

The asymptotic local power function $\pi(\lambda)$ depends only on $\alpha, q$, and $\lambda$.

**Note (printed slip).** Just after (9.20) the non-centrality parameter is printed λ = h′V⁻¹h; the matrix is Vθ, as in (9.20) and in the statement of the theorem, so λ = h′Vθ⁻¹h.

**Note (addendum).** Mathematical completion (triangular-array proof, noncentrality convention, Pitman local equivalence of the trinity $W, J^{\ast}, H, S$, and strict monotonicity of $\pi(\lambda){}$): (1) *Triangular-array proof and noncentrality convention*: Under the vector triangular-array conditions of `Theorem 9.10` ($r \in C^{1}(U)$ near $\beta _ {0}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ solving $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ with $h = 𝑹^{\prime}d$, uniform fourth-moment integrability under $ℙ _ {n}$, and $𝑽 _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ with $\widehat{𝑽} _ {\beta,n} \xrightarrow{p} 𝑽 _ {\beta}$), row-wise MVT around $\beta _ {n}$ and the Lindeberg–Feller CLT (`Theorem 6.4`) yield $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \mathrm{N}(𝟎, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta,n} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$, whence $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {0}) = \sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) + h \xrightarrow{d} Z _ {h} \sim \mathrm{N}(h, 𝑽 _ {\theta})$. Setting $U := 𝑽 _ {\theta}^{-1/2}Z _ {h} \sim \mathrm{N}(𝑽 _ {\theta}^{-1/2}h, 𝑰 _ {q})$, Slutsky's theorem (`Theorem 6.7`) and item 6 of `Theorem 5.3` (which the proof writes with a `.6` sub-item suffix) give $W \xrightarrow{d} Z _ {h}^{\prime}𝑽 _ {\theta}^{-1}Z _ {h} = U^{\prime}U \sim \chi _ {q}^{2}(\lambda)$ with $\lambda = \Vert 𝑽 _ {\theta}^{-1/2}h\Vert^{2} = h^{\prime}𝑽 _ {\theta}^{-1}h = d^{\prime}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}d \ge 0$ (matching `hansen_2022_probabilitystatistics :: Definition (3.19 non-central chi-square distribution)` and `hansen_2022_probabilitystatistics :: Theorem 5.22`, where $\chi _ {q}^{2}(\lambda)$ has $\mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ mixture weights $w _ {m}(\lambda) = e^{-\lambda/2}\frac{(\lambda/2)^{m}}{m!}$ over $\chi _ {q+2m}^{2}$, `hansen_2022_probabilitystatistics :: Theorem 5.23`; some external texts define the noncentrality parameter as $\lambda/2$). Continuity of the $\chi _ {q}^{2}(\lambda)$ CDF on $(0, \infty)$ gives $ℙ _ {n}[W \gt c] \to ℙ[\chi _ {q}^{2}(\lambda) \gt c] = \pi(\lambda)$ at $c = G _ {q}^{-1}(1 - \alpha) \gt 0$. (2) *Pitman local equivalence of* $W, J^{\ast}, H$ *(and* $W^{0}, J^{0}, q F, S$ *under homoskedasticity)*: When $𝑽 _ {\beta} \gt 0$, under $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ feasibility of $\beta _ {0} \in B _ {0}$ yields $J^{\ast}(\widetilde{\beta} _ {\mathrm{emd}}) \le J^{\ast}(\beta _ {0}) = O _ {p}(1)$, so $\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0} = O _ {p}(n^{-1/2})$; row-wise MVT $0 = r(\widetilde{\beta} _ {\mathrm{emd}}) - \theta _ {0} = 𝑹 _ {n}^{\ast\prime}(\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0})$ and the Lagrange FOC $\widehat{𝑽} _ {\beta,n}^{-1}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑹} _ {\mathrm{md}}\widetilde{\lambda}$ give $\sqrt{n}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑽 _ {\beta}𝑹𝑽 _ {\theta}^{-1}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n}) + h] + o _ {p}(1) = 𝑽 _ {\beta}𝑹𝑽 _ {\theta}^{-1}\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {0}) + o _ {p}(1)$, proving $J^{\ast} = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}(\lambda)$ and $H = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}(\lambda)$ (and under $𝔼 _ {n}[e _ {n,i}^{2} \mid X _ {n,i}] = \sigma^{2} \gt 0$, $W^{0}, J^{0}, q F, S$ likewise equal $W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}(\lambda)$, sharing identical first-order local power; Newey and McFadden (1994, Theorem 9.2); van der Vaart (1998, Theorem 16.7)). (3) *Strict monotonicity of* $\pi(\lambda)$: Differentiating $\pi(\lambda) = \sum _ {m=0}^{\infty}e^{-\lambda/2}\frac{(\lambda/2)^{m}}{m!}\bar{G} _ {q+2m}(c)$ ($\bar{G} _ {\nu}(c) := ℙ[\chi _ {\nu}^{2} \gt c]$) termwise on $[0, \infty)$ yields $\pi^{\prime}(\lambda) = \frac{1}{2}\sum _ {m=0}^{\infty}e^{-\lambda/2}\frac{(\lambda/2)^{m}}{m!}[\bar{G} _ {q+2m+2}(c) - \bar{G} _ {q+2m}(c)] \gt 0$ since $\chi _ {q+2m+2}^{2} \stackrel{d}{=} \chi _ {q+2m}^{2} + \chi _ {2}^{2}$ strictly dominates $\chi _ {q+2m}^{2}$ at every $c \gt 0$, with $\lim _ {\lambda \to +\infty}\pi(\lambda) = 1$.

**Note.** The preceding paragraphs obtain the mean-shifted normal vector, take its quadratic form and evaluate its upper tail. Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1069-1069; proof lines 1045-1067; manuscript p. 250.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3376-L3608). Also: [`theorem_9_11_local_power_mono`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3610-L3618)
