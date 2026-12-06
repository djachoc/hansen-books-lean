[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.5

**Depends on:** Definition (9.13 homoskedastic minimum distance statistic), Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. regression under the null, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and constant positive conditional error variance; inherited: Assumptions 7.2, 7.3

**Delivers.** Chi-square null limit with q degrees of freedom for the homoskedastic minimum distance statistic.

**Statement.**
**Theorem 9.5** Under Assumptions 7.2 and 7.3, $𝔼\left[e^{2} \mid X\right]=\sigma^{2}\gt0$, and $ℍ _ {0}: \theta=$ $\theta _ {0} \in ℝ^{q}$, then $J^{0} \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 9.5` and asymptotic equivalence $J^{0} = W^{0} + o _ {p}(1){}$): Assume `Assumption 7.2`, `Assumption 7.3` with $r$ continuous on $ℝ^{k}$ and $C^{1}$ on an open neighborhood $U$ of $\beta _ {0}$ ($\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) = q \le k$), $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$ (or $𝔼[XX^{\prime}e^{2}] = \sigma^{2}𝑸 _ {XX}$ with $\sigma^{2} = 𝔼[e^{2}] \gt 0$), and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0} \in ℝ^{q}$. By `Theorem 7.1` and `Theorem 7.4`, $\widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$ and $s^{2} \xrightarrow{p} \sigma^{2} \gt 0$, so $\widehat{𝑾} _ {0} := \widehat{𝑸} _ {XX}/s^{2} \xrightarrow{p} 𝑾 _ {0} := 𝑸 _ {XX}/\sigma^{2} = 𝑽 _ {\beta}^{-1} \gt 0$ (`Result (7.3 covariance simplification)`), verifying `Assumption 8.2`. Because $\widetilde{\beta} _ {\mathrm{cls}}$ minimizes $J^{0}(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑾} _ {0}(\widehat{\beta} - \beta)$ over the closed set $B _ {0} = \lbrace b \in ℝ^{k} : r(b) = \theta _ {0}\rbrace$ containing $\beta _ {0}$, the eigenvalue sandwich $J^{0}(\widetilde{\beta} _ {\mathrm{cls}}) \le J^{0}(\beta _ {0})$ on $\lbrace\frac{1}{2}\lambda _ {\min}(𝑾 _ {0})𝑰 _ {k} \le \widehat{𝑾} _ {0} \le 2\lambda _ {\max}(𝑾 _ {0})𝑰 _ {k}\rbrace$ implies $\Vert\widetilde{\beta} _ {\mathrm{cls}} - \beta _ {0}\Vert = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$. Applying (8.54) from `Theorem 8.10` with $\widehat{𝑾} = \widehat{𝑾} _ {0}$ and $\widehat{𝑹} _ {\mathrm{cls}} := \frac{\partial}{\partial\beta}r(\widetilde{\beta} _ {\mathrm{cls}})^{\prime} \xrightarrow{p} 𝑹$ yields $\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}}) = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑹} _ {\mathrm{cls}}(𝑹 _ {n}^{\ast\prime}\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹} _ {\mathrm{cls}})^{-1}𝑹 _ {n}^{\ast\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) = 𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) + o _ {p}(1)$. Substituting into $J^{0} = \sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(\widehat{𝑸} _ {XX}/s^{2})\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{cls}})$ and applying `Theorem 7.3`, `Theorem 6.7`, and item 5 of `Theorem 5.3` yields $J^{0} = \sigma^{-2}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})]^{\prime}(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})] + o _ {p}(1) = W^{0} + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ (Newey and McFadden (1994, Theorem 9.2)). Under heteroskedasticity ($\Omega \neq \sigma^{2}𝑸 _ {XX}$), $J^{0} = W^{0} + o _ {p}(1) \xrightarrow{d} \sum _ {j=1}^{q}\mu _ {j}Z _ {j}^{2}$ fails to be $\chi _ {q}^{2}$ (`Theorem 9.3`).

**Note.** Section 9.13 Minimum Distance Tests Under Homoskedasticity. Source passage: Ch_09/Ch_09.md, lines 458-458; manuscript p. 234.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2173-L2276)
