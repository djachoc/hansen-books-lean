[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.14 downward bias of HC0)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Result (4.10 conditional moments of residuals), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** downward conditional bias of the HC0 covariance estimator

**Statement.**
This calculation shows that $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}$ is biased towards zero.

**Referenced equations:**

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2}(X)=\sigma^{2} \qquad (4.3)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Proof.**
In general, the bias of the covariance matrix estimators is complicated but simplify under the assumption of homoskedasticity (4.3). For example, using (4.27),

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(1-h _ {i i}\right) \sigma^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}-\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} h _ {i i}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} \cr
    & \lt\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}=𝑽 _ {\widehat{\beta}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, `Assumption 4.1`, `Assumption 4.2`, and `Assumption 4.3`, with **strict** error-variance positivity $\sigma^{2} \gt 0$ required for the strict Loewner inequality $\lt$ in the final line (at $\sigma^{2} = 0$, both sides equal $𝟎$). To verify that the subtracted bias matrix $𝑩 := \sigma^{2}(𝑿'𝑿)^{-1}(\sum _ {i=1}^{n}h _ {ii}X _ {i}X _ {i}')(𝑿'𝑿)^{-1}$ is **strictly positive definite** ($𝑩 \gt 𝟎$) whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $\sigma^{2} \gt 0$: for any $v \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, $u := (𝑿'𝑿)^{-1}v \ne 𝟎$ implies $𝑿u \ne 𝟎$ since $\ker(𝑿) = \lbrace 𝟎\rbrace$, so $X _ {i _ {0}}'u \ne 0$ for some $i _ {0} \in \lbrace1, \dots, n\rbrace$; then $X _ {i _ {0}} \ne 𝟎$ and $(𝑿'𝑿)^{-1} \gt 𝟎$ imply $h _ {i _ {0}i _ {0}} = X _ {i _ {0}}'(𝑿'𝑿)^{-1}X _ {i _ {0}} \gt 0$, whence $v'𝑩v = \sigma^{2}\sum _ {i=1}^{n}h _ {ii}(X _ {i}'u)^{2} \ge \sigma^{2}h _ {i _ {0}i _ {0}}(X _ {i _ {0}}'u)^{2} \gt 0$. Under general heteroskedasticity (`Result (4.10 conditional moments of residuals)`), $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \mid 𝑿] - 𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}\bigl[\sum _ {i=1}^{n}X _ {i}X _ {i}'(-2h _ {ii}\sigma _ {i}^{2} + \sum _ {j=1}^{n}P _ {ij}^{2}\sigma _ {j}^{2})\bigr] (𝑿'𝑿)^{-1}$ (Chesher and Jewitt (1987, Theorem 1)), which need not even be negative semidefinite if low-leverage observations have much larger $\sigma _ {j}^{2}$ than high-leverage observations.

**Note.** Section 4.14 substitutes (4.27) and isolates the leverage-weighted subtraction. Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 915-915; proof lines 904-913; manuscript p. 115.

**Note (references).** (1) Chesher, Andrew and Ian Jewitt (1987): “The bias of a heteroskedasticity consistent covariance matrix estimator,” *Econometrica*, 55, 1217-1222. · [DOI 10.2307/1911269](https://doi.org/10.2307/1911269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1854-L1977)
