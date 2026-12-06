[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.9

**Depends on:** Definition (15.8 VAR multivariate regression notation), Theorem 15.8, Definition (15.9 VAR least squares estimator), Theorem 14.9

**Regime.** strictly stationary and ergodic m-vector time series Y_t with 0 < Sigma < infty

**Delivers.** consistency of the least squares coefficient estimator A_hat ->\_p A and residual covariance estimator Sigma_hat ->\_p Sigma as n -> infty

**Statement.**
**Theorem 15.9** If $Y _ {t}$ is strictly stationary, ergodic, and ${0\lt\Sigma\lt\infty}$ then $\widehat{𝑨} \xrightarrow[p]{ } 𝑨$ and $\widehat{\Sigma} \underset{p}{\longrightarrow} \Sigma$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Proof.**
If $Y _ {t}$ is strictly stationary and ergodic with finite variances then we can apply the Ergodic Theorem (Theorem 14.9) to deduce that

$$
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t} Y _ {t}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} Y _ {t}^{\prime}\right]
$$

and

$$
    \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} X _ {t}^{\prime}\right] .
$$

Since the latter is positive definite by Theorem 15.8 we conclude that $\widehat{𝑨}$ is consistent for $𝑨$. Standard manipulations show that $\widehat{\Sigma}$ is consistent as well.

**Note (printed slip).** In the consistency argument preceding the statement, the second display prints $\sum _ {t=1}^{n} X _ t X _ t^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ t X _ t^{\prime}\right]$ without the ${1}/n$ factor; read $\frac{1}{n} \sum _ {t=1}^{n} X _ t X _ t^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ t X _ t^{\prime}\right]$.

**Note (addendum).** Mathematical completion: State explicitly the second-moment hypothesis $𝔼\Vert Y _ t\Vert^2 \lt \infty$ (implied in the printed proof by 'with finite variances', and indispensable for `Theorem 14.9`; see `Theorem 15.8` for a strictly stationary counterexample with $𝔼\Vert Y _ t\Vert^2 = \infty$). *Complete proof of both claims*: Since $(Y _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\Vert Y _ t\Vert^2 \lt \infty$, `Theorem 15.8` gives $𝑸 = 𝔼[X _ t X _ t^{\prime}] \gt 0$ and identifies $𝑨 = 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}]$. Each matrix entry of $X _ t X _ t^{\prime}$, $X _ t Y _ t^{\prime}$, and $e _ t e _ t^{\prime}$ (where $e _ t = Y _ t - 𝑨^{\prime}X _ t$) is a fixed Borel-measurable function of the finite block $(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, so by `Theorem 14.5` the sequences $(X _ t X _ t^{\prime}) _ {t \in ℤ}$, $(X _ t Y _ t^{\prime}) _ {t \in ℤ}$, $(X _ t e _ t^{\prime}) _ {t \in ℤ}$, and $(e _ t e _ t^{\prime}) _ {t \in ℤ}$ are strictly stationary and ergodic. Moreover, $𝔼\Vert X _ t\Vert _ 2^2 = 1 + p𝔼\Vert Y _ 0\Vert _ 2^2 \lt \infty$, $𝔼\Vert e _ t\Vert _ 2^2 = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$, and by Cauchy-Schwarz every entry of $X _ t X _ t^{\prime}$, $X _ t Y _ t^{\prime}$, $X _ t e _ t^{\prime}$, and $e _ t e _ t^{\prime}$ lies in $L^1(\Omega)$ (note that fourth moments of $Y _ t$ are *not* needed under ergodicity, unlike Chebyshev variance proofs in Lütkepohl (2005, Corollary 3.2.1)). Applying `Theorem 14.9` entrywise gives $\widehat{𝑸} := \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸$, $\frac{1}{n}\sum _ {t=1}^n X _ t Y _ t^{\prime} \xrightarrow{p} 𝔼[X _ t Y _ t^{\prime}]$, $\frac{1}{n}\sum _ {t=1}^n X _ t e _ t^{\prime} \xrightarrow{p} 𝔼[X _ t e _ t^{\prime}] = 𝟎$, and $\frac{1}{n}\sum _ {t=1}^n e _ t e _ t^{\prime} \xrightarrow{p} \Sigma$ (in fact $ℙ$-a.s.). Because matrix inversion is continuous on the open cone of symmetric positive definite matrices containing $𝑸 \gt 0$ (`Definition (6.6 plug-in estimator)`), `Theorem 6.6` yields $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ (with $ℙ[\widehat{𝑸} \gt 0] \to 1$) and $\widehat{𝑨} = \widehat{𝑸}^{-1}(\frac{1}{n}\sum _ {t=1}^n X _ t Y _ t^{\prime}) \xrightarrow{p} 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}] = 𝑨$. Finally, substituting $\widehat{e} _ t = Y _ t - \widehat{𝑨}^{\prime}X _ t = e _ t - (\widehat{𝑨} - 𝑨)^{\prime}X _ t$ into (15.8) gives the algebraic decomposition $\widehat{\Sigma} = \frac{1}{n}\sum _ {t=1}^n e _ t e _ t^{\prime} - (\frac{1}{n}\sum _ {t=1}^n e _ t X _ t^{\prime})(\widehat{𝑨} - 𝑨) - (\widehat{𝑨} - 𝑨)^{\prime}(\frac{1}{n}\sum _ {t=1}^n X _ t e _ t^{\prime}) + (\widehat{𝑨} - 𝑨)^{\prime}\widehat{𝑸}(\widehat{𝑨} - 𝑨) \xrightarrow{p} \Sigma - 𝟎 - 𝟎 + 𝟎^{\prime}𝑸𝟎 = \Sigma$ by `Theorem 6.6`.

**Note.** The consistency argument appears in the paragraph immediately preceding the boxed statement, applying the Ergodic Theorem and Theorem 15.8. Section 15.9 Estimation. Source passage: Ch_15/Ch_15.md, lines 348-348; proof lines 334-346; manuscript p. 519.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARConsistency.lean#L297-L473). Also: [`theorem_15_9`](../../../lean/Hansen_METRICS/Ch15/VARConsistency.lean#L120-L294)
