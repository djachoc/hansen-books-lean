[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.8

**Depends on:** Definition (15.8 VAR multivariate regression notation), Theorem 14.28

**Regime.** strictly stationary m-vector time series Y_t with positive definite finite projection error covariance 0 < Sigma < infty

**Delivers.** positive definiteness of Q = E[X_t X_t'] and identification of the VAR projection coefficient matrix A

**Statement.**
**Theorem 15.8** If $Y _ {t}$ is strictly stationary and ${0\lt\Sigma\lt\infty}$ for $\Sigma$ defined in (15.6), then $𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$ and the coefficient vector (14.46) is identified.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
The assumption that ${\Sigma\gt0}$ means that if we regress $Y _ {1 t}$ on $Y _ {2 t}, \ldots, Y _ {p t}$ and $Y _ {t-1}, \ldots, Y _ {t-p}$ that the error will have positive variance. If $𝑸$ is singular then there is some $\gamma$ such that $\gamma^{\prime} 𝑸 \gamma=0$. As in the proof of Theorem 14.28 this means that the regression of $Y _ {1 t}$ on $Y _ {2 t}, \ldots, Y _ {p t}, Y _ {t-1}, \ldots, Y _ {t-p+1}$ has a zero variance. This is a contradiction. We conclude that $𝑸$ is not singular.

**Note (printed slip).** The statement prints "the coefficient vector (14.46) is identified"; read "the coefficient matrix $𝑨$ is identified" ((14.46) is the univariate AR($p$) projection vector from Chapter 14).

**Note (printed slip).** The proof prints $Y _ {2t}, \ldots, Y _ {pt}$ twice; read $Y _ {2t}, \ldots, Y _ {mt}$ since $Y _ t$ has dimension $m$ whereas $p$ is the lag length.

**Note (addendum).** The proof asserts that $\gamma^{\prime} 𝑸 \gamma = 0$ for a nonzero $\gamma$ implies that the regression of $Y _ {1t}$ on $Y _ {2t}, \ldots, Y _ {mt}, Y _ {t-1}, \ldots, Y _ {t-p+1}$ has zero error variance. A nonzero $\gamma$ in the nullspace of $𝑸$ may assign zero weight to the first coordinate in its earliest nonzero lag block, in which case the exact linear dependence holds for another component $Y _ {j t}$ rather than $Y _ {1t}$ (contradicting ${\Sigma \gt 0}$ via that component instead).

**Note (addendum).** Mathematical completion (valid proof of Theorem 15.8): First, assume explicitly that $𝔼\Vert Y _ t\Vert^2 \lt \infty$ so that $𝑸 = 𝔼[X _ t X _ t^{\prime}] \in ℝ^{(mp+1) \times (mp+1)}$ and $𝔼[X _ t Y _ t^{\prime}] \in ℝ^{(mp+1) \times m}$ are finite: strict stationarity with ${0 \lt \Sigma \lt \infty}$ alone does not guarantee $𝔼\Vert Y _ t\Vert^2 \lt \infty$ if $𝑨$ is fixed prior to defining $𝑸$ (for $m = p = 1$, $Y _ t = Z + \eta _ t$ with time-invariant Cauchy $Z$ independent of i.i.d. $\eta _ t \sim \mathrm{N}(0, 1)$ is strictly stationary and $Y _ t - Y _ {t-1} = \eta _ t - \eta _ {t-1}$ has variance ${2}$, yet $𝔼[Y _ t^2] = \infty$), whereas defining $e _ t = Y _ t - 𝒫[Y _ t \mid X _ t]$ via $L^2$ projection already presupposes $𝔼\Vert Y _ t\Vert^2 \lt \infty$. Second, to fix the coordinate-selection gap noted in the preceding addendum with a complete coordinate-free proof: since $𝑸 = 𝔼[X _ t X _ t^{\prime}] \ge 0$, suppose for contradiction that $\gamma^{\prime}𝑸\gamma = 𝔼[(\gamma^{\prime}X _ t)^2] = 0$ for some $\gamma = (\gamma _ 0, \gamma _ 1^{\prime}, \dots, \gamma _ p^{\prime})^{\prime} \in ℝ^{mp+1} \setminus \lbrace0\rbrace$ ($\gamma _ 0 \in ℝ$, $\gamma _ {\ell} \in ℝ^m$). Then $\gamma^{\prime}X _ t = \gamma _ 0 + \sum _ {\ell=1}^p \gamma _ {\ell}^{\prime}Y _ {t-\ell} = 0$ $ℙ$-a.s. If $\gamma _ 1 = \dots = \gamma _ p = 0$, then $\gamma _ 0^2 = 0$, contradicting ${\gamma \ne 0}$. Otherwise let $k := \min\lbrace\ell \in \lbrace1, \dots, p\rbrace : \gamma _ {\ell} \ne 0\rbrace$, so $\gamma _ k \in ℝ^m \setminus \lbrace0\rbrace$ and $\gamma _ 0 + \gamma _ k^{\prime}Y _ {t-k} + \sum _ {\ell=k+1}^p \gamma _ {\ell}^{\prime}Y _ {t-\ell} = 0$ $ℙ$-a.s. By strict stationarity (or covariance stationarity) of $(Y _ s) _ {s \in ℤ}$, shifting time forward by $k$ periods preserves the zero second moment, yielding $\gamma _ 0 + \gamma _ k^{\prime}Y _ t + \sum _ {\ell=k+1}^p \gamma _ {\ell}^{\prime}Y _ {t+k-\ell} = 0$ $ℙ$-a.s. Because $1 \le \ell - k \le p - 1$ for every $\ell \in \lbrace k + 1, \dots, p\rbrace$, the random variable $W _ t := -\gamma _ 0 - \sum _ {\ell=k+1}^p \gamma _ {\ell}^{\prime}Y _ {t-(\ell-k)} = c^{\prime}X _ t$ is an exact linear combination of the components of $X _ t = (1, Y _ {t-1}^{\prime}, \dots, Y _ {t-p}^{\prime})^{\prime}$ satisfying $\gamma _ k^{\prime}Y _ t = c^{\prime}X _ t$ $ℙ$-a.s. By optimality of the $L^2$ projection $𝒫[Y _ t \mid X _ t]$ ($e _ t = Y _ t - 𝒫[Y _ t \mid X _ t] \perp X _ t$), $0 \le \gamma _ k^{\prime}\Sigma\gamma _ k = 𝔼[(\gamma _ k^{\prime}e _ t)^2] = \min _ {b \in ℝ^{mp+1}} 𝔼[(\gamma _ k^{\prime}Y _ t - b^{\prime}X _ t)^2] \le 𝔼[(\gamma _ k^{\prime}Y _ t - c^{\prime}X _ t)^2] = 0$, contradicting ${\Sigma \gt 0}$ and $\gamma _ k \ne 0$. Thus $𝑸 \gt 0$, $𝑸^{-1}$ exists, and $𝑨 = 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}]$ is uniquely identified.

**Note.** Section 15.8 Regression Notation. Source passage: Ch_15/Ch_15.md, lines 308-308; proof lines 1252-1252; manuscript p. 518.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L286-L326). Also: [`PositiveVectorInnovations_window`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L184-L194), [`PositiveVectorInnovations_window_of_full`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L196-L202), [`theorem_15_8_window_nonzero_combination`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L204-L284), [`theorem_15_8`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L143-L182)
