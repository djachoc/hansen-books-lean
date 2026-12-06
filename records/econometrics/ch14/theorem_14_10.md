[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.10

**Depends on:** Definition 14.4, Definition (14.9 information set and conditional expectation)

**Regime.** martingale difference sequence (e_t, F_t) with E[e_t^2] < infty

**Delivers.** serial uncorrelatedness cov(e_t, e\_{t-k}) = 0 for all k > 0

**Statement.**
**Theorem 14.10** If $\left(e _ {t}, ℱ _ {t}\right)$ is a MDS and $𝔼\left[e _ {t}^{2}\right]\lt\infty$ then $e _ {t}$ is serially uncorrelated.

**Proof.**
An important property of a square integrable MDS is that it is serially uncorrelated. To see this, observe that by iterated expectations, the conditioning theorem, and the definition of a MDS, for $k\gt0$,

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-k}\right) & =𝔼\left[e _ {t} e _ {t-k}\right] \cr
    & =𝔼\left[𝔼\left[e _ {t} e _ {t-k} \mid ℱ _ {t-1}\right]\right] \cr
    & =𝔼\left[𝔼\left[e _ {t} \mid ℱ _ {t-1}\right] e _ {t-k}\right] \cr
    & =𝔼\left[0 e _ {t-k}\right] \cr
    & =0 .
    \end{aligned}
$$

Thus the autocovariances and autocorrelations are zero.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.10): Both claims require exact integrability hypotheses in Lean 4. For `Theorem 14.10`(1), assuming $(e _ t, ℱ _ t)$ is an MDS in $ℝ^m$ (`Definition 14.4`, so $𝔼\Vert e _ t\Vert \lt \infty$ already holds), the law of iterated expectations gives $𝔼[e _ t] = 𝔼[𝔼[e _ t \mid ℱ _ {t-1}]] = 𝔼[0] = 0$. For `Theorem 14.10`(2), $𝔼[e _ t e _ {t-k}']$ is well-defined in $L^1$ for all $k \ge 1$ under the stated hypothesis $𝔼\Vert e _ t\Vert^2 \lt \infty$ for all $t \in ℤ$ because by Cauchy-Schwarz $𝔼\Vert e _ t e _ {t-k}'\Vert _ F = 𝔼[\Vert e _ t\Vert\thinspace\Vert e _ {t-k}\Vert] \le (𝔼\Vert e _ t\Vert^2)^{1/2}(𝔼\Vert e _ {t-k}\Vert^2)^{1/2} \lt \infty$; then for every $k \ge 1$, nestedness of the filtration gives $ℱ _ {t-k} \subseteq ℱ _ {t-1}$, so $e _ {t-k}$ is $ℱ _ {t-1}$-measurable, and pulling $e _ {t-k}'$ through $𝔼[\cdot \mid ℱ _ {t-1}]$ (justified in $L^1$ since $𝔼[\Vert e _ t\Vert\thinspace\Vert e _ {t-k}\Vert] \lt \infty$) yields $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 𝔼[e _ t e _ {t-k}'] = 𝔼[𝔼[e _ t \mid ℱ _ {t-1}]e _ {t-k}'] = 𝔼[0 \cdot e _ {t-k}'] = 𝟎 _ {m \times m}$ (and for $k \le -1$, $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = \mathop{\mathrm{cov}}\nolimits(e _ {t+\vert k\vert}, e _ t)' = 𝟎 _ {m \times m}$). Without $𝔼\Vert e _ t\Vert^2 \lt \infty$, `Theorem 14.10`(2) fails to type-check: if $e _ t$ are i.i.d. symmetric $\text{Student-}t$ with ${1.5}$ degrees of freedom, $(e _ t)$ is an MDS ($𝔼\vert e _ t\vert \lt \infty$, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$) yet $\mathop{\mathrm{var}}\nolimits[e _ t] = \infty$.

**Note.** Derived in the running text of Section 14.10 preceding the theorem box. Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 387-387; proof lines 357-369; manuscript p. 456.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MartingaleDifferences.lean#L29-L48). Also: [`theorem_14_10_covariance`](../../../lean/Hansen_METRICS/Ch14/MartingaleDifferences.lean#L50-L69)
