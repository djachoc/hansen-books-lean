[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.6 covariance under a linear transformation)

**Depends on:** Assumption 4.2, Result (4.6 conditional error covariance matrix)

**Regime.** A matrix determined by the regressors, with conditional error covariance as in (4.8).

**Delivers.** Conditional covariance of a linear transformation of the response.

**Statement.**
For any $n \times r$ matrix $𝑨=𝑨(𝑿)$,

$$
    \mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒆 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨 . \qquad (4.9)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (4.9)): Assume $𝒀 = 𝑿\beta + 𝒆$ with $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆' \mid 𝑿] = 𝑫$ a.s. satisfying $𝔼[\Vert 𝒆\Vert^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑫) \lt \infty$ a.s., and let $𝑨 = 𝑨(𝑿) : \Omega \to ℝ^{n \times r}$ be any $\sigma(𝑿)$-measurable matrix that is a.s. finite on the conditioning event ($\sigma(𝑿)$-measurability is indispensable: if $n = r = 1$, $e \sim \mathrm{N}(0, 1) \perp X$, $\beta = 0$, and $A = e$, then $\mathop{\mathrm{var}}\nolimits[A'Y \mid X] = \mathop{\mathrm{var}}\nolimits[e^{2}] = 2 \ne e^{2} = A'DA$). By `Theorem 2.3`, $𝔼[𝑨'𝒀 \mid 𝑿] = 𝑨'(𝑿\beta + 𝔼[𝒆 \mid 𝑿]) = 𝑨'𝑿\beta$ a.s. and $𝔼[𝑨'𝒆 \mid 𝑿] = 𝑨'𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., so $𝑨'𝒀 - 𝔼[𝑨'𝒀 \mid 𝑿] = 𝑨'𝒆 = 𝑨'𝒆 - 𝔼[𝑨'𝒆 \mid 𝑿]$ a.s., establishing $\mathop{\mathrm{var}}\nolimits[𝑨'𝒀 \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[𝑨'𝒆 \mid 𝑿]$. Next, $\Vert 𝑨'𝒆\Vert^{2} \le \Vert 𝑨\Vert _ {\mathrm{op}}^{2}\Vert 𝒆\Vert^{2}$ gives $𝔼[\Vert 𝑨'𝒆\Vert^{2} \mid 𝑿] \le \Vert 𝑨\Vert _ {\mathrm{op}}^{2}\mathop{\mathrm{tr}}\nolimits(𝑫) \lt \infty$ a.s., so pulling out the $\sigma(𝑿)$-measurable matrices $𝑨'$ and $𝑨$ entrywise via `Theorem 2.3` yields $\mathop{\mathrm{var}}\nolimits[𝑨'𝒆 \mid 𝑿] = 𝔼[𝑨'𝒆(𝑨'𝒆)' \mid 𝑿] = 𝔼[𝑨'𝒆𝒆'𝑨 \mid 𝑿] = 𝑨'𝔼[𝒆𝒆' \mid 𝑿]𝑨 = 𝑨'𝑫𝑨$ a.s.

**Note.** Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 264-268; manuscript p. 103.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L813-L836)
