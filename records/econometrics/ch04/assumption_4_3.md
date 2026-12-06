[Econometrics: records](../README.md) / [`ch04`](README.md)

### Assumption 4.3

**Depends on:** Assumption 4.2

**Regime.** Constant conditional error variance; inherited: Assumption 4.2.

**Statement.**
**Assumption 4.3 Homoskedastic Linear Regression Model**
In addition to Assumption 4.2

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2}(X)=\sigma^{2} \qquad (4.3)
$$

is independent of $X$.

**Note (addendum).** Mathematical completion: Under `Assumption 4.2`, $e^{2} \in L^{1}(ℙ)$ ensures the conditional variance $\sigma^{2}(X) := 𝔼[e^{2} \mid X] \ge 0$ exists almost surely as a $\sigma(X)$-measurable random variable, and (4.3) requires $\sigma^{2}(X) = \sigma^{2}$ $P _ {X}$-almost surely for a deterministic constant $\sigma^{2} = 𝔼[e^{2}] \in [0, \infty)$ (with strict positivity $\sigma^{2} \gt 0$ needed whenever dividing by $\sigma^{2}$ as in `Theorem 4.4`). Note that $𝔼[e \mid X] = 0$ together with $𝔼[e^{2} \mid X] = \sigma^{2}$ is still strictly weaker than full independence $e \perp X$: if $X \sim \mathrm{Uniform}\lbrace-1, 1\rbrace$, $Z \sim \mathrm{N}(0, 1) \perp X$, $W \sim \chi _ {1}^{2} \perp X$, and $e = Z$ when $X = -1$ while $e = (W - 1)/\sqrt{2}$ when $X = 1$, then $𝔼[e \mid X] = 0$ and $𝔼[e^{2} \mid X] = 1$, yet $𝔼[e^{3} \mid X = 1] = 𝔼[(W - 1)^{3}]/2^{3/2} = 2\sqrt{2} \ne 0 = 𝔼[e^{3} \mid X = -1]$.

**Note.** Section 4.4 Linear Regression Model. Source passage: Ch_04/Ch_04.md, lines 107-114; manuscript p. 100.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L367-L375)
