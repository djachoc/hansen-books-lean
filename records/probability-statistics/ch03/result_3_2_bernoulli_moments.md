[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.2 Bernoulli moments)

**Depends on:** Definition (3.2 Bernoulli distribution)

**Regime.** One Bernoulli variable with $0\lt p\lt1$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =p \cr
    \mathop{\mathrm{var}}\nolimits[X] & =p(1-p) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Bernoulli moments and MGF): Since $X \in \lbrace0, 1\rbrace$ almost surely with $ℙ[X = 0] = 1 - p$ and $ℙ[X = 1] = p$ ($0 \lt p \lt 1$, or $p \in [0, 1]$), idempotence $X^{k} = X$ holds almost surely for every integer $k \ge 1$ (and every real $k \gt 0$), whence $𝔼[X^{k}] = 0^{k}(1 - p) + 1^{k}p = p$ (Bass (2024, Proposition 21.3)). Taking $k = 1$ gives $𝔼[X] = p$, and taking $k = 2$ gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] - (𝔼[X])^{2} = p - p^{2} = p(1 - p) = \frac{1}{4} - (p - \frac{1}{2})^{2} \in (0, \frac{1}{4}]$ for $0 \lt p \lt 1$ (attaining its maximum $\frac{1}{4}$ uniquely at $p = \frac{1}{2}$). By Definition 2.21 and Definition 2.22, the moment generating function and characteristic function are finite for all $t \in ℝ$ and equal $M _ {X}(t) = 𝔼[e^{t X}] = (1 - p)e^{0} + p e^{t} = 1 - p + p e^{t}$ and $C _ {X}(t) = 1 - p + p e^{i t}$.

**Note.** Section 3.2 Bernoulli Distribution. Source passage: Ch_03/Ch_03.md, lines 38-43; manuscript p. 56.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L24-L43)
