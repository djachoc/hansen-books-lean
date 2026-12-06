[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.5 multinomial trial moments)

**Depends on:** Definition (3.5 multinomial trial)

**Regime.** One multinomial trial on $K$ support points with probabilities summing to one.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\sum _ {j=1}^{K} p _ {j} x _ {j} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\sum _ {j=1}^{K} p _ {j} x _ {j}^{2}-\left(\sum _ {j=1}^{K} p _ {j} x _ {j}\right)^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of multinomial trial moments and MGF): Assuming distinct real support points $x _ {1}, \dots, x _ {K} \in ℝ$ and $p _ {j} \ge 0$ with $\sum _ {j=1}^{K} p _ {j} = 1$, finite support guarantees that all moments and the MGF exist (Bass (2024, Proposition 21.3)): $𝔼[X] = \sum _ {j=1}^{K} x _ {j}ℙ[X = x _ {j}] = \sum _ {j=1}^{K} p _ {j}x _ {j}$ and $𝔼[X^{2}] = \sum _ {j=1}^{K} p _ {j}x _ {j}^{2}$. Setting $\mu = 𝔼[X]$, linearity of finite sums gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - \mu)^{2}] = \sum _ {j=1}^{K} p _ {j}(x _ {j} - \mu)^{2} = \sum _ {j=1}^{K} p _ {j}x _ {j}^{2} - 2\mu\sum _ {j=1}^{K} p _ {j}x _ {j} + \mu^{2}\sum _ {j=1}^{K} p _ {j} = \sum _ {j=1}^{K} p _ {j}x _ {j}^{2} - (\sum _ {j=1}^{K} p _ {j}x _ {j})^{2} \ge 0$ (with equality if and only if $p _ {j _ {0}} = 1$ at a single point $x _ {j _ {0}}$, cf. `Result (2.16 variance and degeneracy)`), and Definition 2.21 gives $M _ {X}(t) = \sum _ {j=1}^{K} p _ {j}e^{tx _ {j}} \lt \infty$ for all $t \in ℝ$.

**Note.** Section 3.5 Multinomial Distribution. Source passage: Ch_03/Ch_03.md, lines 115-120; manuscript p. 58.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L187-L216)
