[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.11 best constant predictor)

**Depends on:** Theorem 2.7, Definition (2.9 intercept-only model)

**Regime.** Population prediction by a constant, inherited: Theorem 2.7.

**Delivers.** The unconditional mean minimizes squared prediction loss in expectation.

**Statement.**
Theorem 2.7 shows that the best predictor for $Y$ (in the class of constants) is the unconditional mean $\mu=𝔼[Y]$ in the sense that the mean minimizes the mean squared prediction error.

**Proof.**
It may be helpful to consider this result in the context of the intercept-only model

$$
    \begin{aligned}
    Y & =\mu+e \cr
    𝔼[e] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $𝔼[Y^{2}] \lt \infty$ (inherited from `Theorem 2.7`; if $𝔼\vert Y\vert \lt \infty$ with $𝔼[Y^{2}] = \infty$, then $𝔼[(Y - c)^{2}] = +\infty$ for *every* $c \in ℝ$, so $\mu$ does not uniquely minimize $𝔼[(Y - c)^{2}]$). Under $𝔼[Y^{2}] \lt \infty$, either apply `Theorem 2.7` with constant conditioning variable $X \equiv 1$ (where Borel functions $g(1) = c \in ℝ$ are constants and $m(1) = 𝔼[Y] = \mu$), or expand directly for any $c \in ℝ$: $𝔼[(Y - c)^{2}] = 𝔼[((Y - \mu) + (\mu - c))^{2}] = \mathop{\mathrm{var}}\nolimits[Y] + 2(\mu - c)𝔼[Y - \mu] + (\mu - c)^{2} = \mathop{\mathrm{var}}\nolimits[Y] + (\mu - c)^{2} \ge \mathop{\mathrm{var}}\nolimits[Y]$, with equality if and only if $c = \mu$.

**Note.** Section 2.11 specializes Theorem 2.7 to its displayed intercept-only model and states the consequence immediately afterward. Section 2.11 Best Predictor. Source passage: Ch_02/Ch_02.md, lines 548-548; proof lines 539-546; manuscript p. 25.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L379-L413)
