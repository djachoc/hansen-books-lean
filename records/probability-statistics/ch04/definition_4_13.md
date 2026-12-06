[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.13

**Depends on:** Definition 4.12

**Statement.**
**Definition 4.13** If $X$ and $Y$ have finite variances, the **correlation** between $X$ and $Y$ is

$$
    \mathop{\mathrm{corr}}\nolimits(X, Y)=\frac{\mathop{\mathrm{cov}}\nolimits(X, Y)}{\sqrt{\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y]}} .
$$

**Note (addendum).** Mathematical completion: In addition to finite variances ($\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$), $\mathop{\mathrm{corr}}\nolimits(X, Y)$ is well-defined only when both random variables are non-degenerate (`Result (2.16 variance and degeneracy)`), i.e., $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $0 \lt \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$; if $\mathop{\mathrm{var}}\nolimits[X] = 0$ ($X = 𝔼[X]$ $ℙ$-almost surely) or $\mathop{\mathrm{var}}\nolimits[Y] = 0$ ($Y = 𝔼[Y]$ $ℙ$-almost surely), both numerator and denominator vanish and the ratio is undefined (${0}/0$).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 639-643; manuscript p. 92.
