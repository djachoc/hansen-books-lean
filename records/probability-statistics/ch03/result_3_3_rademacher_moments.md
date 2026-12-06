[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.3 Rademacher moments)

**Depends on:** Definition (3.3 Rademacher distribution)

**Regime.** One Rademacher variable with equal probabilities at $-1$ and ${1}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =1 .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Rademacher moments and MGF): From $ℙ[X = -1] = ℙ[X = 1] = 1/2$, $𝔼[X] = (-1)(1/2) + (1)(1/2) = 0$. Because $X^{2} = 1$ almost surely, $𝔼[X^{2}] = 1$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] - (𝔼[X])^{2} = 1 - 0 = 1$ (more generally, $𝔼[X^{2k}] = 1$ and $𝔼[X^{2k-1}] = 0$ for every integer $k \ge 1$, giving minimal kurtosis $𝔼[X^{4}]/(\mathop{\mathrm{var}}\nolimits[X])^{2} = 1$ and excess kurtosis $-2$). By Definition 2.21 and Definition 2.22, for all $t \in ℝ$ its characteristic function is $C _ {X}(t) = \cos(t)$ and its moment generating function is $M _ {X}(t) = \frac{1}{2}e^{-t} + \frac{1}{2}e^{t} = \cosh(t) = \sum _ {k=0}^{\infty} \frac{t^{2k}}{(2k)!} \le \sum _ {k=0}^{\infty} \frac{t^{2k}}{2^{k}k!} = \exp(t^{2}/2)$ (since $(2k)! \ge 2^{k}k!$ for all $k \ge 0$), establishing exact ${1}$-sub-Gaussianity (companion `hansen_2022_econometrics :: Result (Exponential Inequality B.43)`).

**Note.** Section 3.3 Rademacher Distribution. Source passage: Ch_03/Ch_03.md, lines 56-61; manuscript p. 57.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L66-L80)
