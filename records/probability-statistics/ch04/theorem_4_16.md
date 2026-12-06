[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.16

**Depends on:** Theorem 4.15

**Regime.** Any random variables X and Y and p at least one. No moment condition stated.

**Delivers.** Triangle inequality for the pth moment norm.

**Statement.**
**Theorem 4.16** **Minkowski's Inequality**. For any random variables $X$ and $Y$ and any $p \geq 1$

$$
    \left(𝔼\vert X+Y\vert^{p}\right)^{1 / p} \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p}+\left(𝔼\vert Y\vert^{p}\right)^{1 / p} .
$$

**Proof.**
Using the triangle inequality and then applying Hölder's inequality (Theorem 4.15) to the two expectations

$$
    \begin{aligned}
    𝔼\vert X+Y\vert^{p} & =𝔼\left[\vert X+Y\vert\vert X+Y\vert^{p-1}\right] \cr
    & \leq 𝔼\left[\vert X\vert\vert X+Y\vert^{p-1}\right]+𝔼\left(\vert Y\vert\vert X+Y\vert^{p-1}\right) \cr
    & \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p}\left(𝔼\vert X+Y\vert^{(p-1) q}\right)^{1 / q} \cr
    & +\left(𝔼\vert Y\vert^{p}\right)^{1 / p}\left(𝔼\vert X+Y\vert^{(p-1) q}\right)^{1 / q} \cr
    & =\left(\left(𝔼\vert X\vert^{p}\right)^{1 / p}+\left(𝔼\vert Y\vert^{p}\right)^{1 / p}\right)\left(𝔼\vert X+Y\vert^{p}\right)^{(p-1) / p}
    \end{aligned}
$$

where the second inequality picks $q$ to satisfy ${1} / p+1 / q=1$, and the final equality uses this fact to make the substitution $q=p /(p-1)$ and then collect terms. Dividing both sides by $\left(𝔼\vert X+Y\vert^{p}\right)^{(p-1) / p}$, we complete the proof.

**Note (addendum).** The statement includes p = 1, where Minkowski's inequality reduces directly to the triangle inequality; the proof's conjugate exponent q = p/(p − 1) applies for p > 1.

**Note (addendum).** Mathematical completion (valid proof avoiding ${0}/0$ and $\infty/\infty$ division and exact $ℙ$-a.s. equality conditions): Complementing the $p = 1$ note, in `Mathlib` (`MeasureTheory.eLpNorm_add_le`; Bass (2024, Proposition 15.3), Davidson (1994, Theorem 9.27), `hansen_2022_econometrics :: Result (Minkowski's Inequality B.34)`), for $p \gt 1$ the final step divides both sides by $(𝔼\vert X + Y\vert^{p})^{(p-1)/p}$, which is invalid unless $0 \lt 𝔼\vert X + Y\vert^{p} \lt \infty$ is established *first*: if $𝔼\vert X\vert^{p} = \infty$ or $𝔼\vert Y\vert^{p} = \infty$, the right-hand side is $+\infty$ and the bound holds trivially in $[0, \infty]$; if $𝔼\vert X\vert^{p} \lt \infty$ and $𝔼\vert Y\vert^{p} \lt \infty$, the elementary bound $\vert X + Y\vert^{p} \le (2\max(\vert X\vert, \vert Y\vert))^{p} \le 2^{p}(\vert X\vert^{p} + \vert Y\vert^{p})$ (or $2^{p-1}(\vert X\vert^{p} + \vert Y\vert^{p})$ by convexity of $t \mapsto t^{p}$; Davidson (1994, Theorem 9.28)) first proves $𝔼\vert X + Y\vert^{p} \le 2^{p}(𝔼\vert X\vert^{p} + 𝔼\vert Y\vert^{p}) \lt \infty$ and hence $𝔼\vert X + Y\vert^{(p-1)q} = 𝔼\vert X + Y\vert^{p} \lt \infty$. If $𝔼\vert X + Y\vert^{p} = 0$, the bound $0 \le (𝔼\vert X\vert^{p})^{1/p} + (𝔼\vert Y\vert^{p})^{1/p}$ holds immediately; otherwise $0 \lt (𝔼\vert X + Y\vert^{p})^{(p-1)/p} \lt \infty$, legitimizing the division at the end of the Hölder chain. For $X, Y \in L^{p}(ℙ)$, equality $(𝔼\vert X + Y\vert^{p})^{1/p} = (𝔼\vert X\vert^{p})^{1/p} + (𝔼\vert Y\vert^{p})^{1/p}$ requires simultaneous equality in $\vert X + Y\vert \le \vert X\vert + \vert Y\vert$ ($XY \ge 0$ $ℙ$-a.s. on $\lbrace X + Y \ne 0\rbrace$) and in both Hölder steps (`Theorem 4.15` applied to $(\vert X\vert, \vert X + Y\vert^{p-1})$ and $(\vert Y\vert, \vert X + Y\vert^{p-1}){}$): thus for $1 \lt p \lt \infty$, equality holds if and only if $X = 0$ $ℙ$-a.s., $Y = 0$ $ℙ$-a.s., or $Y = c X$ $ℙ$-a.s. for some constant $c \gt 0$, whereas for $p = 1$, equality holds if and only if $XY \ge 0$ $ℙ$-almost surely.

**Note.** Section 4.17 Hölder's and Minkowski's Inequalities. Source passage: Ch_04/Ch_04.md, lines 1018-1022; proof lines 1024-1036; manuscript p. 99.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L338-L344). Also: [`theorem_4_16_lintegral`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L346-L354)
