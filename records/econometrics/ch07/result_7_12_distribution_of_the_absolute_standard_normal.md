[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.12 distribution of the absolute standard normal)

**Depends on:** none

**Regime.** Standard normal Z. The distribution formula concerns nonnegative u.

**Delivers.** Distribution function of the absolute standard normal.

**Statement.**
Letting $\Phi(u)=ℙ[Z \leq u]$ denote the standard normal distribution function we calculate that the distribution of $\vert Z\vert$ is

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

**Proof.**

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formula (7.34) requires $u \ge 0$: for $u \lt 0$, $\vert Z\vert \ge 0 \gt u$ implies $ℙ[\vert Z\vert \le u] = 0$, whereas $2\Phi(u) - 1 \lt 0$; thus for all $u \in ℝ$ the complete CDF is $F _ {\vert Z\vert}(u) = (2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$, which is continuous everywhere on $ℝ$ (since $2\Phi(0) - 1 = 0$) with half-normal density $f _ {\vert Z\vert}(u) = 2\phi(u)\mathbb{1}\lbrace u \gt 0\rbrace$ on $(0, \infty)$. For $u \ge 0$, disjointness $\lbrace Z \le u\rbrace = \lbrace-u \le Z \le u\rbrace \sqcup \lbrace Z \lt -u\rbrace$ gives the second line, absolute continuity of $Z \sim \mathrm{N}(0, 1)$ gives $ℙ[Z = -u] = 0$ so $ℙ[Z \lt -u] = \Phi(-u)$ in the third line, and evenness $\phi(-z) = \phi(z)$ gives $\Phi(-u) = \int _ {-\infty}^{-u}\phi(z)\thinspace dz = \int _ {u}^{\infty}\phi(v)\thinspace dv = 1 - \Phi(u)$ in the fourth line.

**Note.** The statement and derivation occupy the same aligned display (7.34). The intermediate lines use the symmetry of the standard normal distribution. Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 913-913, 915-922; proof lines 915-922; manuscript p. 180.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L508-L552)
