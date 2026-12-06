[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.36

**Depends on:** none

**Regime.** deterministic power sum; exponent r > 0

**Delivers.** asymptotic limit n^{-1-r} sum\_{t=1}^n t^r -> 1/(1 + r) as n -> infty

**Statement.**
**Theorem 14.36** For any $r\gt0$, as $n \rightarrow \infty, n^{-1-r} \sum _ {t=1}^{n} t^{r} \longrightarrow 1 /(1+r)$.

**Proof.**
We need to study the behavior of the sums in the design matrix. For this the following result is useful, which follows by taking the limit of the Riemann sum for the integral $\int _ {0}^{1} x^{r} d x=1 /(1+r)$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.36): Supply a direct, elementary integral-comparison proof with explicit $\text{finite-}n$ error bounds requiring no external Riemann-sum theorem. Fix any real $r \gt 0$ and integer $n \ge 1$. Because $f(x) := x^r$ is continuous and strictly increasing on $[0, \infty)$, for every integer $t \in \lbrace1, \dots, n\rbrace$ we have $(t - 1)^r \le x^r \le t^r$ for all $x \in [t - 1, t]$. Integrating over $[t - 1, t]$ gives $(t - 1)^r \le \int _ {t-1}^t x^r\thinspace dx \le t^r$ for each $t = 1, \dots, n$. Summing the right-hand inequality $\int _ {t-1}^t x^r\thinspace dx \le t^r$ over $t = 1, \dots, n$ yields the lower bound $\frac{n^{1+r}}{1 + r} = \int _ 0^n x^r\thinspace dx = \sum _ {t=1}^n \int _ {t-1}^t x^r\thinspace dx \le \sum _ {t=1}^n t^r$. Summing the left-hand inequality $(t - 1)^r \le \int _ {t-1}^t x^r\thinspace dx$ over $t = 1, \dots, n$ gives $\sum _ {s=0}^{n-1} s^r \le \int _ 0^n x^r\thinspace dx = \frac{n^{1+r}}{1 + r}$; adding $n^r$ to both sides yields the upper bound $\sum _ {t=1}^n t^r \le \frac{n^{1+r}}{1 + r} + n^r$. Dividing this two-sided sandwich by $n^{1+r} \gt 0$ produces the exact finite-sample inequality $\frac{1}{1 + r} \le n^{-1-r}\sum _ {t=1}^n t^r \le \frac{1}{1 + r} + \frac{1}{n}$ for all $n \ge 1$! By the squeeze theorem as $n \to \infty$, $\lim _ {n \to \infty} n^{-1-r}\sum _ {t=1}^n t^r = \frac{1}{1 + r}$ (at rate $O(n^{-1})$; note the same limit $\frac{1}{1 + r}$ also holds for $r = 0$ trivially and for $-1 \lt r \lt 0$ by reversing the monotone integral inequalities on $[t - 1, t]$!).

**Note.** Justified immediately before the theorem box as the Riemann-sum limit of int_0^1 x^r dx = 1/(1+r). Section 14.42 Time Trends. Source passage: Ch_14/Ch_14.md, lines 1887-1887; proof lines 1885-1885; manuscript p. 492.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/LinearTrends.lean#L25-L70)
