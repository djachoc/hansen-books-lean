[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.4 logarithmic approximation)

**Depends on:** none

**Regime.** Deterministic expansion of the natural logarithm near zero.

**Delivers.** First-order approximation to log(1+x).

**Statement.**
A useful approximation for small $x$ is

$$
    \log (1+x) \simeq x . \qquad (2.3)
$$

**Proof.**
This can be derived from the infinite series expansion of $\log (1+x)$ :

$$
    \log (1+x)=x-\frac{x^{2}}{2}+\frac{x^{3}}{3}-\frac{x^{4}}{4}+\cdots=x+O\left(x^{2}\right) .
$$

The symbol $O\left(x^{2}\right)$ means that the remainder is bounded by $A x^{2}$ as $x \rightarrow 0$ for some $A\lt\infty$. Numerically, the approximation $\log (1+x) \simeq x$ is within 0.001 for $\vert x\vert \leq 0.1$, and the approximation error increases with $\vert x\vert$.

**Note (addendum).** The text says the approximation log(1 + x) ≃ x “is within 0.001 for &#124;x&#124; ≤ 0.1”. That bound does not hold: the error is about 0.0047 at x = 0.1 and 0.0054 at x = −0.1, and it stays below 0.001 only for &#124;x&#124; up to about 0.044.

**Note (addendum).** Mathematical completion: Complementing the addendum on the numerical bound at $\vert x\vert = 0.1$, make the analytic domain, series convergence, and exact remainder explicit (`Real.hasSum_pow_div_log_of_abs_lt_one` in `Mathlib`): $\log(1 + x)$ is real-valued if and only if $x \in (-1, \infty)$, whereas the Mercator power series $\sum _ {n=1}^{\infty} (-1)^{n-1}x^{n}/n$ converges absolutely for $\vert x\vert \lt 1$, converges conditionally at $x = 1$ to ${\log 2}$, and diverges for $\vert x\vert \gt 1$ and at $x = -1$. For *every* $x \gt -1$, the exact integral Taylor remainder gives $\log(1 + x) - x = -\int _ {0}^{x} \frac{x - t}{(1 + t)^{2}}\thinspace dt = -\frac{x^{2}}{2(1 + \xi)^{2}} \le 0$ for some $\xi$ strictly between ${0}$ and $x$, proving global concavity $\log(1 + x) \le x$ on $(-1, \infty)$ (equality iff $x = 0$), exact error monotonicity on $[0, \infty)$ and $(-1, 0]$ separately since $\frac{d}{dx}(x - \log(1 + x)) = \frac{x}{1 + x}$, and the explicit two-sided bounds $\frac{x^{2}}{2(1 + x)^{2}} \le x - \log(1 + x) \le \frac{x^{2}}{2}$ for $x \ge 0$ and $\frac{x^{2}}{2} \le x - \log(1 + x) \le \frac{x^{2}}{2(1 + x)^{2}}$ for $-1 \lt x \le 0$ (hence $\vert\log(1 + x) - x\vert \le \frac{x^{2}}{2(1 - \delta)^{2}}$ whenever $\vert x\vert \le \delta \lt 1$).

**Note.** The series expansion immediately follows the displayed approximation. Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 158-162; proof lines 164-170; manuscript p. 16.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L42-L73). Also: [`result_2_4_logarithmic_approximation_lower_bound`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L637-L665)
