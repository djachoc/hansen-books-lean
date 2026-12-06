[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.5

**Depends on:** Definition (2.10 regression variance), Theorem 2.4

**Regime.** Population CEF error and finite second moment of Y.

**Delivers.** Finiteness of the regression variance.

**Statement.**
**Theorem 2.5** If $𝔼\left[Y^{2}\right]\lt\infty$ then $\sigma^{2}\lt\infty$.

**Proof.**
Theorem 2.4.3 implies the following simple but useful result.

**Note (addendum).** Mathematical completion: Explicitly, $𝔼[Y^{2}] \lt \infty$ first implies $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$ by `Result (Lyapunov's Inequality B.35)` so that $m(X) = 𝔼[Y \mid X]$ and $e = Y - m(X)$ exist (`Theorem 2.13`), after which `Theorem 2.4` part 3 at $r = 2$ gives $\sigma^{2} = 𝔼[e^{2}] \lt \infty$. Moreover, because $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$ (`Result (Conditional Expectation Inequality B.29)`) implies $𝔼\vert m(X)e\vert \le (𝔼[m(X)^{2}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`), `Theorem 2.4` part 4 gives $𝔼[m(X)e] = 0$ and hence the $L^{2}$-orthogonal contraction bound $\sigma^{2} = 𝔼[Y^{2}] - 𝔼[m(X)^{2}] = \mathop{\mathrm{var}}\nolimits[Y] - \mathop{\mathrm{var}}\nolimits[m(X)] \le \mathop{\mathrm{var}}\nolimits[Y] \le 𝔼[Y^{2}] \lt \infty$.

**Note.** The sentence immediately before the box invokes part 3 of the CEF error theorem. The printed reference “Theorem 2.4.3” denotes part 3 of Theorem 2.4. Section 2.10 Regression Variance. Source passage: Ch_02/Ch_02.md, lines 474-474; proof lines 472-472; manuscript p. 24.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L239-L247)
