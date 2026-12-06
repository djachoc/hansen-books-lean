[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.6

**Depends on:** Definition (2.10 regression variance), Theorem 2.2, Theorem 2.3, Theorem 2.1, Result (Conditional Jensen's Inequality B.28)

**Regime.** Population conditional expectations given nested conditioning sets (X1, then X1 and X2), with finite second moment of Y.

**Delivers.** Weak decrease of the unconditional CEF error variance as the conditioning information increases.

**Statement.**
**Theorem 2.6** If $𝔼\left[Y^{2}\right]\lt\infty$ then

$$
    \mathop{\mathrm{var}}\nolimits[Y] \geq \mathop{\mathrm{var}}\nolimits\left[Y-𝔼\left[Y \mid X _ {1}\right]\right] \geq \mathop{\mathrm{var}}\nolimits\left[Y-𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right] .
$$

**Referenced equations:**

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

**Proof.**
The assumption that $𝔼\left[Y^{2}\right]\lt\infty$ implies that all the conditional expectations below exist.

Using the law of iterated expectations (Theorem 2.2) $𝔼\left[Y \mid X _ {1}\right]=𝔼\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right)$ and the conditional Jensen's inequality (B.28),

$$
    \left(𝔼\left[Y \mid X _ {1}\right]\right)^{2}=\left(𝔼\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right)\right)^{2} \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right)^{2} \mid X _ {1}\right] .
$$

Taking unconditional expectations, this implies

$$
    𝔼\left[\left(𝔼\left[Y \mid X _ {1}\right]\right)^{2}\right] \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right)^{2}\right] .
$$

Similarly,

$$
    (𝔼[Y])^{2} \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}\right]\right)^{2}\right] \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right)^{2}\right] . \qquad (2.60)
$$

The variables $Y, 𝔼\left[Y \mid X _ {1}\right]$, and $𝔼\left[Y \mid X _ {1}, X _ {2}\right]$ all have the same expectation $𝔼[Y]$, so the inequality (2.60) implies that the variances are ranked monotonically:

$$
    0 \leq \mathop{\mathrm{var}}\nolimits\left(𝔼\left[Y \mid X _ {1}\right]\right) \leq \mathop{\mathrm{var}}\nolimits\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right) . \qquad (2.61)
$$

Define $e=Y-𝔼[Y \mid X]$ and $u=𝔼[Y \mid X]-\mu$ so that we have the decomposition $Y-\mu=e+u$. Notice $𝔼[e \mid X]=0$ and $u$ is a function of $X$. Thus by the conditioning theorem (Theorem 2.3), $𝔼[e u]=0$ so $e$ and $u$ are uncorrelated. It follows that

$$
    \mathop{\mathrm{var}}\nolimits[Y]=\mathop{\mathrm{var}}\nolimits[e]+\mathop{\mathrm{var}}\nolimits[u]=\mathop{\mathrm{var}}\nolimits[Y-𝔼[Y \mid X]]+\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] . \qquad (2.62)
$$

The monotonicity of the variances of the conditional expectation (2.61) applied to the variance decomposition (2.62) implies the reverse monotonicity of the variances of the differences, completing the proof.

**Note (addendum).** Mathematical completion: Three analytical verifications make the Section 2.33 proof completely rigorous in `Mathlib` (cf. Davidson (1994, Theorem 10.27)): (1) *Moment prerequisites*: $𝔼[Y^{2}] \lt \infty$ implies $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$ (`Result (Lyapunov's Inequality B.35)`), and `Result (Conditional Expectation Inequality B.29)` at $r = 2$ gives $𝔼[(𝔼[Y \mid X _ {1}])^{2}] \le 𝔼[Y^{2}] \lt \infty$ and $𝔼[(𝔼[Y \mid X _ {1}, X _ {2}])^{2}] \le 𝔼[Y^{2}] \lt \infty$, verifying both integrability hypotheses $𝔼\vert Z\vert \lt \infty$ and $𝔼[Z^{2}] \lt \infty$ required to apply `Result (Conditional Jensen's Inequality B.28)` with convex $g(z) = z^{2}$ to $Z := 𝔼[Y \mid X _ {1}, X _ {2}]$ (and unconditional Jensen `Result (Jensen's Inequality B.27)` for $(𝔼[Y])^{2} = (𝔼[𝔼[Y \mid X _ {1}]])^{2} \le 𝔼[(𝔼[Y \mid X _ {1}])^{2}]$). (2) *Product integrability in (2.62)*: For $e = Y - 𝔼[Y \mid X]$ and $u = 𝔼[Y \mid X] - \mu$, `Theorem 2.5` gives $𝔼[e^{2}] \lt \infty$ and $𝔼[u^{2}] = \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] \le 𝔼[Y^{2}] \lt \infty$, so `Result (Cauchy-Schwarz Inequality B.32)` yields $𝔼\vert eu\vert \le (𝔼[e^{2}])^{1/2}(𝔼[u^{2}])^{1/2} \lt \infty$, legitimizing `Theorem 2.4` part 4 (or the general `Theorem 2.3`) to obtain $𝔼[e u] = 0$; also $𝔼[Y - 𝔼[Y \mid X]] = 0$ implies $\mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X]] = 𝔼[e^{2}]$. (3) *Equality conditions*: By $L^{2}$ orthogonality on nested $\text{sub-}\sigma$-algebras $\lbrace\emptyset, \Omega\rbrace \subseteq \sigma(X _ {1}) \subseteq \sigma(X _ {1}, X _ {2})$, $\mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X _ {1}]] - \mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X _ {1}, X _ {2}]] = 𝔼[(𝔼[Y \mid X _ {1}, X _ {2}] - 𝔼[Y \mid X _ {1}])^{2}] \ge 0$, so the second inequality holds with equality if and only if $𝔼[Y \mid X _ {1}, X _ {2}] = 𝔼[Y \mid X _ {1}]$ $ℙ$-almost surely, and the first holds with equality if and only if $𝔼[Y \mid X _ {1}] = 𝔼[Y]$ $ℙ$-almost surely.

**Note.** Section 2.10 Regression Variance. Source passage: Ch_02/Ch_02.md, lines 493-497; proof lines 1959-1991; manuscript p. 24.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L290-L307). Also: [`theorem_2_6_subalgebra_variance_decomp`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L707-L715), [`theorem_2_6_subalgebra_eq_iff`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L717-L756), [`theorem_2_6_eq_iff`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L758-L778)
