[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.3

**Depends on:** Definition (19.8 AMSE and AIMSE), Exercise 19.2

**Regime.** positive weighted integrated squared bias B-bar > 0 and weighted variance sigma-bar^2 > 0 in AIMSE (19.5); inherited: Definition (19.8 AMSE and AIMSE)

**Delivers.** AIMSE-minimizing bandwidth h_0 = (R_K sigma-bar^2 / (4 B-bar))^{1/5} n^{-1/5} and optimal AIMSE rate O(n^{-4/5})

**Statement.**
**Theorem 19.3** The bandwidth which minimizes the AIMSE (19.5) is

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

With $h \sim n^{-1 / 5}$ then $\mathop{\mathrm{AIMSE}}\nolimits[\widehat{m}(x)]=O\left(n^{-4 / 5}\right)$.

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

**Proof.** Not proved in source. The book says: "(See Exercise 19.2.)"

**Note (addendum).** Mathematical completion (strict positivity hypotheses and omitted proof): Minimizing $\mathop{\mathrm{AIMSE}}\nolimits(h) = h^{4}\bar{B} + \frac{R _ {K}}{nh}\bar{\sigma}^{2}$ over $h \in (0, \infty)$ implicitly requires $n \ge 1$, $0 \lt R _ {K} \lt \infty$, $0 \lt \bar{\sigma}^{2} \lt \infty$, and strictly positive integrated squared bias $0 \lt \bar{B} \lt \infty$: if $\bar{B} = 0$ (for example when $m(x) = \alpha$ is constant on $\mathop{\mathrm{supp}}\nolimits(w)$ as in `Exercise 19.5`, or when $m(x) = \alpha + \beta x$ is affine under local linear regression so $m''(x) \equiv 0$), then $\mathop{\mathrm{AIMSE}}\nolimits(h) = \frac{R _ {K}\bar{\sigma}^{2}}{nh}$ is strictly decreasing on $(0, \infty)$ with $\inf _ {h \gt 0}\mathop{\mathrm{AIMSE}}\nolimits(h) = \lim _ {h\to\infty}\mathop{\mathrm{AIMSE}}\nolimits(h) = 0$, no finite minimizer exists on $(0, \infty)$, and formula (19.6) divides by zero. *Proof under* $0 \lt \bar{B}, \bar{\sigma}^{2}, R _ {K} \lt \infty$: Define $A : (0, \infty) \to (0, \infty)$ by $A(h) := h^{4}\bar{B} + c _ {n}h^{-1}$ with $c _ {n} := R _ {K}\bar{\sigma}^{2}/n \gt 0$. Then $A \in C^{\infty}((0, \infty))$ with $\lim _ {h \downarrow 0} A(h) = +\infty$, $\lim _ {h \to \infty} A(h) = +\infty$, first derivative $A'(h) = 4\bar{B}h^{3} - c _ {n}h^{-2} = h^{-2}(4\bar{B}h^{5} - c _ {n})$, and second derivative $A''(h) = 12\bar{B}h^{2} + 2c _ {n}h^{-3} \gt 0$ for every $h \gt 0$. Since $A$ is strictly convex on $(0, \infty)$, the unique root $h _ {0} = (c _ {n}/(4\bar{B}))^{1/5} = \bigl(\frac{R _ {K}\bar{\sigma}^{2}}{4\bar{B}}\bigr)^{1/5}n^{-1/5}$ of $A'(h) = 0$ is the unique global minimizer of $A$ on $(0, \infty)$ (equivalently, applying the 5-term AM–GM inequality to $h^{4}\bar{B}$ and four copies of $\frac{1}{4}c _ {n}h^{-1}$ gives $A(h) \ge 5\bigl(h^{4}\bar{B}(c _ {n}/(4h))^{4}\bigr)^{1/5} = 5\cdot 4^{-4/5}(R _ {K}^{4}\bar{B}\bar{\sigma}^{8})^{1/5}n^{-4/5}$ for all $h \gt 0$, with equality if and only if $h^{4}\bar{B} = \frac{1}{4}c _ {n}h^{-1} \iff h = h _ {0}$). Finally, if $h = h _ {n}$ satisfies $h _ {n} \sim n^{-1/5}$ in the order sense $0 \lt c _ {1} \le n^{1/5}h _ {n} \le c _ {2} \lt \infty$, then $0 \le \mathop{\mathrm{AIMSE}}\nolimits(h _ {n}) = (n^{1/5}h _ {n})^{4}\bar{B}n^{-4/5} + R _ {K}\bar{\sigma}^{2}(n^{1/5}h _ {n})^{-1}n^{-4/5} \le (c _ {2}^{4}\bar{B} + c _ {1}^{-1}R _ {K}\bar{\sigma}^{2})n^{-4/5} = O(n^{-4/5})$.

**Note.** The book defers the proof to Exercise 19.2, which is marked UNVERIFIED (an exercise posed without a solution). Section 19.8 AIMSE. Source passage: Ch_19/Ch_19.md, lines 308-314; manuscript p. 680.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L221-L258). Also: [`theorem_19_3_bounded_ratio`](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L260-L271)
