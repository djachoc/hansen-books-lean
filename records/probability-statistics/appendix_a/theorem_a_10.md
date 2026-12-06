[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.10

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions u(x) and v(x) with v(x) != 0

**Delivers.** quotient rule formula for the derivative of u(x)/v(x)

**Statement.**
**Theorem A.10** **Derivative Rule of Differentiation**. For real-valued functions $u(x)$ and $v(x)$

$$
    \frac{d}{d x} \frac{u(x)}{v(x)}=\frac{v(x) u^{\prime}(x)-u(x) v^{\prime}(x)}{v(x)^{2}} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.10): Despite the printed title \"Derivative Rule\", this is the **Quotient Rule** (`HasDerivAt.div` in `Mathlib`; Rudin (1976, Theorem 5.3)); it requires $u, v : U \to ℝ$ to be differentiable at $x \in U$ ($U \subseteq ℝ$ open) and $v(x) \ne 0$. *Proof*: Because $v$ is differentiable at $x$, $v$ is continuous at $x$ (`Definition A.13`), so $v(x) \ne 0$ gives ${\delta \gt 0}$ such that $(x - \delta, x + \delta) \subseteq U$ and $\vert v(x + h)\vert \ge \vert v(x)\vert/2 \gt 0$ for all $\vert h\vert \le \delta$. For $0 \lt \vert h\vert \le \delta$, the exact algebraic identity $\frac{u(x+h)/v(x+h) - u(x)/v(x)}{h} = \frac{v(x)\frac{u(x+h)-u(x)}{h} - u(x)\frac{v(x+h)-v(x)}{h}}{v(x+h)v(x)}$ holds; letting $h \to 0$ sends the numerator to $v(x)u^{\prime}(x) - u(x)v^{\prime}(x)$ and the denominator to $v(x)^{2} \ne 0$. Similarly, the companion **Product Rule** $(uv)^{\prime}(x) = u^{\prime}(x)v(x) + u(x)v^{\prime}(x)$ (`HasDerivAt.mul`, used in `Theorem A.18` and `Theorem A.21`) follows by letting $h \to 0$ in $\frac{u(x+h)v(x+h) - u(x)v(x)}{h} = u(x+h)\frac{v(x+h)-v(x)}{h} + v(x)\frac{u(x+h)-u(x)}{h}$.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 146-150; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L134-L141)
