[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.11

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions g(x) and f(x) and constants a, b

**Delivers.** linearity identity for differentiation

**Statement.**
**Theorem A.11** **Linearity of Differentiation**

$$
    \frac{d}{d x}(a g(x)+b f(x))=a g^{\prime}(x)+b f^{\prime}(x) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.11): Assume $f, g : U \to ℝ$ are differentiable at $x \in U$ ($U \subseteq ℝ$ open) and $a, b \in ℝ$ are constants (`HasDerivAt.add` and `HasDerivAt.const_mul` in `Mathlib`; Rudin (1976, Theorem 5.3)). *Proof*: For small $h \ne 0$ with $x + h \in U$, $\frac{(ag(x+h) + bf(x+h)) - (ag(x) + bf(x))}{h} = a\frac{g(x+h) - g(x)}{h} + b\frac{f(x+h) - f(x)}{h}$; given ${\epsilon \gt 0}$, choosing ${\delta \gt 0}$ (`Definition A.13`) so that $0 \lt \vert h\vert \le \delta$ implies $\vert\frac{g(x+h)-g(x)}{h} - g^{\prime}(x)\vert \le \frac{\epsilon}{2(\vert a\vert + 1)}$ and $\vert\frac{f(x+h)-f(x)}{h} - f^{\prime}(x)\vert \le \frac{\epsilon}{2(\vert b\vert + 1)}$ yields $\vert\frac{(ag+bf)(x+h)-(ag+bf)(x)}{h} - (ag^{\prime}(x)+bf^{\prime}(x))\vert \le \frac{\vert a\vert}{\vert a\vert+1}\frac{\epsilon}{2} + \frac{\vert b\vert}{\vert b\vert+1}\frac{\epsilon}{2} \lt \epsilon$ by the triangle inequality.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 152-156; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L143-L148)
