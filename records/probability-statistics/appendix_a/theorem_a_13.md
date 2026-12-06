[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.13

**Depends on:** Definition A.10, Definition A.11, Definition A.13

**Regime.** deterministic; elementary real functions on their domains of differentiability

**Delivers.** closed-form derivatives of constants, powers, exponentials, and logarithms

**Statement.**
**Theorem A.13** **Common derivatives**

1. $\frac{d}{d x} c=0$
2. $\frac{d}{d x} x^{a}=a x^{a-1}$
3. $\frac{d}{d x} e^{x}=e^{x}$
4. $\frac{d}{d x} \log (x)=\frac{1}{x}$
5. $\frac{d}{d x} a^{x}=a^{x} \log (x)$.

**Proof.** Not proved in source.

**Note (printed slip).** Item 5 prints $\text{'}\frac{d}{dx} a^{x} = a^{x} \log(x)$'; read $\text{'}\frac{d}{dx} a^{x} = a^{x} \log(a)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.13): Exact domains and non-circular proofs (`deriv_const`, `Real.hasDerivAt_rpow_const`, `Real.hasDerivAt_exp`, `Real.hasDerivAt_log` in `Mathlib`; Rudin (1976, Theorem 8.6)): (1) On $ℝ$, $(c - c)/h = 0 \to 0$. (3) On $ℝ$, item 4 of `Theorem A.7` and `Definition A.10` give $\frac{e^{x+h} - e^{x}}{h} - e^{x} = e^{x}\sum _ {i=2}^{\infty} \frac{h^{i-1}}{i!}$ for $0 \lt \vert h\vert \le 1$, and $i! \ge 2(i - 2)!$ ($i \ge 2$) bounds $\vert\sum _ {i=2}^{\infty} \frac{h^{i-1}}{i!}\vert \le \frac{\vert h\vert}{2}\sum _ {m=0}^{\infty}\frac{\vert h\vert^{m}}{m!} = \frac{\vert h\vert}{2}e^{\vert h\vert} \le \frac{e}{2}\vert h\vert \to 0$. (4) On $(0, \infty)$, for $h \in (-x, \infty) \setminus \lbrace0\rbrace$ set $k(h) := \log(x + h) - \log(x) \ne 0$ (by injectivity in `Definition A.11`), so $e^{k(h)} - 1 = h/x$; for $\vert h\vert \le x/2$, $\vert e^{k(h)} - 1\vert = \vert h\vert/x \le 1/2$, and since $e^{u} - 1 \ge u$ for $u \ge 0$ while $1 - e^{u} \le 1/2 \implies e^{-u} \le 2 \implies \vert u\vert \le e^{-u} - 1 = e^{-u}(1 - e^{u}) \le 2\vert e^{u} - 1\vert$ for $u \lt 0$, we obtain $\vert k(h)\vert \le 2\vert h\vert/x \to 0$ as $h \to 0$, whence $\frac{\log(x+h) - \log(x)}{h} = \frac{1}{x}(\frac{e^{k(h)} - 1}{k(h)})^{-1} \to \frac{1}{x} \cdot 1^{-1} = \frac{1}{x}$ by item 3 at ${0}$ (moreover, $\frac{d}{dx}\log\vert x\vert = \frac{1}{x}$ on $ℝ \setminus \lbrace0\rbrace$ via `Theorem A.9` on $(-\infty, 0){}$). (5) For $a \gt 0$ and $x \in ℝ$, writing $a^{x} = \exp(x \log a)$ and applying `Theorem A.9` and item 3 yields the corrected derivative $a^{x}\log(a)$ (see printed-slip note). (2) For general $a \in ℝ$ and $x \gt 0$, writing $x^{a} = \exp(a \log x)$ and applying `Theorem A.9` with items 3–4 gives $\exp(a \log x)(a/x) = a x^{a-1}$; for $a \in ℤ _ {\ge 1}$ the formula holds on all of $ℝ$ via the binomial expansion of $(x + h)^{a}$, for $a = 0$ on $ℝ \setminus \lbrace0\rbrace$ ($x^{0} = 1$), and for $a \in ℤ _ {\lt 0}$ on $ℝ \setminus \lbrace0\rbrace$ by `Theorem A.10`.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 164-170; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L218-L227). Also: [`theorem_A_13_part1`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L187-L191), [`theorem_A_13_part5`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L211-L216)
