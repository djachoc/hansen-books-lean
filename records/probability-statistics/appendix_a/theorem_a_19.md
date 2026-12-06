[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.19

**Depends on:** Definition A.12, Definition A.13, Definition A.17

**Regime.** deterministic; continuous real-valued function f(x) on [a, b]

**Delivers.** differentiability of F(x) = int_a^x f(t) dt on (a, b) with F'(x) = f(x)

**Statement.**
**Theorem A.19** **First Fundamental Theorem of Calculus**. Let $f(x)$ be a continuous real-valued function on $[a, b]$ and define $F(x)=\int _ {a}^{x} f(t) d t$. Then $F(x)$ has derivative $F^{\prime}(x)=f(x)$ for all $x \in(a, b)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.19): Assume $-\infty \lt a \lt b \lt \infty$ (`intervalIntegral.integral_hasStrictDerivAt_right` in `Mathlib`; Rudin (1976, Theorem 6.20), where one-sided derivatives $F^{\prime} _ {+}(a) = f(a)$ and $F^{\prime} _ {-}(b) = f(b)$ also hold at the endpoints). *Proof*: Continuity of $f$ on $[a, b]$ ensures $f$ is bounded and Riemann integrable on $[a, x]$ for every $x \in [a, b]$ (`Definition A.17`; Bass (2024, Theorem 9.1)). Fix $x \in (a, b)$ and ${\epsilon \gt 0}$; by `Definition A.12`, choose ${\delta \gt 0}$ with $(x - \delta, x + \delta) \subseteq (a, b)$ such that $\vert f(t) - f(x)\vert \le \epsilon$ whenever $\vert t - x\vert \le \delta$. For $0 \lt \vert h\vert \le \delta$, interval additivity of the integral ($\int _ {a}^{x+h} f - \int _ {a}^{x} f = \int _ {x}^{x+h} f$, oriented so $\int _ {x}^{x+h} f := -\int _ {x+h}^{x} f$ when $h \lt 0$) and $\int _ {x}^{x+h} 1\thinspace dt = h$ give $\frac{F(x+h) - F(x)}{h} - f(x) = \frac{1}{h}\int _ {x}^{x+h}(f(t) - f(x))\thinspace dt$, so $\vert\frac{F(x+h) - F(x)}{h} - f(x)\vert \le \frac{1}{\vert h\vert}\int _ {\min(x, x+h)}^{\max(x, x+h)} \vert f(t) - f(x)\vert\thinspace dt \le \frac{1}{\vert h\vert} \cdot \epsilon\vert h\vert = \epsilon$, proving $F^{\prime}(x) = f(x)$ (justifying `Theorem 2.3` at continuity points of a density). More generally, for any Lebesgue-integrable $f \in ℒ^{1}([a, b])$, $F(x) = \int _ {a}^{x} f(t)\thinspace dt$ is absolutely continuous on $[a, b]$ and $F^{\prime}(x) = f(x)$ holds at every Lebesgue point of $f$, hence Lebesgue-almost everywhere on $(a, b)$ by Lebesgue's Differentiation Theorem (Bass (2024, Theorem 14.5)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 256-256; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L94-L106)
