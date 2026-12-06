[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.21

**Depends on:** Definition A.13, Definition A.17, Definition A.18

**Regime.** deterministic; differentiable real-valued functions u(x) and v(x)

**Delivers.** definite and indefinite integration-by-parts identities

**Statement.**
**Theorem A.21** **Integration by Parts**. For real-valued functions $u(x)$ and $v(x)$

$$
    \int _ {a}^{b} u(x) v^{\prime}(x) d x=u(b) v(b)-u(a) v(a)-\int _ {a}^{b} u^{\prime}(x) v(x) d x .
$$

It is often written compactly as

$$
    \int u d v=u v-\int v d u .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.21): Assume $-\infty \lt a \lt b \lt \infty$ and either (i) $u, v$ are continuous on $[a, b]$, differentiable on $(a, b)$, and $u^{\prime}, v^{\prime}$ are Riemann integrable on $[a, b]$ (e.g., $u, v \in C^{1}([a, b])$; Rudin (1976, Theorem 6.22)), or (ii) in the Lebesgue setting, $u$ and $v$ are absolutely continuous on $[a, b]$ (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` in `Mathlib`; Bass (2024, Theorem 14.16), since boundedness of continuous $u, v$ on $[a, b]$ and $u^{\prime}, v^{\prime} \in ℒ^{1}([a, b])$ make $F := u v$ absolutely continuous with $uv^{\prime}, u^{\prime}v \in ℒ^{1}([a, b]){}$). *Proof*: Set $F(x) := u(x)v(x)$; by the product rule (`Theorem A.10`), $F^{\prime}(x) = u^{\prime}(x)v(x) + u(x)v^{\prime}(x)$ on $(a, b)$ (or a.e.), so `Theorem A.20` and `Theorem A.17` give $u(b)v(b) - u(a)v(a) = \int _ {a}^{b} u^{\prime}(x)v(x)\thinspace dx + \int _ {a}^{b} u(x)v^{\prime}(x)\thinspace dx$, which rearranges to the stated identity. For Riemann–Stieltjes integrals (`Definition A.18`), Abel summation of Riemann–Stieltjes sums yields the companion identity $\int _ {a}^{b} u(x)\thinspace dv(x) = u(b)v(b) - u(a)v(a) - \int _ {a}^{b} v(x)\thinspace du(x)$ whenever one of the two integrals exists (used in tail-integral expectation identities `Definition (2.26 positive and negative half-line integrals)`). For improper integrals over $(-\infty, \infty)$ or $(0, \infty)$ (as in `Theorem A.28` item 2 and `Theorem 5.4`), one applies the formula on $[A, B]$ and verifies that $\lim _ {B \to b^{-}} u(B)v(B)$, $\lim _ {A \to a^{+}} u(A)v(A)$, and one of the improper integrals converge finitely.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 264-274; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L120-L130)
