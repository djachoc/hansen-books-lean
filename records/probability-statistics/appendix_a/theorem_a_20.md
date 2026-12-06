[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.20

**Depends on:** Definition A.13, Definition A.17

**Regime.** deterministic; real-valued function f(x) on [a, b] with antiderivative F'(x) = f(x)

**Delivers.** evaluation identity int_a^b f(x) dx = F(b) - F(a)

**Statement.**
**Theorem A.20** **Second Fundamental Theorem of Calculus**. Let $f(x)$ be a real-valued function on $[a, b]$ and $F(x)$ an antiderivative satisfying $F^{\prime}(x)=f(x)$. Then

$$
    \int _ {a}^{b} f(x) d x=F(b)-F(a) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.20): The literal statement omits essential integrability and regularity hypotheses without which it is false: (i) $F(x) = x^{2}\sin(1/x^{2})$ ($x \ne 0$), $F(0) = 0$, is differentiable everywhere on $[0, 1]$ with derivative $f = F^{\prime} \notin ℒ^{1}([0, 1])$ (and Volterra's function has a bounded everywhere-defined derivative $F^{\prime}$ that is discontinuous on a set of positive measure, hence not Riemann integrable by Bass (2024, Theorem 9.1)); (ii) in the Lebesgue setting, if $F^{\prime} = f$ holds only almost everywhere, continuity of $F$ does not suffice (the Cantor–Lebesgue singular function $F$ on $[0, 1]$ is continuous and non-decreasing with $F^{\prime} = 0$ a.e., yet $\int _ {0}^{1} 0\thinspace dx = 0 \ne 1 = F(1) - F(0)$; Bass (2024, Theorem 14.8) and Bass (2024, Section 14.3)). Exact valid regimes ($-\infty \lt a \lt b \lt \infty$; `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` in `Mathlib`): (1) *Riemann setting* (Rudin (1976, Theorem 6.21)): Assume $f$ is Riemann integrable on $[a, b]$, $F$ is continuous on $[a, b]$, and $F^{\prime}(x) = f(x)$ for all $x \in (a, b)$. For any partition $a = x _ {0} \lt x _ {1} \lt \cdots \lt x _ {m} = b$, applying `Theorem A.14` to $F$ on each $[x _ {i-1}, x _ {i}]$ yields $t _ {i} \in (x _ {i-1}, x _ {i})$ with $F(x _ {i}) - F(x _ {i-1}) = f(t _ {i})(x _ {i} - x _ {i-1})$; summing telescopes to $F(b) - F(a) = \sum _ {i=1}^{m} f(t _ {i})(x _ {i} - x _ {i-1})$, and letting $\max _ {i}(x _ {i} - x _ {i-1}) \to 0$ in `Definition A.17` yields $\int _ {a}^{b} f(x)\thinspace dx = F(b) - F(a)$. (2) *Lebesgue setting* (Bass (2024, Theorem 14.16)): Assume $F : [a, b] \to ℝ$ is **absolutely continuous** on $[a, b]$ (for every ${\epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that $\sum _ {j=1}^{m}(b _ {j} - a _ {j}) \lt \delta$ on disjoint subintervals implies $\sum _ {j=1}^{m}\vert F(b _ {j}) - F(a _ {j})\vert \lt \epsilon$), so $F^{\prime} =: f \in ℒ^{1}([a, b])$ exists a.e. and $\int _ {a}^{b} f(x)\thinspace dx = F(b) - F(a)$ (which also holds whenever $F$ is differentiable *everywhere* on $[a, b]$ and $F^{\prime} \in ℒ^{1}([a, b])$; Rudin (1976, Theorem 11.35)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 258-262; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L108-L118)
