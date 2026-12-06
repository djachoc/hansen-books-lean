[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.13

**Depends on:** Definition A.1

**Statement.**
**Definition A.13** The **derivative** of $f(x)$, denoted $f^{\prime}(x)$ or $\frac{d}{d x} f(x)$, is

$$
    \frac{d}{d x} f(x)=\lim _ {h \rightarrow 0} \frac{f(x+h)-f(x)}{h} .
$$

A function $f(x)$ is **differentiable** if the derivative exists and is unique.

**Note (addendum).** Mathematical completion: Differentiability of $f$ at $x \in ℝ$ (`DifferentiableAt ℝ f x` / `HasDerivAt f L x` in `Mathlib`; Rudin (1976, Definition 5.1)) requires $f$ to be real-valued on an open neighborhood $(x - r, x + r)$ ($r \gt 0$) and requires the punctured limit $L := \lim _ {h \to 0} (f(x + h) - f(x))/h$ to exist as a *finite* real number $L \in ℝ$: for every ${\epsilon \gt 0}$ there exists $\delta \in (0, r)$ such that $0 \lt \vert h\vert \le \delta$ implies $\vert(f(x + h) - f(x))/h - L\vert \le \epsilon$ (uniqueness of $L$ in $ℝ$ is then automatic by `Definition A.1`). Moreover, differentiability at $x$ implies continuity at $x$ (`Definition A.12`; `DifferentiableAt.continuousAt` in `Mathlib`, Rudin (1976, Theorem 5.2)), since $f(x + h) - f(x) = ((f(x + h) - f(x))/h) \cdot h \to f^{\prime}(x) \cdot 0 = 0$ as $h \to 0$ (whereas $f(x) = \vert x\vert$ is continuous at ${0}$ with distinct one-sided slopes ${\pm 1}$, hence not differentiable at ${0}$).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 126-132; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
