[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.15

**Depends on:** Definition A.5, Definition A.8, Definition A.13

**Statement.**
**Definition A.15** The **Taylor series expansion** of $f(x)$ at $a$ is

$$
    \sum _ {k=0}^{\infty} \frac{f^{(k)}(a)}{k!}(x-a)^{k} .
$$

**Note (addendum).** Mathematical completion: Forming the Taylor series at $a$ requires $f$ to be infinitely differentiable ($C^{\infty}$, `ContDiff ℝ ⊤` in `Mathlib`) on an open neighborhood of $a$, which suffices for the formal series to exist; the prose remark after `Definition A.16` that infinite differentiability is \"not a sufficient condition\" refers to *convergence of the Taylor series to* $f(x)$ on a neighborhood of $a$. By `Theorem A.16`, the Taylor series at $a$ converges to $f(x)$ if and only if the remainder $r _ {s}(x) = f(x) - \sum _ {k=0}^{s} \frac{f^{(k)}(a)}{k!}(x - a)^{k} \to 0$ as $s \to \infty$; Cauchy's flat function $f(x) = \exp(-1/x^{2})$ for $x \ne 0$ and $f(0) = 0$ lies in $C^{\infty}(ℝ)$ with $f^{(k)}(0) = 0$ for all $k \ge 0$ (Rudin (1976, Exercise 8.1)), so its Maclaurin series (`Definition A.16`) converges everywhere to ${0}$ yet fails to equal $f(x) \gt 0$ for every $x \ne 0$.

**Note.** Following Definition A.16, the text notes that infinite differentiability of $f(x)$ at $a$ is necessary but not sufficient for a Taylor series expansion to exist. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 208-212; manuscript p. 376.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
