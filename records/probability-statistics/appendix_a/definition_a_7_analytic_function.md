[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.7 analytic function)

**Depends on:** Definition A.6

**Statement.**
A function $f(x)$ which equals a convergent power series over an interval is called **analytic** in this interval.

**Note (addendum).** Mathematical completion: In real analysis and `Mathlib` (`AnalyticOn ℝ f I`), a function $f : I \to ℝ$ on an open interval $I \subseteq ℝ$ is called **real analytic** on $I$ if locally around every point $a \in I$ there exist $r _ {a} \gt 0$ and coefficients $(c _ {k}) _ {k \ge 0}$ (necessarily $c _ {k} = f^{(k)}(a)/k!$ by termwise differentiation; Rudin (1976, Theorem 8.1)) such that $f(x) = \sum _ {k=0}^{\infty} c _ {k}(x - a)^{k}$ for all $x \in (a - r _ {a}, a + r _ {a}) \cap I$. A function that is real analytic on an unbounded or large open interval $I$ need not equal a single global power series over all of $I$: for example, $f(x) = (1 + x^{2})^{-1}$ is real analytic on all of $ℝ$, whereas its Maclaurin series $\sum _ {m=0}^{\infty} (-1)^{m} x^{2m}$ has radius of convergence ${1}$ and represents $f$ only on $(-1, 1)$ (unlike `Definition A.10`, whose series represents $\exp(x)$ globally on $ℝ$, and moment generating functions in `Theorem 2.17`, which are real analytic on the interior of their convergence strip).

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 221-221; manuscript p. 376.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
