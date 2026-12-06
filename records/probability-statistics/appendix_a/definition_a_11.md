[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.11

**Depends on:** Definition A.10

**Statement.**
**Definition A.11** The **logarithm** is the function on $(0, \infty)$ which satisfies $\exp (\log (x))=x$, or equivalently $\log (\exp (x))=x$.

**Note (addendum).** Mathematical completion: Defining $\log : (0, \infty) \to ℝ$ as the inverse of $\exp$ (`Real.log` in `Mathlib`; Rudin (1976, Theorem 8.6)) requires verifying that $\exp : ℝ \to (0, \infty)$ is a bijection. By item 5 of `Theorem A.7`, $\exp$ maps $ℝ$ into $(0, \infty)$ and is strictly increasing (hence injective) and continuous; for $y \gt 0$, $\exp(y) \gt 1 + y \to +\infty$ as $y \to +\infty$ and $\exp(-y) = 1/\exp(y) \lt 1/(1 + y) \to 0$ as $y \to +\infty$, so for any $x \in (0, \infty)$ choosing $R \gt \max(x, 1/x)$ gives $\exp(-R) \lt x \lt \exp(R)$ and the Intermediate Value Theorem (Rudin (1976, Theorem 4.23)) yields $y \in (-R, R)$ with $\exp(y) = x$. Note also that the two defining identities have distinct domains: $\exp(\log(x)) = x$ (`Real.exp_log`) holds for all $x \in (0, \infty)$, whereas $\log(\exp(y)) = y$ (`Real.log_exp`) holds for all $y \in ℝ$.

**Note.** Throughout the book, $\text{'}\log$' denotes the natural logarithm (the inverse of $\exp$). Section A.5 Logarithm. Source passage: Appendix_A/Appendix_A.md, lines 112-112; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
