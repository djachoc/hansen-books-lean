[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.17

**Depends on:** Definition A.1, Definition A.5

**Statement.**
**Definition A.17** The **Riemann integral** of $f(x)$ over the interval $[a, b]$ is

$$
    \int _ {a}^{b} f(x) d x=\lim _ {N \rightarrow \infty} \frac{1}{N} \sum _ {i=1}^{N} f\left(a+\frac{i}{N}(b-a)\right) .
$$

The sum on the right is the sum of the areas of the rectangles of width $(b-a) / N$ approximating $f(x)$.

**Note (printed slip).** The displayed formula prints the prefactor $\text{'}\frac{1}{N}$' before the sum; read $\text{'}\frac{b-a}{N}$', matching the rectangle width $(b-a)/N$ stated in the following sentence.

**Note (addendum).** Mathematical completion: Even after replacing the prefactor ${1}/N$ with $(b - a)/N$ (see printed-slip note), the displayed limit is only the uniform right-endpoint Riemann sum, whose convergence is strictly weaker than Riemann integrability: Dirichlet's indicator $f = \mathbb{1} _ {ℚ}$ on $[0, 1]$ satisfies $f(i/N) = 1$ for all $i, N \ge 1$ so $\lim _ {N \to \infty} N^{-1}\sum _ {i=1}^{N} f(i/N) = 1$, yet $f$ is not Riemann integrable on $[0, 1]$ (its lower and upper Darboux sums are ${0}$ and ${1}$, and its Lebesgue integral is ${0}$; Bass (2024, Example 9.2)). Formally, a bounded function $f : [a, b] \to ℝ$ ($-\infty \lt a \le b \lt \infty$) is Riemann integrable with integral $I \in ℝ$ (Rudin (1976, Definition 6.1); Bass (2024, Section 9.1)) if for every ${\epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that $\vert\sum _ {i=1}^{m} f(t _ {i})(x _ {i} - x _ {i-1}) - I\vert \le \epsilon$ for every tagged partition $a = x _ {0} \lt \cdots \lt x _ {m} = b$ of mesh $\max _ {i}(x _ {i} - x _ {i-1}) \le \delta$ and tags $t _ {i} \in [x _ {i-1}, x _ {i}]$. By Lebesgue's criterion (Bass (2024, Theorem 9.1)), a bounded function $f : [a, b] \to ℝ$ is Riemann integrable if and only if $f$ is continuous Lebesgue-almost everywhere on $[a, b]$, in which case its Riemann integral coincides with its Lebesgue integral (`intervalIntegral` in `Mathlib`) and the uniform right-endpoint sum $(b - a)N^{-1}\sum _ {i=1}^{N} f(a + i(b - a)/N)$ converges to $I$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 225-231; manuscript p. 376.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
