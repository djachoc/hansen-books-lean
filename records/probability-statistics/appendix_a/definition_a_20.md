[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.20

**Depends on:** Definition A.10, Definition A.17

**Statement.**
**Definition A.20** The **gamma function** for $x\gt0$ is

$$
    \Gamma(x)=\int _ {0}^{\infty} t^{x-1} e^{-t} d t .
$$

**Note (addendum).** Mathematical completion: Convergence of the improper Lebesgue/Riemann integral $\Gamma(x) = \int _ {0}^{\infty} t^{x-1}e^{-t}\thinspace dt$ (`Real.Gamma` in `Mathlib`; Rudin (1976, Definition 8.17), and Gupta and Nagar (1999, Theorem 1.4.1) at $p = 1$) at both $t \to 0^{+}$ and $t \to +\infty$ holds if and only if $x \gt 0$ (or $\mathop{\mathrm{Re}}\nolimits(x) \gt 0$ over $ℂ$): on $(0, 1]$, $0 \lt t^{x-1}e^{-t} \le t^{x-1}$ has finite integral $\lim _ {\epsilon \downarrow 0} \int _ {\epsilon}^{1} t^{x-1}\thinspace dt = 1/x \lt \infty$ for $x \gt 0$ (`Theorem A.18` item 1; whereas for $x \le 0$, $t^{x-1}e^{-t} \ge e^{-1}t^{-1}$ on $(0, 1]$ diverges to $+\infty$ by `Theorem A.18` item 3); on $[1, \infty)$, choosing an integer $m \ge \max(1, x + 1)$ gives $e^{t/2} \ge (t/2)^{m}/m!$ from `Definition A.10`, so $t^{x-1}e^{-t} = t^{x-1}e^{-t/2}e^{-t/2} \le 2^{m}m! t^{x-1-m}e^{-t/2} \le 2^{m}m! e^{-t/2} \in ℒ^{1}([1, \infty))$. Hence $\Gamma(x) \in (0, \infty)$ is well-defined and strictly positive on $(0, \infty)$ (normalizing `Definition (3.17 gamma distribution)` and `Definition (3.16 chi-square distribution)`); moreover, on every compact $[a, b] \subset (0, \infty)$ and integer $k \ge 1$, $\vert\partial _ {x}^{k}(t^{x-1}e^{-t})\vert = \vert\log t\vert^{k}t^{x-1}e^{-t} \le \vert\log t\vert^{k}(t^{a-1} + t^{b-1})e^{-t} \in ℒ^{1}((0, \infty))$, so $\Gamma \in C^{\infty}((0, \infty))$ by `Theorem A.22`.

**Note.** The text notes that the gamma function is not available in closed form and is evaluated numerically. Section A.10 Gamma Function. Source passage: Appendix_A/Appendix_A.md, lines 330-334; manuscript p. 378.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
