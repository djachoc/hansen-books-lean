[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.10 interval probability from a density)

**Depends on:** Definition 2.7, Definition 2.9

**Regime.** A continuous random variable with density f. No moment condition.

**Delivers.** Probability of an interval as the integral of the density over it.

**Statement.**

$$
    ℙ[a \leq X \leq b]=\int _ {a}^{b} f(x) d x.
$$

This states that the probability that $X$ is in the interval $[a, b]$ is the integral of the density over $[a, b]$. This shows that the area underneath the density function are probabilities.

**Proof.**
A density is a non-negative function which is integrable and integrates to one. By the fundamental theorem of calculus we have the relationship

**Note (addendum).** Mathematical completion: Requires $a \le b$ and *absolute continuity* of $F$, i.e., $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ for $f \in L^{1}(ℝ)$, $f \ge 0$ (as noted in Definition 2.9, differentiability of $F$ a.e. without absolute continuity fails the fundamental theorem of calculus; see Bass (2024, Theorem 14.16), Theorem A.20, and `hansen_2022_econometrics :: Definition (2.2 probability density function)`). For any Lebesgue density $f \in L^{1}(ℝ)$ (without assuming continuity of $f$, which the classical Riemann fundamental theorem of calculus would require), dominated convergence (Theorem A.26; Bass (2024, Theorem 7.9)) on $f(u)\mathbb{1} _ {(-\infty, x _ {n}]}(u)$ dominated by $f$ implies $F$ is continuous on $ℝ$, so $ℙ[X = a] = ℙ[X = b] = 0$ by `Result (2.8 point probabilities for continuous variables)`; combining with `Result (2.8 interval probability)` and domain additivity of the Lebesgue integral (Bass (2024, Theorem 7.4)) gives $ℙ[a \le X \le b] = ℙ[a \lt X \le b] = F(b) - F(a) = \int _ {-\infty}^{b}f(x)\thinspace dx - \int _ {-\infty}^{a}f(x)\thinspace dx = \int _ {a}^{b}f(x)\thinspace dx$ (and likewise for $(a, b)$ and $[a, b){}$).

**Note.** The sentence immediately before the display invokes the fundamental theorem of calculus. Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 339-343; proof lines 337-337; manuscript p. 32.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L297-L304)
