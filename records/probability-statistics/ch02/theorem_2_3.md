[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.3

**Depends on:** Definition 2.9

**Regime.** A function on the real line. No moment condition.

**Delivers.** Characterization of probability densities by nonnegativity and unit integral.

**Statement.**
**Theorem 2.3 Properties of a PDF**. A function $f(x)$ is a density function if and only if

1. $f(x) \geq 0$ for all $x$.
2. $\int _ {-\infty}^{\infty} f(x) d x=1$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of PDF characterization and measurability/a.e. conditions): Implicitly, $f : ℝ \to ℝ$ must be Borel measurable (or Lebesgue measurable), and under the integral definition $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ (Definition 2.9; `hansen_2022_econometrics :: Definition (2.2 probability density function)`), condition 1 is required up to Lebesgue-null sets ($f \ge 0$ $\lambda$-a.e., though modifying a $\lambda$-a.e. nonnegative density on a null set always yields a globally nonnegative representative satisfying condition 1 everywhere). Proof of ($\Rightarrow$): Suppose $f$ is a Borel density of $X \sim F$, so $ℙ[X \in B] = \int _ {B}f(u)\thinspace du$ for all $B \in ℬ(ℝ)$ (and if $F$ is everywhere differentiable with $f = F'$, $F(x+h) - F(x) \ge 0$ for $h \gt 0$ directly gives $f(x) = \lim _ {h\downarrow 0}(F(x+h)-F(x))/h \ge 0$ everywhere; in general, if $N = \lbrace f \lt 0\rbrace = \bigcup _ {n=1}^{\infty}\lbrace f \le -1/n\rbrace$ had $\lambda(N) \gt 0$, some bounded Borel $A \subset \lbrace f \le -1/n\rbrace$ would have $\lambda(A) \in (0, \infty)$ and $0 \le ℙ[X \in A] = \int _ {A}f\thinspace d\lambda \le -\lambda(A)/n \lt 0$, a contradiction, so $f \ge 0$ $\lambda$-a.e.; compare Bass (2024, Proposition 8.2)). Next, since $f \ge 0$ $\lambda$-a.e., the monotone convergence theorem (Theorem A.25; Bass (2024, Theorem 7.1)) applied to $f(u)\mathbb{1} _ {(-n, n]}(u) \uparrow f(u)$ and parts 2–3 of Theorem 2.2 yield $\int _ {-\infty}^{\infty}f(u)\thinspace du = \lim _ {n\to\infty}\int _ {-n}^{n}f(u)\thinspace du = \lim _ {n\to\infty}(F(n) - F(-n)) = 1 - 0 = 1$. Proof of ($\Leftarrow$): Conversely, let $f : ℝ \to [0, \infty)$ be Borel measurable with $\int _ {-\infty}^{\infty}f(u)\thinspace du = 1$, and define $\mu(B) := \int _ {B}f(u)\thinspace du$ for $B \in ℬ(ℝ)$ (`MeasureTheory.Measure.withDensity` in Mathlib). Then $\mu(B) \ge 0$, $\mu(ℝ) = 1$, and for pairwise disjoint Borel sets $B _ {1}, B _ {2}, \ldots$, applying Bass (2024, Theorem 7.1) and Bass (2024, Theorem 7.4) to $\sum _ {j=1}^{N}\mathbb{1} _ {B _ {j}}(u)f(u) \uparrow \sum _ {j=1}^{\infty}\mathbb{1} _ {B _ {j}}(u)f(u) = \mathbb{1} _ {\bigcup _ {j=1}^{\infty}B _ {j}}(u)f(u)$ gives $\mu(\bigcup _ {j=1}^{\infty}B _ {j}) = \sum _ {j=1}^{\infty}\mu(B _ {j})$, so $\mu$ is a Borel probability measure on $ℝ$; taking $(S, ℬ, ℙ) = (ℝ, ℬ(ℝ), \mu)$ and $X(\omega) = \omega$ produces a random variable with CDF $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ and density $f$.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 332-335; manuscript p. 32.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L289-L295). Also: [`theorem_2_3_real`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L273-L287), [`theorem_2_3`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L265-L271)
