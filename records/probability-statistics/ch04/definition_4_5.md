[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.5

**Depends on:** Definition 4.3, Definition 4.4

**Statement.**
**Definition 4.5** The **marginal densities** of $X$ and $Y$ given a joint density $f(x, y)$ are

$$
    f _ {X}(x)=\int _ {-\infty}^{\infty} f(x, y) d y
$$

and

$$
    f _ {Y}(y)=\int _ {-\infty}^{\infty} f(x, y) d x .
$$

**Note (addendum).** Mathematical completion: For any nonnegative joint density $f \in L^{1}(ℝ^{2})$ with $\iint _ {ℝ^{2}} f(x, y)\thinspace dx\thinspace dy = 1$, Tonelli's theorem (`Theorem A.23`; `MeasureTheory.lintegral_prod` in `Mathlib`, Bass (2024, Theorem 11.3)) guarantees that $x \mapsto f _ {X}(x) := \int _ {-\infty}^{\infty} f(x, y)\thinspace dy$ is Borel-measurable into $[0, \infty]$, satisfies $\int _ {-\infty}^{\infty} f _ {X}(x)\thinspace dx = 1$, and is therefore finite for Lebesgue-almost every $x \in ℝ$ (`MeasureTheory.ae_lt_top` in `Mathlib`; setting $f _ {X}(x) := 0$ on the $\lambda _ {1}$-null set $\lbrace x : \int _ {-\infty}^{\infty} f(x, y)\thinspace dy = \infty\rbrace$ yields a real-valued density everywhere, and symmetrically for $f _ {Y}$). Furthermore, for every Borel set $B \in ℬ(ℝ)$, Tonelli's theorem directly gives $ℙ[X \in B] = \iint _ {B \times ℝ} f(x, y)\thinspace dy\thinspace dx = \int _ {B} f _ {X}(x)\thinspace dx$ (in particular $F _ {X}(x) = \int _ {-\infty}^{x} f _ {X}(u)\thinspace du$ so $F _ {X}'(x) = f _ {X}(x)$ $\lambda _ {1}$-a.e. by Bass (2024, Theorem 14.5)) without requiring pointwise differentiation under the integral sign (`Theorem A.22`).

**Note.** Before Definition 4.5, Section 4.6 derives the marginal densities by differentiating the marginal distribution function. Section 4.6 Marginal Distribution. Source passage: Ch_04/Ch_04.md, lines 198-208; manuscript p. 82.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
