[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.4

**Depends on:** Definition 4.9, Definition 4.5

**Regime.** Continuous variables with defined conditional densities. No moment condition.

**Delivers.** Bayes formula for conditional densities.

**Statement.**
**Theorem 4.4 Bayes Theorem for Densities**.

$$
    f _ {Y \mid X}(y \mid x)=\frac{f _ {X \mid Y}(x \mid y) f _ {Y}(y)}{f _ {X}(x)}=\frac{f _ {X \mid Y}(x \mid y) f _ {Y}(y)}{\int _ {-\infty}^{\infty} f _ {X \mid Y}(x \mid y) f _ {Y}(y) d y} .
$$

**Proof.**
First, by rewriting the definition of the conditional density we obtain a density version of Bayes Theorem.

**Note (addendum).** Mathematical completion: Suppose $(X, Y)$ has joint Lebesgue density $f(x, y)$ on $ℝ^{2}$ (continuous analogue of `Theorem 1.6`). On $S _ {Y} := \lbrace y \in ℝ : 0 \lt f _ {Y}(y) \lt \infty\rbrace$, `Definition 4.9` gives $f(x, y) = f _ {X \mid Y}(x \mid y)f _ {Y}(y)$; on $\lbrace y : f _ {Y}(y) = 0\rbrace$, $\int _ {-\infty}^{\infty} f(x, y)\thinspace dx = 0$ with $f \ge 0$ implies $f(x, y) = 0$ for $\lambda _ {1}$-a.e. $x$ (Bass (2024, Proposition 8.1)), so adopting the convention $f _ {X \mid Y}(x \mid y)f _ {Y}(y) := 0$ when $f _ {Y}(y) = 0$ (or specifying $(X, Y)$ hierarchically from a Markov kernel density $f _ {X \mid Y}(x \mid y)$ and prior density $f _ {Y}(y)$ as in `Definition (4.24 hierarchical distribution)`) gives $f _ {X}(x) = \int _ {-\infty}^{\infty} f(x, y)\thinspace dy = \int _ {-\infty}^{\infty} f _ {X \mid Y}(x \mid y)f _ {Y}(y)\thinspace dy$ for $\lambda _ {1}$-a.e. $x$ by Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)). For every $x$ with $0 \lt f _ {X}(x) \lt \infty$ and every $y \in S _ {Y}$, dividing $f(x, y) = f _ {X \mid Y}(x \mid y)f _ {Y}(y)$ by $f _ {X}(x)$ yields the first stated equality, and the second for $\lambda _ {1}$-a.e. such $x$.

**Note.** The sentence before the statement gives the argument as rewriting the definition of conditional density. Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 532-536; proof lines 530-530; manuscript p. 90.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L767-L782). Also: [`theorem_4_4_part1`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L714-L722), [`theorem_4_4_part2`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L724-L765)
