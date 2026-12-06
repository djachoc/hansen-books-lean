[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.7

**Depends on:** Definition 2.1

**Statement.**
**Definition 2.7** The **distribution function** is $F(x)=ℙ[X \leq x]$, the probability of the event $\lbrace X \leq x\rbrace$.

**Note (addendum).** Mathematical completion: When $X : (S, ℬ) \to (ℝ, ℬ(ℝ))$ is Borel measurable (Definition 2.1), $\lbrace X \le x\rbrace = X^{-1}((-\infty, x]) \in ℬ$ for all $x \in ℝ$, so $F : ℝ \to [0, 1]$ is well-defined (`ProbabilityTheory.cdf` in Mathlib; see companion `hansen_2022_econometrics :: Definition (2.2 probability distribution)`). Moreover, because the collection of rays $\lbrace(-\infty, x] : x \in ℝ\rbrace$ is a $\pi$-system (closed under finite intersections, since $(-\infty, x _ {1}] \cap (-\infty, x _ {2}] = (-\infty, \min(x _ {1}, x _ {2})]$) generating $ℬ(ℝ)$, Dynkin's $\pi\text{-}\lambda$ theorem and Carathéodory uniqueness (Billingsley (1999, Example 1.1), Bass (2024, Proposition 4.9), and Bass (2024, Theorem 4.17)) imply that $F$ (even restricted to a dense subset such as $ℚ$, by right-continuity in Davidson (1994, Theorem 8.4)) uniquely determines the pushforward probability law $ℙ _ {X}(B) = ℙ[X \in B]$ on all Borel sets $B \in ℬ(ℝ)$.

**Note.** Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 206-206; manuscript p. 28.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
