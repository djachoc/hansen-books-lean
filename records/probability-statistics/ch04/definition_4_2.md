[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.2

**Depends on:** Definition 4.1

**Statement.**
**Definition 4.2** The **joint distribution function** of $(X, Y)$ is $F(x, y)=ℙ[X \leq x, Y \leq y]=ℙ[\lbrace X \leq x\rbrace \cap\lbrace Y \leq y\rbrace]$.

**Note (addendum).** Mathematical completion: Measurability of $X$ and $Y$ ensures $\lbrace X \le x\rbrace \in ℱ$ and $\lbrace Y \le y\rbrace \in ℱ$, so $\lbrace X \le x\rbrace \cap \lbrace Y \le y\rbrace \in ℱ$ and $F(x, y) = ℙ[X \le x, Y \le y]$ is well-defined for all $(x, y) \in ℝ^{2}$ (Davidson (1994, Section 8.4); cf. `hansen_2022_econometrics :: Definition (2.2 probability distribution)`). Moreover, because the semi-infinite rectangles $\lbrace(-\infty, x] \times (-\infty, y] : (x, y) \in ℝ^{2}\rbrace$ form a $\pi$-system generating $ℬ(ℝ^{2})$ (and finite disjoint unions of half-open rectangles $(a, b] \times (c, d]$ form a generating algebra; Bass (2024, Theorem 2.10)), Dynkin's $\pi\text{-}\lambda$ theorem implies that $F$ uniquely determines the joint Borel probability law $ℙ _ {X, Y}(B) := ℙ[(X, Y) \in B]$ (`Measure.map` in `Mathlib`) for every $B \in ℬ(ℝ^{2})$.

**Note.** Section 4.3 Bivariate Distribution Functions. Source passage: Ch_04/Ch_04.md, lines 31-31; manuscript p. 76.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
