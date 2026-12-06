[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition 1.7

**Depends on:** Definition 1.6

**Statement.**
**Definition 1.7** The **Borel sigma field** is the smallest sigma field on $ℝ$ containing all open intervals ( $a, b$ ). It contains all open intervals and closed intervals, and their countable unions, intersections, and complements.

**Note (addendum).** Mathematical completion: Let $𝒞 := \lbrace(a, b) : a, b \in ℝ,\thinspace a \lt b\rbrace$ (`borel ℝ` via `MeasurableSpace.generateFrom` in `Mathlib`; Bass (2024, Proposition 2.8); Davidson (1994, Example 1.21)). Because $𝒫(ℝ)$ is a sigma field containing $𝒞$ and any nonempty intersection of sigma fields on $ℝ$ is again a sigma field on $ℝ$ (Bass (2024, Lemma 2.7)), the Borel sigma field $ℬ(ℝ) := \bigcap\lbrace ℱ \subseteq 𝒫(ℝ) : ℱ \text{ is a sigma field on }ℝ\text{ and }𝒞 \subseteq ℱ\rbrace$ exists uniquely. Closed intervals $[a, b]$ ($a \le b$, including singletons $\lbrace a\rbrace = [a, a]$) belong to $ℬ(ℝ)$ via $[a, b] = \bigcap _ {n=1}^{\infty} (a - 1/n, b + 1/n)$, open rays via $(a, \infty) = \bigcup _ {n=1}^{\infty} (a, a + n)$ and $(-\infty, b) = \bigcup _ {n=1}^{\infty} (b - n, b)$, closed rays via $(-\infty, b] = (b, \infty)^{c}$ (so $\lbrace(-\infty, b] : b \in ℝ\rbrace$ and $\lbrace(-\infty, q] : q \in ℚ\rbrace$ generate the exact same $ℬ(ℝ)$, since $(a, b) = (\bigcup _ {n=1}^{\infty}(-\infty, b - 1/n]) \setminus (-\infty, a]$ for $a \lt b$), half-open intervals via $(a, b] = (-\infty, b] \cap (a, \infty)$, and arbitrary open sets $U \subseteq ℝ$ via $U = \bigcup _ {(p, q) \in ℚ^{2} : (p, q) \subseteq U} (p, q)$ (cf. Bass (2024, Proposition 1.5)). Note that the second sentence of Definition 1.7 means $ℬ(ℝ)$ is *closed* under complements and countable unions/intersections (requiring transfinite iteration over all countable ordinals $\alpha \lt \omega _ {1}$), not exhausted by a single round of countable operations on intervals.

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 601-601; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
