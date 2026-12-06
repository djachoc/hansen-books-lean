[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.1 sampling model and parameter space)

**Depends on:** none

**Statement.**
Our maintained assumption is that some random vector $X$ has a distribution $F(x)$. Interest focuses on a real-valued (scalar) parameter of interest $\theta$ determined by $F \in ℱ$. The parameter space for $\theta$ is $\Theta$. Hypothesis tests will be constructed from a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ from the distribution $F$.

**Note (addendum).** Mathematical completion: Formally, let $X : \Omega \to ℝ^{d}$ ($d \ge 1$) have Borel probability law $P _ {F}$ with distribution function $F \in ℱ$, let $\theta : ℱ \to \Theta \subseteq ℝ$ be a well-defined statistical functional with image $\Theta = \lbrace\theta(F) : F \in ℱ\rbrace$, and let $(X _ {1}, \dots, X _ {n})$ ($n \ge 1$) be an i.i.d. sample governed by the $n$-fold product probability measure $P _ {F}^{\otimes n}$ on $((ℝ^{d})^{n}, ℬ((ℝ^{d})^{n}))$ (iterating Bass (2024, Definition (product measure))). Although this opening convention restricts $\theta$ to be scalar, Section 13.13 (`Theorem 13.6`) and Section 13.16 (`Definition (13.16 likelihood ratio test for a composite null)`) extend $\theta$ to a finite-dimensional vector parameter in $\Theta \subseteq ℝ^{m}$ ($m \ge 1$; compare `hansen_2022_econometrics :: Definition 9.1` and `hansen_2022_econometrics :: Definition 9.2`).

**Note.** Section 13.1 Introduction. Source passage: Ch_13/Ch_13.md, lines 9-9; manuscript p. 271.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
