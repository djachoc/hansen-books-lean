[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition 6.5

**Depends on:** Definition (6.2 observation and sample)

**Statement.**
**Definition 6.5** A **statistic** is a function of the sample $\left\lbrace X _ {i}: 1, \ldots, n\right\rbrace$.

**Note (addendum).** Mathematical completion: Formally, for observations $X _ {i}$ taking values in $ℝ^{m}$ ($n \ge 1$), a statistic is a Borel-measurable function $T : (ℝ^{m})^{n} \to ℝ^{k}$ of the ordered sample tuple $(X _ {1}, \dots, X _ {n})$ that does not depend on any unknown features of the population distribution $F$. Borel measurability is required so that $T(X _ {1}, \dots, X _ {n})$ is a random vector (Bass (2024, Definition (random vector and joint law))) possessing a well-defined sampling distribution (`Definition (6.8 sampling distribution)`), and although brace notation $\lbrace X _ {i} : 1, \dots, n\rbrace$ is printed, $T$ acts on the indexed tuple $(X _ {1}, \dots, X _ {n})$ rather than an unordered set (for example, $T(X _ {1}, \dots, X _ {n}) = X _ {1}$ in `Example (6.9 unbiased weighted averages)`, whereas permutation-invariant statistics are specifically symmetric statistics as in Efron and Stein (1981, Definition (Eqs. 1.1-1.5))).

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 94-94; manuscript p. 131.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)
