[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.2 test statistic and critical value)

**Depends on:** Definition (9.2 acceptance and rejection regions)

**Statement.**
It is convenient to express this mapping as a real-valued function called a **test statistic**

$$
    T=T\left(\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {n}, X _ {n}\right)\right)
$$

relative to a **critical value** $c$. The hypothesis test then consists of the decision rule:

1. Accept $ℍ _ {0}$ if $T \leq c$.
2. Reject $ℍ _ {0}$ if $T\gt c$.

**Note (addendum).** Mathematical completion: Requiring $T : (ℝ \times ℝ^{k})^{n} \to ℝ$ (or $[-\infty, +\infty]$ with a measurable fallback value such as ${0}$ on finite-sample rank-deficiency or zero-denominator events $\lbrace\det(𝑿^{\prime}𝑿) = 0\rbrace \cup \lbrace s(\widehat{\theta}) = 0\rbrace$) to be Borel measurable ensures that for every $c \in ℝ$ the rejection region $S _ {1} = T^{-1}((c, +\infty])$ and acceptance region $S _ {0} = T^{-1}([-\infty, c])$ belong to $ℬ(ℝ \times ℝ^{k})^{\otimes n}$.

**Note.** Section 9.2 Acceptance and Rejection. Source passage: Ch_09/Ch_09.md, lines 52-61; manuscript p. 223.
