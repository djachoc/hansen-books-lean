[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.8 sampling distribution)

**Depends on:** Definition 6.5, Definition 6.2

**Statement.**
Statistics are functions of the random sample and are therefore random variables themselves. Hence statistics have probability distributions of their own. We often call the distribution of a statistic the **sampling distribution** because it is the distribution induced by samping. When a statistic $\widehat{\theta}=\widehat{\theta}\left(X _ {1}, \ldots, X _ {n}\right)$ is a function of an i.i.d. sample (and nothing else) then its distribution is determined by the distribution $F$ of the observations, the sample size $n$, and the functional form of the statistic. The sampling distribution of $\widehat{\theta}$ is typically unknown, in part because the distribution $F$ is unknown.

**Note (addendum).** Mathematical completion: Formally, if $(X _ {1}, \dots, X _ {n}) : (\Omega, 𝒜, ℙ) \to ((ℝ^{m})^{n}, ℬ(ℝ^{m})^{\otimes n})$ is an i.i.d. sample with marginal law $\mu _ {F}$ and $\widehat{\theta} : (ℝ^{m})^{n} \to ℝ^{k}$ is a Borel-measurable statistic (`Definition 6.5`), its sampling distribution is the pushforward Borel probability measure $ℙ _ {\widehat{\theta}} = \mu _ {F}^{\otimes n} \circ \widehat{\theta}^{-1}$ on $(ℝ^{k}, ℬ(ℝ^{k}))$ given by $ℙ _ {\widehat{\theta}}(B) = \mu _ {F}^{\otimes n}(\widehat{\theta}^{-1}(B))$ for $B \in ℬ(ℝ^{k})$ (Bass (2024, Definition (law of a random variable)) and Bass (2024, Definition (random vector and joint law))), which depends solely on $(F, n, \widehat{\theta})$. For the fifth approach noted at the end of Section 6.8 (bootstrap approximation, replacing unknown $F$ by the empirical distribution $\widehat{F} _ {n}$), see `hansen_2022_econometrics :: Procedure (10.6 nonparametric bootstrap)` and `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)`.

**Note.** Section 6.8 Sampling Distribution. Source passage: Ch_06/Ch_06.md, lines 255-255; manuscript p. 135.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
