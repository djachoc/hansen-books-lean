[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.13 confidence interval)

**Depends on:** Definition (7.13 interval estimator), Definition (7.13 coverage probability)

**Statement.**
An interval estimator $\widehat{C}$ is called a **confidence interval** when the goal is to set the coverage probability to equal a pre-specified target such as 90\% or 95\%. $\widehat{C}$ is called a $1-\alpha$ confidence interval if $\inf _ {\theta} ℙ _ {\theta}[\theta \in \widehat{C}]=1-\alpha$.

**Note (addendum).** Mathematical completion: Because $\theta = r(\beta(P))$ does not uniquely determine the joint law $P$ in a projection model $𝒫$, the notation $\inf _ {\theta}ℙ _ {\theta}[\theta \in \widehat{C}] = 1 - \alpha$ ($\alpha \in (0, 1){}$) represents the uniform coverage requirement $\inf _ {P \in 𝒫}ℙ _ {P}[\theta(P) \in \widehat{C}] = 1 - \alpha$ (or $\ge 1 - \alpha$ in standard mathematical statistics when discrete distributions prevent exact attainment; `hansen_2022_probabilitystatistics :: Definition 14.3` and `hansen_2022_probabilitystatistics :: Definition 14.7`).

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 937-937; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
