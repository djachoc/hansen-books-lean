[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.10 confidence interval and coverage probability)

**Depends on:** Definition (5.10 point and interval estimators)

**Statement.**
An interval estimator $\widehat{C}$ is called a $1-\alpha$ **confidence interval** when $ℙ[\beta \in \widehat{C}]=1-\alpha$ for a selected value of $\alpha$. The value $1-\alpha$ is called the **coverage probability**. Typical choices for the coverage probability $1-\alpha$ are 0.95 or 0.90.

The probability calculation $ℙ[\beta \in \widehat{C}]$ is easily mis-interpreted as treating $\beta$ as random and $\widehat{C}$ as fixed. (The probability that $\beta$ is in $\widehat{C}$.) This is not the appropriate interpretation. Instead, the correct interpretation is that the probability $ℙ[\beta \in \widehat{C}]$ treats the point $\beta$ as fixed and the set $\widehat{C}$ as random. It is the probability that the random set $\widehat{C}$ covers (or contains) the fixed true coefficient $\beta$.

**Note (addendum).** Mathematical completion: Over a statistical model $\lbrace P _ {\theta} : \theta \in \Theta\rbrace$ with target coordinate $\beta _ {j}(\theta) \in ℝ$ and nominal level $1 - \alpha \in (0, 1)$ (`hansen_2022_probabilitystatistics :: Definition 14.2`, `hansen_2022_probabilitystatistics :: Definition 14.3`), $\widehat{C}$ has *exact* coverage $1 - \alpha$ if $P _ {\theta}(\beta _ {j}(\theta) \in \widehat{C}) = 1 - \alpha$ for every $\theta \in \Theta$ (as in `Theorem 5.9`), whereas $\widehat{C}$ has confidence *level* (or conservative uniform coverage) $1 - \alpha$ if $\inf _ {\theta \in \Theta} P _ {\theta}(\beta _ {j}(\theta) \in \widehat{C}) \ge 1 - \alpha$ (as in `Theorem 5.10`).

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 433-435; manuscript p. 148.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
