[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.19 residuals)

**Depends on:** Definition 6.7

**Statement.**
Define the **residuals** $\widehat{e} _ {i}=X _ {i}-\bar{X} _ {n}$. These are the observations centered at their mean.

**Note (addendum).** Mathematical completion: For $n \ge 1$ and $X = (X _ {1}, \dots, X _ {n})^{\prime} \in ℝ^{n}$, the residual vector $\widehat{e} = (\widehat{e} _ {1}, \dots, \widehat{e} _ {n})^{\prime}$ equals the orthogonal projection $\widehat{e} = 𝑴X$, where $𝑴 = 𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime}$ is symmetric and idempotent ($𝑴^{\prime} = 𝑴$, $𝑴^{2} = 𝑴$) with $𝑴𝟏 _ {n} = 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = n - 1$, so $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ holds deterministically on every sample (the intercept-only $𝑿 = 𝟏 _ {n}$ special case of `hansen_2022_econometrics :: Definition (3.8 fitted value and residual)` and `hansen_2022_econometrics :: Result (3.8 residual orthogonality and zero mean)`).

**Note.** Section 6.19 Normal Residuals. Source passage: Ch_06/Ch_06.md, lines 756-756; manuscript p. 144.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
