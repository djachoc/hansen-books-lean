[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.6 conditional MSE matrix)

**Depends on:** none

**Statement.**
We can measure estimation efficiency by the mean squared error (MSE) matrix

$$
    \mathop{\mathrm{mse}}\nolimits[\widehat{\beta} \mid 𝑿]=𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} \mid 𝑿\right] .
$$

Define $\underline{\sigma}^{2}=\min _ {x \in 𝒳} \sigma^{2}(x)$ where $𝒳$ is the support of $X$.

**Note (addendum).** Mathematical completion: Well-posedness of $\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} \mid 𝑿]$ requires $𝔼[\Vert\widehat{\beta}\Vert _ {2}^{2} \mid 𝑿] \lt \infty$ a.s., under which $\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] + \mathop{\mathrm{bias}}\nolimits[\widehat{\beta} \mid 𝑿]\mathop{\mathrm{bias}}\nolimits[\widehat{\beta} \mid 𝑿]^{\prime} \ge 0$ (`hansen_2022_probabilitystatistics :: Result (15.2 weighted bias-variance decomposition)`). In matrix inequalities such as `Theorem 29.2`, $𝑴 _ {1} \lt 𝑴 _ {2}$ denotes the strict Loewner order ($𝑴 _ {2} - 𝑴 _ {1}$ symmetric positive definite), which is equivalent to $c^{\prime}𝑴 _ {1}c \lt c^{\prime}𝑴 _ {2}c$ for every $c \in ℝ^{p} \setminus \lbrace0\rbrace$ (and implies $\mathop{\mathrm{tr}}\nolimits(𝑾𝑴 _ {1}) \lt \mathop{\mathrm{tr}}\nolimits(𝑾𝑴 _ {2})$ for every nonzero symmetric $𝑾 \ge 0$). Also write $\underline{\sigma}^{2} := \inf _ {x \in 𝒳} \sigma^{2}(x)$ (or $\min _ {1 \le i \le n} \sigma^{2}(X _ {i})$ conditional on $𝑿$), since $\sigma^{2}(\cdot)$ need not attain a minimum on a non-compact support $𝒳$.

**Note.** Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 264-270; manuscript p. 928.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
