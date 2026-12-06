[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.3 significance level and asymptotic critical value)

**Depends on:** Definition (9.3 asymptotic size), Definition (9.3 asymptotically pivotal statistic)

**Statement.**
In the dominant approach to hypothesis testing the researcher pre-selects a **significance level** $\alpha \in$ $(0,1)$ and then selects $c$ so the asymptotic size is no larger than $\alpha$. When the asymptotic null distribution $G$ is pivotal we accomplish this by setting $c$ equal to the $1-\alpha$ quantile of the distribution $G$. (If the distribution $G$ is not pivotal more complicated methods must be used.) We call $c$ the **asymptotic critical value** because it has been selected from the asymptotic null distribution.

**Note (addendum).** Mathematical completion: When $G$ is continuous on $ℝ$ (`Definition (9.3 asymptotic null distribution)`), $\lim _ {u \to -\infty} G(u) = 0$ and $\lim _ {u \to +\infty} G(u) = 1$ imply by the Intermediate Value Theorem that $\lbrace c \in ℝ : 1 - G(c) = \alpha\rbrace$ is nonempty for every $\alpha \in (0, 1)$, and setting $c = G^{-1}(1 - \alpha) := \inf\lbrace u \in ℝ : G(u) \ge 1 - \alpha\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 11.2`) achieves exact equality $1 - G(c) = \alpha$ (`hansen_2022_probabilitystatistics :: Theorem 13.1`); if $G$ is also strictly increasing on $\lbrace u \in ℝ : 0 \lt G(u) \lt 1\rbrace$, this solution $c$ is unique.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 111-111; manuscript p. 224.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
