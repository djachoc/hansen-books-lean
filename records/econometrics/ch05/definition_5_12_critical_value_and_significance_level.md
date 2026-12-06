[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.12 critical value and significance level)

**Depends on:** Definition (5.12 two-sided t test)

**Statement.**
The constant $c$ which appears in the statement of the test is called the **critical value**. Its value is selected to control the probability of false rejections.

We select the value $c$ so that this probability equals a pre-selected value called the **significance level** which is typically written as $\alpha$. It is conventional to set $\alpha=0.05$, though this is not a hard rule.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 13.6`, `hansen_2022_probabilitystatistics :: Definition 13.8`), the significance level $\alpha \in (0, 1)$ bounds the worst-case Type I error $\sup _ {(\beta, \sigma^{2}) \in \Theta _ {0}} P _ {\beta, \sigma^{2}, G _ {X}}(\vert T\vert \gt c) \le \alpha$ over the composite null $\Theta _ {0}$. Because $T$ is pivotal on $\Theta _ {0}$ (`Theorem 5.8`), $P _ {\beta, \sigma^{2}, G _ {X}}(\vert T\vert \gt c) = 2(1 - F _ {t _ {n-k}}(c))$ is constant across all $(\beta, \sigma^{2}) \in \Theta _ {0}$ and full-rank regressor laws $G _ {X}$ (a Neyman-similar test), so choosing $c = F _ {t _ {n-k}}^{-1}(1 - \alpha/2)$ achieves exact uniform size $\alpha$.

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 561-561, 574-574; manuscript p. 150.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
