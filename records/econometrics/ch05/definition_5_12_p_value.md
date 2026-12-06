[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.12 p-value)

**Depends on:** Definition (5.12 critical value and significance level)

**Statement.**
To report the result of a hypothesis test we need to pre-determine the significance level $\alpha$ in order to calculate the critical value $c$. This can be inconvenient and arbitrary. A simplification is to report what is known as the **p-value** of the test. In general, when a test takes the form "Reject $ℍ _ {0}$ if $S\gt c$ " and $S$ has null distribution $G(u)$ then the p-value of the test is $p=1-G(S)$. A test with significance level $\alpha$ can be restated as "Reject $ℍ _ {0}$ if $p\lt\alpha$ ". It is sufficient to report the p-value $p$ and we can interpret the value of $p$ as indexing the test's strength of rejection of the null hypothesis.

A p-value reports the strength of evidence against $ℍ _ {0}$ but is not itself a probability. A common misunderstanding is that the p-value is the "probability that the null hypothesis is true". This is an incorrect interpretation. It is a statistic, is random, and is a measure of the evidence against $ℍ _ {0}$. Nothing more.

**Note (addendum).** Mathematical completion: Let $S$ be a real-valued test statistic with null CDF $G(u) = ℙ _ {ℍ _ {0}}(S \le u)$ (`hansen_2022_probabilitystatistics :: Definition (13.15 p-value)`, `hansen_2022_probabilitystatistics :: Result (13.15 p-value rejection rule)`). When $G$ is continuous and strictly increasing on the support of $S$—as holds for $S = \vert T\vert$ under $ℍ _ {0}$ in `Theorem 5.12`, where $G(u) = 2F _ {n-k}(u) - 1$ on $[0, \infty)$ is a strictly increasing $C^{\infty}$ bijection onto $[0, 1)$—setting $c = G^{-1}(1 - \alpha)$ for $\alpha \in (0, 1)$ gives the exact samplewise equivalence $S \gt c \iff G(S) \gt 1 - \alpha \iff p = 1 - G(S) \lt \alpha$, and under $ℍ _ {0}$ the random statistic $p = 1 - G(S)$ follows the exact $\mathrm{Uniform}(0, 1)$ distribution ($ℙ _ {ℍ _ {0}}(p \le \alpha) = ℙ _ {ℍ _ {0}}(S \ge G^{-1}(1 - \alpha)) = 1 - G(G^{-1}(1 - \alpha)) = \alpha$ for all $\alpha \in (0, 1){}$).

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 579-579, 583-583; manuscript p. 151.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
