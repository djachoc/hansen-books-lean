[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.18 simulated quantiles)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
Suppose we are interested in the 5\% and 95\% quantile of $T=\widehat{\theta}$ or $T=(\widehat{\theta}-\theta) / s(\widehat{\theta})$. We then compute the 5\% and 95\% sample quantiles of the sample $\left\lbrace T _ {b}\right\rbrace$. For details on quantile estimation see Section 11.13 of *Probability and Statistics for Economists*.

**Note (addendum).** Mathematical completion: By `hansen_2022_probabilitystatistics :: Theorem 11.9`, if the sampling CDF $G(\cdot, F)$ of $T _ {b}$ is differentiable at the $\tau$-quantile $q(\tau)$ ($\tau \in (0, 1){}$) with positive density $g(q(\tau)) := \frac{\partial}{\partial u}G(q(\tau), F) \gt 0$, then as $B \to \infty$ the simulated sample quantile satisfies $\sqrt{B}(\widehat{q} _ {B}(\tau) - q(\tau)) \xrightarrow{d} \mathrm{N}(0, \frac{\tau(1 - \tau)}{g(q(\tau))^{2}})$ (and $\widehat{q} _ {B}(\tau) \xrightarrow{p} [q(\tau), q^{+}(\tau)]$ for general $G(\cdot, F)$ by `hansen_2022_probabilitystatistics :: Theorem 11.8`), showing that extreme tail quantiles where $g(q(\tau))$ is small require much larger $B$ for comparable precision.

**Note.** For quantile estimation the text points to Section 11.13 of Probability and Statistics for Economists. Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 790-790; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
