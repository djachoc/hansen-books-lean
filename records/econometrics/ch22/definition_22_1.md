[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition 22.1

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.3 population criterion and identification)

**Statement.**
**Definition 22.1** $S _ {n}(\theta)$ **converges in probability** to $S(\theta)$ **uniformly** over $\theta \in \Theta$ if

$$
    \sup _ {\theta \in \Theta}\left\vert S _ {n}(\theta)-S(\theta)\right\vert \xrightarrow[p]{ } 0
$$

as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Because $\Theta$ may be uncountable, $\sup _ {\theta \in \Theta}\vert S _ {n}(\theta) - S(\theta)\vert$ need not be $ℱ$-measurable without separability: when $\Theta \subset ℝ^{k}$ (hence separable with countable dense subset $\Theta _ {0}$) and $\theta \mapsto S _ {n}(\theta) - S(\theta)$ is almost surely continuous on $\Theta$ (as holds under `Theorem 22.2`), $\sup _ {\theta \in \Theta}\vert S _ {n}(\theta) - S(\theta)\vert = \sup _ {\theta \in \Theta _ {0}}\vert S _ {n}(\theta) - S(\theta)\vert$ a.s. is a bona fide measurable random variable; for discontinuous criteria (such as step-function losses), uniform convergence in probability is interpreted in outer probability $ℙ^{\ast}[\sup _ {\theta \in \Theta}\vert S _ {n}(\theta) - S(\theta)\vert \gt \varepsilon] \to 0$ as in `hansen_2022_probabilitystatistics :: Definition 18.1`.

**Note.** Section 22.4 Consistency. Source passage: Ch_22/Ch_22.md, lines 93-99; manuscript p. 763.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
