[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.3 parameter and estimator notation)

**Depends on:** Definition (1.3 scalar vector and matrix notation)

**Statement.**
We typically use Greek letters such as ${\beta, \theta}$, and $\sigma^{2}$ to denote unknown parameters (scalar or vectors). Parameter matrices are written using upper case Latin boldface, e.g. $𝑨$. Estimators are typically denoted by putting a hat “^”, tilde “~”, or bar “-” over the corresponding letter, e.g. $\widehat{\beta}$ and $\widetilde{\beta}$ are estimators of $\beta$, and $\widehat{𝑨}$ is an estimator of $𝑨$.

**Note (addendum).** Mathematical completion: Formally, a parameter $\theta = \theta(F) \in \Theta$ (with parameter space $\Theta \subseteq ℝ^{k}$ or $ℝ^{r \times c}$, incorporating domain restrictions such as $\sigma^{2} \in (0, \infty)$ or $[0, \infty){}$) is a deterministic functional of the unknown population distribution $F$ (`hansen_2022_probabilitystatistics :: Definition 6.4`), whereas for sample size $n \ge 1$ an estimator $\widehat{\theta} = \widehat{\theta} _ {n}$ is a Borel-measurable map $T _ {n} : (ℝ^{d})^{n} \to ℝ^{k}$ applied to the ordered sample tuple $W^{(n)} = (W _ {1}, \dots, W _ {n})$ that does not depend on unknown features of $F$ (`hansen_2022_probabilitystatistics :: Definition 6.5` and `hansen_2022_probabilitystatistics :: Definition 6.6`). Borel measurability of $T _ {n}$ is required so that the composition $\widehat{\theta} _ {n} = T _ {n} \circ W^{(n)} : \Omega \to ℝ^{k}$ is an $ℱ$-measurable random vector possessing a well-defined sampling distribution, and formalization of asymptotic statements must restore the suppressed sample-size index $n$ by modeling $(\widehat{\theta} _ {n}) _ {n \ge 1}$ as a sequence of estimators.

**Note.** Section 1.3 Econometric Terms. Source passage: Ch_01/Ch_01.md, lines 59-59; manuscript p. 3.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
