[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.7 likelihood score)

**Depends on:** Definition 10.5

**Statement.**
Assume that $f(x \mid \theta)$ is differentiable with respect to $\theta$. The **likelihood score** is the derivative of the likelihood function. When $\theta$ is a vector the score is a vector of partial derivatives:

$$
    S _ {n}(\theta)=\frac{\partial}{\partial \theta} \ell _ {n}(\theta)=\sum _ {i=1}^{n} \frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \theta\right) .
$$

**Note (printed slip).** The prose defines the likelihood score as 'the derivative of the likelihood function'; as the display shows, read 'the derivative of the log-likelihood function'.

**Note (addendum).** Mathematical completion: Well-definedness of $S _ {n}(\theta) \in ℝ^{m}$ at $\theta$ requires $\theta \in \mathop{\mathrm{int}}\nolimits(\Theta) \subseteq ℝ^{m}$, strict positivity $f(X _ {i} \mid \theta) \gt 0$ for all $i = 1, \dots, n$, and partial (or Fréchet) differentiability of $\theta \mapsto f(X _ {i} \mid \theta)$ at $\theta$, under which the chain rule gives the $m \times 1$ column vector $S _ {n}(\theta) = \sum _ {i=1}^{n} f(X _ {i} \mid \theta)^{-1}\frac{\partial}{\partial \theta}f(X _ {i} \mid \theta)$; compare `hansen_2022_econometrics :: Definition (5.14 likelihood scores)` and `hansen_2022_econometrics :: Definition (22.6 score functions)`.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 431-435; manuscript p. 202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
