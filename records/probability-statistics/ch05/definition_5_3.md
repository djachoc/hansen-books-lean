[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Definition 5.3

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function)

**Statement.**
**Definition 5.3** The function $\lambda(x)=\phi(x) / \Phi(x)$ is $\text{called}{ }^{1}$ the **inverse Mills ratio**.

**Note (addendum).** Mathematical completion: Because $\phi(x) \gt 0$ and $\Phi(x) = \int _ {-\infty}^{x}\phi(u)\thinspace du \in (0, 1)$ for every $x \in ℝ$ with $\phi, \Phi \in C^{\infty}(ℝ)$ (`Definition (5.2 standard normal distribution function)`), the inverse Mills ratio $\lambda = \phi/\Phi : ℝ \to (0, \infty)$ is everywhere well-defined (no division by zero at any finite $x$) and infinitely differentiable on $ℝ$, matching the identical convention $\lambda(x) = \phi(x)/\Phi(x)$ in `hansen_2022_econometrics :: Definition (25.5 log-link derivatives and inverse Mills ratio)` and `hansen_2022_econometrics :: Definition (27.3 inverse Mills ratio)` (note that some selection texts instead call the upper-tail hazard rate $h(x) := \phi(x)/(1 - \Phi(x)) = \lambda(-x)$ the inverse Mills ratio).

**Note.** Footnote 1 on folio 116 reads “The function $\phi(x) /(1-\Phi(x))$ is also often called the inverse Mills ratio.” Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 139-139; manuscript p. 116.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
