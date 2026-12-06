[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.7

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Definition 10.7** The **expected Hessian** is

$$
    ℋ _ {\theta}=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell\left(\theta _ {0}\right) .
$$

**Note (addendum).** Mathematical completion: Well-definedness of $ℋ _ {\theta} = -\frac{\partial^{2}}{\partial \theta \partial \theta'}\ell(\theta _ {0}) \in ℝ^{m \times m}$ requires $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$ to be finite on an open neighborhood of $\theta _ {0}$ and twice differentiable at $\theta _ {0}$ (matching $𝑸 = \frac{\partial^{2}}{\partial\theta\partial\theta'}S(\theta _ {0})$ for $S(\theta) = -\ell(\theta)$ in `hansen_2022_econometrics :: Definition (22.6 expected Hessian matrix)`). Note that $\ell(\theta)$ can be $C^{2}$ even when $x \mapsto \log f(x \mid \theta)$ is not twice differentiable everywhere (`Example (10.8 double exponential information)`). Whenever $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ maximizes $\ell$ and $\ell$ is $C^{2}$ near $\theta _ {0}$, $ℋ _ {\theta}$ is symmetric positive semidefinite ($ℋ _ {\theta} \ge 0$).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 487-491; manuscript p. 204.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
