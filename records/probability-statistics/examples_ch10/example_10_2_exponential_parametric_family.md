[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.2 exponential parametric family)

**Depends on:** Definition (10.2 parametric model and parameter space)

**Statement.**
As another example, a parametric model is that $X$ is exponentially distributed with density $f(x \mid \lambda)=$ $\lambda^{-1} \exp (-x / \lambda)$ and parameter ${\lambda\gt0}$.

**Note (addendum).** Mathematical completion: The exponential density on $(ℝ, ℬ(ℝ))$ with Lebesgue dominating measure requires the explicit non-negative support indicator $x \ge 0$, i.e., $f(x \mid \lambda) = \lambda^{-1}\exp(-x/\lambda)\mathbb{1}\lbrace x \ge 0\rbrace$ for $x \in ℝ$ and $\lambda \in \Theta = (0, \infty)$, so that $\int _ {-\infty}^{\infty} f(x \mid \lambda)\thinspace dx = \int _ {0}^{\infty} \lambda^{-1}\exp(-x/\lambda)\thinspace dx = 1$ and the support $[0, \infty)$ does not depend on $\lambda$.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 17-17; manuscript p. 192.
