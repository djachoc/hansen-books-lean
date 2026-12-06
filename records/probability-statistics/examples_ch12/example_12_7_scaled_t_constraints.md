[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.7 scaled t constraints)

**Depends on:** none

**Statement.**
In many cases the function cannot literally be calculated for all values of $\theta$ unless the parameter space is appropriately restricted. Take, for example, the scaled student t log likelihood. The parameters must satisfy $s^{2}\gt0$ and $r\gt2$ or the likelihood cannot be calculated. To enforce these constraints we use constrained optimization methods. Most constraints can be written as either equality or inequality constraints on the parameters. We consider these two cases separately.

**Note (addendum).** Mathematical completion: Under the scale parameterization $(s^{2}, r)$ (`Definition (3.14 scaled Student t distribution)`) with density $p(x \mid r, s^{2}) = \frac{\Gamma((r+1)/2)}{\sqrt{\pi r s^{2}}\thinspace\Gamma(r/2)}(1 + \frac{x^{2}}{r s^{2}})^{-(r+1)/2}$, the log-likelihood itself can in fact be evaluated smoothly for all $s^{2} \gt 0$ and *all* $r \gt 0$ (for example, $r = 1$ is the Cauchy likelihood); the stricter constraint $r \gt 2$ is required either to impose finite population variance $\mathop{\mathrm{var}}\nolimits[X _ {i}] = \frac{r}{r - 2}s^{2} \lt \infty$ (`Result (3.14 scaled Student t variance)`) as a model restriction or when reparameterizing the likelihood directly in terms of the variance $\sigma^{2} = \frac{r}{r - 2}s^{2} \gt 0$ as in `Example (12.9 scaled t reparameterization)`, where $s^{2} = \frac{r - 2}{r}\sigma^{2} \gt 0$ breaks down for $r \le 2$.

**Note.** Here s² is the scale and r is the degrees-of-freedom parameter. Section 12.9 returns to these two parameters. Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 628-628; manuscript p. 266.
