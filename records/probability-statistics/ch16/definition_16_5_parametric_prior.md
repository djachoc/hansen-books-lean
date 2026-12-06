[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.5 parametric prior)

**Depends on:** Definition (16.2 prior)

**Statement.**
It is typical to specify the prior density $\pi(\theta \mid \alpha)$ as a parametric distribution on $\Theta$. A parametric prior depends on a parameter vector $\alpha$ which is used to control the shape (centering and spread) of the prior. The prior density is typically selected from a standard parametric family.

Choices for the prior parametric family will be partly determined by the parameter space $\Theta$.

1. Probabilities (such as $p$ in a Bernoulli model) lie in [0, 1] so need a distribution constrained to that interval. The Beta distribution is a natural choice.
2. Variances lie in $ℝ _ {+}$ so need a distribution on the positive real line. The gamma or inverse-gamma are natural choices.
3. The mean $\mu$ from a normal distribution is unconstrained so needs an unconstrained distribution. The normal is a typical choice.

Given a parametric prior $\pi(\theta \mid \alpha)$ the user needs to select the prior parameters $\alpha$. When selecting the prior parameters it is useful to think about centering and spread.

**Note (addendum).** Mathematical completion: Precise parameter-space domains are required for proper normalized Lebesgue densities: in `Definition (3.20 beta distribution and beta function)`, $\mathop{\mathrm{beta}}\nolimits(\alpha, \beta)$ requires ${\alpha \gt 0}$ and ${\beta \gt 0}$ on the open unit interval $\Theta = (0, 1)$ when ${\alpha \lt 1}$ or ${\beta \lt 1}$ (where $p^{\alpha - 1}(1 - p)^{\beta - 1} \to \infty$ at the boundary, although endpoints have Lebesgue measure ${0}$), and in `Definition (3.17 gamma distribution)`, $ℝ _ {+}$ must be read as the strictly positive half-line $(0, \infty)$ (excluding ${0}$ so variance or precision parameters in `Definition (16.9 normal precision)` are nondegenerate) with strictly positive shape ${\alpha \gt 0}$ and rate ${\beta \gt 0}$.

**Note.** Section 16.5 Parametric Priors. Source passage: Ch_16/Ch_16.md, lines 142-150; manuscript p. 319-320.
