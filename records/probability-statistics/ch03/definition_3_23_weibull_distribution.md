[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.23 Weibull distribution)

**Depends on:** none

**Statement.**
A **Weibull** random variable has density and distribution function

$$
    \begin{aligned}
    f(x \mid \alpha, \lambda) & =\frac{\alpha}{\lambda}\left(\frac{x}{\lambda}\right)^{\alpha-1} \exp \left(-\left(\frac{x}{\lambda}\right)^{\alpha}\right), \quad x \geq 0 \cr
    F(x \mid \alpha, \lambda) & =1-\exp \left(-\left(\frac{x}{\lambda}\right)^{\alpha}\right) \cr
    \alpha & \gt0 \cr
    \lambda & \gt0 .
    \end{aligned}
$$

The Weibull distribution is used in survival analysis. The parameter $\alpha$ controls the shape and the parameter $\lambda$ controls the scale.

**Note (printed slip).** The sentence on Figure 3.6(a) and the legend of that figure write $k=1/2,1,2,4$ for the shape parameter. This $k$ is the $\alpha$ of the Weibull density.

**Note (addendum).** Mathematical completion: Extend $F(x \mid \alpha, \lambda) = 0$ and $f(x \mid \alpha, \lambda) = 0$ for $x \lt 0$, and note that at $x = 0$, $(x/\lambda)^{\alpha-1}$ diverges when ${0 \lt \alpha \lt 1}$ and uses $0^{0} = 1$ when $\alpha = 1$ (Johnson, Kotz, and Balakrishnan (1994, Chapter 21)). For ${\alpha \gt 0}$ and ${\lambda \gt 0}$, $x \mapsto (x/\lambda)^{\alpha}$ increases continuously from ${0}$ to $+\infty$ on $[0, \infty)$, so $F(\cdot \mid \alpha, \lambda)$ satisfies Theorem 2.2 with $F(0 \mid \alpha, \lambda) = 0$ and $F'(x \mid \alpha, \lambda) = f(x \mid \alpha, \lambda) \gt 0$ on $(0, \infty)$, confirming $\int _ {0}^{\infty} f(x \mid \alpha, \lambda)\thinspace dx = 1$. Its hazard rate $h(x) = \frac{f(x \mid \alpha, \lambda)}{1 - F(x \mid \alpha, \lambda)} = \frac{\alpha}{\lambda}\left(\frac{x}{\lambda}\right)^{\alpha-1}$ is strictly decreasing for ${0 \lt \alpha \lt 1}$, constant at $\alpha = 1$, and strictly increasing for ${\alpha \gt 1}$; for i.i.d. draws, $n^{1/\alpha}\min(X _ {1}, \dots, X _ {n}) \sim \mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda)$ is minimum-stable (corresponding under negation to Type III extreme value $\Psi _ {\alpha}$ in Resnick (1987, Proposition 0.3)), while its upper tail lies in the Gumbel maximum domain $D(\Lambda)$ by Resnick (1987, Proposition 1.1).

**Note.** Section 3.23 Weibull Distribution. Source passage: Ch_03/Ch_03.md, lines 566-577; manuscript p. 66-67.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)
