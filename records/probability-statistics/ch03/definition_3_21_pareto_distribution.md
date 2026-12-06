[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.21 Pareto distribution)

**Depends on:** none

**Statement.**
A **Pareto** random variable has density

$$
    \begin{aligned}
    f(x \mid \alpha, \beta) & =\frac{\alpha \beta^{\alpha}}{x^{\alpha+1}} \quad x \geq \beta \cr
    \alpha & \gt0, \cr
    \beta & \gt0 .
    \end{aligned}
$$

It is used to model thick-tailed distributions. The parameter $\alpha$ controls the rate at which the tail of the density declines to zero.

**Note (addendum).** Mathematical completion: Setting $f(x \mid \alpha, \beta) = 0$ for $x \lt \beta$, for all ${\alpha \gt 0}$ and ${\beta \gt 0}$ we have $f(x \mid \alpha, \beta) \gt 0$ on $[\beta, \infty)$ and $\int _ {-\infty}^{\infty} f(x \mid \alpha, \beta)\thinspace dx = \alpha\beta^{\alpha}\int _ {\beta}^{\infty} x^{-\alpha-1}\thinspace dx = \beta^{\alpha}\left[-x^{-\alpha}\right] _ {\beta}^{\infty} = 1$, with CDF $F(x \mid \alpha, \beta) = (1 - (\beta/x)^{\alpha})\mathbb{1}\lbrace x \ge \beta\rbrace$ (Johnson, Kotz, and Balakrishnan (1994, Chapter 20)). Equivalently, $X \sim \mathop{\mathrm{Pareto}}\nolimits(\alpha, \beta)$ if and only if $\log(X/\beta) \sim \mathop{\mathrm{exponential}}\nolimits(1/\alpha)$ (`Definition (3.9 exponential distribution)`), the conditional exceedance law is scale-invariant ($X \mid (X \ge c) \sim \mathop{\mathrm{Pareto}}\nolimits(\alpha, c)$ for all $c \ge \beta$), and the survival tail $1 - F(x \mid \alpha, \beta) = \beta^{\alpha}x^{-\alpha}$ is regularly varying of index $-\alpha$, placing $\mathop{\mathrm{Pareto}}\nolimits(\alpha, \beta)$ in the Fréchet maximum domain of attraction $D(\Phi _ {\alpha})$ (Resnick (1987, Proposition 1.11)).

**Note.** Section 3.21 Pareto Distribution. Source passage: Ch_03/Ch_03.md, lines 514-524; manuscript p. 65.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)
