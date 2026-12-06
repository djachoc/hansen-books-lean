[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.20 beta distribution and beta function)

**Depends on:** Definition A.20

**Statement.**
A **Beta** random variable has density

$$
    \begin{aligned}
    f(x \mid \alpha, \beta) & =\frac{1}{B(\alpha, \beta)} x^{\alpha-1}(1-x)^{\beta-1}, \quad 0 \leq x \leq 1 \cr
    \alpha & \gt0 \cr
    \beta & \gt0
    \end{aligned}
$$

where

$$
    B(\alpha, \beta)=\int _ {0}^{1} t^{\alpha-1}(1-t)^{\beta-1} d t=\frac{\Gamma(\alpha) \Gamma(\beta)}{\Gamma(\alpha+\beta)}
$$

is the beta function, and $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** Mathematical completion: When ${0 \lt \alpha \lt 1}$ (resp. ${0 \lt \beta \lt 1}$), $x^{\alpha-1}$ (resp. $(1-x)^{\beta-1}$) diverges at $x = 0$ (resp. $x = 1$), and $\alpha = 1$ or $\beta = 1$ uses $0^{0} = 1$ at the endpoints, so the density is canonically supported on $(0, 1)$ with $f(x \mid \alpha, \beta) = 0$ outside $(0, 1)$ (Gupta and Nagar (1999, Definition 5.2.1); Johnson, Kotz, and Balakrishnan (1995, Chapter 25); specializing to $U(0, 1)$ at $\alpha = \beta = 1$ and the arcsine density $(\pi\sqrt{x(1-x)})^{-1}$ at $\alpha = \beta = 1/2$). For all ${\alpha \gt 0, \beta \gt 0}$, $B(\alpha, \beta) \in (0, \infty)$ because $t^{\alpha-1}(1-t)^{\beta-1}$ is bounded by $\max(1, 2^{1-\beta})t^{\alpha-1}$ on $(0, 1/2]$ and by $\max(1, 2^{1-\alpha})(1-t)^{\beta-1}$ on $[1/2, 1)$, ensuring $\int _ {0}^{1} f(x \mid \alpha, \beta)\thinspace dx = 1$. To prove $B(\alpha, \beta) = \frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha+\beta)}$ (Gupta and Nagar (1999, Theorem 1.4.2) at dimension ${1}$), apply Tonelli's Theorem (Theorem A.23) to $\Gamma(\alpha)\Gamma(\beta) = \int _ {0}^{\infty}\int _ {0}^{\infty} u^{\alpha-1}v^{\beta-1}e^{-(u+v)}\thinspace du\thinspace dv$ and change variables via the diffeomorphism $(s, x) = (u + v, \frac{u}{u+v}) : (0, \infty)^{2} \to (0, \infty) \times (0, 1)$, whose inverse $(u, v) = (s x, s(1-x))$ has Jacobian determinant $\frac{\partial(u,v)}{\partial(s,x)} = x(-s) - s(1-x) = -s$ ($\vert-s\vert = s \gt 0$, Theorem 4.24): this factors $\Gamma(\alpha)\Gamma(\beta) = (\int _ {0}^{\infty} s^{\alpha+\beta-1}e^{-s}\thinspace ds)(\int _ {0}^{1} x^{\alpha-1}(1-x)^{\beta-1}\thinspace dx) = \Gamma(\alpha+\beta)B(\alpha, \beta)$, and simultaneously proves that for independent $U \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \theta)$ and $V \sim \mathop{\mathrm{gamma}}\nolimits(\beta, \theta)$ (${\theta \gt 0}$), $U + V \sim \mathop{\mathrm{gamma}}\nolimits(\alpha+\beta, \theta)$ and $\frac{U}{U+V} \sim \mathop{\mathrm{Beta}}\nolimits(\alpha, \beta)$ are independent (see also `Example (16.7 Beta)` for Binomial–Beta conjugacy).

**Note.** Section 3.20 Beta Distribution. Source passage: Ch_03/Ch_03.md, lines 484-500; manuscript p. 65.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)
