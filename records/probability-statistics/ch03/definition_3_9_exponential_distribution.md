[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.9 exponential distribution)

**Depends on:** none

**Statement.**
An **Exponential** random variable has density

$$
    \begin{aligned}
    f(x \mid \lambda) & =\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right), \quad x \geq 0 \cr
    \lambda & \gt0 .
    \end{aligned}
$$

**Note (printed slip).** The text says the exponential density is displayed in Figure 3.2(b) for $\lambda=1$. In Figure 3.2 the exponential density is panel (a); panel (b) is the double exponential.

**Note (addendum).** Mathematical completion: Setting $f(x \mid \lambda) = 0$ for $x \lt 0$, note that ${\lambda \gt 0}$ here is a **scale** parameter (inverse rate), whereas much of probability theory and `Example (10.5 exponential rate transformation)` parameterize the exponential law by its **rate** $\theta = 1/\lambda \gt 0$ with density $\theta e^{-\theta x}$ (Ross (2011, Definition 5.1); `ProbabilityTheory.expMeasure` in `Mathlib`; Johnson, Kotz, and Balakrishnan (1994, Chapter 19)). On $[0, \infty)$, $f(x \mid \lambda) \gt 0$ and $\int _ {-\infty}^{\infty} f(x \mid \lambda)\thinspace dx = \int _ {0}^{\infty} \lambda^{-1}e^{-x/\lambda}\thinspace dx = \lim _ {R \to \infty}(1 - e^{-R/\lambda}) = 1$, with CDF $F(x \mid \lambda) = (1 - e^{-x/\lambda})\mathbb{1}\lbrace x \ge 0\rbrace$, constant hazard rate $\frac{f(x \mid \lambda)}{1 - F(x \mid \lambda)} = \frac{1}{\lambda}$ on $[0, \infty)$, and the characterizing memoryless property $ℙ[X \gt s + t \mid X \gt s] = e^{-(s+t)/\lambda}/e^{-s/\lambda} = e^{-t/\lambda} = ℙ[X \gt t]$ for all $s, t \ge 0$.

**Note.** Section 3.9 Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 194-201; manuscript p. 59.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Ross, N. (2011), "Fundamentals of Stein's method", Probability Surveys 8, 210-293. · [DOI 10.1214/11-PS182](https://doi.org/10.1214/11-PS182)
