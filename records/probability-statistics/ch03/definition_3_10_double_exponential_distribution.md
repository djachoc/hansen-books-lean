[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.10 double exponential distribution)

**Depends on:** none

**Statement.**
A **Double Exponential** or **Laplace** random variable has density

$$
    \begin{aligned}
    f(x \mid \lambda) & =\frac{1}{2 \lambda} \exp \left(-\frac{\vert x\vert}{\lambda}\right), \quad x \in ℝ \cr
    \lambda & \gt0 .
    \end{aligned}
$$

**Note (printed slip).** The text says the double exponential density is displayed in Figure 3.2(c) for $\lambda=2$. Figure 3.2 has no panel (c); the double exponential density is panel (b).

**Note (addendum).** Mathematical completion: For ${\lambda \gt 0}$, $f(x \mid \lambda) \gt 0$ on $ℝ$ is symmetric ($f(-x \mid \lambda) = f(x \mid \lambda){}$) and satisfies $\int _ {-\infty}^{\infty} f(x \mid \lambda)\thinspace dx = 2\int _ {0}^{\infty} \frac{1}{2\lambda}e^{-x/\lambda}\thinspace dx = 1$, with continuous CDF $F(x \mid \lambda) = \frac{1}{2}e^{x/\lambda}$ for $x \lt 0$ and $1 - \frac{1}{2}e^{-x/\lambda}$ for $x \ge 0$ (unique median ${0}$; Johnson, Kotz, and Balakrishnan (1995, Chapter 24)). Stochastically, $X \stackrel{d}{=} SY$ for independent Rademacher $S$ (`Definition (3.3 Rademacher distribution)`) and $Y \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$, and $X \stackrel{d}{=} Y _ {1} - Y _ {2}$ for independent $Y _ {1}, Y _ {2} \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ (by Theorem 4.25, $\int _ {\max(0,-x)}^{\infty} \lambda^{-2}e^{-(x+2y)/\lambda}\thinspace dy = \frac{1}{2\lambda}e^{-\vert x\vert/\lambda}$). In econometrics, the Laplace log-likelihood $-n\log(2\lambda) - \lambda^{-1}\sum _ {i=1}^{n} \vert Y _ {i} - X _ {i}^{\prime}\beta\vert$ makes the Least Absolute Deviations (LAD) median regression estimator the exact maximum likelihood estimator (and asymmetric Laplace check-loss yields $\tau$-quantile regression; see companion `hansen_2022_econometrics :: Theorem 24.1`, `hansen_2022_econometrics :: Definition (24.3 LAD estimator)`, and `hansen_2022_econometrics :: Theorem 24.2`).

**Note.** Section 3.10 Double Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 225-232; manuscript p. 60.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)
