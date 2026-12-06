[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.22 lognormal distribution)

**Depends on:** Definition (3.12 normal distribution)

**Statement.**
A **Lognormal** random variable has density

$$
    \begin{aligned}
    f(x \mid \theta, v) & =\frac{1}{\sqrt{2 \pi v}} x^{-1} \exp \left(-\frac{(\log x-\theta)^{2}}{2 v}\right), \quad x\gt0 \cr
    \theta & \in ℝ \cr
    v & \gt0 .
    \end{aligned}
$$

The name comes from the fact that $\log (X) \sim \mathrm{N}(\theta, v)$. It is very common in applied econometrics to apply a normal model to variables after taking logarithms, which implicitly is applying a lognormal model to the levels. The lognormal distribution is highly skewed with a thick right tail.

**Note (addendum).** Mathematical completion: Setting $f(x \mid \theta, v) = 0$ for $x \le 0$, the smooth strictly increasing bijection $y \mapsto x = e^{y}$ from $ℝ$ onto $(0, \infty)$ has inverse $y = \log x$ with Jacobian $dy/dx = x^{-1} \gt 0$ (Theorem 2.4; Johnson, Kotz, and Balakrishnan (1994, Chapter 14)). Hence if $Y \sim \mathrm{N}(\theta, v)$ ($\theta \in ℝ, v \gt 0$) and $X = \exp(Y)$, change of variables gives $f _ {X}(x) = f _ {Y}(\log x)x^{-1} = f(x \mid \theta, v)$ for $x \gt 0$, confirming $\int _ {0}^{\infty} f(x \mid \theta, v)\thinspace dx = \int _ {-\infty}^{\infty} f _ {Y}(y)\thinspace dy = 1$, $\log(X) \sim \mathrm{N}(\theta, v)$, CDF $F(x \mid \theta, v) = \Phi((\log x - \theta)/\sqrt{v})$ for $x \gt 0$ (${0}$ for $x \le 0$), median $e^{\theta}$, and unique mode $e^{\theta - v}$ (used for wage distributions and random-coefficients demand in `Example (10.17 fitting log-normal wages)`, `Example (11.8 log normal)`, companion `hansen_2022_econometrics :: Example (2.2 mean and log wages)`, and `hansen_2022_econometrics :: Definition (26.12 BLP contraction mapping and nonlinear GMM estimator)`).

**Note.** Section 3.22 Lognormal Distribution. Source passage: Ch_03/Ch_03.md, lines 543-553; manuscript p. 66.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html)
