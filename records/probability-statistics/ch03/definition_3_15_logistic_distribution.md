[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.15 logistic distribution)

**Depends on:** none

**Statement.**
A **Logistic** random variable has density and distribution function

$$
    \begin{aligned}
    F(x) & =\frac{1}{1+e^{-x}}, \quad x \in ℝ \cr
    f(x) & =F(x)(1-F(x)) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto e^{-x}$ is smooth, strictly positive, and strictly decreasing on $ℝ$ with $\lim _ {x \to -\infty} e^{-x} = +\infty$ and $\lim _ {x \to +\infty} e^{-x} = 0$, $F(x) = (1 + e^{-x})^{-1} \in (0, 1)$ satisfies Theorem 2.2 with smooth strictly positive derivative $F'(x) = \frac{e^{-x}}{(1+e^{-x})^{2}} = F(x)(1 - F(x)) = \frac{1}{4}\mathop{\mathrm{sech}}\nolimits^{2}(x/2) = f(x) \gt 0$, so $\int _ {-\infty}^{\infty} f(x)\thinspace dx = 1$, and $1 - F(x) = (1 + e^{x})^{-1} = F(-x)$ implies $f(-x) = f(x)$ (Johnson, Kotz, and Balakrishnan (1995, Chapter 23)). Moreover, $\frac{d^{2}}{dx^{2}}\log f(x) = -2f(x) \lt 0$ everywhere, so $f$ is strictly log-concave, underpinning global log-likelihood concavity in companion `hansen_2022_econometrics :: Definition (25.3 logit model)` and `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`.

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 347-354; manuscript p. 62.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)
