[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.16 chi-square distribution)

**Depends on:** Definition A.20

**Statement.**
A **Chi-Square** random variable, written $Q \sim \chi _ {r}^{2}$ or $\chi^{2}(r)$, has density

$$
    \begin{aligned}
    f(x \mid r) & =\frac{1}{2^{r / 2} \Gamma(r / 2)} x^{r / 2-1} \exp (-x / 2), \quad x \geq 0 \qquad (3.2)\cr
    r & \gt0,
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** Mathematical completion: Although (3.2) is printed on $x \ge 0$, when $0 \lt r \lt 2$ the factor $x^{r/2-1}$ diverges to $+\infty$ as $x \downarrow 0$ and is undefined at $x = 0$ (while at $r = 2$, $f(0 \mid 2) = 1/2$ requires $0^{0} = 1$); defining $f(x \mid r)$ on $(0, \infty)$ and ${0}$ on $(-\infty, 0]$ specifies the same Lebesgue-absolutely-continuous probability measure for all $r \gt 0$ (univariate Wishart $W _ {1}(r, 1)$ in Gupta and Nagar (1999, Theorem 3.2.2); Johnson, Kotz, and Balakrishnan (1994, Chapter 18)). Substituting $t = x/2$ ($dx = 2\thinspace dt$) and applying Definition A.20 gives $\int _ {0}^{\infty} f(x \mid r)\thinspace dx = \frac{1}{\Gamma(r/2)}\int _ {0}^{\infty} t^{r/2-1}e^{-t}\thinspace dt = 1$. For integer $r \ge 1$ and independent $Z _ {1}, \dots, Z _ {r} \sim \mathrm{N}(0, 1)$, `Result (2.12 density of a squared variable)` ($ℙ[Z _ {1}^{2} \le x] = 2\Phi(\sqrt{x}) - 1$ for $x \gt 0$) differentiates to $x^{-1/2}\phi(\sqrt{x}) = (2\pi x)^{-1/2}e^{-x/2} = f(x \mid 1)$ via $\Gamma(1/2) = \sqrt{\pi}$ (part 5 of Theorem A.28), and MGF multiplication via Theorem 3.2 yields $\sum _ {i=1}^{r} Z _ {i}^{2} \sim \chi _ {r}^{2}$ (Theorem 5.18; companion `hansen_2022_econometrics :: Theorem 5.5` and `hansen_2022_econometrics :: Theorem 5.7`).

**Note.** Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 371-380; manuscript p. 63.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html)
