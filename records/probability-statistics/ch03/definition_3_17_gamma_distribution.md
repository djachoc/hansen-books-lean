[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.17 gamma distribution)

**Depends on:** Definition A.20

**Statement.**
A **Gamma** random variable has density

$$
    \begin{aligned}
    f(x \mid \alpha, \beta) & =\frac{\beta^{\alpha}}{\Gamma(\alpha)} x^{\alpha-1} \exp (-x \beta), \quad x \geq 0 \cr
    \alpha & \gt0 \cr
    \beta & \gt0,
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (printed slip).** The text after the density calls $\beta$ a scale parameter. In the printed density, with $\exp(-x\beta)$ and mean $\alpha/\beta$, $\beta$ is a rate (inverse scale) parameter; the scale is $1/\beta$.

**Note (addendum).** Mathematical completion: When ${0 \lt \alpha \lt 1}$, $x^{\alpha-1} \to +\infty$ as $x \downarrow 0$ and is undefined at $x = 0$ (while $\alpha = 1$ requires $0^{0} = 1$ at $x = 0$), so $f(x \mid \alpha, \beta)$ is canonically supported on $(0, \infty)$ with $f(x \mid \alpha, \beta) = 0$ for $x \le 0$ (unimodal with mode $(\alpha - 1)/\beta$ for ${\alpha \gt 1}$ and log-concave for ${\alpha \ge 1}$, strictly so for ${\alpha \gt 1}$; Jørgensen (1982, Result (named special cases of the GIG law)) and Jørgensen (1982, Result (Eq. 2.6)); Johnson, Kotz, and Balakrishnan (1994, Chapter 17)). For all ${\alpha \gt 0}$ and ${\beta \gt 0}$, part 3 of Theorem A.28 gives $\int _ {0}^{\infty} f(x \mid \alpha, \beta)\thinspace dx = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} x^{\alpha-1}\exp(-\beta x)\thinspace dx = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\beta^{-\alpha}\Gamma(\alpha) = 1$. **Parameterization warning across chapters:** In this chapter, `Example (11.8 gamma)`, `Definition (16.6 normal-gamma distribution)`, `Example (16.7 Gamma)`, and companion `hansen_2022_econometrics :: Definition (26.11 negative binomial regression model)`, ${\beta \gt 0}$ enters as $\exp(-x\beta)$ and is therefore a **rate** (inverse-scale) parameter (despite the prose calling $\beta$ a scale parameter), whereas `Example (12.2 gamma likelihood derivatives)` and `Example (12.8 concentrated gamma likelihood)` switch to the **shape-scale** density $\frac{1}{\Gamma(\alpha)\beta _ {\mathrm{scale}}^{\alpha}}x^{\alpha-1}\exp(-x/\beta _ {\mathrm{scale}})$ with $\beta _ {\mathrm{scale}} = 1/\beta$.

**Note.** Section 3.17 Gamma Distribution. Source passage: Ch_03/Ch_03.md, lines 406-416; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (3) Jørgensen, B. (1982). Statistical Properties of the Generalized Inverse Gaussian Distribution. Lecture Notes in Statistics 9. Springer-Verlag, New York. · [DOI 10.1007/978-1-4612-5698-4](https://doi.org/10.1007/978-1-4612-5698-4)
