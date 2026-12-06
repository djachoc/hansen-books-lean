[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.14 Student t distribution)

**Depends on:** Definition A.20

**Statement.**
A **Student t** random variable, typically written $X \sim t _ {r}$ or $t(r)$, has density

$$
    f(x \mid r)=\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}, \quad-\infty\lt x\lt\infty, \qquad (3.1)
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20). The parameter $r$ is called the “degrees of freedom”.

**Note (addendum).** Mathematical completion: Requires real degrees of freedom $r \gt 0$ so that $\sqrt{r}$, $\Gamma(r/2)$, and $\Gamma((r+1)/2)$ are defined and positive (Gupta and Nagar (1999, Definition 4.2.1); Johnson, Kotz, and Balakrishnan (1995, Chapter 28)). To verify $\int _ {-\infty}^{\infty} f(x \mid r)\thinspace dx = 1$, use evenness and substitute $u = (1 + x^{2}/r)^{-1} \in (0, 1]$ on $[0, \infty)$ ($x = \sqrt{r}(u^{-1}-1)^{1/2}$, $dx = \frac{\sqrt{r}}{2}u^{-3/2}(1-u)^{-1/2}\thinspace du$), yielding $2\int _ {0}^{\infty} f(x \mid r)\thinspace dx = \frac{\Gamma((r+1)/2)}{\sqrt{\pi}\Gamma(r/2)}\int _ {0}^{1} u^{r/2-1}(1-u)^{1/2-1}\thinspace du = 1$ via $\Gamma(1/2) = \sqrt{\pi}$ (part 5 of Theorem A.28) and the beta–gamma identity in `Definition (3.20 beta distribution and beta function)` (at $r = 1$, $f(x \mid 1) = \frac{1}{\pi(1+x^{2})}$ recovers `Definition (3.13 Cauchy distribution)`). Furthermore, if $Z \sim \mathrm{N}(0, 1)$ and $Q \sim \chi _ {r}^{2}$ are independent (Gupta and Nagar (1999, Theorem 4.2.1); companion `hansen_2022_econometrics :: Theorem 5.3`), the diffeomorphism $(T, W) = (Z/\sqrt{Q/r}, Q) : ℝ \times (0, \infty) \to ℝ \times (0, \infty)$ has inverse $(z, q) = (t\sqrt{w/r}, w)$ with Jacobian determinant $\sqrt{w/r} \gt 0$ (Theorem 4.24); integrating out $w \in (0, \infty)$ by Tonelli's Theorem (Theorem A.23) and part 3 of Theorem A.28 gives $f _ {T}(t) = \int _ {0}^{\infty} \frac{1}{\sqrt{2\pi}}e^{-t^{2}w/(2r)}\frac{w^{r/2-1}e^{-w/2}}{2^{r/2}\Gamma(r/2)}\sqrt{\frac{w}{r}}\thinspace dw = \frac{1}{\sqrt{r\pi}\thinspace2^{(r+1)/2}\Gamma(r/2)}\int _ {0}^{\infty} w^{(r+1)/2-1}e^{-w(1+t^{2}/r)/2}\thinspace dw = f(t \mid r)$, proving $Z/\sqrt{Q/r} \sim t _ {r}$ (used for exact OLS $t$-ratios in companion `hansen_2022_econometrics :: Definition (5.9 t-ratio)` and `hansen_2022_econometrics :: Theorem 5.8`).

**Note.** Section 3.14 identifies the Cauchy distribution as the case with one degree of freedom. Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 310-316; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)
