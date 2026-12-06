[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.18 F distribution)

**Depends on:** Definition A.20

**Statement.**
An F random variable, typically written $X \sim F _ {m, r}$ or $F(m, r)$, has density

$$
    f(x \mid m, r)=\frac{\left(\frac{m}{r}\right)^{m / 2} x^{m / 2-1} \Gamma\left(\frac{m+r}{2}\right)}{\Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)\left(1+\frac{m}{r} x\right)^{(m+r) / 2}}, \quad x\gt0, \qquad (3.3)
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** Mathematical completion: Requires real degrees of freedom $m \gt 0$ and $r \gt 0$, setting $f(x \mid m, r) = 0$ for $x \le 0$ (also note that $x^{m/2-1}$ diverges at $x = 0$ when $0 \lt m \lt 2$; Gupta and Nagar (1999, Definition 5.2.2); Johnson, Kotz, and Balakrishnan (1995, Chapter 27)). Substituting $u = \frac{(m/r)x}{1 + (m/r)x} \in (0, 1)$ on $(0, \infty)$ ($(m/r)x = \frac{u}{1-u}$ and $(m/r)\thinspace dx = (1-u)^{-2}\thinspace du$) transforms $X$ to $U \sim \mathop{\mathrm{Beta}}\nolimits(m/2, r/2)$ and yields $\int _ {0}^{\infty} f(x \mid m, r)\thinspace dx = \frac{\Gamma((m+r)/2)}{\Gamma(m/2)\Gamma(r/2)} \int _ {0}^{1} u^{m/2-1}(1-u)^{r/2-1}\thinspace du = 1$ by `Definition (3.20 beta distribution and beta function)`. Moreover, if $Q _ {1} \sim \chi _ {m}^{2}$ and $Q _ {2} \sim \chi _ {r}^{2}$ are independent (Gupta and Nagar (1999, Theorem 5.2.5) at dimension ${1}$) and $(X, W) = (\frac{Q _ {1}/m}{Q _ {2}/r}, Q _ {2}) : (0, \infty)^{2} \to (0, \infty)^{2}$, the inverse map $(q _ {1}, q _ {2}) = (\frac{m}{r}xw, w)$ has Jacobian determinant $\frac{m}{r}w \gt 0$ (Theorem 4.24); integrating out $w \in (0, \infty)$ via Tonelli's Theorem (Theorem A.23) and part 3 of Theorem A.28 gives $f _ {X}(x) = \int _ {0}^{\infty} f _ {\chi _ {m}^{2}}(\frac{m}{r}xw)f _ {\chi _ {r}^{2}}(w)\frac{m}{r}w\thinspace dw = f(x \mid m, r)$, establishing $\frac{Q _ {1}/m}{Q _ {2}/r} \sim F _ {m,r}$ (with reciprocal symmetry $1/X \sim F _ {r,m}$ and $T^{2} \sim F _ {1,r}$ for $T \sim t _ {r}$, underlying exact joint regression $F$-tests in companion `hansen_2022_econometrics :: Result (5.13 equivalent F statistic)` and `hansen_2022_econometrics :: Theorem 5.13`).

**Note.** Section 3.18 F Distribution. Source passage: Ch_03/Ch_03.md, lines 438-444; manuscript p. 64.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)
