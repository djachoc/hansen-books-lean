[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.11 generalized exponential distribution)

**Depends on:** Definition A.20

**Statement.**
A **Generalized Exponential (GED)** random variable has density

$$
    \begin{aligned}
    f(x \mid \lambda, r) & =\frac{1}{2 \Gamma(1 / r) \lambda} \exp \left(-\left\vert\frac{x}{\lambda}\right\vert^{r}\right), \quad x \in ℝ \cr
    \lambda & \gt0 \cr
    r & \gt0
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** The density is printed with the constant $1/(2\Gamma(1/r)\lambda)$. With that constant the function integrates to ${1}/r$, so it has unit mass only when $r=1$; unit mass in general requires $r/(2\Gamma(1/r)\lambda)$, which equals $1/(2\Gamma(1+1/r)\lambda)$.

**Note (addendum).** Mathematical completion: Substituting $u = (x/\lambda)^{r}$ ($dx = \frac{\lambda}{r}u^{1/r - 1}\thinspace du$) on $(0, \infty)$ for ${\lambda \gt 0}$ and $r \gt 0$ yields $\int _ {-\infty}^{\infty} \exp(-\vert x/\lambda\vert^{r})\thinspace dx = \frac{2\lambda}{r}\int _ {0}^{\infty} u^{1/r - 1}e^{-u}\thinspace du = \frac{2\lambda}{r}\Gamma(1/r) = 2\lambda\Gamma(1 + 1/r)$ by Definition A.20 and part 2 of Theorem A.28, proving that the printed prefactor $\frac{1}{2\Gamma(1/r)\lambda}$ integrates to ${1}/r$ and the properly normalized Subbotin / exponential-power density is $f _ {\mathrm{GED}}(x \mid \lambda, r) = \frac{r}{2\Gamma(1/r)\lambda}\exp(-\vert x/\lambda\vert^{r}) = \frac{1}{2\Gamma(1+1/r)\lambda}\exp(-\vert x/\lambda\vert^{r})$ (Subbotin (1923); Box and Tiao (1973); Johnson, Kotz, and Balakrishnan (1995, Chapter 24)). Under $f _ {\mathrm{GED}}$, setting $r = 1$ ($\Gamma(1) = 1$) recovers the double exponential density $\frac{1}{2\lambda}\exp(-\vert x\vert/\lambda)$ of `Definition (3.10 double exponential distribution)`, setting $r = 2$ and $\lambda = \sqrt{2}\sigma$ ($\Gamma(1/2) = \sqrt{\pi}$ by part 5 of Theorem A.28) recovers the $\mathrm{N}(0, \sigma^{2})$ density $\frac{1}{\sqrt{2\pi\sigma^{2}}}\exp(-x^{2}/(2\sigma^{2}))$ of `Definition (3.12 normal distribution)`, and letting $r \to \infty$ converges pointwise on $ℝ \setminus \lbrace\pm\lambda\rbrace$ (and in $L^{1}(ℝ){}$) to the $U[-\lambda, \lambda]$ density $\frac{1}{2\lambda}\mathbb{1}\lbrace\vert x\vert \lt \lambda\rbrace$. By the same $u$-substitution, $𝔼[\vert X\vert^{p}] = \lambda^{p}\frac{\Gamma((p+1)/r)}{\Gamma(1/r)} \lt \infty$ iff $p \gt -1$, giving $𝔼[X] = 0$, $\mathop{\mathrm{var}}\nolimits[X] = \lambda^{2}\frac{\Gamma(3/r)}{\Gamma(1/r)}$, kurtosis $\frac{\Gamma(5/r)\Gamma(1/r)}{(\Gamma(3/r))^{2}}$ (${\gt 3}$ for $0 \lt r \lt 2$, $= 3$ at $r = 2$, ${\lt 3}$ for $r \gt 2$), and MGF domain $\lbrace t \in ℝ : M _ {X}(t) \lt \infty\rbrace$ equal to $ℝ$ when $r \gt 1$, $(-1/\lambda, 1/\lambda)$ when $r = 1$, and ${\lbrace0\rbrace}$ when $0 \lt r \lt 1$.

**Note.** The book adds that the generalized exponential nests the double exponential and normal distributions. Section 3.11 Generalized Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 247-257; manuscript p. 60.

**Note (references).** (1) Box, George E. P. and George C. Tiao (1973): *Bayesian Inference in Statistical Analysis*, Addison-Wesley. · [Reprint DOI 10.1002/9781118033197](https://doi.org/10.1002/9781118033197) · [Reprint ISBN 0-471-57428-7](https://openlibrary.org/isbn/0471574287) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html) (3) Subbotin, M. T. (1923): “On the law of frequency of error,” *Matematicheskii Sbornik*, 31, 296-301. · No DOI, ISBN or JSTOR identifier found.
