[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.14 scaled Student t distribution)

**Depends on:** Definition (3.14 Student t distribution)

**Statement.**
A **scaled student t random variable** has density

$$
    f(x \mid r, v)=\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi v} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r v}\right)^{-\left(\frac{r+1}{2}\right)}, \quad-\infty\lt x\lt\infty,
$$

where $v$ is a scale parameter.

**Note (addendum).** Mathematical completion: Requires $r \gt 0$ and $v \gt 0$. If $T \sim t _ {r}$ has density (3.1) of `Definition (3.14 Student t distribution)` and $X = \sqrt{v}\thinspace T$, the linear change of variables $t = x/\sqrt{v}$ ($dt = v^{-1/2}\thinspace dx$, Theorem 2.4; Gupta and Nagar (1999, Theorem 4.3.5)) yields $f _ {X}(x) = v^{-1/2}f(x/\sqrt{v} \mid r) = f(x \mid r, v)$, confirming $\int _ {-\infty}^{\infty} f(x \mid r, v)\thinspace dx = 1$; note that $v \gt 0$ is a squared-scale parameter (while $\sqrt{v}$ is the linear scale parameter, and adding location $\mu \in ℝ$ gives the Bayesian normal-gamma marginal $\mu + \sqrt{v}\thinspace T$ in `Result (16.6 scaled t marginal)`).

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 334-340; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5
