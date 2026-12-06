[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.8 scaled student t)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.5 central moments and sample analogs)

**Statement.**
**Example**: Scaled student t. $X$ has a scaled student t distribution if $T=(X-\theta) / v$ has a student $t$ distribution with degree of freedom parameter $r$. If $r\gt4$ the first four central moments of $X$ are

$$
    \begin{aligned}
    \mu & =\theta \cr
    \mu _ {2} & =\frac{r}{r-2} v^{2} \cr
    \mu _ {3} & =0 \cr
    \mu _ {4} & =\frac{3 r^{2}}{(r-2)(r-4)} v^{4} .
    \end{aligned}
$$

Inverting and using the fact that $\mu _ {4} \geq 3 \mu _ {2}$ (for the student t distribution) we can find that

$$
    \begin{aligned}
    \theta & =\mu \cr
    v^{2} & =\frac{\mu _ {4} \mu _ {2}}{2 \mu _ {4}-3 \mu _ {2}^{2}} \cr
    r & =\frac{4 \mu _ {4}-6 \mu _ {2}^{2}}{\mu _ {4}-3 \mu _ {2}^{2}} .
    \end{aligned}
$$

To estimate the parameters ( $\theta, v^{2}, r$ ) we can use the first, second and fourth moments. Let $\bar{X} _ {n}, \widehat{\sigma}^{2}$, and $\widehat{\mu} _ {4}$ be the sample mean, variance, and centered fourth moment. We have the moment equations

$$
    \begin{aligned}
    \widehat{\theta} & =\bar{X} _ {n} \cr
    \widehat{v}^{2} & =\frac{\widehat{\mu} _ {4} \widehat{\sigma}^{2}}{2 \widehat{\mu} _ {4}-3 \widehat{\sigma}^{4}} \cr
    \widehat{r} & =\frac{4 \widehat{\mu} _ {4}-6 \widehat{\sigma}^{4}}{\widehat{\mu} _ {4}-3 \widehat{\sigma}^{4}} .
    \end{aligned}
$$

Using the wage data we find $\widehat{\theta}=32, \widehat{v}^{2}=467$ and $\widehat{r}=4.55$. The point estimate for the degree of freedom parameter is only slightly above the threshold for a finite fourth moment.

**Note (printed slip).** The text prints “the first four central moments of X are” before listing μ = θ, μ₂, μ₃, and μ₄; the first entry μ = θ is the mean rather than a central moment, while μ₂, μ₃, and μ₄ are the second through fourth central moments.

**Note (printed slip).** Inverting the moments uses a condition printed as μ₄ ≥ 3μ₂; read μ₄ > 3μ₂² (or μ₄ ≥ 3μ₂²), matching the denominator μ₄ − 3μ₂² in the formula for r.

**Note (addendum).** Mathematical completion: Assumes scale $v \gt 0$ and $r \gt 4$ (`Definition (3.14 scaled Student t distribution)` and `Result (3.14 Student t moments)`). Writing the kurtosis $\kappa := \mu _ {4}/\mu _ {2}^{2} = \frac{3(r-2)}{r-4} = 3 + \frac{6}{r-4} \gt 3$ yields $r = 4 + \frac{6}{\kappa - 3} = \frac{4\mu _ {4} - 6\mu _ {2}^{2}}{\mu _ {4} - 3\mu _ {2}^{2}}$ and $v^{2} = \frac{r-2}{r}\mu _ {2} = \frac{\mu _ {4}\mu _ {2}}{2\mu _ {4} - 3\mu _ {2}^{2}}$. In finite samples, $\widehat{r} \gt 4$ and $\widehat{v}^{2} \gt 0$ require sample excess kurtosis $\widehat{\mu} _ {4} \gt 3\widehat{\sigma}^{4} \gt 0$ (which holds with probability tending to ${1}$ whenever $r \gt 4$). Crucially, while $r \gt 4$ ($𝔼[X^{4}] \lt \infty$) suffices for consistency $(\widehat{\theta}, \widehat{v}^{2}, \widehat{r}) \xrightarrow{p} (\theta, v^{2}, r)$ by Theorem 7.4 and Theorem 7.7, standard $\sqrt{n}$-asymptotic normality of $(\widehat{v}^{2}, \widehat{r})$ via `Result (11.7 parametric moment estimator limit)` requires $\mathop{\mathrm{var}}\nolimits[X^{4}] \lt \infty$, i.e. $𝔼[X^{8}] \lt \infty \iff r \gt 8$ (so at a true value near $\widehat{r} = 4.55 \in (4, 8]$, $\widehat{\mu} _ {4}$ and $\widehat{r}$ fail $\sqrt{n}$-normality and converge at the slower heavy-tailed rate $n^{1 - 4/r}$ to a non-Gaussian stable law).

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 623-654; manuscript p. 236.
