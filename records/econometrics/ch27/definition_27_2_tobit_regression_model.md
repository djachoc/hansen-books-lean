[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.2 Tobit regression model)

**Depends on:** none

**Statement.**
To answer these questions it is useful to have a statistical model. A classical framework is **censored regression**, which posits that the observed variable is a censored version of a latent continuously-distributed variable. Without loss of generality we focus on the case of **censoring from below** at zero.

The censored regression model was proposed by Tobin (1958) to explain household consumption of durable goods. Tobin observed that in survey data, durable good consumption is zero for a positive fraction of households. He proposed treating the observations as censored realizations from a continuous distribution. His model is

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

This model is known as **Tobit regression** or **censored regression**. It is also known as the **Type 1 Tobit model**. The variable $Y^{\ast}$ is latent (unobserved). The observed variable $Y$ is censored from below at zero. This means that positive values are uncensored and negative values are transformed to 0 . This censoring model replicates the observed phenomenon of a pile-up of observations at 0.

**Note (addendum).** Mathematical completion: Well-posedness of (27.1) on $(\Omega, ℱ, ℙ)$ requires $X \in ℝ^{k}$, $\beta \in ℝ^{k}$, and strictly positive error scale ${\sigma \gt 0}$ (at $\sigma = 0$, $e = 0$ a.s. eliminates the continuous component and causes division by zero whenever expressions standardize by $\sigma$). Because $\sigma^{2}$ does not depend on $X$, the conditional normality specification $e \mid X \sim \mathrm{N}(0, \sigma^{2})$ has nonrandom conditional characteristic function $𝔼[\exp(ite) \mid X] = \exp(-\sigma^{2}t^{2}/2)$, which by the law of iterated expectations is equivalent to $e \sim \mathrm{N}(0, \sigma^{2})$ being statistically independent of $X$ ($e \perp X$). Since $y \mapsto \max(y, 0)$ is ${1}$-Lipschitz and hence Borel measurable, $Y = \max(X'\beta + e, 0)$ is a nonnegative random variable whose regular conditional law $P _ {Y \mid X = x}$ on $([0, \infty), ℬ([0, \infty)))$ has Lebesgue decomposition $\Phi(-x'\beta/\sigma)\delta _ {0} + [\sigma^{-1}\phi((y - x'\beta)/\sigma)\mathbb{1} _ {(0, \infty)}(y)]\thinspace dy$ (`hansen_2022_probabilitystatistics :: Result (2.22 distribution and mean under censoring)`). Censoring at an arbitrary known threshold $c \in ℝ$ from below ($Y = \max(Y^{\ast}, c){}$) or from above ($Y = \min(Y^{\ast}, c){}$) reduces algebraically to (27.1) via $Y - c = \max(Y^{\ast} - c, 0)$ or $c - Y = \max(c - Y^{\ast}, 0)$.

**Note.** Introduces censored regression (Tobit regression or Type 1 Tobit model) with censoring from below at zero. Section 27.2 Censoring. Source passage: Ch_27/Ch_27.md, lines 17-29; manuscript p. 853-854.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Tobin, James (1958): “Estimation of relationships for limited dependent variables,” *Econometrica, 2*6, 24-36. · [DOI 10.2307/1907382](https://doi.org/10.2307/1907382)
