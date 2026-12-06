[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.16 normal mean with unknown variance)

**Depends on:** Definition (13.16 likelihood ratio test for a composite null), Definition (13.8 t statistic for a mean), Theorem 13.2

**Statement.**
In some cases, however, we can obtain specific simplications and insight. The primary example is the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ under a test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$. The log-likelihood function is

$$
    \ell _ {n}(\beta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2} .
$$

The unconstrained MLE is $\widehat{\beta}=\left(\bar{X} _ {n}, \widehat{\sigma}^{2}\right)$ with maximized log-likelihood

$$
    \ell _ {n}(\widehat{\beta})=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\widehat{\sigma}^{2}\right)-\frac{n}{2} .
$$

The constrained estimator sets $\mu=\mu _ {0}$ and then maximizes the likelihood over $\sigma^{2}$ alone. This yields $\widetilde{\beta}=\left(\mu _ {0}, \widetilde{\sigma}^{2}\right)$ where

$$
    \tilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2} .
$$

The maximized log-likelihood is

$$
    \ell _ {n}(\widetilde{\beta})=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\widetilde{\sigma}^{2}\right)-\frac{n}{2} .
$$

The likelihood ratio statistic is

$$
    \begin{aligned}
    \mathrm{LR} _ {n} & =2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right) \cr
    & =-n \log \left(\widehat{\sigma}^{2}\right)+n \log \left(\widetilde{\sigma}^{2}\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) .
    \end{aligned}
$$

The test rejects if $\mathrm{LR} _ {n}\gt c$ which is the same as

$$
    n\left(\frac{\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}}{\widehat{\sigma}^{2}}\right)\gt b^{2}
$$

for some $b^{2}$. We can write

$$
    n\left(\frac{\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}}{\widehat{\sigma}^{2}}\right)=\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}-\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}}{\widehat{\sigma}^{2}}=\frac{n\left(\bar{X} _ {n}-\mu _ {0}\right)^{2}}{\widehat{\sigma}^{2}}=T^{2}
$$

where

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{\widehat{\sigma}^{2} / n}}
$$

is the t-ratio for the sample mean centered at the hypothesized value. Rejection if $T^{2}\gt b^{2}$ is the same as rejection if $\vert T\vert\gt b$. To summarize, we have shown that the LR test is equivalent to the absolute t-ratio.

Since the t-ratio has an exact student t distribution with $n-1$ degrees of freedom, we deduce that the probability of a Type I error is

$$
    ℙ\left[\vert T\vert\gt b \mid \mu _ {0}\right]=2 ℙ\left[t _ {n-1}\gt b\right]=2\left(1-G _ {n-1}(b)\right)
$$

where $G _ {n-1}(x)$ is the student t distribution function. To achieve a test of size $\alpha$ we set

$$
    2\left(1-G _ {n-1}(b)\right)=\alpha
$$

or

$$
    G _ {n-1}(b)=1-\alpha / 2 .
$$

This means that $b$ equals the $1-\alpha / 2$ quantile of the $t _ {n-1}$ distribution.

**Note (addendum).** The example uses the maximum-likelihood variance with divisor n in T and then assigns T a Student t distribution with n − 1 degrees of freedom. With this denominator T has the distribution of a Student t variable multiplied by √(n/(n − 1)).

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 2$ and $\sigma^{2} \gt 0$ (if $n = 1$, $\widehat{\sigma}^{2} = 0$ identically so $\ell _ {1}(\bar{X} _ {1}, \sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$ and $\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}$ divides by zero; for $n \ge 2$ and $\sigma^{2} \gt 0$, $0 \lt \widehat{\sigma}^{2} \le \widetilde{\sigma}^{2}$ holds with probability ${1}$). To verify global maximization on $ℝ \times (0, \infty)$, note $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = n\widehat{\sigma}^{2} + n(\bar{X} _ {n} - \mu)^{2} \ge n\widehat{\sigma}^{2}$ (strict unless $\mu = \bar{X} _ {n}$), and for any $S \gt 0$ the profile function $g(v) := -\frac{n}{2}\log(2\pi v) - \frac{nS}{2v}$ on $(0, \infty)$ has derivative $g^{\prime}(v) = \frac{n}{2v^{2}}(S - v)$, strictly positive on $(0, S)$ and strictly negative on $(S, \infty)$, proving $v = \widehat{\sigma}^{2}$ and $v = \widetilde{\sigma}^{2}$ uniquely maximize the unconstrained and constrained log-likelihoods (compare `hansen_2022_econometrics :: Result (5.13 normal regression log-likelihood ratio)`). Furthermore, writing $W _ {\mathrm{ML}} := T^{2} = n(\bar{X} _ {n} - \mu _ {0})^{2}/\widehat{\sigma}^{2}$ for the MLE Wald statistic and $\mathrm{LM} _ {n} := n(\bar{X} _ {n} - \mu _ {0})^{2}/\widetilde{\sigma}^{2} = W _ {\mathrm{ML}}/(1 + W _ {\mathrm{ML}}/n)$ for the expected-information score statistic at $\widetilde{\beta}$ (`hansen_2022_econometrics :: Result (9.16 score and F test equivalence)`), $\widetilde{\sigma}^{2}/\widehat{\sigma}^{2} = 1 + W _ {\mathrm{ML}}/n$ gives $\mathrm{LR} _ {n} = n\log(1 + W _ {\mathrm{ML}}/n)$ with the exact **deterministic finite-sample inequality** $\mathrm{LM} _ {n} \le \mathrm{LR} _ {n} \le W _ {\mathrm{ML}}$ (since $\frac{u}{1+u} \le \log(1+u) \le u$ for all $u \ge 0$, strict for $\bar{X} _ {n} \ne \mu _ {0}$), and strict monotonicity of $u \mapsto n\log(1 + u)$ on $[0, \infty)$ gives $\mathrm{LR} _ {n} \gt c \iff T^{2} \gt b^{2}$ with $b = \sqrt{n(e^{c/n} - 1)}$ for any $c \ge 0$.

**Note.** Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 646-718; manuscript p. 291-292.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
