[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.8

**Depends on:** Definition (13.16 likelihood ratio test for a composite null), Definition (13.8 t statistic for a mean), Definition 13.6

**Regime.** i.i.d. normal sample, unknown variance, two-sided test of the specified mean.

**Delivers.** Equivalence of the LR test to an absolute t-ratio test and a claimed exact size of α with the Student critical value.

**Statement.**
**Theorem 13.8** In the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$, the LR test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$ rejects if $\vert T\vert\gt q$ where $q$ is the $1-\alpha / 2$ quantile of the $t _ {n-1}$ distribution. This test has exact size $\alpha$.

**Proof.**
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

**Note (addendum).** The proof defines T using the maximum-likelihood variance estimator with divisor n. For this T, the exact critical value is the stated tₙ₋₁ quantile multiplied by √(n/(n − 1)), while the unscaled quantile q applies to the usual t statistic based on the sample variance s² with divisor n − 1.

**Note (addendum).** Mathematical completion: Complementing the $\text{divisor-}n$ vs $\text{divisor-}(n-1)$ slip, assume $(X _ {1}, \dots, X _ {n})$ are i.i.d. $\mathrm{N}(\mu, \sigma^{2})$ with $n \ge 2$, unknown $\sigma^{2} \gt 0$, and $\alpha \in (0, 1)$, and let $T _ {n-1} := \sqrt{n}(\bar{X} _ {n} - \mu _ {0})/s$ denote the standard Student $t$-ratio from `Definition (13.8 t statistic for a mean)` (so the text's MLE-scaled $T _ {\mathrm{ML}} = \sqrt{n}(\bar{X} _ {n} - \mu _ {0})/\widehat{\sigma}$ satisfies $T _ {\mathrm{ML}}^{2} = \frac{n}{n-1}T _ {n-1}^{2}$ since $\widehat{\sigma}^{2} = \frac{n-1}{n}s^{2}$). Then $\mathrm{LR} _ {n} = n\log(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}) = n\log(1 + \frac{T _ {n-1}^{2}}{n - 1})$ almost surely (van der Vaart (1998, Example 16.9); `hansen_2022_econometrics :: Result (5.13 normal regression log-likelihood ratio)`). Hence setting the LR critical value to $c _ {\alpha} := n\log(1 + \frac{q^{2}}{n - 1}) \gt 0$ (equivalently rejecting for $\vert T _ {\mathrm{ML}}\vert \gt \sqrt{\frac{n}{n-1}}\thinspace q$), where $q = q _ {1-\alpha/2}(t _ {n-1})$, makes $\lbrace\mathrm{LR} _ {n} \gt c _ {\alpha}\rbrace = \lbrace\vert T _ {n-1}\vert \gt q\rbrace$ almost surely, achieving exact uniform size $\sup _ {\sigma^{2} \gt 0} ℙ _ {\mu _ {0}, \sigma^{2}}[\mathrm{LR} _ {n} \gt c _ {\alpha}] = \alpha$ (`Theorem 13.2`) and UMP unbiasedness (Lehmann and Romano (2005, Theorem 5.1.1)); as $n \to \infty$, $c _ {\alpha} = q^{2} + O(n^{-1}) \to Z _ {1-\alpha/2}^{2} = q _ {1-\alpha}(\chi _ {1}^{2})$, recovering `Theorem 13.6`.

**Note.** The worked normal-model example immediately preceding the theorem derives the likelihood ratio and the proposed critical value. Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 720-720; proof lines 646-718; manuscript p. 292.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/LikelihoodRatioTests.lean#L750-L858)
