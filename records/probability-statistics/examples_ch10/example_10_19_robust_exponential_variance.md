[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.19 robust exponential variance)

**Depends on:** Example (10.15 exponential standard errors), Definition (10.19 robust covariance and standard errors)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We found earlier that the MLE is $\widehat{\lambda}=\bar{X} _ {n}, \widehat{ℋ}=1 / \bar{X} _ {n}^{2}$, and $\widehat{ℐ}=\widehat{\sigma}^{2} / \bar{X}^{4}$. It follows that the robust variance estimator is $\widehat{V}=\widehat{ℋ}^{-2} \widehat{ℐ}=\bar{X} _ {n}^{4} \widehat{\sigma}^{2} / \bar{X}^{4}=\widehat{\sigma}^{2}$.

The lesson is that in the exponential model while the classical Hessian-based estimator for the asymptotic variance is $\bar{X} _ {n}^{2}$, when we allow for potential mis-specification the estimator for the asymptotic variance is $\widehat{\sigma}^{2}$. The Hessian-based estimator exploits the knowledge that the variance of $X$ is $\lambda^{2}$, while the robust estimator does not make this information.

**Note (addendum).** Mathematical completion: Under any data-generating distribution on $[0, \infty)$ with $\lambda _ {0} := 𝔼[X] \gt 0$ and $\sigma^{2} := \mathop{\mathrm{var}}\nolimits[X] \lt \infty$, the exponential QMLE $\widehat{\lambda} = \bar{X} _ {n}$ has pseudo-true parameter $\lambda _ {0}$ (Gourieroux, Monfort, and Trognon (1984, Theorem 1)), $ℋ _ {\lambda} = \lambda _ {0}^{-2}$, $ℐ _ {\lambda} = 𝔼[(X - \lambda _ {0})^{2}/\lambda _ {0}^{4}] = \sigma^{2}/\lambda _ {0}^{4}$, and sandwich asymptotic variance $V = ℋ _ {\lambda}^{-2}ℐ _ {\lambda} = \sigma^{2}$, matching the direct CLT $\sqrt{n}(\bar{X} _ {n} - \lambda _ {0}) \xrightarrow{d} \mathrm{N}(0, \sigma^{2})$ (`Theorem 8.4`) and estimated consistently by $\widehat{V} = \widehat{\sigma}^{2}$ (forming the intermediate quantities $\widehat{ℋ}$ and $\widehat{ℐ}$ requires $\bar{X} _ {n} \gt 0$, while $\bar{X}$ and $\bar{X} _ {n}$ denote the same sample mean; in the final sentence, read 'make use of this information').

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1084-1086; manuscript p. 216.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)
