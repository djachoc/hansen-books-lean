[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.15 exponential standard errors)

**Depends on:** Example (10.3 exponential likelihood maximization), Example (10.8 exponential information equality), Definition (10.15 expected Hessian estimator), Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator), Definition (10.15 asymptotic standard errors)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. Recall that $\widehat{\lambda}=\bar{X} _ {n}$, the first and second derivatives of the log density are $\frac{d}{d \lambda} \log f(x \mid \lambda)=-1 / \lambda+x / \lambda^{2}$ and $\frac{d^{2}}{d \lambda^{2}} \log f(x \mid \lambda)=1 / \lambda^{2}-2 x / \lambda^{3}$. We find

$$
    \begin{aligned}
    \widehat{ℋ}(\lambda) & =\frac{1}{n} \sum _ {i=1}^{n}-\frac{\partial^{2}}{\partial \lambda^{2}} \log f\left(X _ {i} \mid \lambda\right)=\frac{1}{n} \sum _ {i=1}^{n}\left(-\frac{1}{\lambda^{2}}+\frac{2 X _ {i}}{\lambda^{3}}\right)=-\frac{1}{\lambda^{2}}+\frac{2 \bar{X} _ {n}}{\lambda^{3}} \cr
    \widehat{ℋ} & =-\frac{1}{\bar{X} _ {n}^{2}}+\frac{2 \bar{X} _ {n}}{\bar{X} _ {n}^{3}}=\frac{1}{\bar{X} _ {n}^{2}} .
    \end{aligned}
$$

Hence

$$
    \widehat{V} _ {0}=\widehat{V} _ {1}=\bar{X} _ {n}^{2} .
$$

Also

$$
    \begin{aligned}
    \widehat{ℐ}(\lambda) & =\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{\partial}{\partial \lambda} \log f\left(X _ {i} \mid \lambda\right)\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{X _ {i}-\lambda}{\lambda^{2}}\right)^{2} \cr
    \widehat{ℐ} & =\widehat{ℐ}(\widehat{\lambda})=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{X _ {i}-\bar{X}}{\bar{X} _ {n}^{2}}\right)^{2}=\frac{\widehat{\sigma}^{2}}{\bar{X}^{4}} .
    \end{aligned}
$$

Hence

$$
    \widehat{V} _ {2}=\frac{\bar{X}^{4}}{\widehat{\sigma}^{2}} .
$$

A standard error for $\widehat{\lambda}$ is $s(\widehat{\theta})=n^{-1 / 2} \bar{X} _ {n}$ if $\widehat{V} _ {0}$ or $\widehat{V} _ {1}$ is used, or $s(\widehat{\theta})=n^{-1 / 2} \bar{X} _ {n}^{2} / \widehat{\sigma}$ if $s(\widehat{\theta})=n^{-1 / 2} \bar{X} _ {n}$ if $\widehat{V} _ {2}$ is used.

**Note (printed slip).** In the final sentence, s(θ̂) is printed for the standard error of λ̂; read s(λ̂).

**Note (printed slip).** In the final sentence, 'if s(θ̂) = n⁻¹ᐟ² X̄ₙ if V̂₂ is used' repeats the first formula by mistake; read simply 'if V̂₂ is used'.

**Note (addendum).** Mathematical completion: Finite-sample well-definedness requires $\bar{X} _ {n} \gt 0$ (which holds with probability ${1}$ for all $n \ge 1$) for $\widehat{V} _ {0}, \widehat{V} _ {1}$ and additionally $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \gt 0$ for $\widehat{V} _ {2} = \bar{X} _ {n}^{4}/\widehat{\sigma}^{2}$ (which fails identically when $n = 1$, where $\widehat{\sigma}^{2} = 0$, in agreement with the general rank bound $n \ge m + 1 = 2$ of `Definition (10.15 outer product estimator)`, and holds with probability ${1}$ for all $n \ge 2$ under continuous exponential sampling; also note $\bar{X}$ and $\bar{X} _ {n}$ denote the same sample mean).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 939-969; manuscript p. 213.
