[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.15 sample Hessian estimator)

**Depends on:** Definition 10.4, Definition (10.7 likelihood Hessian)

**Statement.**
**Sample Hessian Estimator**. This is the most common variance estimator. It is based on the formula for the expected Hessian, and equals the second derivative matrix of the log-likelihood function

$$
    \begin{aligned}
    \widehat{ℋ} _ {\theta} & =\frac{1}{n} \sum _ {i=1}^{n}-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \widehat{\theta}\right)=-\frac{1}{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\widehat{\theta}) \cr
    \widehat{𝑽} _ {1} & =\widehat{ℋ} _ {\theta}^{-1} .
    \end{aligned}
$$

The second derivative matrix can be calculated analytically if the derivatives are known. Alternatively it can be calculated using numerical derivatives.

**Note (printed slip).** The prose identifies the estimator with the second derivative matrix, although the display takes the inverse of the negative average second derivative matrix.

**Note (addendum).** Mathematical completion: Note that the text reuses the symbol $\widehat{ℋ} _ {\theta}$ from `Definition (10.15 expected Hessian estimator)` for the distinct observed-information average $\widehat{ℋ} _ {1,\theta} := -\frac{1}{n}\sum _ {i=1}^{n}\frac{\partial^{2}}{\partial \theta \partial \theta'}\log f(X _ {i} \mid \widehat{\theta})$. In finite samples $\widehat{𝑽} _ {1} = \widehat{ℋ} _ {1,\theta}^{-1}$ requires $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $f(X _ {i} \mid \widehat{\theta}) \gt 0$ and twice differentiability of $\theta \mapsto \log f(X _ {i} \mid \theta)$ at $\widehat{\theta}$ for all $i = 1, \dots, n$, and $\det \widehat{ℋ} _ {1,\theta} \ne 0$ (even at an interior maximum of a $C^{2}$ log-likelihood, second-order optimality guarantees only $\widehat{ℋ} _ {1,\theta} \ge 0$, while strict positive definiteness holds w.p.a. ${1}$ when $\widehat{ℋ} _ {1,\theta} \xrightarrow{p} ℋ _ {\theta} \gt 0$).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 903-912; manuscript p. 212.
