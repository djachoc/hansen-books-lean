[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.15 expected Hessian estimator)

**Depends on:** Definition 10.4, Definition (10.13 expected Hessian function)

**Statement.**
**Expected Hessian Estimator**. Recall the expected log density $\ell(\theta)$ and (10.2). Evaluated at the MLE the latter is

$$
    \widehat{ℋ} _ {\theta}=ℋ _ {\theta}(\widehat{\theta}) .
$$

The expected Hessian estimator of the variance is

$$
    \widehat{𝑽} _ {0}=\widehat{ℋ} _ {\theta}^{-1} .
$$

This can only be computed when $ℋ _ {\theta}(\theta)$ is available as an explicit function of $\theta$, which is not common.

**Referenced equations:**

$$
    ℋ _ {\theta}(\theta)=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼[\log f(X \mid \theta)] . \qquad (10.2)
$$

**Note (addendum).** Mathematical completion: In finite samples $\widehat{𝑽} _ {0} = ℋ _ {\theta}(\widehat{\theta})^{-1}$ (the expected/Fisher-scoring information inverse of Newey and McFadden (1994, Theorem 4.4)) is defined on the event $\lbrace\widehat{\theta} \in 𝒩\rbrace \cap \lbrace\det ℋ _ {\theta}(\widehat{\theta}) \ne 0\rbrace$, which has probability tending to ${1}$ under `Theorem 10.9` since $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in 𝒩$, $ℋ _ {\theta}(\cdot)$ is continuous on $𝒩$, and $ℋ _ {\theta}(\theta _ {0}) \gt 0$ (in total-function `Mathlib` formalizations, assign a fallback or Moore–Penrose pseudoinverse outside this event).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 889-901; manuscript p. 212.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
