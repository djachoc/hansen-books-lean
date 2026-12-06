[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.15 outer product estimator)

**Depends on:** Definition 10.4, Definition 10.6

**Statement.**
**Outer Product Estimator**. This is based on the formula for the Fisher Information. It is

$$
    \begin{aligned}
    \widehat{ℐ} _ {\theta} & =\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \widehat{\theta}\right)\right)\left(\frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \widehat{\theta}\right)\right)^{\prime} \cr
    \widehat{𝑽} _ {2} & =\widehat{ℐ} _ {\theta}^{-1} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Whenever $\theta \mapsto \log f(X _ {i} \mid \theta)$ is differentiable at $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ with $f(X _ {i} \mid \widehat{\theta}) \gt 0$, the outer-product-of-gradients (OPG / BHHH) matrix $\widehat{ℐ} _ {\theta} = \frac{1}{n}\sum _ {i=1}^{n} s _ {i}(\widehat{\theta})s _ {i}(\widehat{\theta})'$ ($s _ {i}(\theta) = \nabla _ {\theta}\log f(X _ {i} \mid \theta)$; Berndt, Hall, Hall, and Hausman (1974), Newey and McFadden (1994, Definition (the information matrix estimators from the score))) is symmetric positive semidefinite without requiring second derivatives. However, at any interior MLE, `Result (10.7 score at an interior maximum)` enforces $\sum _ {i=1}^{n} s _ {i}(\widehat{\theta}) = 0$, so $\lbrace s _ {1}(\widehat{\theta}), \dots, s _ {n}(\widehat{\theta})\rbrace \subseteq ℝ^{m}$ spans a subspace of dimension at most $\min(m, n - 1)$; hence $\widehat{ℐ} _ {\theta}$ has rank at most $\min(m, n - 1)$ and is algebraically singular whenever $n \le m$, making $n \ge m + 1$ strictly necessary for $\widehat{𝑽} _ {2} = \widehat{ℐ} _ {\theta}^{-1}$ to exist.

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 914-921; manuscript p. 212.

**Note (references).** (1) Berndt, Ernst R., Bronwyn H. Hall, Robert E. Hall, and Jerry A. Hausman (1974): “Estimation and inference in nonlinear structural models,” *Annals of Economic and Social Measurement*, 3, 653-665. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
