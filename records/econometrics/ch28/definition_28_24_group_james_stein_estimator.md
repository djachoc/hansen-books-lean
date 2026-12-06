[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.24 group James-Stein estimator)

**Depends on:** Definition (28.22 positive-part James-Stein estimator)

**Statement.**
The James-Stein estimator can be applied to groups (blocks) of parameters. Suppose we have the parameter vector $\theta=\left(\theta _ {1}, \theta _ {2}, \ldots, \theta _ {G}\right)$ partitioned into $G$ groups each of dimension $K _ {g} \geq 3$. We have a standard estimator $\widehat{\theta}=\left(\widehat{\theta} _ {1}, \widehat{\theta} _ {2}, \ldots, \widehat{\theta} _ {G}\right)$ (for example, least squares regression or MLE) with covariance matrix $𝑽$. The group James-Stein estimator is

$$
    \begin{aligned}
    \widetilde{\theta} & =\left(\widetilde{\theta} _ {1}, \widetilde{\theta} _ {2}, \ldots, \widetilde{\theta} _ {G}\right) \cr
    \widetilde{\theta} _ {g} & =\widehat{\theta} _ {g}\left(1-\frac{K _ {g}-2}{\widehat{\theta} _ {g}^{\prime} 𝑽 _ {g}^{-1} \widehat{\theta} _ {g}}\right) _ {+}
    \end{aligned}
$$

where $𝑽 _ {g}$ is the $g^{t h}$ diagonal block of $𝑽$. A feasible version of the estimator replaces $𝑽$ with $\widehat{𝑽}$ and $𝑽 _ {g}$ with $\widehat{𝑽} _ {g}$.

**Note (addendum).** Mathematical completion: Partitioning $\theta \in ℝ^{K}$ into $G \ge 1$ blocks of dimensions $K _ {1}, \dots, K _ {G} \ge 3$ ($\sum _ {g=1}^{G}K _ {g} = K$), if the full covariance matrix satisfies $𝑽 \gt 0$ (or $\widehat{𝑽} \gt 0$), then every principal diagonal block $𝑽 _ {g} \in ℝ^{K _ {g} \times K _ {g}}$ ($\widehat{𝑽} _ {g}$) is automatically symmetric positive definite ($𝑽 _ {g} \gt 0$; Horn and Johnson (2012, Observation 7.1.2)), so $𝑽 _ {g}^{-1}$ exists and each $\widetilde{\theta} _ {g}$ is continuous and globally Lipschitz on $ℝ^{K _ {g}}$ (compare blockwise Stein shrinkage in Tsybakov (2009, Definition 3.5) and Tsybakov (2009, Theorem 3.4)).

**Note.** Defines the blockwise positive-part group James-Stein estimator $\widetilde{\theta}=(\widetilde{\theta} _ 1,\ldots,\widetilde{\theta} _ G)$ across $G$ parameter blocks of dimensions $K _ g\geq 3$, along with its feasible plug-in version. Section 28.24 Group James-Stein. Source passage: Ch_28/Ch_28.md, lines 1156-1165; manuscript p. 900-901.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
