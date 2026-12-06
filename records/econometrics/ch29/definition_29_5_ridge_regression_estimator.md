[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.5 ridge regression estimator)

**Depends on:** none

**Statement.**
As discussed in the previous section, when $p$ is large the least squares coefficient estimate can be numerically unreliable due to an ill-conditioned $𝑿^{\prime} 𝑿$. As a numerical improvement, Hoerl and Kennard (1970) proposed the **ridge regression estimator**

$$
    \widehat{\beta} _ {\text {ridge }}=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} 𝑿^{\prime} 𝒀
$$

where ${\lambda\gt0}$ is called the ridge parameter. This estimator has the property that it is well-defined and does not suffer from multicollinearity or ill-conditioning. This even holds if $p\gt n$! That is, the ridge regression estimator is well-defined even when the number of regressors exceeds the sample size.

The ridge parameter $\lambda$ controls the extent of shrinkage, and can be viewed as a tuning parameter. We discuss how to select $\lambda$ below.

**Note (addendum).** Mathematical completion: For any $𝑿 \in ℝ^{n \times p}$, $𝒀 \in ℝ^{n}$, and ${\lambda \gt 0}$, `Result (29.5 full rank of ridge inverse)` guarantees $𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p} \gt 0$, so $\widehat{\beta} _ {\mathrm{ridge}}(\lambda)$ is uniquely defined on $ℝ^{p}$. Premultiplying $(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})𝑿^{\prime} = 𝑿^{\prime}(𝑿𝑿^{\prime} + \lambda 𝑰 _ {n})$ by $(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}$ and postmultiplying by $(𝑿𝑿^{\prime} + \lambda 𝑰 _ {n})^{-1}$ yields the exact push-through (kernel-ridge) identity $\widehat{\beta} _ {\mathrm{ridge}}(\lambda) = 𝑿^{\prime}(𝑿𝑿^{\prime} + \lambda 𝑰 _ {n})^{-1}𝒀$, which reduces computation when $p \gg n$ from $O(p^{3})$ to $O(n^{3})$ and shows $\widehat{\beta} _ {\mathrm{ridge}}(\lambda) \in \mathop{\mathrm{row}}\nolimits(𝑿) = \ker(𝑿)^{\perp}$ for all ${\lambda \gt 0}$, with $\lim _ {\lambda \downarrow 0} \widehat{\beta} _ {\mathrm{ridge}}(\lambda) = 𝑿^{\dagger}𝒀$ (the Moore–Penrose $\text{minimum-}\ell _ {2}$-norm least squares solution) and $\lim _ {\lambda \to \infty} \widehat{\beta} _ {\mathrm{ridge}}(\lambda) = 0$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 112-120; manuscript p. 925.

**Note (references).** (1) Hoerl, Arthur E. and Robert W. Kennard (1970): “Ridge regression: Biased estimation for nonorthogonal problems,” *Technometrics*, 12, 55-67. · [DOI 10.1080/00401706.1970.10488634](https://doi.org/10.1080/00401706.1970.10488634)
