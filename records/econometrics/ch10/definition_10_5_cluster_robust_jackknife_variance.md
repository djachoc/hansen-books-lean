[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.5 cluster-robust jackknife variance)

**Depends on:** Definition (10.1 jackknife)

**Statement.**
In Section 4.21 we introduced the clustered regression model, cluster-robust variance estimators, and cluster-robust standard errors. Jackknife variance estimation can also be used for clustered samples but with some natural modifications. Recall that the least squares estimator in the clustered sample context can be written as

$$
    \widehat{\beta}=\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right)
$$

where $g=1, \ldots, G$ indexes the cluster. Instead of leave-one-out estimators, it is natural to use delete-cluster estimators, which delete one cluster at a time. They take the form (4.58):

$$
    \widehat{\beta} _ {(-g)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g}
$$

where

$$
    \begin{aligned}
    & \widetilde{𝒆} _ {g}=\left(𝑰 _ {n _ {g}}-𝑿 _ {g}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime}\right)^{-1} \widehat{𝒆} _ {g} \cr
    & \widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} .
    \end{aligned}
$$

The delete-cluster jackknife estimator of the variance of $\widehat{\beta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} & =\frac{G-1}{G} \sum _ {g=1}^{G}\left(\widehat{\beta} _ {(-g)}-\bar{\beta}\right)\left(\widehat{\beta} _ {(-g)}-\bar{\beta}\right)^{\prime} \cr
    \bar{\beta} & =\frac{1}{G} \sum _ {g=1}^{G} \widehat{\beta} _ {(-g)} .
    \end{aligned}
$$

We call $\widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }}$ a **cluster-robust jackknife estimator of variance**.

**Referenced equations:**

$$
    \widehat{\beta} _ {(-g)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g} . \qquad (4.58)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the delete-cluster jackknife variance estimator requires $G \ge 2$ mutually independent clusters and existence of every leave-one-cluster-out estimator $\widehat{\theta} _ {(-g)} \in ℝ^q$ ($g = 1, \dots, G$); for clustered OLS $\widehat{\beta} _ {(-g)} = (𝑿 _ {(-g)}'𝑿 _ {(-g)})^{-1}𝑿 _ {(-g)}'𝒀 _ {(-g)}$, the Woodbury determinant identity $\det(𝑿 _ {(-g)}'𝑿 _ {(-g)}) = \det(𝑿'𝑿)\det(𝑰 _ {n _ g} - 𝑯 _ {gg})$ with cluster leverage block $𝑯 _ {g g} = 𝑿 _ g(𝑿'𝑿)^{-1}𝑿 _ g'$ (`Result (4.21 leave-one-cluster-out identities)`) shows that $\widehat{\beta} _ {(-g)}$ exists for all $g = 1, \dots, G$ iff $𝑿'𝑿 \gt 0$ and $\lambda _ {\max}(𝑯 _ {gg}) \lt 1$ for every $g = 1, \dots, G$, which fails whenever a regressor is supported exclusively inside a single cluster (e.g. treatment assigned to only one cluster, `Example (4.22 single treated cluster)`, or cluster-specific fixed effects not absorbed prior to checking invertibility).

**Note.** Section 10.5 Jackknife for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 228-258; manuscript p. 262-263.
