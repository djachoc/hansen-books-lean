[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.5 transformed delete-cluster estimator)

**Depends on:** Definition (10.5 cluster-robust jackknife variance)

**Statement.**
For parameters which are functions $\widehat{\theta}=r(\widehat{\beta})$ of the least squares estimator, the delete-cluster jackknife estimator of the variance of $\widehat{\theta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{G-1}{G} \sum _ {g=1}^{G}\left(\widehat{\theta} _ {(-g)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-g)}-\bar{\theta}\right)^{\prime} \cr
    \widehat{\theta} _ {(-i)} & =r\left(\widehat{\beta} _ {(-g)}\right) \cr
    \bar{\theta} & =\frac{1}{G} \sum _ {g=1}^{G} \widehat{\theta} _ {(-g)} .
    \end{aligned}
$$

**Note (printed slip).** In the display defining the delete-cluster jackknife variance of $\widehat{\theta}$, the second line prints $\widehat{\theta} _ {(-i)}=r\left(\widehat{\beta} _ {(-g)}\right)$. Read $\widehat{\theta} _ {(-g)}=r\left(\widehat{\beta} _ {(-g)}\right)$: the subscript is the omitted cluster $g$, as in the first and third lines.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{\theta} _ {(-g)} = g(\widehat{\beta} _ {(-g)})$ requires each $\widehat{\beta} _ {(-g)}$ ($g = 1, \dots, G$) to lie in the domain $D _ g \subset ℝ^k$ of the parameter transformation $g$ (note the local notation switch from $\theta = r(\beta)$ in the preceding paragraph to $\theta = g(\beta)$ here, using $g$ simultaneously as the cluster index and transformation symbol); in Lean 4 one avoids symbol collision by writing $r : D _ r \to ℝ^q$ and defining $\widehat{\theta} _ {(-g)} = r(\widehat{\beta} _ {(-g)})$ for $g \in \lbrace1, \dots, G\rbrace$, extended measurably outside $D _ r$ on finite-sample events before taking the $G \to \infty$ limit.

**Note.** Section 10.5 Jackknife for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 262-270; manuscript p. 263.
