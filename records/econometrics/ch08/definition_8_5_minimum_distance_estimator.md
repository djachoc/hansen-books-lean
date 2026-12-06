[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.5 minimum distance estimator)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
A minimum distance estimator tries to find a parameter value satisfying the constraint which is as close as possible to the unconstrained estimator. Let $\widehat{\beta}$ be the unconstrained least squares estimator, and for some $k \times k$ positive definite weight matrix $\widehat{𝑾}$ define the quadratic criterion function

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) . \qquad (8.19)
$$

This is a (squared) weighted Euclidean distance between $\widehat{\beta}$ and $\beta$. $J(\beta)$ is small if $\beta$ is close to $\widehat{\beta}$, and is minimized at zero only if $\beta=\widehat{\beta}$. A **minimum distance estimator** $\widetilde{\beta} _ {\text {md }}$ for $\beta$ minimizes $J(\beta)$ subject to the constraint (8.1), that is,

$$
    \widetilde{\beta} _ {\mathrm{md}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $J(\beta)$ and uniqueness of $\widetilde{\beta} _ {\mathrm{md}}$ require $\widehat{\beta} \in ℝ^{k}$ to exist ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$), $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (so $B = \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ is nonempty), and $\widehat{𝑾} \in ℝ^{k \times k}$ to be symmetric positive definite ($\widehat{𝑾} \gt 0$; any asymmetric weight matrix is first symmetrized via $\frac{1}{2}(\widehat{𝑾} + \widehat{𝑾}^{\prime}){}$). Under $\widehat{𝑾} \gt 0$, $J(\beta) = n\Vert\widehat{𝑾}^{1/2}(\widehat{\beta} - \beta)\Vert^{2}$ is strictly convex and coercive on $ℝ^{k}$ with $J(\beta) = 0 \iff \beta = \widehat{\beta}$, so $\widetilde{\beta} _ {\mathrm{md}}$ is uniquely defined as the $\widehat{𝑾}$-inner-product orthogonal projection of $\widehat{\beta}$ onto the affine subspace $B$ (if $\widehat{𝑾} \ge 0$ is only positive semidefinite as in Newey and McFadden (1994, Theorem 3.2), uniqueness on $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta\rbrace$ holds iff $𝑹 _ {\perp}^{\prime}\widehat{𝑾}𝑹 _ {\perp} \gt 0$).

**Note.** Section 8.5 Minimum Distance. Source passage: Ch_08/Ch_08.md, lines 336-346; manuscript p. 202-203.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
