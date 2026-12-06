[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.2 constrained least squares)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
An intuitively appealing method to estimate a constrained linear projection is to minimize the least squares criterion subject to the constraint $𝑹^{\prime} \beta=𝒄$.

The constrained least squares estimator is

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

where

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=𝒀^{\prime} 𝒀-2 𝒀^{\prime} 𝑿 \beta+\beta^{\prime} 𝑿^{\prime} 𝑿 \beta . \qquad (8.4)
$$

The estimator $\widetilde{\beta} _ {\text {cls }}$ minimizes the sum of squared errors over all $\beta \in B$, or equivalently such that the restriction (8.1) holds. We call $\widetilde{\beta} _ {\text {cls }}$ the **constrained least squares** (CLS) estimator. We use the convention of using a tilde “~” rather than a hat “^” to indicate that $\widetilde{\beta} _ {\text {cls }}$ is a restricted estimator in contrast to the unrestricted least squares estimator $\widehat{\beta}$ and write it as $\widetilde{\beta} _ {\text {cls }}$ to be clear that the estimation method is CLS.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Writing $\widetilde{\beta} _ {\mathrm{cls}} = \mathop{\mathrm{argmin}}\nolimits _ {𝑹^{\prime}\beta = 𝒄} \mathop{\mathrm{SSE}}\nolimits(\beta)$ as a unique vector requires existence and uniqueness of the minimizer on $B = \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$. When $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (so $B \ne \emptyset$ is closed and affine) and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (requiring $n \ge k$, so $𝑿^{\prime}𝑿 \gt 0$), $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits(\beta)$ is continuous, strictly convex, and coercive on $ℝ^{k}$, guaranteeing a unique global minimizer on $B$. More generally, even if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, parameterizing $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta : \theta \in ℝ^{k-q}\rbrace$ with $\mathop{\mathrm{col}}\nolimits(𝑹 _ {\perp}) = \ker(𝑹^{\prime})$ shows that $\widetilde{\beta} _ {\mathrm{cls}}$ exists and is unique on $B$ if and only if $\ker(𝑿) \cap \ker(𝑹^{\prime}) = \lbrace0\rbrace$ (equivalently $𝑹 _ {\perp}^{\prime}𝑿^{\prime}𝑿𝑹 _ {\perp} \gt 0$, or $\mathop{\mathrm{rank}}\nolimits[𝑿^{\prime}, 𝑹]^{\prime} = k$); if a nonzero $d \in \ker(𝑿) \cap \ker(𝑹^{\prime})$ exists, then $\beta + td \in B$ and $\mathop{\mathrm{SSE}}\nolimits(\beta + td) = \mathop{\mathrm{SSE}}\nolimits(\beta)$ for all $t \in ℝ$, destroying uniqueness.

**Note.** Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 57-71; manuscript p. 197.
