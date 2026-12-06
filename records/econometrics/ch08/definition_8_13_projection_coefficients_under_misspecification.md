[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.13 projection coefficients under misspecification)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator), Definition (8.1 linear constraints)

**Statement.**
For example, we can describe some characteristics of the approximating projections. The CLS estimator projection coefficient has the representation

$$
    \beta _ {\mathrm{cls}}^{\ast}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right],
$$

the best linear predictor subject to the constraint (8.1). The minimum distance estimator converges in probability to

$$
    \beta _ {\mathrm{md}}^{\ast}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits}\left(\beta-\beta _ {0}\right)^{\prime} 𝑾\left(\beta-\beta _ {0}\right)
$$

where $\beta _ {0}$ is the true coefficient. That is, $\beta _ {\text {md }}^{\ast}$ is the coefficient vector satisfying (8.1) closest to the true value in the weighted Euclidean norm. These calculations show that the constrained estimators are still reasonable in the sense that they produce good approximations to the true coefficient conditional on being required to satisfy the constraint.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Assume $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$, $𝑾 \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, with unrestricted projection vector $\beta _ {0} = 𝑸 _ {XX}^{-1}𝔼[XY]$ and error $e = Y - X^{\prime}\beta _ {0}$ satisfying $𝔼[X e] = 0$. Both population minimization problems are strictly convex and coercive on $B = \lbrace b \in ℝ^{k} : 𝑹^{\prime}b = 𝒄\rbrace$ and agree algebraically with the probability limit in (8.38): first, $𝔼[(Y - X^{\prime}b)^{2}] = 𝔼[(e + X^{\prime}(\beta _ {0} - b))^{2}] = 𝔼[e^{2}] + (b - \beta _ {0})^{\prime}𝑸 _ {XX}(b - \beta _ {0})$ by $𝔼[eX^{\prime}] = 0$; second, for any $𝑾 \gt 0$ and $b \in B$, setting $\beta _ {\mathrm{md}}^{\ast} := \beta _ {0} - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝑹^{\prime}\beta _ {0} - 𝒄) \in B$ gives $(b - \beta _ {\mathrm{md}}^{\ast})^{\prime}𝑾(\beta _ {\mathrm{md}}^{\ast} - \beta _ {0}) = -[(b - \beta _ {\mathrm{md}}^{\ast})^{\prime}𝑹] (𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝑹^{\prime}\beta _ {0} - 𝒄) = 0$, whence $(b - \beta _ {0})^{\prime}𝑾(b - \beta _ {0}) = (\beta _ {\mathrm{md}}^{\ast} - \beta _ {0})^{\prime}𝑾(\beta _ {\mathrm{md}}^{\ast} - \beta _ {0}) + (b - \beta _ {\mathrm{md}}^{\ast})^{\prime}𝑾(b - \beta _ {\mathrm{md}}^{\ast})$, uniquely minimized over $b \in B$ at $\beta _ {\mathrm{md}}^{\ast}$ (and at $\beta _ {\mathrm{cls}}^{\ast}$ when $𝑾 = 𝑸 _ {X X}$).

**Note.** The CLS projection minimizes population mean squared prediction error. The MD projection uses the population weight to measure distance from the true coefficient. Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 833-845; manuscript p. 213.
