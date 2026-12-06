[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.5 normal regression model)

**Depends on:** Definition (5.2 univariate normal distribution)

**Statement.**
The normal regression model is the linear regression model with an independent normal error

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    e & \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
    \end{aligned}
    \qquad (5.1)
$$

As we learned in Section 5.4, the normal regression model holds when $(Y, X)$ are jointly normally distributed. Normal regression, however, does not require joint normality. All that is required is that the conditional distribution of $Y$ given $X$ is normal (the marginal distribution of $X$ is unrestricted). In this sense the normal regression model is broader than joint normality. Notice that for notational convenience we have written (5.1) so that $X$ contains the intercept.

**Note (addendum).** Mathematical completion: In measure-theoretic (`StatLean`) terms, for fixed parameters $\beta \in ℝ^{k}$ and $\sigma^{2} \gt 0$, specifying $Y = X'\beta + e$ with conditional distribution $Y \mid X \sim \mathrm{N}(X'\beta, \sigma^{2})$ (equivalently $e \mid X \sim \mathrm{N}(0, \sigma^{2}){}$) is mathematically equivalent to requiring that $e := Y - X'\beta$ is statistically independent of $X$ ($e \perp X$) with marginal law $e \sim \mathrm{N}(0, \sigma^{2})$: indeed, for every $t \in ℝ$ and Borel set $B \in ℬ(ℝ^{k})$, $𝔼[e^{ite}\mathbb{1} _ {B}(X)] = 𝔼[\mathbb{1} _ {B}(X)𝔼[e^{ite} \mid X]] = e^{-\sigma^{2}t^{2}/2}ℙ(X \in B)$, so the joint law of $(e, X)$ is the product measure $\mathrm{N}(0, \sigma^{2}) \otimes P _ {X}$ while leaving the marginal distribution $P _ {X}$ completely arbitrary. Point identification of $(\beta, \sigma^{2})$ from the conditional law $P _ {Y \mid X}$ requires that $X$ is not supported on a proper linear hyperplane of $ℝ^{k}$ (e.g., $𝔼[XX'] \gt 0$ when $𝔼\Vert X\Vert^{2} \lt \infty$).

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 173-183; manuscript p. 142.
