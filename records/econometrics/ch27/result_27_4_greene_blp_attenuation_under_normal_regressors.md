[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.4 Greene BLP attenuation under normal regressors)

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.3 inverse Mills ratio), hansen_2022_probabilitystatistics :: Theorem 5.8

**Regime.** censored normal regression Y* = alpha + X'beta + e with e &#124; X ~ N(0, sigma^2), Y = max(Y*, 0), and normal regressors X ~ N(0, Sigma) with invertible Sigma

**Delivers.** algebraic identity beta_BLP = beta (1 - pi) relating the best linear predictor slope to the latent slope and censoring probability pi = P[Y = 0]

**Statement.**
Write the model with an explicit intercept as $Y^{\ast}=\alpha+X^{\prime} \beta+e$ and assume $X \sim \mathrm{\nobreakspace N}(0, \Sigma)$. Greene showed that the best linear predictor slope coefficient is

$$
    \beta _ {\mathrm{BLP}}=\beta(1-\pi) \qquad (27.4)
$$

where $\pi=ℙ[Y=0]$ is the censoring probability.

**Referenced equations:**

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

**Proof.**
We close this section by deriving (27.4). The calculation is simplified by a trick suggested by Goldberger (1981). Notice that $Y^{\ast} \sim \mathrm{\nobreakspace N}\left(\alpha, \sigma _ {Y}^{2}\right)$ with $\sigma _ {Y}^{2}=\sigma^{2}+\beta^{\prime} \Sigma \beta$. Using the moments of the truncated normal distribution (*Probability and Statistics for Economists*, Theorems 5.7.6 and 5.7.8) and setting $\lambda=\lambda\left(\alpha / \sigma _ {Y}\right)$ we can calculate that

$$
    \begin{aligned}
    𝔼\left[\left(Y^{\ast}-\alpha\right) Y^{\ast} \mid Y^{\ast}\gt0\right] & =\mathop{\mathrm{var}}\nolimits\left[Y^{\ast} \mid Y^{\ast}\gt0\right]+\left(𝔼\left[Y^{\ast} \mid Y^{\ast}\gt0\right]-\alpha\right) 𝔼\left[Y^{\ast} \mid Y^{\ast}\gt0\right] \cr
    & =\sigma _ {Y}^{2}\left(1-\frac{\alpha}{\sigma _ {Y}} \lambda-\lambda^{2}\right)+\sigma _ {Y} \lambda\left(\alpha+\sigma _ {Y} \lambda\right)=\sigma _ {Y}^{2} .
    \end{aligned}
$$

The projection of $X$ on $Y^{\ast}$ is $X=𝔼\left[X Y^{\ast}\right] \sigma _ {Y}^{-2}\left(Y^{\ast}-\alpha\right)+u$ where $u$ is independent of $Y^{\ast}$. This implies

$$
    \begin{aligned}
    𝔼\left[X Y^{\ast} \mid Y^{\ast}\gt0\right] & =𝔼\left[\left(𝔼\left[X Y^{\ast}\right] \sigma _ {Y}^{-2}\left(Y^{\ast}-\alpha\right)+u\right) Y^{\ast} \mid Y^{\ast}\gt0\right] \cr
    & =𝔼\left[X Y^{\ast}\right] \sigma _ {Y}^{-2} 𝔼\left[\left(Y^{\ast}-\alpha\right) Y^{\ast} \mid Y^{\ast}\gt0\right] \cr
    & =𝔼\left[X Y^{\ast}\right] .
    \end{aligned}
$$

Hence

$$
    \begin{aligned}
    \beta _ {\mathrm{BLP}} & =𝔼\left[X X^{\prime}\right]^{-1} 𝔼[X Y] \cr
    & =𝔼\left[X X^{\prime}\right]^{-1} 𝔼\left[X Y^{\ast} \mid Y^{\ast}\gt0\right] (1-\pi) \cr
    & =𝔼\left[X X^{\prime}\right]^{-1} 𝔼\left[X Y^{\ast}\right] (1-\pi) \cr
    & =\beta(1-\pi)
    \end{aligned}
$$

which is (27.4) as claimed.

**Note (printed slip).** The derivation cites 'Probability and Statistics for Economists, Theorems 5.7.6 and 5.7.8' for the moments of the truncated normal distribution; read 'Theorems 5.8.6 and 5.8.8' (parts 6 and 8 of Theorem 5.8, as Theorem 5.7 gives properties of the inverse Mills ratio).

**Note (addendum).** Mathematical completion: Implicitly requires symmetric positive-definite regressor covariance ${\Sigma \gt 0}$ (so $𝔼[XX'] = \Sigma$ is invertible), $e \mid X \sim \mathrm{N}(0, \sigma^{2})$ ($e \perp X$), and $\sigma _ {Y}^{2} = \sigma^{2} + \beta'\Sigma\beta \gt 0$ (guaranteed whenever ${\sigma \gt 0}$, while if $\sigma = 0$ and $\beta = 0$ then $Y = \max(\alpha, 0)$ is constant and $\beta _ {\mathrm{BLP}} = 0 = \beta(1 - \pi)$ trivially); if $X \sim \mathrm{N}(\mu _ {X}, \Sigma)$ has nonzero mean $\mu _ {X} \in ℝ^{k}$, centering $\widetilde{X} := X - \mu _ {X} \sim \mathrm{N}(0, \Sigma)$ and $\widetilde{\alpha} := \alpha + \mu _ {X}'\beta$ yields the same slope $\beta _ {\mathrm{BLP}} = \Sigma^{-1}\mathop{\mathrm{cov}}\nolimits(X, Y) = \beta(1 - \pi)$. In Goldberger's (1981) proof, independence $X \perp e$ and `hansen_2022_probabilitystatistics :: Theorem 5.15` imply that $(X', Y^{\ast})'$ is jointly normal with $\mathop{\mathrm{cov}}\nolimits(X, Y^{\ast}) = 𝔼[XY^{\ast}] = \Sigma\beta$; hence by `hansen_2022_probabilitystatistics :: Theorem 5.16` and `hansen_2022_probabilitystatistics :: Theorem 5.13`, the reverse-projection error $u := X - 𝔼[XY^{\ast}]\sigma _ {Y}^{-2}(Y^{\ast} - \alpha)$ has $𝔼[u] = 0$, $\mathop{\mathrm{cov}}\nolimits(u, Y^{\ast}) = 0$, and full independence $u \perp Y^{\ast}$ (mere uncorrelatedness would not suffice), so Fubini's theorem gives $𝔼[uY^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace] = 𝔼[u]\thinspace 𝔼[Y^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace] = 0$ and thus $𝔼[uY^{\ast} \mid Y^{\ast} \gt 0] = 0$; finally $Y = Y^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ and $ℙ[Y^{\ast} = 0] = 0$ yield $𝔼[XY] = 𝔼[XY^{\ast} \mid Y^{\ast} \gt 0] (1 - \pi) = \Sigma\beta(1 - \pi)$ (equivalently, Stein's Lemma in `hansen_2022_probabilitystatistics :: Theorem 15.4` applied to $g(y) = \max(y, 0)$ with weak derivative $\mathbb{1}\lbrace y \gt 0\rbrace$ gives $\mathop{\mathrm{cov}}\nolimits(X, \max(Y^{\ast}, 0)) = \mathop{\mathrm{cov}}\nolimits(X, Y^{\ast})ℙ[Y^{\ast} \gt 0]$; Greene (1981)). Without joint normality of $X$, proportionality (27.4) fails and censoring can even induce nonzero BLP coefficients on irrelevant regressors: for $X _ {1} \sim \mathrm{N}(0, 1)$, $X _ {2} = (X _ {1}^{2} - 1)/\sqrt{2}$ ($𝔼[X] = 0$, $\mathop{\mathrm{var}}\nolimits(X) = 𝑰 _ {2}$), $\alpha = 0$, $\sigma = 1$, and $\beta = (1, 0)'$, Greene's formula gives $\beta _ {2}(1 - \pi) = 0$ whereas integration by parts yields $\beta _ {\mathrm{BLP}, 2} = 𝔼[X _ {2}(X _ {1}\Phi(X _ {1}) + \phi(X _ {1}))] = (2\sqrt{2\pi})^{-1} \gt 0$. On the truncated subsample $\lbrace Y \gt 0\rbrace$ under $X \sim \mathrm{N}(0, \Sigma)$, $u \perp Y^{\ast}$ similarly gives $\mathop{\mathrm{cov}}\nolimits(X, Y^{\ast} \mid Y^{\ast} \gt 0) = (1 - \delta)\Sigma\beta$ and $\mathop{\mathrm{var}}\nolimits(X \mid Y^{\ast} \gt 0) = \Sigma - \delta\sigma _ {Y}^{-2}\Sigma\beta\beta'\Sigma$ with $\delta := -\lambda'(\alpha/\sigma _ {Y}) \in (0, 1)$, whence Sherman–Morrison inversion yields $\beta _ {\mathrm{trunc}} = \frac{1 - \delta}{1 - \delta R^{2}}\beta$ ($R^{2} := \beta'\Sigma\beta/\sigma _ {Y}^{2} \in [0, 1){}$), which is strictly attenuated whenever ${\sigma \gt 0}$ (Goldberger (1981)).

**Note.** The derivation is given in the closing paragraph of Section 27.4 via Goldberger's (1981) reverse-projection argument. Section 27.4 The Bias of Least Squares Estimation. Source passage: Ch_27/Ch_27.md, lines 105-111; proof lines 116-146; manuscript p. 856.

**Note (references).** (1) Goldberger, Arthur S. (1981): “Linear regression after selection,” *Journal of Econometrics*, 15, 357-366. · [DOI 10.1016/0304-4076(81)90100-7](https://doi.org/10.1016/0304-4076%2881%2990100-7) (2) Greene, William H. (1981): “On the asymptotic bias of the ordinary least squares estimator of the Tobit model,” *Econometrica*, 49, 505-513. · [DOI 10.2307/1913323](https://doi.org/10.2307/1913323) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L700-L813)
