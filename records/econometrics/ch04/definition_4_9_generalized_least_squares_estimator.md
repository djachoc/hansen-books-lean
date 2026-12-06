[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.9 generalized least squares estimator)

**Depends on:** Definition (4.9 generalized linear regression covariance model)

**Statement.**
Take the linear model (4.17) and pre-multiply by $\Sigma^{-1 / 2}$. This produces the equation $\widetilde{𝒀}=\widetilde{𝑿} \beta+\widetilde{𝒆}$ where $\widetilde{𝒀}=\Sigma^{-1 / 2} 𝒀, \widetilde{𝑿}=\Sigma^{-1 / 2} 𝑿$, and $\widetilde{𝒆}=\Sigma^{-1 / 2} 𝒆$. Consider OLS estimation of $\beta$ in this equation.

$$
    \begin{aligned}
    \widetilde{\beta} _ {\text {gls }} & =\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1} \widetilde{𝑿}^{\prime} \widetilde{𝒀} \cr
    & =\left(\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝑿\right)\right)^{-1}\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝒀\right) \cr
    & =\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1} 𝒀 . \qquad (4.22)
    \end{aligned}
$$

This is called the **Generalized Least Squares** (GLS) estimator of $\beta$.

In the linear regression model with independent observations and known conditional variances, so that $\Sigma=𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)$, the GLS estimator takes the form

$$
    \begin{aligned}
    \widetilde{\beta} _ {\text {gls }} & =\left(𝑿^{\prime} 𝑫^{-1} 𝑿\right)^{-1} 𝑿^{\prime} 𝑫^{-1} 𝒀 \cr
    & =\left(\sum _ {i=1}^{n} \mkern0mu \sigma _ {i}^{-2} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \sigma _ {i}^{-2} X _ {i} Y _ {i}\right) .
    \end{aligned}
$$

The assumption ${\Sigma\gt0}$ in this case reduces to $\sigma _ {i}^{2}\gt0$ for $i=1, \ldots n$.

**Referenced equations:**

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (4.17)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (4.22) requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and symmetric positive definite $\Sigma = \Sigma(𝑿) \gt 𝟎$: by `Definition (A.13 matrix square root)` and `Theorem A.4`, the principal symmetric square root $\Sigma^{1/2} \gt 𝟎$ and its inverse $\Sigma^{-1/2} = (\Sigma^{1/2})^{-1} \gt 𝟎$ are symmetric and nonsingular, so $\mathop{\mathrm{rank}}\nolimits(\widetilde{𝑿}) = \mathop{\mathrm{rank}}\nolimits(\Sigma^{-1/2}𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $\widetilde{𝑿}'\widetilde{𝑿} = 𝑿'\Sigma^{-1}𝑿 \gt 𝟎$ is strictly positive definite (and $(𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝒀$ does not depend on which square-root factor $𝑩$ satisfying $\Sigma = 𝑩𝑩'$ is used). Note that in the independent heteroskedastic specialization $\Sigma = 𝑫 = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$, the scale $\sigma^{2}$ in (4.19) is normalized to ${1}$, which leaves $\widetilde{\beta} _ {\mathrm{gls}}$ unchanged.

**Note.** The second passage specializes GLS to inverse-variance weighting under independent observations with known positive conditional variances. Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 523-533, 551-560; manuscript p. 108.
