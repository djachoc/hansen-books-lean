[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.8 efficient minimum distance estimator)

**Depends on:** Definition (8.5 minimum distance estimator)

**Statement.**
We call the minimum distance estimator with $\widehat{𝑾}=\widehat{𝑽} _ {\beta}^{-1}$ the **efficient minimum distance estimator** and takes the form

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Note (addendum).** Mathematical completion: Defining $\widetilde{\beta} _ {\mathrm{emd}}$ as the minimizer of $J(\beta)$ with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$ requires $\widehat{𝑽} _ {\beta} \gt 0$ (symmetric positive definite), whereas the closed-form expression (8.25) requires only invertibility of the $q \times q$ matrix $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹$ together with $\widehat{\beta}$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$); w.p.a. 1 well-posedness of both forms requires a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (such as $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}}$ in `Theorem 7.6`) and strict positive definiteness $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$ so $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} \gt 0$. When $\widehat{𝑽} _ {\beta} \gt 0$, substituting (8.25) into (8.19) shows that the minimized efficient minimum distance criterion equals the Wald / overidentification $J$-statistic $J(\widetilde{\beta} _ {\mathrm{emd}}) = n(𝑹^{\prime}\widehat{\beta} - 𝒄)^{\prime}(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄)$.

**Note.** The preceding paragraph specifies a consistent estimator of the inverse asymptotic covariance of unconstrained least squares for the weight. Section 8.8 Efficient Minimum Distance Estimator. Source passage: Ch_08/Ch_08.md, lines 486-490; manuscript p. 205.
