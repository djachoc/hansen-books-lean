[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.10 homoskedastic Wald statistic)

**Depends on:** Definition (9.9 Wald statistic)

**Statement.**
If the error is known to be homoskedastic then it is appropriate to use the homoskedastic Wald statistic (7.38) which replaces $\widehat{𝑽} _ {\widehat{\theta}}$ with the homoskedastic estimator $\widehat{𝑽} _ {\widehat{\theta}}^{0}$. This statistic equals

$$
    \begin{aligned}
    W^{0} & =\left(\widehat{\theta}-\theta _ {0}\right)^{\prime}\left(\widehat{𝑽} _ {\widehat{\theta}}^{0}\right)^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \cr
    & =\left(r(\widehat{\beta})-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{𝑹}\right)^{-1}\left(r(\widehat{\beta})-\theta _ {0}\right) / s^{2} .
    \end{aligned}
$$

In the case of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$ we can write this as

$$
    W^{0}=\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) / s^{2} . \qquad (9.7)
$$

We call $W^{0}$ a **homoskedastic Wald statistic** as it is appropriate when the errors are conditionally homoskedastic.

When $q=1$ then $W^{0}=T^{2}$, the square of the t-statistic where the latter is computed with a homoskedastic standard error.

**Referenced equations:**

$$
    W^{0}(\theta)=(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\widehat{\theta}}^{0}\right)^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\theta}^{0}\right)^{-1}(\widehat{\theta}-\theta) . \qquad (7.38)
$$

**Note (printed slip).** In the display defining W⁰ the second expression has its middle factor printed (R′(X′X)⁻¹R̂)⁻¹, with a hat on the second R only; read (R̂′(X′X)⁻¹R̂)⁻¹, with the estimated derivative R̂ in both places.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $W^{0}$ requires $n \gt k$ (so $s^{2} = (n - k)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ is defined), $s^{2} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q \le k$, which guarantees $\widehat{𝑹}^{\prime}(𝑿^{\prime}𝑿)^{-1}\widehat{𝑹} \gt 0$ (`Theorem A.4`); substituting $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿$ into (7.29) reconciles $n(\widehat{𝑽} _ {\theta}^{0})^{-1} = n(s^{2}\widehat{𝑹}^{\prime}\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹})^{-1} = (\widehat{𝑹}^{\prime}(𝑿^{\prime}𝑿)^{-1}\widehat{𝑹})^{-1}/s^{2}$.

**Note.** Section 9.10 Homoskedastic Wald Tests. Source passage: Ch_09/Ch_09.md, lines 303-320; manuscript p. 231.
