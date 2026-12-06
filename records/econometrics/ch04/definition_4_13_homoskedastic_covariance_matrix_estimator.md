[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.13 homoskedastic covariance matrix estimator)

**Depends on:** Assumption 4.3, Definition (4.11 bias-corrected error variance estimator)

**Statement.**
For inference we need an estimator of the covariance matrix $𝑽 _ {\widehat{\beta}}$ of the least squares estimator. In this section we consider the homoskedastic regression model (Assumption 4.3).

Under homoskedasticity the covariance matrix takes the simple form

$$
    𝑽 _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}
$$

which is known up to the scale $\sigma^{2}$. In Section 4.11 we discussed three estimators of $\sigma^{2}$. The most commonly used choice is $s^{2}$ leading to the classic covariance matrix estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{𝑽} _ {\widehat{\beta}}^{0} = s^{2}(𝑿'𝑿)^{-1}$ requires $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; because $(𝑿'𝑿)^{-1} \gt 𝟎$ (`Theorem A.4` item 2) and $s^{2} \ge 0$, $\widehat{𝑽} _ {\widehat{\beta}}^{0} \ge 𝟎$ always, with $\widehat{𝑽} _ {\widehat{\beta}}^{0} \gt 𝟎$ if and only if $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$ ($s^{2} \gt 0$).

**Note.** Section 4.13 Covariance Matrix Estimation Under Homoskedasticity. Source passage: Ch_04/Ch_04.md, lines 793-805; manuscript p. 112.
