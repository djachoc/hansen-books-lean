[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.17 homoskedastic Wald statistic)

**Depends on:** Definition (7.16 Wald statistic), Definition (7.10 asymptotic covariance matrix estimator)

**Statement.**
Under the conditional homoskedasticity assumption $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ we can construct the Wald statistic using the homoskedastic covariance matrix estimator $\widehat{𝑽} _ {\theta}^{0}$ defined in (7.29). This yields a homoskedastic Wald statistic

$$
    W^{0}(\theta)=(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\widehat{\theta}}^{0}\right)^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\theta}^{0}\right)^{-1}(\widehat{\theta}-\theta) . \qquad (7.38)
$$

**Referenced equations:**

$$
    \widehat{𝑽} _ {\theta}^{0}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{0} \widehat{𝑹}=\widehat{𝑹}^{\prime} \widehat{𝑸} _ {X X}^{-1} \widehat{𝑹}s^{2} . \qquad (7.29)
$$

**Note (addendum).** Mathematical completion: Because $\widehat{𝑽} _ {\theta}^{0} = \widehat{𝑹}'\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹}s^{2}$ in (7.29), finite-sample well-posedness of $W^{0}(\theta)$ in (7.38) requires $n \gt k$, $\det\widehat{𝑸} _ {XX} \gt 0$, $\widehat{\beta} \in U$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, and $s^{2} \gt 0$ ($\widehat{𝒆} \ne 0$), under which $W^{0}(\theta) = (n/s^{2})(\widehat{\theta} - \theta)'(\widehat{𝑹}'\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹})^{-1}(\widehat{\theta} - \theta) \ge 0$ (for linear $r(\beta) = 𝑹'\beta$, $W^{0}(\theta)/q$ equals the classical homoskedastic $F$-statistic, which has exact $F _ {q,n-k}$ law under normal regression, `Theorem 5.13` (stated for exclusion restrictions; a general $𝑹'\beta$ follows by reparametrization)).

**Note.** Section 7.17 Homoskedastic Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1121-1125; manuscript p. 185.
