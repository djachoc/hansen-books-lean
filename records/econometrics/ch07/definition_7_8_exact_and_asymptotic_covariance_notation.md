[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.8 exact and asymptotic covariance notation)

**Depends on:** Definition (7.7 HC0 asymptotic covariance estimator), Definition (7.6 homoskedastic plug-in covariance estimator)

**Statement.**
The exact variance of $\widehat{\beta}$ (under the assumptions of the linear regression model) and the asymptotic variance of $\sqrt{n}(\widehat{\beta}-\beta)$ (under the more general assumptions of the linear projection model) are

$$
    \begin{aligned}
    𝑽 _ {\widehat{\beta}} & =\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    𝑽 _ {\beta} & =\mathop{\mathrm{avar}}\nolimits[\sqrt{n}(\widehat{\beta}-\beta)]=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} .
    \end{aligned}
$$

The HC0 estimators of these two covariance matrices are

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1}
    \end{aligned}
$$

and satisfy the simple relationship $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}$.

Similarly, under the assumption of homoskedasticity the exact and asymptotic variances simplify to

$$
    \begin{aligned}
    𝑽 _ {\widehat{\beta}}^{0} & =\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} \cr
    𝑽 _ {\beta}^{0} & =𝑸 _ {X X}^{-1} \sigma^{2} .
    \end{aligned}
$$

Their standard estimators are

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} \cr
    & \widehat{𝑽} _ {\beta}^{0}=\widehat{𝑸} _ {X X}^{-1} s^{2}
    \end{aligned}
$$

which also satisfy the relationship $\widehat{𝑽} _ {\beta}^{0}=n \widehat{𝑽} _ {\widehat{\beta}}^{0}$.

**Note (addendum).** Mathematical completion: Structurally, $𝑽 _ {\widehat{\beta}}$ and $𝑽 _ {\widehat{\beta}}^{0}$ are $\sigma(𝑿)$-measurable random $k \times k$ matrices defined on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ under the linear CEF regression model ($𝔼[𝒆 \mid 𝑿] = 0$ a.s., plus $𝔼[𝒆𝒆' \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ for $𝑽 _ {\widehat{\beta}}^{0}$), whereas $𝑽 _ {\beta}$ and $𝑽 _ {\beta}^{0}$ are deterministic population matrices defined in the broader linear projection model ($𝔼[X e] = 0$); on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (with $n \gt k$ for $s^{2}$), the exact scaling identities $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} = n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}}$ and $\widehat{𝑽} _ {\beta}^{0} = n\widehat{𝑽} _ {\widehat{\beta}}^{0}$ hold algebraically via $\widehat{𝑸} _ {XX} = n^{-1}𝑿'𝑿$.

**Note.** The chapter distinguishes the covariance of the estimator from the covariance after square-root-n scaling. Section 7.8 Summary of Covariance Matrix Notation. Source passage: Ch_07/Ch_07.md, lines 523-561; manuscript p. 173.
