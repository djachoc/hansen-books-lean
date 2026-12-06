[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.23 unbalanced-panel bias-corrected heteroskedasticity-robust variance estimator)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Statement.**
The estimator is

$$
    \begin{aligned}
    & \widetilde{𝑽} _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \widetilde{\Omega} _ {\mathrm{fe}}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}  \qquad (17.60)\cr
    & \widetilde{\Omega} _ {\mathrm{fe}}=\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\left[\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}-\widehat{\sigma} _ {i}^{2}}{T _ {i}-2}\right) \mathbb{1}\left\lbrace T _ {i}\gt2\right\rbrace+\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}}{T _ {i}-1}\right) \mathbb{1}\left\lbrace T _ {i}=2\right\rbrace\right]
    \end{aligned}
$$

where

$$
    \widehat{\sigma} _ {i}^{2}=\frac{1}{T _ {i}-1} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of (17.60) requires $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ and requires understanding how singleton units ($T _ {i} = 1$) behave: for any unit with $T _ {i} = 1$, $\widehat{\sigma} _ {i}^{2} = (T _ {i} - 1)^{-1}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it}^{2}$ has a ${0}/0$ denominator, *but* both indicator weights $\mathbb{1}\lbrace T _ {i} \gt 2\rbrace$ and $\mathbb{1}\lbrace T _ {i} = 2\rbrace$ in $\widetilde{\boldsymbol{\Omega}} _ {\mathrm{fe}}$ equal ${0}$ (and $\dot{X} _ {it} = 𝟎$ as well), so in code/Lean 4 formalization one defines $\widehat{\sigma} _ {i}^{2} := (T _ {i} - 1)^{-1}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it}^{2}$ for $T _ {i} \ge 2$ and ${0}$ for $T _ {i} \le 1$. Observe that when $T _ {i} \equiv T \gt 2$ is balanced and $k = 0$, $\sum _ {t=1}^{T}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\frac{T\widehat{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T - 2} = \frac{T}{T - 2}\sum _ {t=1}^{T}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\widehat{\varepsilon} _ {it}^{2} - \frac{1}{T - 2}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\widehat{\sigma} _ {i}^{2}$, which reduces (17.60) to $\frac{T - 1}{T - 2}\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$, confirming the $-\frac{1}{T - 2}$ correction noted in `Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)`.

**Note.** Section 17.23 Heteroskedasticity-Robust Estimation - Unbalanced Case. Source passage: Ch_17/Ch_17.md, lines 1247-1260; manuscript p. 627.
