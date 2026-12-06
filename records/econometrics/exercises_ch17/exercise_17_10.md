[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.10

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.10** Show (17.57).

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

$$
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right]=\sigma _ {i t}^{2} . \qquad (17.55)
$$

$$
    𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]=\left(\frac{T-2}{T}\right) \sigma _ {i t}^{2}+\frac{\bar{\sigma} _ {i}^{2}}{T} \qquad (17.57)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): As in the derivation in Section 17.22, assume a balanced panel ($T \ge 1$), idealized within residuals $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} = \varepsilon _ {it} - T^{-1}\sum _ {j=1}^{T}\varepsilon _ {ij}$ evaluated at the true $\beta$, (17.18) $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$, (17.26) $𝔼[\varepsilon _ {ij}\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ for all $j \ne t$, and (17.55) $𝔼[\varepsilon _ {it}^{2} \mid 𝑿 _ {i}] = \sigma _ {it}^{2} \lt \infty$ with $\bar{\sigma} _ {i}^{2} := T^{-1}\sum _ {j=1}^{T}\sigma _ {ij}^{2}$.

**Note.** Asks for a derivation of equation (17.57) used in Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2427-2427; manuscript p. 652.
