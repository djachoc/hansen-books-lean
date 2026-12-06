[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.32 asymptotic distribution of AR(1) without intercept)

**Depends on:** Result (14.22 AR(1) moments and autocorrelations), Theorem 14.31

**Statement.**
A particularly useful insight which can be derived from Theorem 14.31 is to focus on the simple AR(1) with no intercept. In this case $Q=𝔼\left[Y _ {t}^{2}\right]=\sigma^{2} /\left(1-\alpha _ {1}^{2}\right)$ so the asymptotic distribution simplifies to

$$
    \sqrt{n}\left(\widehat{\alpha} _ {1}-\alpha _ {1}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,1-\alpha _ {1}^{2}\right) .
$$

Thus the asymptotic variance depends only on $\alpha _ {1}$ and is decreasing with $\alpha _ {1}^{2}$. An intuition is that larger $\alpha _ {1}^{2}$ means greater signal and hence greater estimation precision. This result also shows that the asymptotic distribution is non-similar: the variance is a function of the parameter of interest. This means that we can expect (from advanced statistical theory) asymptotic inference to be less accurate than indicated by nominal levels.

**Note (addendum).** Mathematical completion: For causal stationary $Y _ t = \alpha _ 1 Y _ {t-1} + e _ t$ with $\vert\alpha _ 1\vert \lt 1$ and conditionally homoskedastic MDS $e _ t$ ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2 \gt 0$, note $\sigma^2 \gt 0$ is needed so $Q = \frac{\sigma^2}{1 - \alpha _ 1^2} \gt 0$ is invertible!), `Theorem 14.31` (applied to regressor $X _ t = Y _ {t-1}$) gives $V = Q^{-1}\sigma^2 = \big(\frac{\sigma^2}{1 - \alpha _ 1^2}\big)^{-1}\sigma^2 = 1 - \alpha _ 1^2$ (the identical $\mathrm{N}(0, 1 - \alpha _ 1^2)$ slope limit also holds *with* an intercept because in $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$,

$$
    𝑸 = \begin{pmatrix} 1 & \mu \cr \mu & \mu^2 + \gamma(0) \end{pmatrix}
$$

has $(2, 2)$ inverse entry $\gamma(0)^{-1} = \frac{1 - \alpha _ 1^2}{\sigma^2}$!). As $\vert\alpha _ 1\vert \uparrow 1$, $1 - \alpha _ 1^2 \downarrow 0$ reflects discontinuity of the limiting law at the unit-root boundary $\alpha _ 1 = 1$, where the scaling jumps from $\sqrt{n}$ to $n$ and the limit switches to the non-Gaussian Dickey-Fuller distribution (`Theorem 16.4`).

**Note.** Section 14.32 Distribution Under Homoskedasticity. Source passage: Ch_14/Ch_14.md, lines 1463-1469; manuscript p. 481-482.
