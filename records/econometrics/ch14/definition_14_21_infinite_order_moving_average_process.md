[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.21 infinite-order moving average process)

**Depends on:** Definition 14.2, Definition 14.6, Definition (14.7 ergodicity)

**Statement.**
An **infinite-order moving average process**, denoted **MA(**$\infty$**)**, also known as a **linear process**, is

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \theta _ {j} e _ {t-j} \qquad (14.24)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process, $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\sigma^{2}$, and $\sum _ {j=0}^{\infty}\left\vert\theta _ {j}\right\vert\lt\infty$.

**Note (addendum).** Mathematical completion: Under weak white noise $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`) with $\theta _ 0 := 1$, the square-summability condition $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$ is both necessary (when $\sigma^2 \gt 0$) and sufficient for the partial sums $S _ {t,N} := \mu + \sum _ {j=0}^N \theta _ j e _ {t-j}$ to converge in $L^2(\Omega, ℱ, ℙ)$: for $N \gt M \ge 0$, pairwise uncorrelatedness of $(e _ s)$ gives $𝔼[(S _ {t,N} - S _ {t,M})^2] = \sigma^2 \sum _ {j=M+1}^N \theta _ j^2 \to 0$ iff $\sigma^2 = 0$ or $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$, so completeness of $L^2$ yields a unique $L^2$-limit $Y _ t = \mu + \sum _ {j=0}^\infty \theta _ j e _ {t-j}$. Note that if $(e _ t) _ {t \in ℤ}$ are mutually independent with $𝔼[e _ t] = 0$ and $\mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, Kolmogorov's Two-Series Theorem additionally upgrades $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$ to $ℙ$-almost-sure convergence of $S _ {t,N}$, whereas under mere weak white noise without independence, pointwise a.s. convergence is guaranteed under the stronger absolute summability $\sum _ {j=0}^\infty \vert\theta _ j\vert \lt \infty$ (`Theorem 14.3`).

**Note.** Section 14.21 Infinite-Order Moving Average Process. Source passage: Ch_14/Ch_14.md, lines 770-776; manuscript p. 465-466.
