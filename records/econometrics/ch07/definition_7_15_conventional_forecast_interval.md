[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.15 conventional forecast interval)

**Depends on:** Definition (7.15 point forecast and forecast error)

**Statement.**
Under homoskedasticity, $𝔼\left[e _ {n+1}^{2} \mid X _ {n+1}\right]=\sigma^{2}$.
In this case a simple estimator of (7.36) is $\widehat{\sigma}^{2}+x^{\prime} 𝑽 _ {\widehat{\beta}} x$ so a standard error for the forecast is $\widehat{s}(x)=\sqrt{\widehat{\sigma}^{2}+x^{\prime} 𝑽 _ {\widehat{\beta}} x}$. Notice that this is different from the standard error for the conditional expectation.

The conventional $95 {\char"25}$ forecast interval for $Y _ {n+1}$ uses a normal approximation and equals $\left[x^{\prime} \widehat{\beta} \pm 2 \widehat{s}(x)\right]$.
It is difficult, however, to fully justify this choice. It would be correct if we have a normal approximation to the ratio

$$
    \frac{e _ {n+1}-x^{\prime}(\widehat{\beta}-\beta)}{\widehat{s}(x)} .
$$

The difficulty is that the equation error $e _ {n+1}$ is generally non-normal and asymptotic theory cannot be applied to a single observation. The only special exception is the case where $e _ {n+1}$ has the exact distribution $\mathrm{N}\left(0, \sigma^{2}\right)$ which is generally invalid.

An accurate forecast interval would use the conditional distribution of $e _ {n+1}$ given $X _ {n+1}=x$, which is more challenging to estimate. Due to this difficulty many applied forecasters use the simple approximate interval $\left[x^{\prime} \widehat{\beta} \pm 2 \widehat{s}(x)\right]$ despite the lack of a convincing justification.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[\widehat{e} _ {n+1}^{2} \mid X _ {n+1}=x\right] & =𝔼\left[e _ {n+1}^{2}-2 x^{\prime}(\widehat{\beta}-\beta) e _ {n+1}+x^{\prime}(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime} x \mid X _ {n+1}=x\right] \cr
    & =𝔼\left[e _ {n+1}^{2} \mid X _ {n+1}=x\right]+x^{\prime} 𝔼\left[(\widehat{\beta}-\beta)(\widehat{\beta}-\beta)^{\prime}\right] x \cr
    & =\sigma^{2}(x)+x^{\prime} 𝑽 _ {\widehat{\beta}} x . \qquad (7.36)
    \end{aligned}
$$

**Note (printed slip).** The estimator of (7.36) is printed as σ̂² + x′V_β̂ x and the forecast standard error as ŝ(x) = √(σ̂² + x′V_β̂ x), with V_β̂ unhatted. V_β̂ is the unknown variance of β̂. A computable standard error uses its estimator: read σ̂² + x′V̂\_β̂ x and ŝ(x) = √(σ̂² + x′V̂\_β̂ x).

**Note (addendum).** Mathematical completion: Under i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n+1}$ satisfying `Assumption 7.2`, $𝔼[e \mid X] = 0$, and $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$, we have $x'(\widehat{\beta} - \beta) = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$ (`Theorem 7.3`), $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$ (`Theorem 7.4`), and $x'\widehat{𝑽} _ {\widehat{\beta}}x = n^{-1}x'\widehat{𝑽} _ {\beta}x \xrightarrow{p} 0$ (`Theorem 7.6`), so the feasible forecast standard error $\widehat{s}(x) = \sqrt{\widehat{\sigma}^{2} + x'\widehat{𝑽} _ {\widehat{\beta}}x}$ satisfies $\widehat{s}(x) \xrightarrow{p} \sigma \gt 0$. Consequently, conditional on $X _ {n+1} = x$, Slutsky's theorem yields $(e _ {n+1} - x'(\widehat{\beta} - \beta))/\widehat{s}(x) \xrightarrow{d} e _ {n+1}/\sigma$, whose conditional coverage limit $ℙ[\vert e _ {n+1}\vert \le c\sigma \mid X _ {n+1} = x]$ equals $2\Phi(c) - 1$ for all $c \gt 0$ if and only if $e _ {n+1} \mid X _ {n+1} = x \sim \mathrm{N}(0, \sigma^{2})$ (for non-normal errors, valid asymptotic $1 - \alpha$ forecast intervals instead require estimating the conditional quantiles of $e _ {n+1} \mid X _ {n+1} = x$ or conformal prediction).

**Note.** Section 7.15 Forecast Intervals. Source passage: Ch_07/Ch_07.md, lines 1083-1095; manuscript p. 184.
