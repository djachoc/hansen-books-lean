[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.5 maximized log-likelihood)

**Depends on:** Result (5.5 normal regression maximum likelihood estimates), Definition (5.5 normal regression likelihood and log-likelihood)

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Closed form for the maximized normal log-likelihood.

**Statement.**

$$
    \ell _ {n}\left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)-\frac{n}{2} . \qquad (5.6)
$$

**Referenced equations:**

$$
    \log L _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \stackrel{\text { def }}{=} \ell _ {n}\left(\beta, \sigma^{2}\right) \qquad (5.2)
$$

**Proof.**
Plugging the estimators into (5.2) we obtain the maximized log-likelihood

$$
    \ell _ {n}\left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)-\frac{n}{2} . \qquad (5.6)
$$

**Note (addendum).** Mathematical completion: Finiteness of (5.6) requires only $\widehat{\sigma} _ {\mathrm{mle}}^{2} \gt 0$; $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ is needed only for uniqueness of $\widehat{\beta} _ {\mathrm{mle}}$ and its closed form (if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ and $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$, every least squares solution attains the same finite maximum). Under $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\widehat{\sigma} _ {\mathrm{mle}}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \gt 0$ (which holds with probability ${1}$ under `Definition (5.5 normal regression model)` when $n \gt k$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$; if $n = k$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, then $\widehat{𝒆} = 𝟎$ gives $\widehat{\sigma} _ {\mathrm{mle}}^{2} = 0$ and $\sup _ {\beta, \sigma^{2} \gt 0}\ell _ {n}(\beta, \sigma^{2}) = +\infty$). When $\widehat{\sigma} _ {\mathrm{mle}}^{2} \gt 0$, substituting $\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\widehat{\beta} _ {\mathrm{mle}})^{2} = n\widehat{\sigma} _ {\mathrm{mle}}^{2}$ into (5.2) cancels $\widehat{\sigma} _ {\mathrm{mle}}^{2}$ in the second term to give $-\frac{n}{2}\log(2\pi\widehat{\sigma} _ {\mathrm{mle}}^{2}) - \frac{n}{2}$.

**Note.** The author gives the substitution and its value in (5.6). The displayed result closes the argument. Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 258-260; proof lines 256-260; manuscript p. 144.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L718-L734)
