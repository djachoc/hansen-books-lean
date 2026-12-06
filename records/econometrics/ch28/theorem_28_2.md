[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.2

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.4 Kullback-Leibler information criterion and target T), Definition (28.4 normal linear regression log-likelihood and idealized target T0)

**Regime.** Estimated normal linear regression model with $K$ regressors and known variance $\sigma^2$; true data-generating density $g(y)$ is conditionally homoskedastic linear regression with variance $\sigma^2$.

**Delivers.** Exact finite-sample identities $T=T _ 0+K$ and $𝔼[-2\ell _ n(\widehat{\theta})]=T _ 0-K$.

**Statement.**
**Theorem 28.2** Suppose $\widehat{f}(y)$ is an estimated normal linear regression model with $K$ regressors and a known variance $\sigma^{2}$. Suppose that the true density $g(y)$ is a conditionally homoskedastic regression with variance $\sigma^{2}$. Then

$$
    \begin{aligned}
    T & =n \log \left(2 \pi \sigma^{2}\right)+n+K=T _ {0}+K  \qquad (28.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[-2 \ell _ {n}(\widehat{\theta})\right] & =n \log \left(2 \pi \sigma^{2}\right)+n-K=T _ {0}-K . \qquad (28.13)
    \end{aligned}
$$

**Referenced equations:**

$$
    T=-2 𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.9)
$$

$$
    \log f(Y, 𝑿, \theta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} . \qquad (28.11)
$$

**Proof.**
From (28.11)

$$
    \begin{aligned}
    \int g(y) \log f(y, \widehat{\theta}) d y & =-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n} \int\left(y-X _ {i}^{\prime} \widehat{\beta}\right)^{2} g\left(y \mid X _ {i}\right) d y \cr
    & =-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(\sigma^{2}+(\widehat{\beta}-\beta)^{\prime} X _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta)\right) \cr
    & =-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{n}{2}-\frac{1}{2 \sigma^{2}} 𝒆^{\prime} 𝑷 𝒆 .
    \end{aligned}
$$

Thus

$$
    T=-2 𝔼\left[\int g(y) \log \widehat{f}(y) d y\right]=n \log \left(2 \pi \sigma^{2}\right)+n+\frac{1}{\sigma^{2}} 𝔼\left[𝒆^{\prime} 𝑷 𝒆\right]=n \log \left(2 \pi \sigma^{2}\right)+n+K .
$$

This is (28.12). The final equality holds under the assumption of conditional homoskedasticity.

Evaluating (28.11) at $\widehat{\beta}$ we obtain the log likelihood

$$
    -2 \ell _ {n}(\widehat{\beta})=n \log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}=n \log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}} 𝒆^{\prime} 𝑴 𝒆 .
$$

This has expectation

$$
    -𝔼\left[2 \ell _ {n}(\widehat{\beta})\right]=n \log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}} 𝔼\left[𝒆^{\prime} 𝑴 𝒆\right]=n \log \left(2 \pi \sigma^{2}\right)+n-K .
$$

This is (28.13). The final equality holds under conditional homoskedasticity.

**Note (addendum).** Mathematical completion: Both identities (28.12) and (28.13) require four conditions left implicit in the statement: (i) $\sigma^{2} \gt 0$ and full column rank $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿) = K] = 1$ ($K \le n$) so $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$ and $𝑴 = 𝑰 _ {n} - 𝑷$ exist with $\mathop{\mathrm{tr}}\nolimits(𝑷) = K$ and $\mathop{\mathrm{tr}}\nolimits(𝑴) = n - K$; (ii) *correct linear conditional-mean specification* $𝔼[𝒀 \mid 𝑿] = 𝑿\beta$ (if instead $𝔼[𝒀 \mid 𝑿] = 𝒎 \ne 𝑿\beta$, then $(\widehat{\beta} - \beta)$ is replaced by $\widehat{𝒎} - 𝒎 = -𝑴𝒎 + 𝑷𝒆$, adding the positive omitted-variable bias $\sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎] \gt 0$ to *both* $T$ and $𝔼[-2\ell _ {n}(\widehat{\theta})]$ and falsifying (28.12)–(28.13), although the difference $T - 𝔼[-2\ell _ {n}(\widehat{\theta})] = 2K$ still cancels!); (iii) *conditional cross-observation uncorrelatedness* $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ (not merely marginal $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$), so $𝔼[𝒆^{\prime}𝑷𝒆 \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑷𝔼[𝒆𝒆^{\prime} \mid 𝑿]) = \sigma^{2}K$; and (iv) *same-design out-of-sample evaluation* holding $𝑿$ fixed in $\int g(y \mid 𝑿)\log f(y, 𝑿, \widehat{\theta})\thinspace dy$ (if out-of-sample covariates $\widetilde{𝑿}$ are redrawn i.i.d. independently of $𝑿$, $𝔼[\mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿)^{-1}\widetilde{𝑿}^{\prime}\widetilde{𝑿})] \gt K$ in finite samples). Under conditional heteroskedasticity $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ with $\bar{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}\sigma _ {i}^{2} = \sigma^{2}$, $𝔼[𝒆^{\prime}𝑷𝒆 \mid 𝑿] = \sum _ {i=1}^{n}h _ {ii}\sigma _ {i}^{2}$ and $𝔼[𝒆^{\prime}𝑴𝒆 \mid 𝑿] = n\sigma^{2} - \sum _ {i=1}^{n}h _ {ii}\sigma _ {i}^{2}$, so $T - 𝔼[-2\ell _ {n}(\widehat{\theta}) \mid 𝑿] = \frac{2}{\sigma^{2}}\sum _ {i=1}^{n}h _ {ii}\sigma _ {i}^{2} \ne 2K$ whenever leverage $h _ {i i}$ covaries with $\sigma _ {i}^{2}$.

**Note.** Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 215-227; proof lines 1596-1626; manuscript p. 874.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L86-L177)
