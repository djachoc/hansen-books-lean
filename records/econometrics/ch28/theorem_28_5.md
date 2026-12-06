[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.5

**Depends on:** Definition (28.6 Mallows criterion), Definition (28.6 prediction accuracy and adjusted Mallows criterion)

**Regime.** Linear estimator $\widehat{𝒎}=𝑨𝒀$ with $𝑨$ depending only on $𝑿$, $𝔼[e\mid X]=0$, $𝔼[e^2\mid X]=\sigma^2$, and preliminary variance estimator $\widetilde{\sigma}^2$ satisfying $𝔼[\widetilde{\sigma}^2\mid 𝑿]=\sigma^2$.

**Delivers.** Unbiasedness $𝔼[C _ p^\ast]=R$ of the adjusted Mallows criterion for prediction accuracy $R$.

**Statement.**
**Theorem 28.5** If $\widehat{𝒎}=𝑨 𝒀$ is a linear estimator, the regression error is conditionally mean zero and homoskedastic, and $\widetilde{\sigma}^{2}$ is unbiased for $\sigma^{2}$, then

$$
    𝔼\left[C _ {p}^{\ast}\right]=R
$$

so the adjusted Mallows criterion $C _ {p}^{\ast}$ is an unbiased estimator of $R$.

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

**Proof.**
Using matrix notation we can write $\widehat{𝒎}-𝒎=-\left(𝑰 _ {n}-𝑨\right) 𝒎+𝑨 𝒆$. We can then write the fit as

$$
    \begin{aligned}
    R & =𝔼\left[(\widehat{𝒎}-𝒎)^{\prime}(\widehat{𝒎}-𝒎) \mid 𝑿\right] \cr
    & =𝔼\left[𝒎^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right)\left(𝑰 _ {n}-𝑨\right) 𝒎-2 𝒎^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right) 𝑨 𝒆+𝒆^{\prime} 𝑨^{\prime} 𝑨 𝒆 \mid 𝑿\right] \cr
    & =𝒎^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right)\left(𝑰 _ {n}-𝑨\right) 𝒎+\sigma^{2} \mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right) .
    \end{aligned}
$$

Notice that this calculation relies on the assumption of conditional homoskedasticity.

Now consider the Mallows criterion. We find that

$$
    \begin{aligned}
    C _ {p}^{\ast} & =\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨)-𝒆^{\prime} 𝒆 \cr
    & =(𝒎+𝒆)^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right)\left(𝑰 _ {n}-𝑨\right)(𝒎+𝒆)+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨)-𝒆^{\prime} 𝒆 \cr
    & =𝒎^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right)\left(𝑰 _ {n}-𝑨\right) 𝒎+2 𝒎^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right)\left(𝑰 _ {n}-𝑨\right) 𝒆+𝒆^{\prime} 𝑨^{\prime} 𝑨 𝒆-2 𝒆^{\prime} 𝑨 𝒆+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) .
    \end{aligned}
$$

Taking expectations and using the assumptions of conditional homoskedasticity and $𝔼\left[\tilde{\sigma}^{2} \mid 𝑿\right]=\sigma^{2}$

$$
    𝔼\left[C _ {p}^{\ast} \mid 𝑿\right]=𝒎^{\prime}\left(𝑰 _ {n}-𝑨^{\prime}\right)\left(𝑰 _ {n}-𝑨\right) 𝒎+\sigma^{2} \mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right)=R .
$$

This is the result as stated.

**Note (addendum).** Mathematical completion: Both the statement and proof omit *conditional cross-observation uncorrelatedness* given the full design matrix $𝑿$, namely $𝔼[𝒆 \mid 𝑿] = 0$ and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \in [0, \infty)$, alongside $\sigma(𝑿)$-measurability of $𝑨$, $𝔼[\Vert 𝒎\Vert^{2} \mid 𝑿] \lt \infty$, and $𝔼[\widetilde{\sigma}^{2} \mid 𝑿] = \sigma^{2}$; cf. Mallows (1973) and Tsybakov (2009, Section 1.9)). Marginal conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ without $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ ($i \ne j$) is false: for $n = 2$, $𝒎 = 0$, $\widetilde{\sigma}^{2} \equiv \sigma^{2} = 1$, $e _ {1} = e _ {2} \sim \mathrm{N}(0, 1)$, and $𝑨 = \frac{1}{2}𝟏 _ {2}𝟏 _ {2}^{\prime}$ ($\mathop{\mathrm{tr}}\nolimits(𝑨) = 1$), we have $\widehat{𝒎} = 𝒆$ and $\widehat{𝒆} = 0$, so $R = 𝔼[\Vert 𝒆\Vert^{2}] = 2$ whereas $𝔼[C _ {p}^{\ast}] = 0 + 2 - 2 = 0 \ne R$. In the proof, even for asymmetric $𝑨^{\prime} \ne 𝑨$, $(𝑰 _ {n} - 𝑨^{\prime})(𝑰 _ {n} - 𝑨) = 𝑰 _ {n} - 𝑨 - 𝑨^{\prime} + 𝑨^{\prime}𝑨$ gives $𝒆^{\prime}(𝑰 _ {n} - 𝑨^{\prime})(𝑰 _ {n} - 𝑨)𝒆 - 𝒆^{\prime}𝒆 = 𝒆^{\prime}𝑨^{\prime}𝑨𝒆 - 2𝒆^{\prime}𝑨𝒆$ (since $𝒆^{\prime}𝑨^{\prime}𝒆 = (𝒆^{\prime}𝑨𝒆)^{\prime} = 𝒆^{\prime}𝑨𝒆$), and $𝔼[𝒆^{\prime}𝑩𝒆 \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑩𝔼[𝒆𝒆^{\prime} \mid 𝑿]) = \sigma^{2}\mathop{\mathrm{tr}}\nolimits(𝑩)$ applied to $𝑩 = 𝑨^{\prime}𝑨$ and $𝑩 = 𝑨$ cancels $-2\sigma^{2}\mathop{\mathrm{tr}}\nolimits(𝑨) + 2\sigma^{2}\mathop{\mathrm{tr}}\nolimits(𝑨) = 0$, leaving $𝔼[C _ {p}^{\ast} \mid 𝑿] = 𝒎^{\prime}(𝑰 _ {n} - 𝑨^{\prime})(𝑰 _ {n} - 𝑨)𝒎 + \sigma^{2}\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = R(𝑿)$ (and $𝔼[C _ {p}^{\ast}] = 𝔼[R(𝑿)]$ unconditionally). Under conditional heteroskedasticity $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ with $𝔼[\widetilde{\sigma}^{2} \mid 𝑿] = \bar{\sigma}^{2}$, $𝔼[C _ {p}^{\ast} \mid 𝑿] - R(𝑿) = 2(\bar{\sigma}^{2}\mathop{\mathrm{tr}}\nolimits(𝑨) - \mathop{\mathrm{tr}}\nolimits(𝑨\boldsymbol{\Sigma}))$, so for OLS ($𝑨 = 𝑷(m){}$) the exact unbiased penalty is $2\sum _ {i=1}^{n}h _ {ii}(m)\sigma _ {i}^{2} \ne 2\bar{\sigma}^{2}K(m)$.

**Note.** Section 28.6 Mallows Criterion. Source passage: Ch_28/Ch_28.md, lines 330-336; proof lines 1673-1701; manuscript p. 877.

**Note (references).** (1) Mallows, C. L. (1973): “Some comments on $C _ p$,” *Technometrics*, 15, 661-675. · [DOI 10.1080/00401706.1973.10489103](https://doi.org/10.1080/00401706.1973.10489103) (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L201-L251)
