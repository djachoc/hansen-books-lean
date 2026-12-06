[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.10 homoskedastic approximation of cross-validation)

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Result (28.8 least squares cross-validation formula), Definition (28.10 Shibata FPE and GCV criteria)

**Regime.** Linear least squares regression with small leverage $h _ {i i}$, WLLN for sample moments, and conditional homoskedasticity $𝔼[e^2\mid X]=\sigma^2$.

**Delivers.** First-order asymptotic approximation relating leave-one-out cross-validation to $n\widehat{\sigma} _ K^2+2K\sigma^2$ and Shibata's criterion under conditional homoskedasticity.

**Statement.**
Interestingly there also is a connection between CV and the above criteria. Again using the expansion $(1-x)^{-2} \simeq 1+2 x$ we find that

$$
    \begin{aligned}
    \mathrm{CV} & =\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} \cr
    & \simeq \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+\sum _ {i=1}^{n} 2 h _ {i i} \widehat{e} _ {i}^{2} \cr
    & =n \widehat{\sigma} _ {K}^{2}+2 \sum _ {i=1}^{n} X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widehat{e} _ {i}^{2} \cr
    & =n \widehat{\sigma} _ {K}^{2}+2 \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\right) \cr
    & \simeq n \widehat{\sigma} _ {K}^{2}+2 \mathop{\mathrm{tr}}\nolimits\left(\left(𝔼\left[X X^{\prime}\right]\right)^{-1}\left(𝔼\left[X X^{\prime} e^{2}\right]\right)\right) \cr
    & =n \widehat{\sigma} _ {K}^{2}+2 K \sigma^{2} \cr
    & \simeq \text { Shibata. }
    \end{aligned}
$$

**Referenced equations:**

$$
    \mathrm{CV}=\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (28.5)
$$

**Proof.**
The third-to-last line holds asymptotically by the WLLN. The following equality holds under conditional homoskedasiticity. The final approximation replaces $\sigma^{2}$ by the estimator $\widehat{\sigma} _ {K}^{2}$. This calculation shows that under the assumption of conditional homoskedasticity the CV criterion is similar to the other criteria. It differs under heteroskedasticity, however, which is one of its primary advantages.

**Note (printed slip).** The display begins from the unscaled sum $\mathrm{CV}=\sum _ {i=1}^n(1-h _ {ii})^{-2}\widehat{e} _ i^2$ of (28.5) to obtain $n\widehat{\sigma} _ K^2+2K\sigma^2$, then writes $\simeq\text{Shibata}$; since $\text{Shibata}=\widehat{\sigma} _ K^2(1+2K/n)$, read $\simeq n\cdot\text{Shibata}$ (or divide $\mathrm{CV}$ by $n$ throughout).

**Note (addendum).** Mathematical completion: Making the heuristic chain rigorous (reading $n\cdot\text{Shibata}$ on the final line per the printed-slip note) requires: (1) *Leverage expansion*: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \lt n$ and $\bar{h} _ {K} := \max _ {1 \le i \le n}h _ {ii} \lt 1$. Since $0 \le (1 - h)^{-2} - (1 + 2h) = \frac{h^{2}(3 - 2h)}{(1 - h)^{2}} \le \frac{3\bar{h} _ {K}}{(1 - \bar{h} _ {K})^{2}}h$ for $h \in [0, \bar{h} _ {K}]$, we have $0 \le \sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\widehat{e} _ {i}^{2} - (n\widehat{\sigma} _ {K}^{2} + 2\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2}) \le \frac{3\bar{h} _ {K}}{(1 - \bar{h} _ {K})^{2}}\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2}$, which is $o _ {p}(1)$ for fixed $K$ whenever $\bar{h} _ {K} \xrightarrow{p} 0$ and $\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2} = O _ {p}(1)$. (2) *Asymptotic penalty under general heteroskedasticity vs homoskedasticity*: Assuming i.i.d. $(Y _ {i}, X _ {i})$ with $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$ ($𝔼[X _ {i}e _ {i}] = 0$), $𝑸 _ {XX} := 𝔼[X _ {i}X _ {i}^{\prime}] \gt 0$, and $𝔼\Vert X _ {i}\Vert^{4} \lt \infty, 𝔼[e _ {i}^{4}] \lt \infty$, `Theorem 7.1` gives $(n^{-1}𝑿^{\prime}𝑿)^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$, `Theorem 7.17` (with $r = 2$) gives $\bar{h} _ {K} \xrightarrow{p} 0$, and `Theorem 7.6` gives $n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{e} _ {i}^{2} \xrightarrow{p} \boldsymbol{\Omega} := 𝔼[X _ {i}X _ {i}^{\prime}e _ {i}^{2}]$, so $2\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2} \xrightarrow{p} 2\mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}^{-1}\boldsymbol{\Omega})$—showing that leave-one-out CV automatically estimates the heteroskedasticity-robust Takeuchi/Andrews penalty $2\mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}^{-1}\boldsymbol{\Omega})$ without specifying $𝔼[e _ {i}^{2} \mid X _ {i}]$ (Andrews (1991c, Theorem 1)). Only when conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ holds does $\boldsymbol{\Omega} = \sigma^{2}𝑸 _ {XX}$ collapse $2\mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}^{-1}\boldsymbol{\Omega})$ to $2K\sigma^{2} = 2K\widehat{\sigma} _ {K}^{2} + o _ {p}(1)$.

**Note.** The paragraph following the display justifies the last three steps via the WLLN, conditional homoskedasticity, and plug-in variance estimation. Section 28.10 Many Selection Criteria are Similar. Source passage: Ch_28/Ch_28.md, lines 498-510; proof lines 512-512; manuscript p. 882.

**Note (references).** (1) Andrews, Donald W. K. (1991c): “Asymptotic optimality of generalized $C _ L$, cross-validation, and generalized cross-validation in regression with heteroskedastic errors,” *Journal of Econometrics*, 47, 359-377. · [DOI 10.1016/0304-4076(91)90107-o](https://doi.org/10.1016/0304-4076%2891%2990107-o)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/CrossValidationAsymptotics.lean#L271-L395). Also: [`result_28_10_homoskedastic_approximation_cross_validation_projection`](../../../lean/Hansen_METRICS/Ch28/CrossValidationAsymptotics.lean#L398-L439), [`result_28_10_homoskedastic_approximation_cross_validation`](../../../lean/Hansen_METRICS/Ch28/CrossValidationAsymptotics.lean#L126-L267)
