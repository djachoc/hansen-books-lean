[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.6

**Depends on:** Definition (9.14 F statistic), Result (9.13 linear homoskedastic test equality), Theorem 9.3, Assumption 7.2

**Regime.** i.i.d. regression, linear restrictions, finite fourth moments, positive definite regressor second moment and constant positive conditional error variance under the null; inherited: Assumption 7.2

**Delivers.** Exact equality F = W⁰/q and a scaled chi-square null limit with q degrees of freedom.

**Statement.**
**Theorem 9.6** For tests of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0} \in ℝ^{q}$, the F statistic equals $F=W^{0} / q$ where $W^{0}$ is the homoskedastic Wald statistic. Thus under 7.2, $𝔼\left[e^{2} \mid X\right]=\sigma^{2}\gt0$, and $ℍ _ {0}: \theta=\theta _ {0}$, then $F \xrightarrow[d]{ } \chi _ {q}^{2} / q$.

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

**Proof.**
This shows that $F$ is a criterion-based statistic. Using (8.21) we can also write $F=J^{0} / q$, so the $F$ statistic is identical to the homoskedastic minimum distance statistic divided by the number of restrictions $q$.

As we discussed in the previous section, in the special case of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}, J^{0}=$ $W^{0}$. It follows that in this case $F=W^{0} / q$. Thus for linear restrictions the $F$ statistic equals the homoskedastic Wald statistic divided by $q$. It follows that they are equivalent tests for $ℍ _ {0}$ against $ℍ _ {1}$.

**Note (addendum).** Mathematical completion (omitted rank condition $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, exact normal distribution, and heteroskedastic failure): The statement omits **$\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (`Assumption 7.3`)** (and prints "under 7.2" for `Assumption 7.2`): if $\mathop{\mathrm{rank}}\nolimits(𝑹) = r _ {0} \lt q$ with a consistent restriction $𝑹^{\prime}\beta = \theta _ {0}$, $(𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹)^{-1}$ in $W^{0}$ does not exist while $[\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}})]/(qs^{2}) \xrightarrow{d} \chi _ {r _ {0}}^{2}/q \neq \chi _ {q}^{2}/q$. For $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and $s^{2} \gt 0$, `Theorem 3.1` ($𝑿^{\prime}\widehat{𝒆} = 𝟎$) decomposes $\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}}) = (\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(𝑿^{\prime}𝑿)(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}) = s^{2}J^{0}$, and `Result (9.13 linear homoskedastic test equality)` gives $J^{0} = W^{0}$, establishing $F = W^{0}/q$ in every finite sample. Under `Assumption 7.2`, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$, and $ℍ _ {0} : 𝑹^{\prime}\beta = \theta _ {0}$, `Theorem 9.3` and `Theorem 6.7` yield $F = W^{0}/q \xrightarrow{d} \chi _ {q}^{2}/q$ (moreover, under nonlinear restrictions satisfying `Theorem 9.5`, $F = J^{0}/q = W^{0}/q + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}/q$, and in the exact normal linear regression model of `Definition (5.5 normal regression model)` under linear $ℍ _ {0}$, $F \sim F _ {q,n-k}$ in finite samples, extending `Theorem 5.13`). Crucially, under conditional heteroskedasticity ($\Omega \neq \sigma^{2}𝑸 _ {XX}$), the residual-sum-of-squares statistic (9.13) satisfies $qF = W^{0} \xrightarrow{d} \sum _ {j=1}^{q}\mu _ {j}Z _ {j}^{2} \neq \chi _ {q}^{2}$ and does **not** equal the heteroskedasticity-robust $W/q$ of `Definition (9.9 F version of Wald statistic)`.

**Note.** The two paragraphs before the box express F in terms of the homoskedastic minimum distance statistic and invoke the equality for linear restrictions. Section 9.14 F Tests. Source passage: Ch_09/Ch_09.md, lines 482-482; proof lines 478-480; manuscript p. 235.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2280-L2638)
