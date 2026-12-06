[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.16 score and F test equivalence)

**Depends on:** Definition (9.16 score statistic), Definition (9.14 F statistic), Definition (9.10 homoskedastic Wald statistic)

**Regime.** normal regression with linear equality restrictions and constrained least squares estimation

**Delivers.** Monotone relation between the score and F statistics, giving the same rejection rule.

**Statement.**
This is identical to the homoskedastic Wald statistic with $s^{2}$ replaced by $\widetilde{\sigma}^{2}$. We can also write $S$ as a monotonic transformation of the $F$ statistic, as

$$
    S=n \frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right)}{\widetilde{\sigma}^{2}}=n\left(1-\frac{\widehat{\sigma}^{2}}{\widetilde{\sigma}^{2}}\right)=n\left(1-\frac{1}{1+\frac{q}{n-k} F}\right) .
$$

The test "Reject $ℍ _ {0}$ for large values of $S$ " is identical to the test "Reject $ℍ _ {0}$ for large values of $F$ " so they are identical tests. Since for the normal regression model the exact distribution of $F$ is known, it is better to use the $F$ statistic with $F$ p-values.

**Proof.**
We explore the score statistic in the context of the normal regression model and linear hypotheses $r(\beta)=𝑹^{\prime} \beta$. Recall that in the normal regression log-likelihood function is

$$
    \ell _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} .
$$

The constrained MLE under linear hypotheses is constrained least squares

$$
    \begin{aligned}
    \widetilde{\beta} & =\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) \cr
    \widetilde{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} \cr
    \widetilde{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} .
    \end{aligned}
$$

We can calculate that the derivative and Hessian are

$$
    \begin{aligned}
    \frac{\partial}{\partial \beta} \ell _ {n}\left(\widetilde{\beta}, \widetilde{\sigma}^{2}\right) & =\frac{1}{\widetilde{\sigma}^{2}} \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}\right)=\frac{1}{\widetilde{\sigma}^{2}} 𝑿^{\prime} \widetilde{𝒆} \cr
    -\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}\left(\widetilde{\beta}, \widetilde{\sigma}^{2}\right) & =\frac{1}{\widetilde{\sigma}^{2}} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=\frac{1}{\widetilde{\sigma}^{2}} 𝑿^{\prime} 𝑿 .
    \end{aligned}
$$

Since $\widetilde{𝒆}=𝒀-𝑿 \widetilde{\beta}$ we can further calculate that

$$
    \begin{aligned}
    \frac{\partial}{\partial \beta} \ell _ {n}\left(\tilde{\beta}, \widetilde{\sigma}^{2}\right) & =\frac{1}{\widetilde{\sigma}^{2}}\left(𝑿^{\prime} 𝑿\right)\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \tilde{\beta}\right) \cr
    & =\frac{1}{\widetilde{\sigma}^{2}}\left(𝑿^{\prime} 𝑿\right)(\widehat{\beta}-\widetilde{\beta}) \cr
    & =\frac{1}{\widetilde{\sigma}^{2}} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) .
    \end{aligned}
$$

Together we find that

$$
    S=\left(𝑹^{\prime} \widehat{\boldsymbol{\beta}}-𝒄\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\boldsymbol{\beta}}-𝒄\right) / \widetilde{\sigma}^{2} .
$$

**Note (addendum).** Mathematical completion: Assume $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and $\widehat{\sigma}^{2} \gt 0$ (so $\widetilde{\sigma}^{2} \ge \widehat{\sigma}^{2} \gt 0$). From `Result (8.2 closed-form CLS estimator)`, $(𝑹^{\prime}\widehat{\beta} - 𝒄)^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄) = \mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) = n(\widetilde{\sigma}^{2} - \widehat{\sigma}^{2})$, which yields both the uncentered auxiliary-regression identity $S = \frac{\widetilde{𝒆}^{\prime}𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}\widetilde{𝒆}}{\widetilde{\sigma}^{2}} = n R _ {\mathrm{aux}}^{2}$ (regressing $\widetilde{e} _ {i}$ on $X _ {i}$; Engle (1984)) and $S = \psi(F) := \frac{nqF}{n - k + qF}$ via $\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}} = 1 + \frac{q}{n - k}F$. Because $\psi^{\prime}(u) = \frac{nq(n - k)}{(n - k + qu)^{2}} \gt 0$ for all $u \ge 0$, $\psi : [0, \infty) \to [0, n)$ is a strictly increasing bijection with $\lbrace S \gt \psi(c _ {F})\rbrace = \lbrace F \gt c _ {F}\rbrace$ (note $S \lt n$ is bounded in every finite sample!). Moreover, applying $\frac{t}{1 + t} \le \log(1 + t) \le t$ at $t := \frac{q}{n - k}F \ge 0$ yields the deterministic finite-sample ordering $S \le \mathrm{LR} \le W _ {\mathrm{MLE}}^{0}$ where $\mathrm{LR} := n\log(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2})$ (`Result (5.13 normal regression log-likelihood ratio)`) and $W _ {\mathrm{MLE}}^{0} := n\frac{\widetilde{\sigma}^{2} - \widehat{\sigma}^{2}}{\widehat{\sigma}^{2}} = \frac{nq}{n - k}F$ (Berndt and Savin (1977, Theorem 1)). Under `Assumption 7.2`, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝔼[e^{2} \mid X] = \sigma^{2} \gt 0$, and $ℍ _ {0}$, `Theorem 9.6` and `Theorem 6.7` give $S = \frac{qF}{1 - k/n + (q/n)F} = qF + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ (whereas under heteroskedasticity, $S \xrightarrow{d} \sum _ {j=1}^{q}\mu _ {j}Z _ {j}^{2} \neq \chi _ {q}^{2}$).

**Note.** The preceding derivation evaluates the restricted likelihood score and Hessian for the normal linear model. The vector c in the constrained least squares formula is the hypothesized value of the linear restriction. Section 9.16 Score Tests. Source passage: Ch_09/Ch_09.md, lines 596-602; proof lines 555-594; manuscript p. 237.

**Note (references).** (1) Berndt, Ernst R. and N. Eugene Savin (1977): “Conflict among criteria for testing hypotheses in the multivariate linear regression model,” *Econometrica*, 45, 1263-1277. · [DOI 10.2307/1914072](https://doi.org/10.2307/1914072) (2) Engle, Robert F. (1984): “Wald, likelihood ratio, and Lagrange multiplier tests in econometrics,” in Zvi Griliches and Michael D. Intriligator (editors) *Handbook of Econometrics*, Volume 2, 775-826, North Holland. · [DOI 10.1016/s1573-4412(84)02005-5](https://doi.org/10.1016/s1573-4412%2884%2902005-5)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3667-L3872). Also: [`result_9_16_score_f_test_equivalence_lr_order`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3874-L3907)
