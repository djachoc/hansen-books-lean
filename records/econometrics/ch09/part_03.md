[Econometrics: records](../README.md) / [`ch09`](../ch09.md) / part 3 of 4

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

---

### Definition (9.15 Hausman statistic)

**Depends on:** Definition (9.12 minimum distance statistic)

**Statement.**
Hausman (1978) introduced a general idea about how to test a hypothesis $ℍ _ {0}$. If you have two estimators, one which is efficient under $ℍ _ {0}$ but inconsistent under $ℍ _ {1}$, and another which is consistent under $ℍ _ {1}$, then construct a test as a quadratic form in the differences of the estimators. In the case of testing a hypothesis $ℍ _ {0}: r(\beta)=\theta _ {0}$ let $\widehat{\beta} _ {\text {ols }}$ denote the unconstrained least squares estimator and let $\widetilde{\beta} _ {\text {emd }}$ denote the efficient minimum distance estimator which imposes $r(\beta)=\theta _ {0}$. Both estimators are consistent under $ℍ _ {0}$ but $\widetilde{\beta} _ {\text {emd }}$ is asymptotically efficient. Under $ℍ _ {1}, \widehat{\beta} _ {\text {ols }}$ is consistent for $\beta$ but $\widetilde{\beta} _ {\text {emd }}$ is inconsistent. The difference has the asymptotic distribution

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}\right) .
$$

Let $𝑨^{-}$ denote the Moore-Penrose generalized inverse. The Hausman statistic for $ℍ _ {0}$ is

$$
    \begin{aligned}
    H & =\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{\mathop{\mathrm{avar}}\nolimits}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{-}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) \cr
    & =n\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime}\left(\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}\right)^{-}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right).
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Under `Assumption 7.2`, `Assumption 7.3` ($r \in C^{1}$ near $\beta _ {0}$), $𝑽 _ {\beta} \gt 0$, and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0}$, (8.54) gives $\sqrt{n}(\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0}) = (𝑰 _ {k} - 𝑷)Z _ {\beta} + o _ {p}(1)$ and $\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑷Z _ {\beta} + o _ {p}(1)$ where $Z _ {\beta} \sim \mathrm{N}(𝟎, 𝑽 _ {\beta})$ and $𝑷 := 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}$; because $(𝑰 _ {k} - 𝑷)𝑽 _ {\beta}𝑷^{\prime} = 𝟎$, the efficient estimator $\widetilde{\beta} _ {\mathrm{emd}}$ and the discrepancy $\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}$ are asymptotically uncorrelated, yielding Hausman's variance-difference identity $\mathop{\mathrm{avar}}\nolimits(\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})) = 𝑽 _ {\beta} - 𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ (`Result (8.11 asymptotic Hausman Equality)`; Hausman (1978, Lemma 2.1)). Whenever $q \lt k$, this $k \times k$ covariance matrix has rank $q \lt k$ and is singular, necessitating a generalized inverse $𝑨^{-}$.

**Note.** Section 9.15 Hausman Tests. Source passage: Ch_09/Ch_09.md, lines 494-507; manuscript p. 235.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827)

---

### Theorem 9.7

**Depends on:** Definition (9.15 Hausman statistic), Definition (9.9 Wald statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4, Result (A.11 Moore-Penrose generalized inverse of a symmetric idempotent matrix)

**Regime.** i.i.d. regression, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and positive definite contrast covariance under the null; inherited: Assumptions 7.2, 7.3, 7.4

**Delivers.** Quadratic representation and chi-square null limit with q degrees of freedom for the Hausman statistic.

**Statement.**
**Theorem 9.7** For general hypotheses the Hausman test statistic is

$$
    H=n\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) .
$$

Under Assumptions 7.2, 7.3, 7.4, and $ℍ _ {0}: r(\beta)=\theta _ {0} \in ℝ^{q}, H \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.**
The matrix $\widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{1 / 2}$ idempotent so its generalized inverse is itself. (See Section A.11.) It follows that

$$
    \begin{aligned}
    \left(\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}\right)^{-} & =\widehat{𝑽} _ {\beta}^{-1 / 2}\left(\widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{1 / 2}\right)^{-} \widehat{𝑽} _ {\beta}^{-1 / 2} \cr
    & =\widehat{𝑽} _ {\beta}^{-1 / 2} \widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}^{1 / 2} \widehat{𝑽} _ {\beta}^{-1 / 2} \cr
    & =\widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} .
    \end{aligned}
$$

Thus the Hausman statistic is

$$
    H=n\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) .
$$

In the context of linear restrictions, $\widehat{𝑹}=𝑹$ and $𝑹^{\prime} \widetilde{\beta}=\theta _ {0}$ so the statistic takes the form

$$
    H=n\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-\theta _ {0}\right)^{\prime} \widehat{𝑹}\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-\theta _ {0}\right),
$$

which is precisely the Wald statistic. With nonlinear restrictions $W$ and $H$ can differ.

In either case we see that that the asymptotic null distribution of the Hausman statistic $H$ is $\chi _ {q}^{2}$, so the appropriate test is to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $H\gt c$ where $c$ is a critical value taken from the $\chi _ {q}^{2}$ distribution.

**Note (printed slip).** The form for linear restrictions is printed H = n(R′β̂ols − θ₀)′ R̂ (R′V̂βR)⁻¹ (R′β̂ols − θ₀); the R̂ after the first factor does not belong there (the product is not conformable), and without it the expression is the Wald statistic (9.6).

**Note (addendum).** The text takes A⁻ to be the Moore–Penrose inverse and then moves the factors V̂β^(1/2) outside the generalized inverse of V̂β^(1/2) P V̂β^(1/2), with P idempotent; that step produces a generalized inverse (A A⁻ A = A holds) but in general not the Moore–Penrose inverse. The theorem is unaffected: it defines H by the resulting formula, and for linear restrictions the quadratic form is the same for every generalized inverse, because β̂ols − β̃emd lies in the column space of the matrix being inverted.

**Note (addendum).** Mathematical completion (invariance across all generalized inverses and omitted nonlinear proof of $H \xrightarrow{d} \chi _ {q}^{2}$): (1) *Generalized-inverse invariance*: Assume $\widehat{𝑽} _ {\beta} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q \le k$. Let $𝑨 _ {\mathrm{H}} := \widehat{𝑽} _ {\beta}\widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}$ and $𝑮 _ {\mathrm{H}} := \widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}$. Direct multiplication verifies $𝑨 _ {\mathrm{H}}𝑮 _ {\mathrm{H}}𝑨 _ {\mathrm{H}} = 𝑨 _ {\mathrm{H}}$ and $𝑮 _ {\mathrm{H}}𝑨 _ {\mathrm{H}}𝑮 _ {\mathrm{H}} = 𝑮 _ {\mathrm{H}}$ (whereas the Moore–Penrose inverse `Definition (A.6 Moore-Penrose generalized inverse)` is $𝑨 _ {\mathrm{H}}^{+} = \widehat{𝑽} _ {\beta}\widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}^{2}\widehat{𝑹})^{-1}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}^{2}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}$). Crucially, when $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widetilde{\beta} _ {\mathrm{emd}})^{\prime}$ as in (8.48), the Lagrange FOC $\widehat{𝑽} _ {\beta}^{-1}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑹}\widetilde{\lambda}$ implies $\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}} = \widehat{𝑽} _ {\beta}\widehat{𝑹}\widetilde{\lambda} = 𝑨 _ {\mathrm{H}}\widehat{𝑹}\widetilde{\lambda} \in \mathop{\mathrm{col}}\nolimits(𝑨 _ {\mathrm{H}})$, so $H = n(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})^{\prime}𝑨 _ {\mathrm{H}}^{-}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})$ is **identically invariant** across *every* generalized inverse $𝑨 _ {\mathrm{H}}^{-}$ (including $𝑨 _ {\mathrm{H}}^{+}$ and $𝑮 _ {\mathrm{H}}$; Newey and McFadden (1994, Lemma 9.7)) and in fact equals $J^{\ast} = n\widetilde{\lambda}^{\prime}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹}\widetilde{\lambda}$ identically! (2) *Complete nonlinear proof of* $H \xrightarrow{d} \chi _ {q}^{2}$: Assume `Assumption 7.2`, `Assumption 7.3` with $r$ continuous on $ℝ^{k}$ and $C^{1}$ near $\beta _ {0}$, full $k \times k$ positive definiteness $𝑽 _ {\beta} \gt 0$ (strengthening `Assumption 7.4` so $\widetilde{\beta} _ {\mathrm{emd}}$ is well-defined w.p.a. 1), $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0}$. Whether $\widehat{𝑹}$ is evaluated at $\widehat{\beta} _ {\mathrm{ols}}$ or $\widetilde{\beta} _ {\mathrm{emd}}$, `Theorem 9.4` gives $\widehat{𝑹} \xrightarrow{p} 𝑹$ and $\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta _ {0}) + o _ {p}(1)$, so $\widehat{𝑹}^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta _ {0}) + o _ {p}(1) \xrightarrow{d} Z _ {\theta} \sim \mathrm{N}(𝟎, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$ (and if $𝑨 _ {\mathrm{H}}^{+}$ is used with $\widehat{𝑹}(\widehat{\beta} _ {\mathrm{ols}})$, $H _ {\mathrm{MP}} = H + o _ {p}(1)$ as well); by `Theorem 6.7` and item 5 of `Theorem 5.3`, $H = W + o _ {p}(1) = J^{\ast} + o _ {p}(1) \xrightarrow{d} Z _ {\theta}^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}Z _ {\theta} \sim \chi _ {q}^{2}$ (Hausman (1978, Theorem 2.1); Newey and McFadden (1994, Theorem 9.2)).

**Note.** The paragraphs preceding the box simplify the inverse weight, specialize to linear restrictions and state the null limit. Section 9.15 Hausman Tests. Source passage: Ch_09/Ch_09.md, lines 535-541; proof lines 509-533; manuscript p. 236.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3503-L3609). Also: [`theorem_9_7_hausman_eq_md`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3611-L3663), [`theorem_9_7`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3287-L3500)

---

### Definition (9.16 score statistic)

**Depends on:** Definition (9.1 point hypothesis)

**Statement.**
Given the log likelihood function $\ell _ {n}\left(\beta, \sigma^{2}\right)$, a restriction $ℍ _ {0}: r(\beta)=\theta _ {0}$, and restricted estimators $\widetilde{\beta}$ and $\widetilde{\sigma}^{2}$, the **score statistic** for $ℍ _ {0}$ is defined as

$$
    S=\left(\frac{\partial}{\partial \beta} \ell _ {n}\left(\tilde{\beta}, \tilde{\sigma}^{2}\right)\right)^{\prime}\left(-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}\left(\tilde{\beta}, \tilde{\sigma}^{2}\right)\right)^{-1}\left(\frac{\partial}{\partial \beta} \ell _ {n}\left(\tilde{\beta}, \tilde{\sigma}^{2}\right)\right) .
$$

The idea is that if the restriction is true then the restricted estimators should be close to the maximum of the log-likelihood where the derivative is zero. However if the restriction is false then the restricted estimators should be distant from the maximum and the derivative should be large. Hence small values of $S$ are expected under $ℍ _ {0}$ and large values under $ℍ _ {1}$. Tests of $ℍ _ {0}$ reject for large values of $S$.

**Note (addendum).** Mathematical completion: In the full parameter vector $\psi = (\beta^{\prime}, \sigma^{2})^{\prime} \in ℝ^{k} \times (0, \infty)$ of `Definition (5.5 normal regression model)`, the restricted MLE $(\widetilde{\beta}, \widetilde{\sigma}^{2})$ solves $\frac{\partial}{\partial\sigma^{2}}\ell _ {n}(\widetilde{\beta}, \widetilde{\sigma}^{2}) = -\frac{n}{2\widetilde{\sigma}^{2}} + \frac{1}{2\widetilde{\sigma}^{4}}\sum _ {i=1}^{n}\widetilde{e} _ {i}^{2} = 0$, so the full score vector is $(\frac{\partial}{\partial\beta^{\prime}}\ell _ {n}(\widetilde{\beta}, \widetilde{\sigma}^{2}), 0)^{\prime}$. Although the *observed* cross-Hessian $-\frac{\partial^{2}\ell _ {n}}{\partial\beta\partial\sigma^{2}}(\widetilde{\beta}, \widetilde{\sigma}^{2}) = \widetilde{\sigma}^{-4}𝑿^{\prime}\widetilde{𝒆}$ is nonzero whenever $\widetilde{\beta} \neq \widehat{\beta}$, the *expected* Fisher information matrix $ℐ _ {n}(\beta, \sigma^{2}) = \mathop{\mathrm{diag}}\nolimits(\sigma^{-2}𝑿^{\prime}𝑿,\thinspace \frac{n}{2\sigma^{4}})$ is block-diagonal (`Result (5.14 normal regression information matrix)`), whose $(\beta, \beta)$ block coincides with $-\frac{\partial^{2}\ell _ {n}}{\partial\beta\partial\beta^{\prime}}(\widetilde{\beta}, \widetilde{\sigma}^{2}) = \widetilde{\sigma}^{-2}𝑿^{\prime}𝑿$; hence $S$ equals the exact full-parameter Rao (1948) / Lagrange multiplier score statistic evaluated with expected information. In general likelihood models where nuisance parameters $\eta$ are not information-orthogonal to $\beta$ ($ℐ _ {\beta\eta} \neq 𝟎$), replacing $-\frac{\partial^{2}\ell _ {n}}{\partial\beta\partial\beta^{\prime}}$ by the Schur complement $ℐ _ {\beta\beta} - ℐ _ {\beta\eta}ℐ _ {\eta\eta}^{-1}ℐ _ {\eta\beta}$ is mandatory to preserve a $\chi _ {q}^{2}$ limit (Neyman (1959, Theorem 1); Newey and McFadden (1994, Theorem 9.2)).

**Note.** Section 9.16 Score Tests. Source passage: Ch_09/Ch_09.md, lines 547-553; manuscript p. 236.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Neyman, Jerzy (1959): “Optimal asymptotic tests of composite statistical hypotheses,” in Ulf Grenander (editor) *Probability and Statistics: The Harald Cramér Volume*, 213-234, Almqvist & Wiksell and Wiley. · No DOI, ISBN or JSTOR identifier found. (3) Rao, C. Radhakrishna (1948): “Large sample tests of statistical hypotheses concerning several parameters with applications to problems of estimation,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 44, 50-57. · [DOI 10.1017/s0305004100023987](https://doi.org/10.1017/s0305004100023987)

---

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

---

### Result (9.17 invariance of minimum distance tests)

**Depends on:** Definition (9.12 minimum distance statistic), Example (9.17 powers of the mean), Example (9.17 ratio of coefficients)

**Regime.** deterministic comparison of algebraic formulations of the same restriction in minimum distance testing

**Delivers.** Invariance to algebraic reformulation of the null restriction.

**Statement.**
A simple solution is to use the minimum distance statistic $J$ which equals $W$ with $r=1$ in the first example, and $\left\vert T _ {2}\right\vert$ in the second example. The minimum distance statistic is invariant to the algebraic formulation of the null hypothesis so is immune to this problem. Whenever possible, the Wald statistic should not be used to test nonlinear hypotheses.

**Proof.** Not proved in source.

**Note (printed slip).** The text says the minimum distance statistic “equals W with r = 1 in the first example”; the first example indexes the hypothesis by s, so read s = 1 (the statistic W₁).

**Note (printed slip).** The text says the minimum distance statistic equals “&#124;T₂&#124; in the second example”; with one linear restriction it equals the Wald statistic T₂², which gives the same test as &#124;T₂&#124; (T₂² > 3.84 exactly when &#124;T₂&#124; > 1.96).

**Note (addendum).** Mathematical completion (omitted proof of reparameterization invariance and exact calculation on the Section 9.17 examples): (1) *General invariance proof*: Let $r _ {1} : B \to ℝ^{q _ {1}}$ and $r _ {2} : B \to ℝ^{q _ {2}}$ be any two (possibly nonlinear and even differently dimensioned) constraint mappings that specify the **identical null subset** $B _ {0} = \lbrace\beta \in B : r _ {1}(\beta) = \theta _ {1,0}\rbrace = \lbrace\beta \in B : r _ {2}(\beta) = \theta _ {2,0}\rbrace \subseteq B$. Because the minimum distance criterion $J(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑾}(\widehat{\beta} - \beta)$ in (9.8) depends on $ℍ _ {0}$ exclusively through the feasible set $B _ {0}$ and never differentiates $r _ {1}$ or $r _ {2}$, $\inf _ {\beta \in B : r _ {1}(\beta) = \theta _ {1,0}} J(\beta) = \inf _ {\beta \in B _ {0}} J(\beta) = \inf _ {\beta \in B : r _ {2}(\beta) = \theta _ {2,0}} J(\beta)$ holds identically for every dataset and every weight matrix $\widehat{𝑾}$ (the same set-only invariance holds for $J^{0}$ and $F$; Dagenais and Dufour (1991)). (2) *Verification on the two Section 9.17 examples*: In `Example (9.17 powers of the mean)` ($\widehat{\sigma}^{2} \gt 0$), for any odd integer $s \ge 1$ on $B = ℝ$—or for *any* integer $s \ge 1$ on the positive domain $B = (0, \infty)$—we have $B _ {0} = \lbrace\beta \in B : \beta^{s} = 1\rbrace = \lbrace1\rbrace$, so $\widetilde{\beta} _ {\mathrm{emd}} = 1$ and $J^{\ast} = n(\widehat{\beta} - 1)^{2}/\widehat{\sigma}^{2} = W _ {1}$ identically (note a subtle algebraic caveat for *even* $s$ on $B = ℝ$: $\lbrace\beta \in ℝ : \beta^{s} = 1\rbrace = \lbrace-1, 1\rbrace$ strictly enlarges ${\lbrace1\rbrace}$, giving $J^{\ast} = n\min((\widehat{\beta} - 1)^{2}, (\widehat{\beta} + 1)^{2})/\widehat{\sigma}^{2}$, which equals $W _ {1}$ iff $\widehat{\beta} \ge 0$, an event of probability $1 - \Phi(-\sqrt{n}/\sigma) \to 1$ under $\beta = 1$). In `Example (9.17 ratio of coefficients)` ($\widehat{𝑽} _ {\widehat{\beta}} \gt 0$), on the domain $B = \lbrace\beta \in ℝ^{3} : \beta _ {2} \neq 0\rbrace$ where $\beta _ {1}/\beta _ {2}$ is defined, $B _ {0} = \lbrace\beta \in B : \beta _ {1}/\beta _ {2} = \theta _ {0}\rbrace = \lbrace\beta \in B : \beta _ {1} - \theta _ {0}\beta _ {2} = 0\rbrace$ is dense in the closed hyperplane $\overline{B} _ {0} = \lbrace\beta \in ℝ^{3} : 𝑹 _ {2}^{\prime}\beta = 0\rbrace$; by continuity of $\beta \mapsto J^{\ast}(\beta)$ and `Result (9.12 linear minimum distance and Wald equality)`, $\inf _ {\beta \in B _ {0}} J^{\ast}(\beta) = \min _ {\beta \in \overline{B} _ {0}} J^{\ast}(\beta) = T _ {2}^{2}$.

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 737-737; manuscript p. 241.

**Note (references).** (1) Dagenais, Marcel G. and Jean-Marie Dufour (1991): “Invariance, nonlinear models, and asymptotic tests,” *Econometrica*, 59, 1601-1615. · [DOI 10.2307/2938281](https://doi.org/10.2307/2938281)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L3911-L3925)

---

### Definition (9.18 exact sampling distribution)

**Depends on:** none

**Statement.**
Recall, our data consist of observations $\left(Y _ {i}, X _ {i}\right)$ which are random draws from a population distribution $F$. Let $\theta$ be a parameter and let $T=T\left(\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {n}, X _ {n}\right), \theta\right)$ be a statistic of interest, for example an estimator $\widehat{\theta}$ or a t-statistic $(\widehat{\theta}-\theta) / s(\widehat{\theta})$. The exact distribution of $T$ is

$$
    G(u, F)=ℙ[T \leq u \mid F] .
$$

While the asymptotic distribution of $T$ might be known, the exact (finite sample) distribution $G$ is generally unknown.

Monte Carlo simulation uses numerical simulation to compute $G(u, F)$ for selected choices of $F$. This is useful to investigate the performance of the statistic $T$ in reasonable situations and sample sizes. The basic idea is that for any given $F$ the distribution function $G(u, F)$ can be calculated numerically through simulation. The name **Monte Carlo** derives from the Mediterranean gambling resort where games of chance are played.

**Note (addendum).** Mathematical completion: Formally, for a fixed sample size $n \ge 1$ and population distribution $F$ on $(ℝ \times ℝ^{k}, ℬ(ℝ \times ℝ^{k}))$ with implied parameter $\theta = \theta(F)$, if $T(\cdot, \theta(F))$ is Borel measurable and $F^{\otimes n}$-almost surely finite, $u \mapsto G(u, F) := F^{\otimes n}(\lbrace z \in (ℝ \times ℝ^{k})^{n} : T(z, \theta(F)) \le u\rbrace)$ is the exact finite-sample pushforward CDF of $T$ under $F^{\otimes n}$ (`hansen_2022_probabilitystatistics :: Definition (6.8 sampling distribution)`).

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 745-753; manuscript p. 241.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Procedure (9.18 Monte Carlo simulation)

**Depends on:** Definition (9.18 exact sampling distribution)

**Statement.**
The method of Monte Carlo is simple to describe. The researcher chooses $F$ (the distribution of the pseudo data) and the sample size $n$. A "true" value of $\theta$ is implied by this choice, or equivalently the value $\theta$ is selected directly by the researcher which implies restrictions on $F$.

Then the following experiment is conducted by computer simulation:

1. $n$ independent random pairs $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right), i=1, \ldots, n$, are drawn from the distribution $F$ using the computer's random number generator.
2. The statistic $T=T\left(\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right), \theta\right)$ is calculated on this pseudo data.

For step 1, computer packages have built-in random number procedures including $\mathrm{U}[0,1]$ and $\mathrm{N}(0,1)$. From these most random variables can be constructed. (For example, a chi-square can be generated by sums of squares of normals.)

For step 2, it is important that the statistic be evaluated at the "true" value of $\theta$ corresponding to the choice of $F$.

The above experiment creates one random draw $T$ from the distribution $G(u, F)$. This is one observation from an unknown distribution. Clearly, from one observation very little can be said. So the researcher repeats the experiment $B$ times where $B$ is a large number. Typically, we set $B \geq 1000$. We will discuss this choice later.

**Proof.**
Notationally, let the $b^{t h}$ experiment result in the draw $T _ {b}, b=1, \ldots, B$. These results are stored. After all $B$ experiments have been calculated these results constitute a random sample of size $B$ from the distribution of $G(u, F)=ℙ\left[T _ {b} \leq u\right]=ℙ[T \leq u \mid F]$.

From a random sample we can estimate any feature of interest using (typically) a method of moments estimator. We now describe some specific examples.

**Note (addendum).** Mathematical completion: Modeling the $B$ independent replications on the product space $\bigotimes _ {b=1}^{B}((ℝ \times ℝ^{k})^{n}, ℬ^{\otimes n}, F^{\otimes n})$, the draws $T _ {1}, \dots, T _ {B}$ are i.i.d. with exact CDF $G(\cdot, F)$, so the simulated empirical CDF $\widehat{G} _ {B}(u) := \frac{1}{B}\sum _ {b=1}^{B}\mathbb{1}\lbrace T _ {b} \le u\rbrace$ satisfies $\sup _ {u \in ℝ}\vert\widehat{G} _ {B}(u) - G(u, F)\vert \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ as $B \to \infty$ (`hansen_2022_probabilitystatistics :: Result (11.12 pointwise EDF consistency)`) and the non-asymptotic Dvoretzky–Kiefer–Wolfowitz–Massart bound $ℙ[\sup _ {u \in ℝ}\vert\widehat{G} _ {B}(u) - G(u, F)\vert \gt \epsilon] \le 2e^{-2B\epsilon^{2}}$ for all $B \ge 1, \epsilon \gt 0$ (Massart (1990, Theorem 1), modulo negligible floating-point and pseudo-random generator period approximations). Note that letting $B \to \infty$ eliminates Monte Carlo noise $O _ {p}(B^{-1/2})$ at the single chosen pair $(n, F)$, not finite-sample error $G(u, F) - G _ {\infty}(u)$ or worst-case variation across $F \in 𝒫 _ {0}$.

**Note.** Immediately after the two steps, Hansen identifies the independent repetitions as a random sample from the target distribution. Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 755-766; proof lines 768-770; manuscript p. 241-242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746)

---

### Definition (9.18 number of replications)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
As discussed above the researcher must select the number of experiments $B$. Often this is called the number of **replications**.

**Note (addendum).** Mathematical completion: To guarantee that a simulated rejection probability $\widehat{P}$ estimates $p = G\text{-tail} \in (0, 1)$ within margin of error $\pm \epsilon$ at asymptotic confidence level $1 - \gamma$, `Result (9.18 precision of simulated rejection probabilities)` requires $B \ge \lceil \Phi^{-1}(1 - \gamma/2)^{2}p(1 - p)/\epsilon^{2} \rceil$ replications (for example, at $p = 0.05$ and $1 - \gamma = 0.95$, achieving $\epsilon = 0.005$ requires $B \ge \lceil \Phi^{-1}(0.975)^{2}(0.0475)/0.005^{2} \rceil = 7{,}299$ (with $\Phi^{-1}(0.975) = 1.95996\ldots$; the rounded value ${1.96}$ gives $\lceil 7{,}299.04 \rceil = 7{,}300$), motivating $B \ge 10{,}000$).

**Note.** The rest of the paragraph relates precision to the simulation cost and suggests 10,000 replications when feasible. Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 794-794; manuscript p. 242.

---

### Result (9.18 precision of simulated rejection probabilities)

**Depends on:** Example (9.18 simulated test size), Definition (9.18 number of replications)

**Regime.** Independent identically distributed simulation replications with Bernoulli rejection indicators.

**Delivers.** Unbiasedness and standard error of the simulated rejection probability.

**Statement.**
In particular, it is simple to make inferences about rejection probabilities from statistical tests, such as the percentage estimate reported in (9.15).
The random variable $\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace$ is i.i.d. Bernoulli, equalling 1 with probability $p=𝔼\left[\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace\right]$.
The average (9.15) is therefore an unbiased estimator of $p$ with standard error $s(\widehat{p})=\sqrt{p(1-p) / B}$. As $p$ is unknown, this may be approximated by replacing $p$ with $\widehat{p}$ or with an hypothesized value.

**Referenced equations:**

$$
    \widehat{P}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace, \qquad (9.15)
$$

**Proof.**
The random variable $\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace$ is i.i.d. Bernoulli, equalling 1 with probability $p=𝔼\left[\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace\right]$.

**Note (printed slip).** The simulated rejection frequency is written P̂ in (9.15) and p̂ in the standard-error formulas; both denote the same average.

**Note (addendum).** Mathematical completion: Across independent Monte Carlo replications $b = 1, \dots, B$, the indicators $I _ {b} := \mathbb{1}\lbrace T _ {b} \ge 1.96\rbrace \in \lbrace0, 1\rbrace$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ with $p = ℙ _ {F}[T _ {b} \ge 1.96] \in [0, 1]$, so $B\widehat{P} = \sum _ {b=1}^{B}I _ {b} \sim \mathop{\mathrm{Binomial}}\nolimits(B, p)$ (`hansen_2022_probabilitystatistics :: Result (3.4 binomial moments)`). Linearity of expectation and independence give $𝔼[\widehat{P}] = p$ and $\mathop{\mathrm{var}}\nolimits[\widehat{P}] = \frac{p(1 - p)}{B} \le \frac{1}{4B}$ (since $p(1 - p) \le 1/4$ on $[0, 1]$), with $\text{finite-}B$ Hoeffding concentration $ℙ[\vert\widehat{P} - p\vert \ge \epsilon] \le 2e^{-2B\epsilon^{2}}$ for all ${\epsilon \gt 0}$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.8), applied to $I _ {b}$ and to $1 - I _ {b}$, adding the two one-sided tails). When $0 \lt p \lt 1$, as $B \to \infty$, $\sqrt{B}(\widehat{P} - p) \xrightarrow{d} \mathrm{N}(0, p(1 - p))$ (`hansen_2022_probabilitystatistics :: Theorem 11.5`) and $\widehat{P}(1 - \widehat{P}) \xrightarrow{p} p(1 - p) \gt 0$, so $(\widehat{P} - p)/\sqrt{\widehat{P}(1 - \widehat{P})/B} \xrightarrow{d} \mathrm{N}(0, 1)$ (whereas on the $\text{finite-}B$ boundary event $\lbrace\widehat{P} \in \lbrace0, 1\rbrace\rbrace$ the plug-in standard error vanishes, which replacing $p$ by a hypothesized $p _ {0} \in (0, 1)$ avoids).

**Note.** The middle sentence of the passage identifies the independent Bernoulli indicators whose average is (9.15). Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 797-799; proof lines 798-798; manuscript p. 242.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L338-L411)

---

### Definition (9.19 test statistic inversion)

**Depends on:** Definition (9.2 acceptance and rejection regions), Definition (9.2 absolute t-statistic)

**Statement.**
There is a close relationship between hypothesis tests and confidence intervals. We observed in Section 7.13 that the standard 95\% asymptotic confidence interval for a parameter $\theta$ is

$$
    \widehat{C}=[\widehat{\theta}-1.96 \times s(\widehat{\theta}), \quad \widehat{\theta}+1.96 \times s(\widehat{\theta})]=\lbrace\theta:\vert T(\theta)\vert \leq 1.96\rbrace . \qquad (9.16)
$$

That is, we can describe $\widehat{C}$ as "The point estimate plus or minus 2 standard errors" or "The set of parameter values not rejected by a two-sided t-test." The second definition, known as **test statistic inversion**, is a general method for finding confidence intervals, and typically produces confidence intervals with excellent properties.

Given a test statistic $T(\theta)$ and critical value $c$, the acceptance region "Accept if $T(\theta) \leq c$ " is identical to the confidence interval $\widehat{C}=\lbrace\theta: T(\theta) \leq c\rbrace$.

**Note (addendum).** Mathematical completion: For a general parameterized test statistic $\theta \mapsto T(\theta)$ on $\Theta \subseteq ℝ^{q}$, the inverted set $\widehat{C} = \lbrace\theta \in \Theta : T(\theta) \le c\rbrace$ is a **confidence set** (`Definition (7.13 set estimator)`, `hansen_2022_probabilitystatistics :: Definition (14.8 test inversion)`) that is an interval as in (9.16) when $T(\theta) = \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta})$ has $\theta$-free denominator $s(\widehat{\theta}) \gt 0$, a compact ellipsoid when $T(\theta) = W(\theta)$ is a linear Wald statistic with $\widehat{𝑽} _ {\widehat{\theta}} \gt 0$, and potentially disconnected, unbounded, all of $\Theta$, or empty when the denominator or Jacobian varies with $\theta$ (`Example (9.19 confidence set for a ratio)`); indeed, whenever the denominator of a ratio parameter can be arbitrarily close to zero across $𝒫$, *every* confidence set with uniform coverage $1 - \alpha \gt 0$ must have infinite Lebesgue measure with positive probability (Gleser and Hwang (1987, Theorem 1); Dufour (1997, Theorem 3.1)).

**Note.** Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 811-819; manuscript p. 243.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Gleser, Leon Jay and Jiunn Tzon Hwang (1987): “The nonexistence of 100(1 − α)% confidence sets of finite expected diameter in errors-in-variables and related models,” *The Annals of Statistics*, 15, 1351-1362. · [DOI 10.1214/aos/1176350597](https://doi.org/10.1214/aos/1176350597) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

[Previous part](part_02.md) · [Next part](part_04.md)
