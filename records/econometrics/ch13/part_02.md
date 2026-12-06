[Econometrics: records](../README.md) / [`ch13`](../ch13.md) / part 2 of 6

### Theorem 13.6

**Depends on:** Theorem 13.2, Theorem 13.4, Definition (13.8 efficient GMM estimator), Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2, inherited: Assumption 12.2

**Delivers.** Asymptotic efficiency of the 2SLS estimator as an efficient GMM estimator under conditional homoskedasticity.

**Statement.**
**Theorem 13.6** Under Assumption 12.2 and $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}, \widehat{\beta} _ {2 \text { sls }}$ is efficient GMM.

**Proof.**
To answer this question recall that 2SLS is GMM given the weight matrix $\widehat{𝑾}=\left(𝒁^{\prime} 𝒁\right)^{-1}$ or equivalently $\widehat{𝑾}=\left(n^{-1} 𝒁^{\prime} 𝒁\right)^{-1}$ since scaling doesn't matter. Since $\widehat{𝑾} \xrightarrow[p]{ }\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$ this is asymptotically equivalent to the weight matrix $𝑾=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$. In contrast, the efficient weight matrix takes the form $\left(𝔼\left[Z Z^{\prime} e^{2}\right]\right)^{-1}$. Now suppose that the structural equation error $e$ is conditionally homoskedastic in the sense that $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}$. Then the efficient weight matrix equals $𝑾=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} \sigma^{-2}$ or equivalently $𝑾=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$ since scaling doesn't matter. The latter weight matrix is the same as the 2SLS asymptotic weight matrix. This shows that the 2SLS weight matrix is the efficient weight matrix under conditional homoskedasticity.

**Note (addendum).** Mathematical completion: Under `Assumption 12.2` and conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2}$ a.s., the Law of Iterated Expectations (`Theorem 2.1`) and the Conditioning Theorem (`Theorem 2.3`) give $\Omega = 𝔼[ZZ^{\prime}𝔼[e^{2} \mid Z]] = \sigma^{2}𝔼[ZZ^{\prime}]$; since ${\Omega \gt 0}$ (`Assumption 12.2`) and $𝔼[ZZ^{\prime}] \gt 0$ (`Assumption 12.1`), this automatically forces $\sigma^{2} \gt 0$. By `Theorem 6.2`, $n^{-1}𝒁^{\prime}𝒁 \xrightarrow{p} 𝔼[ZZ^{\prime}] \gt 0$, so $ℙ(\det(𝒁^{\prime}𝒁) \gt 0) \to 1$; on this event `Theorem 13.2` identifies $\widehat{\beta} _ {2\mathrm{sls}}$ with linear GMM using $\widehat{𝑾} = (𝒁^{\prime}𝒁)^{-1}$, and rescaling by $c _ {n} = n \gt 0$ gives $n\widehat{𝑾} = (n^{-1}𝒁^{\prime}𝒁)^{-1} \xrightarrow{p} (𝔼[ZZ^{\prime}])^{-1} = \sigma^{2}\Omega^{-1} \gt 0$ (`Theorem 6.6`). By `Theorem 13.3` and `Theorem 13.4`, $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) \xrightarrow{d} \mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}) = \mathrm{N}(0, \sigma^{2}(𝑸^{\prime}(𝔼[ZZ^{\prime}])^{-1}𝑸)^{-1})$, achieving the `Theorem 13.5` bound for the fixed instrument vector $Z$ (efficiency over *all* nonlinear functions of $Z$ under $𝔼[e \mid Z] = 0$ additionally requires linear conditional expectation $𝔼[X \mid Z] = \Gamma^{\prime}Z$; Newey and McFadden (1994, Section 5.4)).

**Note.** Section 13.9 shows immediately before the theorem that under $𝔼[e^{2} \mid Z] = \sigma^{2}$ the probability limit of the scaled 2SLS weight matrix $(n^{-1}𝒁^{\prime}𝒁)^{-1}$ matches $\Omega^{-1}$ up to the scalar factor $\sigma^{-2}$. Section 13.9 Efficient GMM versus 2SLS. Source passage: Ch_13/Ch_13.md, lines 259-259; proof lines 257-257; manuscript p. 420.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L1284-L1357)

---

### Definition (13.10 two-step GMM and weight matrix estimators)

**Depends on:** Definition 13.1, Definition (13.6 one-step GMM estimator), Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Statement.**
To construct the efficient GMM estimator we need a consistent estimator $\widehat{𝑾}$ of $𝑾 _ {0}=\Omega^{-1}$. The convention is to form an estimator $\widehat{\Omega}$ of $\Omega$ and then set $\widehat{𝑾}=\widehat{\Omega}^{-1}$.

The **two-step GMM estimator** proceeds by using a one-step consistent estimator of $\beta$ to construct the weight matrix estimator $\widehat{𝑾}$. In the linear model the natural one-step estimator for $\beta$ is 2SLS. Set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}}, \widetilde{g} _ {i}=g _ {i}(\widetilde{\beta})=Z _ {i} \widetilde{e} _ {i}$, and $\bar{g} _ {n}=n^{-1} \sum _ {i=1}^{n} \widetilde{g} _ {i}$. Two moment estimators of $\Omega$ are

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \tilde{g} _ {i} \tilde{g} _ {i}^{\prime} \qquad (13.8)
$$

and

$$
    \widehat{\Omega}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)^{\prime} . \qquad (13.9)
$$

The estimator (13.8) is an uncentered covariance matrix estimator while the estimator (13.9) is a centered version. Either is consistent when $𝔼[Z e]=0$ which holds under correct specification. However under misspecification we may have $𝔼[Z e] \neq 0$. In the latter context $\widehat{\Omega}^{\ast}$ remains an estimator of $\mathop{\mathrm{var}}\nolimits[Z e]$ while $\widehat{\Omega}$ is an estimator of $𝔼\left[Z Z^{\prime} e^{2}\right]$. In this sense $\widehat{\Omega}^{\ast}$ is a robust variance estimator. For some testing problems it turns out to be preferable to use a covariance matrix estimator which is robust to the alternative hypothesis. For these reasons estimator (13.9) is generally preferred. The uncentered estimator (13.8) is more commonly seen in practice since it is the default choice by most packages. It is also worth observing that when the model is just identified then $\bar{g} _ {n}=0$ so the two are algebraically identical. The choice of weight matrix may also impact covariance matrix estimation as discussed in Section 13.12.

Given the choice of covariance matrix estimator we set $\widehat{𝑾}=\widehat{\Omega}^{-1}$ or $\widehat{𝑾}=\widehat{\Omega}^{\ast-1}$. Given this weight matrix we construct the **two-step GMM estimator** as (13.6) using the weight matrix $\widehat{𝑾}$.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) . \qquad (13.6)
$$

**Note (addendum).** Mathematical completion: In the narrative preceding (13.8), $\widetilde{\beta}$ denotes the preliminary consistent estimator (such as $\widehat{\beta} _ {2\mathrm{sls}}$). Algebraically, $\widehat{\Omega}^{\ast} = \widehat{\Omega} - \bar{g} _ {n}\bar{g} _ {n}^{\prime} \ge 0$ satisfies the exact finite-sample Loewner ordering $0 \le \widehat{\Omega}^{\ast} \le \widehat{\Omega}$ (with equality iff $\bar{g} _ {n} = 0$, as holds w.p.a. 1 when $\ell = k$); nonsingularity $\widehat{\Omega} \gt 0$ requires $n \ge \ell$, while $\widehat{\Omega}^{\ast} \gt 0$ requires $n \ge \ell + 1$ since $\sum _ {i=1}^{n}(\widetilde{g} _ {i} - \bar{g} _ {n}) = 0$ constrains the span of the $n$ centered summands. Under correct specification $𝔼[Z e] = 0$ and $\widetilde{\beta} - \beta = O _ {p}(n^{-1/2})$, $\bar{g} _ {n} = O _ {p}(n^{-1/2})$ makes $\widehat{\Omega} - \widehat{\Omega}^{\ast} = \bar{g} _ {n}\bar{g} _ {n}^{\prime} = O _ {p}(n^{-1}) = o _ {p}(1)$, leaving first-order null asymptotics unchanged; however, under fixed or local misspecification $𝔼[Ze] = \mu _ {g} \ne 0$, uncentered $\widehat{\Omega} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[Ze] + \mu _ {g}\mu _ {g}^{\prime} \gt \mathop{\mathrm{var}}\nolimits[Ze]$ inflates the covariance estimate along $\mu _ {g}$ and strictly reduces the power of overidentification tests relative to centered $\widehat{\Omega}^{\ast} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[Ze]$ (Hall (2000, Theorem 1); Hall (2000, Theorem 2)).

**Note.** Section 13.10 Estimation of the Efficient Weight Matrix. Source passage: Ch_13/Ch_13.md, lines 265-281; manuscript p. 420-421.

**Note (references).** (1) Hall, Alastair R. (2000): “Covariance matrix estimation and the power of the overidentifying restrictions test,” *Econometrica*, 68, 1517-1527. · [DOI 10.1111/1468-0262.00171](https://doi.org/10.1111/1468-0262.00171)

---

### Theorem 13.7

**Depends on:** Definition (13.10 two-step GMM and weight matrix estimators), Theorem 13.4, Definition (13.7 linear GMM population matrices), Exercise 13.3, Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with positive definite moment covariance Omega > 0 and two-step weight matrix W_hat = Omega_hat^{-1} or Omega_hat^{*-1}, inherited: Assumption 12.2

**Delivers.** Asymptotic normality and efficiency of the two-step linear GMM estimator with covariance matrix (Q' Omega^{-1} Q)^{-1}.

**Statement.**
**Theorem 13.7** Under Assumption 12.2 and ${\Omega\gt0}$, if $\widehat{𝑾}=\widehat{\Omega}^{-1}$ or $\widehat{𝑾}=$ $\widehat{\Omega}^{\ast-1}$ where the latter are defined in (13.8) and (13.9) then as $n \rightarrow \infty$, $\sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.

**Referenced equations:**

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \tilde{g} _ {i} \tilde{g} _ {i}^{\prime} \qquad (13.8)
$$

$$
    \widehat{\Omega}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)^{\prime} . \qquad (13.9)
$$

**Proof.**
Since the 2SLS estimator is consistent for $\beta$, by arguments nearly identical to those used for covariance matrix estimation we can show that $\widehat{\Omega}$ and $\widehat{\Omega}^{\ast}$ are consistent for $\Omega$ and thus $\widehat{𝑾}$ is consistent for $\Omega^{-1}$. See Exercise 13.3.

This also means that the two-step GMM estimator satisfies the conditions for Theorem 13.4.

**Note (addendum).** Mathematical completion (complete proof of $\widehat{\Omega}, \widehat{\Omega}^{\ast} \xrightarrow{p} \Omega$ and two-step efficiency): Assume `Assumption 12.2` (which already includes $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$) and let $\widetilde{\beta} = \widehat{\beta} _ {2\mathrm{sls}}$ (so $\Delta _ {n} := \widetilde{\beta} - \beta \xrightarrow{p} 0$ by `Theorem 12.1`; any consistent preliminary $\widetilde{\beta} \xrightarrow{p} \beta$ suffices). Writing $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widetilde{\beta} = e _ {i} - X _ {i}^{\prime}\Delta _ {n}$ gives $\widetilde{e} _ {i}^{2} - e _ {i}^{2} = -2e _ {i}X _ {i}^{\prime}\Delta _ {n} + (X _ {i}^{\prime}\Delta _ {n})^{2}$, so $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} + 𝑹 _ {n}$ with $𝑹 _ {n} := n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}(\widetilde{e} _ {i}^{2} - e _ {i}^{2})$. First, since $𝔼[\Vert Z\Vert^{2}e^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$ (`Theorem 12.2`), `Theorem 6.2` (WLLN) yields $n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} \xrightarrow{p} \Omega$. Second, by the triangle and Cauchy–Schwarz inequalities, $\Vert 𝑹 _ {n}\Vert _ {F} \le 2\bigl(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert\vert e _ {i}\vert\bigr)\Vert\Delta _ {n}\Vert + \bigl(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert^{2}\bigr)\Vert\Delta _ {n}\Vert^{2}$. By Hölder's inequality with exponents $(2, 4, 4)$, $𝔼[\Vert Z\Vert^{2}\Vert X\Vert\vert e\vert] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼\Vert X\Vert^{4})^{1/4}(𝔼[e^{4}])^{1/4} \lt \infty$ and $𝔼[\Vert Z\Vert^{2}\Vert X\Vert^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, so both sample averages converge in probability to finite constants by `Theorem 6.2` and are $O _ {p}(1)$; since $\Vert\Delta _ {n}\Vert = o _ {p}(1)$, $\Vert 𝑹 _ {n}\Vert _ {F} = O _ {p}(1)o _ {p}(1) + O _ {p}(1)o _ {p}(1) = o _ {p}(1)$ and $\widehat{\Omega} \xrightarrow{p} \Omega$. Third, $\bar{g} _ {n} = n^{-1}\sum _ {i=1}^{n}Z _ {i}e _ {i} - (n^{-1}\sum _ {i=1}^{n}Z _ {i}X _ {i}^{\prime})\Delta _ {n} \xrightarrow{p} 𝔼[Ze] - 𝑸\cdot 0 = 0$, whence $\widehat{\Omega}^{\ast} = \widehat{\Omega} - \bar{g} _ {n}\bar{g} _ {n}^{\prime} \xrightarrow{p} \Omega$. Because ${\Omega \gt 0}$, $ℙ(\widehat{\Omega} \gt 0,\thinspace \widehat{\Omega}^{\ast} \gt 0) \to 1$ and $\widehat{\Omega}^{-1}, \widehat{\Omega}^{\ast-1} \xrightarrow{p} \Omega^{-1}$ by `Theorem 6.6`; invoking `Theorem 13.3` and `Theorem 13.4` for random weight matrices yields $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1})$ (Hansen (1982, Theorem 3.2); Newey and McFadden (1994, Theorem 4.5)).

**Note.** Section 13.10 invokes consistency of the two-step weight matrix estimators (referring to Exercise 13.3) and applies Theorem 13.4 immediately before the theorem. The proof invokes consistency of the optimal weight matrix estimator from Exercise 13.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.10 Estimation of the Efficient Weight Matrix. Source passage: Ch_13/Ch_13.md, lines 287-287; proof lines 283-285; manuscript p. 421.

**Note (references).** (1) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L1703-L1761)

---

### Definition (13.11 iterated GMM estimator)

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Statement.**
The asymptotic distribution of the two-step GMM estimator does not depend on the choice of the preliminary one-step estimator. However, the actual value of the estimator depends on this choice and so will the finite sample distribution. This is undesirable and likely inefficient. To remove this dependence we can iterate the estimation sequence. Specifically, given $\widehat{\beta} _ {\text {gmm }}$ we can construct an updated weight matrix estimate $\widehat{𝑾}$ and then re-estimate $\widehat{\beta} _ {\text {gmm }}$. This updating can be iterated until convergence ${ }^{1}$. The result is called the **iterated GMM estimator** and is a common implementation of efficient GMM.

Interestingly, B. E. Hansen and Lee (2021) show that the iterated GMM estimator is unaffected if the weight matrix is computed with or without centering. Standard errors and test statistics, however, will be affected by the choice.

**Note (addendum).** Mathematical completion: Define the uncentered and centered sample moment outer-product maps $\widetilde{\Omega}(\beta) := n^{-1}\sum _ {i=1}^{n}g _ {i}(\beta)g _ {i}(\beta)^{\prime}$ and $\widetilde{\Omega}^{\ast}(\beta) := \widetilde{\Omega}(\beta) - \bar{g} _ {n}(\beta)\bar{g} _ {n}(\beta)^{\prime}$, and let $\widehat{𝑮}(\beta) := \frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\beta)$ ($-n^{-1}𝒁^{\prime}𝑿$ in linear IV). A limit $\widehat{\beta} _ {\mathrm{igmm}}$ of the iteration $\beta _ {(m+1)} = \mathop{\mathrm{argmin}}\nolimits _ {\beta} n\bar{g} _ {n}(\beta)^{\prime}\widehat{𝑾}(\beta _ {(m)})\bar{g} _ {n}(\beta)$ satisfies the stationary equation $\widehat{𝑮}(\widehat{\beta} _ {\mathrm{igmm}})^{\prime}\widehat{𝑾}(\widehat{\beta} _ {\mathrm{igmm}})\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{igmm}}) = 0$. The invariance of $\widehat{\beta} _ {\mathrm{igmm}}$ to centering vs uncentering proved by Hansen and Lee (2021, Theorem 4) follows from the Sherman–Morrison rank-one inverse identity: whenever $\widetilde{\Omega}(\beta) \gt 0$ and $s(\beta) := \bar{g} _ {n}(\beta)^{\prime}\widetilde{\Omega}(\beta)^{-1}\bar{g} _ {n}(\beta) \lt 1$ (which holds if and only if $\widetilde{\Omega}^{\ast}(\beta) \gt 0$, since $\det\widetilde{\Omega}^{\ast}(\beta) = (1 - s(\beta))\det\widetilde{\Omega}(\beta)$ by the matrix determinant lemma), one has $\widetilde{\Omega}^{\ast}(\beta)^{-1} = \widetilde{\Omega}(\beta)^{-1} + (1 - s(\beta))^{-1}\widetilde{\Omega}(\beta)^{-1}\bar{g} _ {n}(\beta)\bar{g} _ {n}(\beta)^{\prime}\widetilde{\Omega}(\beta)^{-1}$ and therefore $\widetilde{\Omega}^{\ast}(\beta)^{-1}\bar{g} _ {n}(\beta) = (1 - s(\beta))^{-1}\widetilde{\Omega}(\beta)^{-1}\bar{g} _ {n}(\beta)$, so $\widehat{𝑮}(\beta)^{\prime}\widetilde{\Omega}^{\ast}(\beta)^{-1}\bar{g} _ {n}(\beta) = 0 \iff \widehat{𝑮}(\beta)^{\prime}\widetilde{\Omega}(\beta)^{-1}\bar{g} _ {n}(\beta) = 0$! Under `Assumption 12.2`, Hansen and Lee (2021, Theorem 1) show that the update operator is a contraction on shrinking neighborhoods of $\beta _ {0}$ w.p.a. 1, so $\widehat{\beta} _ {\mathrm{igmm}}$ exists, is locally unique w.p.a. 1, and shares the `Theorem 13.7` efficient limit $\mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1})$.

**Note.** Footnote 1 notes that numerical convergence is declared when successive parameter updates fall below a prespecified tolerance, with large-sample contraction properties established in B. Hansen and Lee (2021). Section 13.11 Iterated GMM. Source passage: Ch_13/Ch_13.md, lines 295-297; manuscript p. 421.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2021): “Inference for iterated GMM under misspecification”, *Econometrica*, 89, 1419-1447. · [DOI 10.3982/ecta16274](https://doi.org/10.3982/ecta16274)

---

### Definition (13.12 GMM covariance matrix estimators and standard errors)

**Depends on:** Definition 13.1, Definition (13.6 one-step GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.11 iterated GMM estimator)

**Statement.**
An estimator of the asymptotic variance of $\widehat{\beta} _ {\text {gmm }}$ can be obtained by replacing the matrices in the asymptotic variance formula by consistent estimators.

For the one-step or two-step GMM estimator the covariance matrix estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{\Omega} \widehat{𝑾} \widehat{𝑸}\right)\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1} \qquad (13.10)
$$

where $\widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}$. The weight matrix is constructed using either the uncentered estimator (13.8) or centered estimator (13.9) with the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{gmm}}$.

For the efficient iterated GMM estimator the covariance matrix estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

$\widehat{\Omega}$ can be computed using either the uncentered estimator (13.8) or centered estimator (13.9). Based on the asymptotic approximation the estimator (13.11) can be used as well for the two-step estimator but should use the final residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{gmm}}$.

Asymptotic standard errors are given by the square roots of the diagonal elements of $n^{-1} \widehat{𝑽} _ {\beta}$.

**Referenced equations:**

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \tilde{g} _ {i} \tilde{g} _ {i}^{\prime} \qquad (13.8)
$$

$$
    \widehat{\Omega}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)^{\prime} . \qquad (13.9)
$$

**Note (printed slip).** After (13.10), the text states that 'The weight matrix is constructed using either the uncentered estimator (13.8) or centered estimator (13.9) with the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{gmm}}$'; in (13.10) this describes the moment covariance estimator $\widehat{\Omega}$, whereas $\widehat{𝑾}$ is the estimation weight matrix.

**Note (addendum).** Mathematical completion: Both (13.10) and (13.11) are symmetric positive semidefinite whenever $\widehat{\Omega} \ge 0$ (or $\widehat{\Omega}^{\ast} \gt 0$ in (13.11)) and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸}) = k$ with $\widehat{𝑾} \gt 0$ (and (13.10) is invariant to positive scalar rescaling of $\widehat{𝑾}$). Under `Assumption 12.2` and $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$, the `Theorem 13.7` bound applied to $\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{gmm}}$ gives $\widehat{\Omega} \xrightarrow{p} \Omega$ and $\widehat{\Omega}^{\ast} \xrightarrow{p} \Omega$, so (13.10) gives $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ by `Theorem 6.6`, while (13.11) converges to $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$, which equals $𝑽 _ {\beta}$ only for efficient or iterated GMM ($𝑾 \propto \Omega^{-1}$) or when $\ell = k$. Moreover, the finite-sample ordering $0 \lt \widehat{\Omega}^{\ast} \le \widehat{\Omega}$ (`Definition (13.10 two-step GMM and weight matrix estimators)`) rigorously justifies the text's comparison of standard errors: in (13.10) for fixed $\widehat{𝑾}$, congruence preserves Loewner order so $\widehat{𝑽} _ {\beta}(\widehat{\Omega}^{\ast}) \le \widehat{𝑽} _ {\beta}(\widehat{\Omega})$; in (13.11), double Loewner inversion (`Theorem A.4`; Horn and Johnson (2012, Corollary 7.7.4)) gives $(\widehat{\Omega}^{\ast})^{-1} \ge \widehat{\Omega}^{-1} \gt 0 \implies \widehat{𝑸}^{\prime}(\widehat{\Omega}^{\ast})^{-1}\widehat{𝑸} \ge \widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸} \gt 0 \implies (\widehat{𝑸}^{\prime}(\widehat{\Omega}^{\ast})^{-1}\widehat{𝑸})^{-1} \le (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$, whence every diagonal standard error is weakly smaller under centering (and $J^{\ast} = \frac{J}{1 - J/n} \ge J$).

**Note.** Section 13.12 Covariance Matrix Estimation. Source passage: Ch_13/Ch_13.md, lines 303-321; manuscript p. 421-422.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (13.13 cluster-robust GMM estimator and covariance matrix)

**Depends on:** Definition 13.1, Definition (13.6 one-step GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.11 iterated GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Statement.**
The structural equation for the $g^{t h}$ cluster can be written as the matrix system $𝒀 _ {g}=𝑿 _ {g} \beta+𝒆 _ {g}$. Using this notation the centered GMM estimator with weight matrix $𝑾$ can be written as

$$
    \widehat{\beta} _ {\mathrm{gmm}}-\beta=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 𝑾\left(\sum _ {g=1}^{G} \mkern0mu 𝒁 _ {g}^{\prime} 𝒆 _ {g}\right) .
$$

The cluster-robust covariance matrix estimator for $\widehat{\beta} _ {\mathrm{gmm}}$ is

$$
    \widehat{𝑽} _ {\beta}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 𝑾 \widehat{𝑺} 𝑾 𝒁^{\prime} 𝑿\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} \qquad (13.12)
$$

with

$$
    \widehat{𝑺}=\sum _ {g=1}^{G} 𝒁 _ {g}^{\prime} \widehat{𝒆} _ {g} \widehat{𝒆} _ {g}^{\prime} 𝒁 _ {g} \qquad (13.13)
$$

and the clustered residuals

$$
    \widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} _ {\mathrm{gmm}} . \qquad (13.14)
$$

The cluster-robust estimator (13.12) is appropriate for the one-step or two-step GMM estimator. It is also appropriate for the iterated estimator when the latter uses a conventional (non-clustered) efficient weight matrix. However in the clustering context it is more natural to use a cluster-robust weight matrix such as $𝑾=\widehat{𝑺}^{-1}$ where $\widehat{𝑺}$ is a cluster-robust covariance estimator as in (13.13) based on a one-step or iterated residual. This gives rise to the cluster-robust GMM estimator

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝒀 . \qquad (13.15)
$$

An appropriate cluster-robust covariance matrix estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝑿\right)^{-1}
$$

where $\widehat{𝑺}$ is calculated using the final residuals.

To implement a cluster-robust weight matrix use the 2SLS estimator for first step. Compute the cluster residuals (13.14) and covariance matrix (13.13). Then (13.15) is the two-step GMM estimator. Iterating the residuals and covariance matrix until convergence we obtain the iterated GMM estimator.

**Note (addendum).** Mathematical completion: Three structural details are critical when formalizing (13.12)–(13.15): (1) *Sampling-variance vs asymptotic-variance scaling*: Unlike (13.10)–(13.11) in Section 13.12 (which normalize $\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$ and $\widehat{\Omega} = O _ {p}(1)$ so standard errors take square roots of $n^{-1}\widehat{𝑽} _ {\beta}$), (13.12) and $\widehat{𝑽} _ {\beta} = (𝑿^{\prime}𝒁\widehat{𝑺}^{-1}𝒁^{\prime}𝑿)^{-1}$ use unnormalized sums $𝑿^{\prime}𝒁$ and $\widehat{𝑺} = \sum _ {g=1}^{G}𝒁 _ {g}^{\prime}\widehat{𝒆} _ {g}\widehat{𝒆} _ {g}^{\prime}𝒁 _ {g} = n\widehat{\Omega} _ {\mathrm{cl}}$; consequently $\widehat{𝑽} _ {\beta}$ here directly estimates the finite-sample variance $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{gmm}}]$, and cluster-robust standard errors are $\sqrt{(\widehat{𝑽} _ {\beta}) _ {jj}}$ *without* dividing by $n$ a second time! (2) *Cluster-count rank bound*: Since $\widehat{𝑺} = \sum _ {g=1}^{G}\widehat{s} _ {g}\widehat{s} _ {g}^{\prime}$ ($\widehat{s} _ {g} := 𝒁 _ {g}^{\prime}\widehat{𝒆} _ {g} \in ℝ^{\ell}$) is a sum of $G$ rank-one outer products, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑺}) \le \min(\ell, G)$ (and $\le \min(\ell, G - 1)$ if $\widehat{s} _ {g}$ is centered), so cluster-efficient GMM (13.15) requires $G \ge \ell$ ($G \ge \ell + 1$ when centered) for $\widehat{𝑺}^{-1}$ to exist. (3) *Asymptotic validity*: Under $G$ mutually independent clusters with $𝔼[𝒁 _ {g}^{\prime}𝒆 _ {g}] = 0$, $\lambda _ {\min}(n^{-1}\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝒆 _ {g}𝒆 _ {g}^{\prime}𝒁 _ {g}]) \ge \lambda \gt 0$, full column rank $k$ of $n^{-1}\sum _ {g=1}^{G}𝔼[𝒁 _ {g}^{\prime}𝑿 _ {g}]$, uniform $L^{r}$ moment bounds ($r \ge 4$ for residual plug-in), and non-dominating cluster sizes $(\sum _ {g=1}^{G}n _ {g}^{r})^{2/r}/n \le C \lt \infty$ with $\max _ {g \le G} n _ {g}^{2}/n \to 0$ ($G \to \infty$), Hansen and Lee (2019, Theorem 2), Hansen and Lee (2019, Theorem 3), and Hansen and Lee (2019, Theorem 9) yield self-normalized Gaussianity $\widehat{𝑽} _ {\beta}^{-1/2}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$ even when components converge at heterogeneous rates between $n^{-1/2}$ and $G^{-1/2}$.

**Note.** Section 13.13 Clustered Dependence. Source passage: Ch_13/Ch_13.md, lines 331-369; manuscript p. 422-423.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Definition (13.14 GMM Wald statistic)

**Depends on:** Definition 13.1, Definition (13.12 GMM covariance matrix estimators and standard errors)

**Statement.**
For a given function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ we define the parameter $\theta=r(\beta)$. The GMM estimator of $\theta$ is $\widehat{\theta} _ {\text {gmm }}=r\left(\widehat{\beta} _ {\text {gmm }}\right)$. By the delta method it is asymptotically normal with covariance matrix $𝑽 _ {\theta}=$ $𝑹^{\prime} 𝑽 _ {\beta} 𝑹$ where $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$. An estimator of the asymptotic covariance matrix is $\widehat{𝑽} _ {\theta}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}$ where $\widehat{𝑹}=\frac{\partial}{\partial \beta} r\left(\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime}$. When $\theta$ is scalar then an asymptotic standard error for $\widehat{\theta} _ {\mathrm{gmm}}$ is formed as $\sqrt{n^{-1} \widehat{𝑽} _ {\theta}}$.

A standard test of the hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is based on the Wald statistic

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

Let $G _ {q}(u)$ denote the $\chi _ {q}^{2}$ distribution function.

**Note (addendum).** Mathematical completion: In the displayed statistic $W = n(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta _ {0})$, the subscript on $\widehat{𝑽} _ {\widehat{\theta}}^{-1}$ mixes the two scaling conventions of `Definition (7.16 Wald statistic)`: because the preceding paragraph defines $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} = O _ {p}(1)$ at the $\sqrt{n}$-scaled asymptotic-variance level (with scalar standard error $\sqrt{n^{-1}\widehat{𝑽} _ {\theta}}$), read $W = n(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta} - \theta _ {0}) = (\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta _ {0})$ where $\widehat{𝑽} _ {\widehat{\theta}} := n^{-1}\widehat{𝑽} _ {\theta}$. Well-posedness requires $1 \le q \le k$, differentiability of $r$ at $\widehat{\beta} _ {\mathrm{gmm}}$, and $\widehat{𝑽} _ {\theta} \gt 0$ (which requires $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ and holds w.p.a. 1 under `Assumption 12.2` and `Assumption 7.3`); for nonlinear $r(\beta)$, $W$ is *not* invariant to algebraically equivalent nonlinear reformulations of $ℍ _ {0}$ (cf. Section 9.17 and `Theorem 13.12`).

**Note.** Section 13.14 Wald Test. Source passage: Ch_13/Ch_13.md, lines 375-383; manuscript p. 423.

---

### Theorem 13.8

**Depends on:** Definition (13.14 GMM Wald statistic), Theorem 13.3, Exercise 13.5, Assumption 12.2, Assumption 7.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2, continuously differentiable q-dimensional parameter function r(beta) with full-rank Jacobian under Assumption 7.3, and null hypothesis H_0: r(beta) = theta_0, inherited: Assumption 12.2, Assumption 7.3

**Delivers.** Asymptotic chi-square distribution with q degrees of freedom and asymptotic size alpha for the GMM Wald test.

**Statement.**
**Theorem 13.8** Under Assumption 12.2, Assumption 7.3, and $ℍ _ {0}$, as $n \rightarrow \infty$, $W \underset{d}{\longrightarrow} \chi _ {q}^{2}$. For $c$ satisfying $\alpha=1-G _ {q}(c), ℙ\left[W\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $W\gt c$ " has asymptotic size $\alpha$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 13.5."

**Note (addendum).** Mathematical completion (omitted proof of GMM Wald test asymptotics): Assume `Assumption 12.2` (which includes ${\Omega \gt 0}$), `Assumption 7.3` ($r : ℝ^{k} \to ℝ^{q}$ with $1 \le q \le k$ is continuously differentiable on an open neighborhood $U$ of $\beta$ and $𝑹 := \frac{\partial}{\partial\beta}r(\beta)^{\prime} \in ℝ^{k \times q}$ has $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), symmetric estimation weight $\widehat{𝑾}$ satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$, $\widehat{𝑽} _ {\beta}$ from (13.10) (or from (13.11) when $𝑽 _ {\beta} = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$, as for efficient or iterated GMM with $𝑾 \propto \Omega^{-1}$ or when $\ell = k$; for other $𝑾$, (13.11) converges to $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1} \le 𝑽 _ {\beta}$, the Wald statistic is asymptotically a weighted sum of $\chi^{2} _ {1}$ variables with weights ${\ge 1}$, and the test over-rejects whenever $𝑹^{\prime}𝑽 _ {\beta}𝑹 \ne 𝑹^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹$), significance level $\alpha \in (0, 1)$, and $ℍ _ {0} : r(\beta) = \theta _ {0}$ (with $W = n(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta} - \theta _ {0}){}$). (1) *Nondegenerate Delta-Method limit*: By `Theorem 13.3`, $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ and $\widehat{\beta} _ {\mathrm{gmm}} \xrightarrow{p} \beta$. Since ${\Omega \gt 0}$, $𝑾 \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$, `Theorem A.4` gives $𝑸^{\prime}𝑾\Omega 𝑾𝑸 \gt 0$ and hence $𝑽 _ {\beta} \gt 0$; combined with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, $𝑽 _ {\theta} := 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (`Assumption 7.4` holds automatically). Under $ℍ _ {0}$, the multivariate Delta Method (`Theorem 6.8`) yields $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = \sqrt{n}(r(\widehat{\beta} _ {\mathrm{gmm}}) - r(\beta)) = 𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) + o _ {p}(1) \xrightarrow{d} U _ {\theta} \sim \mathrm{N}(0, 𝑽 _ {\theta})$. (2) *Covariance consistency and* $\chi _ {q}^{2}$ *limit*: Continuity of $b \mapsto \frac{\partial}{\partial b}r(b)^{\prime}$ at $\beta$ and `Theorem 6.6` give $\widehat{𝑹} \xrightarrow{p} 𝑹$ on $\lbrace\widehat{\beta} _ {\mathrm{gmm}} \in U\rbrace$, while `Definition (13.12 GMM covariance matrix estimators and standard errors)` gives $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$; hence $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$, $ℙ(\det(\widehat{𝑽} _ {\theta}) \gt 0) \to 1$, and $\widehat{𝑽} _ {\theta}^{-1} \xrightarrow{p} 𝑽 _ {\theta}^{-1}$. By `Theorem 6.7` (Slutsky/CMT) and `Theorem 5.3` (item 5; `hansen_2022_probabilitystatistics :: Theorem 5.19`), $W \xrightarrow{d} U _ {\theta}^{\prime}𝑽 _ {\theta}^{-1}U _ {\theta} \sim \chi _ {q}^{2}$ (Newey and McFadden (1994, Theorem 9.2)). (3) *Asymptotic size* $\alpha$: Since $q \ge 1$, the $\chi _ {q}^{2}$ CDF $G _ {q}$ is continuous and strictly increasing on $(0, \infty)$, so $c = G _ {q}^{-1}(1 - \alpha) \gt 0$ uniquely solves $\alpha = 1 - G _ {q}(c)$ and continuity of $G _ {q}$ at $c$ (`Definition 6.2`) gives $ℙ[W \gt c \mid ℍ _ {0}] \to 1 - G _ {q}(c) = \alpha$ (counterexample without $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$: for $r(\beta) = (\beta _ {1} - \beta _ {1,0})^{2}$ at $\beta _ {1} = \beta _ {1,0}$, $𝑹 = 0$ makes $𝑽 _ {\theta} = 0$ and invalidates the $\chi _ {1}^{2}$ limit).

**Note.** The book defers the proof to Exercise 13.5, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.14 Wald Test. Source passage: Ch_13/Ch_13.md, lines 385-385; manuscript p. 423.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L1939-L2124)

---

### Definition (13.15 linearly constrained GMM estimator)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
It is often desirable to impose restrictions on the coefficients. In this section we consider estimation subject to the linear constraints $𝑹^{\prime} \beta=𝒄$. In the following section we consider nonlinear constraints.

The constrained GMM estimator minimizes the GMM criterion subject to the constraint. It is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

This is the parameter vector which makes the estimating equations as close to zero as possible with respect to the weighted quadratic distance while imposing the restriction on the parameters.

**Note (addendum).** Mathematical completion: For $𝑹 \in ℝ^{k \times q}$ and $𝒄 \in ℝ^{q}$, the affine constraint set $B _ {𝑹, 𝒄} := \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ is nonempty if and only if $𝒄 \in \mathop{\mathrm{col}}\nolimits(𝑹^{\prime})$ (guaranteed whenever $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, in which case $\dim B _ {𝑹, 𝒄} = k - q$; if $q = k$, $B _ {𝑹, 𝒄} = \lbrace(𝑹^{\prime})^{-1}𝒄\rbrace$ is a singleton). In the linear IV model with symmetric $𝑾 \gt 0$, a unique constrained minimizer $\widehat{\beta} _ {\mathrm{cgmm}}$ exists whenever $\ker(𝑹^{\prime}) \cap \ker(𝒁^{\prime}𝑿) = \lbrace0\rbrace$ (requiring only $\ell \ge k - q$), whereas writing $\widehat{\beta} _ {\mathrm{cgmm}}$ as an oblique projection of the unconstrained estimator $\widehat{\beta} _ {\mathrm{gmm}}$ in (13.16) additionally requires $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$.

**Note.** Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 393-401; manuscript p. 424.

---

[Previous part](part_01.md) · [Next part](part_03.md)
