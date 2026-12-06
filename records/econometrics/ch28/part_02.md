[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 2 of 7

### Theorem 28.4

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.4 Kullback-Leibler information criterion and target T)

**Regime.** Correctly specified parametric model estimated by maximum likelihood under standard MLE regularity conditions and uniform integrability of the Taylor remainder in (28.34) and Wald statistic in (28.35).

**Delivers.** Asymptotic unbiasedness of AIC for $T$ up to an $O(n^{-1/2})$ remainder.

**Statement.**
**Theorem 28.4** Under standard regularity conditions for maximum likelihood estimation, plus the assumption that certain statistics (identified in the proof) are uniformly integrable, $𝔼[\mathrm{AIC}]=T+O\left(n^{1 / 2}\right)$. AIC is thus an approximately unbiased estimator of $T$.

**Referenced equations:**

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

$$
    T=-2 𝔼[\log (\widehat{f}(\widetilde{Y}))] \qquad (28.10)
$$

**Proof.**
The proof uses Taylor expansions similar to those used for the asymptotic distribution theory of the MLE in nonlinear models. We avoid technical details so this is not a full proof.

Write the model density as $f(y, \theta)$ and the estimated model as $\widehat{f}(y)=f(y, \widehat{\theta})$. Recall from (28.10) that we can write the target $T$ as

$$
    T=-2 𝔼[\log f(\widetilde{Y}, \widehat{\theta})]
$$

where $\widetilde{Y}$ is an independent copy of $Y$. Let $\widetilde{\theta}$ be the MLE calculated on the sample $\widetilde{Y} . \widetilde{\theta}$ is an independent copy of $\widehat{\theta}$. By symmetry we can write $T$ as

$$
    T=-2 𝔼[\log f(Y, \widetilde{\theta})] . \qquad (28.33)
$$

Define the Hessian $H=-\frac{\partial}{\partial \theta \partial \theta^{\prime}} 𝔼[\log f(Y, \theta)]\gt0$. Now take a second-order Taylor series expansion of the log likelihood $\log f(Y, \widetilde{\theta})$ about $\widehat{\theta}$. This is

$$
    \begin{aligned}
    \log f(Y, \widetilde{\theta}) & =\log f(Y, \widehat{\theta})+\frac{\partial}{\partial \theta^{\prime}} \log f(Y, \widehat{\theta})(\widetilde{\theta}-\widehat{\theta})-\frac{1}{2}(\widetilde{\theta}-\widehat{\theta})^{\prime} H(\widetilde{\theta}-\widehat{\theta})+O _ {p}\left(n^{-1 / 2}\right) \cr
    & =\log f(Y, \widehat{\theta})-\frac{n}{2}(\widetilde{\theta}-\widehat{\theta})^{\prime} H(\widetilde{\theta}-\widehat{\theta})+O _ {p}\left(n^{-1 / 2}\right) . \qquad (28.34)
    \end{aligned}
$$

The second equality holds because of the first-order condition for the MLE $\widehat{\theta}$.

If the $O _ {p}\left(n^{-1 / 2}\right)$ term in (28.34) is uniformly integrable (28.33) and (28.34) imply that

$$
    \begin{aligned}
    T & =-𝔼[2 \log f(Y, \widehat{\theta})]+𝔼\left[n(\widetilde{\theta}-\widehat{\theta})^{\prime} H(\widetilde{\theta}-\widehat{\theta})\right]+O\left(n^{-1 / 2}\right) \cr
    & =-𝔼[2 \log L(\widehat{\theta})]+𝔼\left[n(\widetilde{\theta}-\theta)^{\prime} H(\widetilde{\theta}-\theta)\right]+𝔼\left[n(\widehat{\theta}-\theta)^{\prime} H(\widehat{\theta}-\theta)\right] \cr
    & +2 𝔼\left[n(\widetilde{\theta}-\theta)^{\prime} H(\widehat{\theta}-\theta)\right]+O\left(n^{-1 / 2}\right) \cr
    & =-𝔼\left[2 \ell _ {n}(\widehat{\theta})\right]+𝔼\left[\chi _ {K}^{2}\right]+𝔼\left[\widetilde{\chi} _ {K}^{2}\right]+O\left(n^{-1 / 2}\right) \cr
    & =-𝔼\left[2 \ell _ {n}(\widehat{\theta})\right]+2 K+O\left(n^{-1 / 2}\right)
    \end{aligned}
$$

where $\chi _ {K}^{2}$ and $\widetilde{\chi} _ {K}^{2}$ are chi-square random variables with $K$ degrees of freedom. The second-to-last equality holds if

$$
    n(\widehat{\theta}-\theta)^{\prime} H(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \chi _ {K}^{2} \qquad (28.35)
$$

and the Wald statistic on the left-side of (28.35) is uniformly integrable. The asymptotic convergence (28.35) holds for the MLE under standard regularity conditions (including correct specification).

**Note (printed slip).** The statement prints $𝔼[\mathrm{AIC}]=T+O\left(n^{1 / 2}\right)$; read $𝔼[\mathrm{AIC}]=T+O\left(n^{-1 / 2}\right)$, matching $T=-𝔼[2\ell _ n(\widehat{\theta})]+2K+O(n^{-1/2})$ at the end of the proof.

**Note (printed slip).** In the proof, the Hessian $H=-\frac{\partial}{\partial\theta\partial\theta'}𝔼[\log f(Y,\theta)]$ is defined without $n^{-1}$ and written without $n$ in the first line of (28.34), whereas the second line of (28.34) and (28.35) treat $H$ as per-observation and multiply by $n$; in addition, $+2𝔼[n(\widetilde{\theta}-\theta)'H(\widehat{\theta}-\theta)]$ has a plus sign for $-2𝔼[n(\widetilde{\theta}-\theta)'H(\widehat{\theta}-\theta)]$, which vanishes by independence of $\widetilde{\theta}$ and $\widehat{\theta}$.

**Note (addendum).** Mathematical completion (Takeuchi (1976) TIC derivation and necessity of the Information Matrix Identity for AIC): Let $Y _ {1}, \dots, Y _ {n}$ be i.i.d. from true law $G$ and let $\ell _ {n}(\theta) = \sum _ {i=1}^{n}\log f _ {1}(Y _ {i}, \theta)$ ($\theta \in \Theta \subseteq ℝ^{K}$) have unique interior pseudo-true KLIC minimizer $\theta _ {\ast} = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}𝔼[\log f _ {1}(Y _ {1}, \theta)] \in \mathop{\mathrm{int}}\nolimits(\Theta)$ with per-observation negative expected Hessian $𝑯 := -𝔼[\nabla _ {\theta}^{2}\log f _ {1}(Y _ {1}, \theta _ {\ast})] \gt 0$ and score covariance $\boldsymbol{\Omega} := 𝔼[\nabla _ {\theta}\log f _ {1}(Y _ {1}, \theta _ {\ast})\nabla _ {\theta}\log f _ {1}(Y _ {1}, \theta _ {\ast})^{\prime}] \ge 0$ (`Theorem 22.4`; Claeskens and Hjort (2008, Theorem 2.2)). Assume $\log f _ {1}(y, \cdot) \in C^{3}$ near $\theta _ {\ast}$ with integrable local third-derivative envelope, $\widehat{\theta} \xrightarrow{p} \theta _ {\ast}$ with $\nabla _ {\theta}\ell _ {n}(\widehat{\theta}) = 0$ w.p.a. 1, uniform integrability of $n\Vert\widehat{\theta} - \theta _ {\ast}\Vert^{2}$, $\sup _ {n}𝔼[(\sqrt{n}\Vert\widehat{\theta} - \theta _ {\ast}\Vert)^{3}] \lt \infty$, and moment bounds on the local third-derivative envelope and the sample Hessian sufficient for Hölder's inequality. For an independent copy $\widetilde{Y} = (\widetilde{Y} _ {1}, \dots, \widetilde{Y} _ {n}) \stackrel{d}{=} Y$, expanding $𝔼 _ {\widetilde{Y}}[\sum _ {i=1}^{n}\log f _ {1}(\widetilde{Y} _ {i}, \widehat{\theta})]$ around $\theta _ {\ast}$ using the pseudo-true first-order condition $𝔼[\nabla _ {\theta}\log f _ {1}(\widetilde{Y} _ {1}, \theta _ {\ast})] = 0$ gives $𝔼 _ {\widetilde{Y}}[\widetilde{\ell} _ {n}(\widehat{\theta})] = n𝔼[\log f _ {1}(\widetilde{Y} _ {1}, \theta _ {\ast})] - \frac{n}{2}(\widehat{\theta} - \theta _ {\ast})^{\prime}𝑯(\widehat{\theta} - \theta _ {\ast}) + R _ {1n}$, while expanding $\ell _ {n}(\theta _ {\ast})$ around $\widehat{\theta}$ using $\nabla _ {\theta}\ell _ {n}(\widehat{\theta}) = 0$ gives $\ell _ {n}(\theta _ {\ast}) = \ell _ {n}(\widehat{\theta}) - \frac{n}{2}(\widehat{\theta} - \theta _ {\ast})^{\prime}𝑯(\widehat{\theta} - \theta _ {\ast}) + R _ {2n}$, where $𝔼\vert R _ {1n}\vert + 𝔼\vert R _ {2n}\vert = O(n^{-1/2})$. Since $𝔼[\ell _ {n}(\theta _ {\ast})] = n𝔼[\log f _ {1}(\widetilde{Y} _ {1}, \theta _ {\ast})]$, subtracting and multiplying by $-2$ yields $T - 𝔼[-2\ell _ {n}(\widehat{\theta})] = 2𝔼[n(\widehat{\theta} - \theta _ {\ast})^{\prime}𝑯(\widehat{\theta} - \theta _ {\ast})] + O(n^{-1/2})$. Because $\sqrt{n}(\widehat{\theta} - \theta _ {\ast}) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑯^{-1}\boldsymbol{\Omega}𝑯^{-1})$ (White (1982, Theorem 3.2)), uniform integrability gives $𝔼[n(\widehat{\theta} - \theta _ {\ast})^{\prime}𝑯(\widehat{\theta} - \theta _ {\ast})] = 𝔼[Z^{\prime}𝑯Z] + o(1) = \mathop{\mathrm{tr}}\nolimits(𝑯𝑯^{-1}\boldsymbol{\Omega}𝑯^{-1}) + o(1) = \mathop{\mathrm{tr}}\nolimits(𝑯^{-1}\boldsymbol{\Omega}) + o(1)$ (error $O(n^{-1/2})$ under Edgeworth moment bounds, and $O(n^{-1})$ when cubic remainder expectations cancel). Hence in general $T = 𝔼[-2\ell _ {n}(\widehat{\theta})] + 2\mathop{\mathrm{tr}}\nolimits(𝑯^{-1}\boldsymbol{\Omega}) + O(n^{-1/2})$, motivating Takeuchi's Information Criterion $\mathrm{TIC} = -2\ell _ {n}(\widehat{\theta}) + 2\mathop{\mathrm{tr}}\nolimits(\widehat{𝑯} _ {n}^{-1}\widehat{\boldsymbol{\Omega}} _ {n})$ (Takeuchi (1976)); this penalty reduces to Akaike's ${2}K$ (Akaike (1973)) *if and only if* $\mathop{\mathrm{tr}}\nolimits(𝑯^{-1}\boldsymbol{\Omega}) = K$, which is guaranteed under correct parametric specification by the Information Matrix Identity $𝑯 = \boldsymbol{\Omega}$ (`hansen_2022_probabilitystatistics :: Theorem 10.5`) and fails under misspecified QMLE (e.g., overdispersed Poisson regression with $\boldsymbol{\Omega} = \phi 𝑯$, ${\phi \ne 1}$, where $2\mathop{\mathrm{tr}}\nolimits(𝑯^{-1}\boldsymbol{\Omega}) = 2\phi K \ne 2K$).

**Note.** Section 28.5 Akaike Information Criterion for Likelihood. Source passage: Ch_28/Ch_28.md, lines 259-259; proof lines 1628-1671; manuscript p. 876.

**Note (references).** (1) Akaike, Hirotugu (1973). “Information theory and an extension of the maximum likelihood principle,” in B. Petrov and F. Csaki (editors), *Second International Symposium on Information Theory*, 267-281. Akademiai Kiado. · [Reprint DOI 10.1007/978-1-4612-1694-0_15](https://doi.org/10.1007/978-1-4612-1694-0_15) (2) Claeskens, Gerda and Nils Lid Hjort (2008): *Model Selection and Model Averaging*, Cambridge University Press. · [DOI 10.1017/CBO9780511790485](https://doi.org/10.1017/CBO9780511790485) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Takeuchi, Kei (1976): “Distribution of informational statistics and a criterion of model fitting,” *Suri-Kagaku (Mathematical Sciences)*, 153, 12-18 (in Japanese). · No DOI, ISBN or JSTOR identifier found. (5) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/AkaikeAsymptotics.lean#L227-L371). Proved: the expectation of AIC, given the Taylor expansion of the likelihood, the limit of the score and uniform integrability. Not proved: that standard regularity conditions give these inputs.

---

### Definition (28.6 Mallows criterion)

**Depends on:** none

**Statement.**
Take the homoskedastic regression framework

$$
    \begin{aligned}
    Y & =m+e \cr
    m & =m(X) \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2} .
    \end{aligned}
$$

Write the first equation in vector notation for the $n$ observations as $𝒀=𝒎+𝒆$. Let $\widehat{𝒎}=𝑨 𝒀$ be a linear estimator of $𝒎$, meaning that $𝑨$ is some $n \times n$ function of the regressor matrix $𝑿$ only. The residuals are $\widehat{𝒆}=𝒀-\widehat{𝒎}$. The class of linear estimators includes least squares, weighted least squares, kernel regression, local linear regression, and series regression. For example, the least squares estimator using a regressor matrix $𝒁$ is the case $𝑨=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}$.

Mallows (1973) proposed the criterion

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

where $\widetilde{\sigma}^{2}$ is a preliminary estimator of $\sigma^{2}$ (typically based on fitting a large model). In the case of least squares regression with $K$ coefficients this simplifies to

$$
    C _ {p}=n \widehat{\sigma}^{2}+2 K \widetilde{\sigma}^{2} . \qquad (28.15)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (28.14) requires $𝑨 = 𝑨(𝑿) \in ℝ^{n \times n}$ to be $\sigma(𝑿)$-measurable (not depending on $𝒀$); $𝑨$ need *not* be symmetric or idempotent (for example, Nadaraya–Watson kernel and $k$-nearest-neighbor smoothers have asymmetric $𝑨$; Li and Racine (2007, Section 14.4)). In the least squares specialization (28.15) with regressor matrix $𝒁 \in ℝ^{n \times K}$, $𝑨 = 𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}$ requires $\mathop{\mathrm{rank}}\nolimits(𝒁) = K \le n$, under which cyclic trace invariance gives $\mathop{\mathrm{tr}}\nolimits(𝑨) = \mathop{\mathrm{tr}}\nolimits((𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝒁) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$ (`Theorem 3.6`).

**Note.** Defines Mallows' $C _ p$ criterion (28.14) for a general linear estimator $\widehat{𝒎}=𝑨𝒀$ in a homoskedastic regression model and its least squares specialization (28.15). Section 28.6 Mallows Criterion. Source passage: Ch_28/Ch_28.md, lines 269-292; manuscript p. 876.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Mallows, C. L. (1973): “Some comments on $C _ p$,” *Technometrics*, 15, 661-675. · [DOI 10.1080/00401706.1973.10489103](https://doi.org/10.1080/00401706.1973.10489103)

---

### Definition (28.6 prediction accuracy and adjusted Mallows criterion)

**Depends on:** Definition (28.6 Mallows criterion)

**Statement.**
Mallows designed the criterion $C _ {p}$ as an unbiased estimator of the following measure of fit

$$
    R=𝔼\left[\sum _ {i=1}^{n}\left(\widehat{m} _ {i}-m _ {i}\right)^{2}\right] .
$$

This is the expected squared difference between the estimated and true regressions evaluated at the observations.

An alternative motivation for $R$ is in terms of prediction accuracy. Consider an independent set of observations $\widetilde{Y} _ {i}, i=1, \ldots, n$, which have the same regressors $X _ {i}$ as those in sample. Consider prediction of $\widetilde{Y} _ {i}$ given $X _ {i}$ and the fitted regression. The least squares predictor is $\widehat{m} _ {i}$. The sum of expected squared prediction errors is

$$
    \text { MSFE }=\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-\widehat{m} _ {i}\right)^{2}\right] .
$$

The best possible (infeasible) value of this quantity is

$$
    \mathop{\mathrm{MSFE}}\nolimits _ {0}=\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-m _ {i}\right)^{2}\right] .
$$

The difference is the **prediction accuracy** of the estimator:

$$
    \begin{aligned}
    {\mathop{\mathrm{MSFE}}\nolimits-\mathop{\mathrm{MSFE}}\nolimits _ {0}} & =\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-\widehat{m} _ {i}\right)^{2}\right]-\sum _ {i=1}^{n} 𝔼\left[\left(\widetilde{Y} _ {i}-m _ {i}\right)^{2}\right] \cr
    & =𝔼\left[\sum _ {i=1}^{n}\left(\widehat{m} _ {i}-m _ {i}\right)^{2}\right] \cr
    & =R
    \end{aligned}
$$

which equals Mallows' measure of fit. Thus $R$ is a measure of prediction accuracy.

We stated that the Mallows criterion is an unbiased estimator of $R$. More accurately, the adjusted criterion $C _ {p}^{\ast}=C _ {p}-𝒆^{\prime} 𝒆$ is unbiased for $R$. When comparing models $C _ {p}$ and $C _ {p}^{\ast}$ are equivalent so this substitution has no consequence for model selection.

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

**Note (addendum).** Mathematical completion: For the omitted cross-term step in $\mathrm{MSFE} - \mathrm{MSFE} _ {0} = R$, assume $𝔼[\Vert\widehat{𝒎} - 𝒎\Vert^{2}] \lt \infty$ and let $\widetilde{𝒀} = 𝒎 + \widetilde{𝒆}$ be conditionally independent of $𝒀$ given $𝑿$ with $𝔼[\widetilde{𝒆} \mid 𝑿] = 0$ and $𝔼[\Vert\widetilde{𝒆}\Vert^{2}] \lt \infty$ (homoskedasticity is not needed for this decomposition). Expanding $(\widetilde{Y} _ {i} - \widehat{m} _ {i})^{2} - (\widetilde{Y} _ {i} - m _ {i})^{2} = (\widehat{m} _ {i} - m _ {i})^{2} - 2\widetilde{e} _ {i}(\widehat{m} _ {i} - m _ {i})$ and conditioning on $𝑿$, conditional independence $\widetilde{e} _ {i} \perp \widehat{m} _ {i} \mid 𝑿$ gives $𝔼[\widetilde{e} _ {i}(\widehat{m} _ {i} - m _ {i}) \mid 𝑿] = 𝔼[\widetilde{e} _ {i} \mid 𝑿]𝔼[\widehat{m} _ {i} - m _ {i} \mid 𝑿] = 0$, and taking unconditional expectations yields $\mathrm{MSFE} - \mathrm{MSFE} _ {0} = 𝔼[\sum _ {i=1}^{n}(\widehat{m} _ {i} - m _ {i})^{2}] = R$. Note that Section 28.6 writes $R$ unconditionally here, whereas the proof of `Theorem 28.5` defines $R$ conditionally given $𝑿$; the law of iterated expectations $𝔼[C _ {p}^{\ast}] = 𝔼[𝔼[C _ {p}^{\ast} \mid 𝑿]]$ links the two immediately.

**Note.** Defines in-sample regression fit $R$, out-of-sample $\mathrm{MSFE}$ and $\mathrm{MSFE} _ 0$, prediction accuracy $\mathrm{MSFE}-\mathrm{MSFE} _ 0=R$, and the adjusted Mallows criterion $C _ p^\ast=C _ p-𝒆'𝒆$. Section 28.6 Mallows Criterion. Source passage: Ch_28/Ch_28.md, lines 296-328; manuscript p. 876-877.

---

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

---

### Definition (28.7 hold-out evaluation criterion)

**Depends on:** none

**Statement.**
Dividing the sample into two parts, one for estimation and the second for evaluation, creates a simple device for model evaluation and selection. This procedure is often labelled **hold-out evaluation**. In the recent machine learning literature the data division is typically described as a **training sample** and a **test sample**.

The sample is typically divided randomly so that the estimation (training) sample has $N$ observations and the evaluation (test) sample has $P$ observations, where $N+P=n$. There is no universal rule for the choice of $N {\char"26} P$, but $N=P=n / 2$ is a standard choice.

Take the standard case of a bipartite division where $1 \leq i \leq N$ is the estimation sample and $N+1 \leq$ $i \leq N+P$ is the evaluation sample. On the estimation sample we construct the parameter estimates, for example the least squares coefficients

$$
    \widetilde{\beta} _ {N}=\left(\sum _ {i=1}^{N} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} X _ {i} Y _ {i}\right) .
$$

Combining this coefficient with the evaluation sample we calculate the prediction errors $\widetilde{e} _ {N, i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {N}$ for $i \geq N+1$.

In Section 4.12 we defined the mean squared forecast error (MSFE) based on a estimation sample of size $N$ as the expectation of the squared out-of-sample prediction error $\mathop{\mathrm{MSFE}}\nolimits _ {N}=𝔼\left[\widetilde{e} _ {N, i}^{2}\right]$. The hold-out estimator of the MSFE is the average of the squared prediction errors

$$
    \widetilde{\sigma} _ {N, P}^{2}=\frac{1}{P} \sum _ {i=N+1}^{N+P} \widetilde{e} _ {N, i}^{2} .
$$

We can see that $\widetilde{\sigma} _ {N, P}^{2}$ is unbiased for $\mathop{\mathrm{MSFE}}\nolimits _ {N}$.

When $N=P$ we can improve estimation of the MSFE by flipping the procedure. Exchanging the roles of estimation and evaluation samples we obtain a second MSFE estimator, say $\widetilde{\omega} _ {N, P}^{2}$. The global estimator is their average $\widetilde{\sigma} _ {N, P}^{\ast 2}=\left(\widetilde{\sigma} _ {N, P}^{2}+\widetilde{\omega} _ {N, P}^{2}\right) / 2$. This estimator also has expectation MSFE ${\rule{0pt}{1ex}} _ {N}$ but has reduced variance.

The estimated MSFE $\widetilde{\sigma} _ {N, P}^{\ast 2}$ can be used for model selection. The quantity $\widetilde{\sigma} _ {N, P}^{\ast 2}$ is calculated for a set of proposed models. The selected model is the one with the smallest value of $\widetilde{\sigma} _ {N, P}^{\ast 2}$. The method is intuitive, general, and flexible, and does not rely on technical assumptions.

**Note (addendum).** Mathematical completion: Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. (independent of the random training/evaluation split of sizes $N \ge k$ and $P = n - N \ge 1$), $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1:N}) = k] = 1$ so $\widetilde{\beta} _ {N}$ is a.s. unique, and $\mathrm{MSFE} _ {N} := 𝔼[(Y _ {N+1} - X _ {N+1}^{\prime}\widetilde{\beta} _ {N})^{2}] \lt \infty$ (under random design this requires $𝔼[Y _ {1}^{2}] \lt \infty$ and $𝔼[\Vert X _ {1}^{\prime}(\sum _ {j=1}^{N}X _ {j}X _ {j}^{\prime})^{-1}\sum _ {j=1}^{N}X _ {j}Y _ {j}\Vert^{2}] \lt \infty$). Because each test pair $(Y _ {i}, X _ {i})$ ($i = N + 1, \dots, N + P$) is independent of $\widetilde{\beta} _ {N}$ and identically distributed, $(Y _ {i} - X _ {i}^{\prime}\widetilde{\beta} _ {N})^{2}$ has common expectation $\mathrm{MSFE} _ {N}$, proving $𝔼[\widetilde{\sigma} _ {N,P}^{2}] = P^{-1}\sum _ {i=N+1}^{N+P}\mathrm{MSFE} _ {N} = \mathrm{MSFE} _ {N}$. When $N = P = n/2$ and $𝔼[\widetilde{e} _ {N,N+1}^{4}] \lt \infty$, exchangeability of the two halves implies $\mathop{\mathrm{var}}\nolimits[\widetilde{\sigma} _ {N,P}^{2}] = \mathop{\mathrm{var}}\nolimits[\widetilde{\omega} _ {N,P}^{2}] =: v _ {N} \lt \infty$, so Cauchy–Schwarz (`Result (Cauchy-Schwarz Inequality B.32)`) gives $\mathop{\mathrm{var}}\nolimits[\widetilde{\sigma} _ {N,P}^{\ast2}] = \frac{1}{4}(2v _ {N} + 2\mathop{\mathrm{cov}}\nolimits(\widetilde{\sigma} _ {N,P}^{2}, \widetilde{\omega} _ {N,P}^{2})) \le v _ {N}$, with strict inequality whenever $ℙ[\widetilde{\sigma} _ {N,P}^{2} \ne \widetilde{\omega} _ {N,P}^{2}] \gt 0$.

**Note.** Defines hold-out evaluation using a training sample of size $N$ and test sample of size $P$, the out-of-sample MSFE estimator $\widetilde{\sigma} _ {N,P}^2$, and the two-fold swapped estimator $\widetilde{\sigma} _ {N,P}^{\ast2}$ when $N=P$. Section 28.7 Hold-Out Criterion. Source passage: Ch_28/Ch_28.md, lines 342-344, 348-366; manuscript p. 877-878.

---

### Definition (28.8 leave-one-out cross-validation criterion)

**Depends on:** none

**Statement.**
In Section 3.20 we defined the leave-one-out estimator as that obtained by applying an estimation formula to the sample omitting the $i^{t h}$ observation. This is identical to the hold-out problem as described previously, where the estimation sample is $N=n-1$ and the evaluation sample is $P=1$. The estimator obtained omitting observation $i$ is written as $\widehat{\beta} _ {(-i)}$. The prediction error is $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}$.

The out-of-sample mean squared error "estimate" is $\widetilde{e} _ {i}^{2}$. This is repeated $n$ times, once for each observation $i$, and the MSFE estimate is the average of the $n$ squared prediction errors

$$
    \mathrm{CV}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} .
$$

The estimator CV is called the **cross-validation** (CV) criterion. It is a natural generalization of the hold-out criterion and eliminates the two disadvantages described in the previous section. First, the CV criterion is an unbiased estimator of $\mathop{\mathrm{MSFE}}\nolimits _ {n-1}$, which is essentially the same as $\mathop{\mathrm{MSFE}}\nolimits _ {n}$. Thus CV is essentially unbiased for model selection. Second, the CV criterion does not depend on a random sorting of the observations. As there is no random component the criterion takes the same value in any implementation.

**Note (addendum).** Mathematical completion: Under i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ ($n \ge 2$) and any permutation-symmetric measurable estimator $\widehat{\beta} _ {n-1}$ for which $\widehat{\beta} _ {(-i)}$ exists a.s. and $\mathrm{MSFE} _ {n-1} := 𝔼[(Y _ {n} - X _ {n}^{\prime}\widehat{\beta} _ {(-n)})^{2}] \lt \infty$, exchangeability gives $(Y _ {i}, X _ {i}, \widehat{\beta} _ {(-i)}) \stackrel{d}{=} (Y _ {n}, X _ {n}, \widehat{\beta} _ {(-n)})$ with $(Y _ {i}, X _ {i}) \perp \widehat{\beta} _ {(-i)}$ for each $i = 1, \dots, n$, so linearity of expectation yields exact unbiasedness $𝔼[\mathrm{CV}] = n^{-1}\sum _ {i=1}^{n}𝔼[\widetilde{e} _ {i}^{2}] = \mathrm{MSFE} _ {n-1}$ without homoskedasticity or parametric correct specification (Stone (1974); Allen (1974)).

**Note.** Defines the leave-one-out prediction error $\widetilde{e} _ i=Y _ i-X _ i'\widehat{\beta} _ {(-i)}$ and the sample-averaged cross-validation criterion $\mathrm{CV}=n^{-1}\sum _ {i=1}^n\widetilde{e} _ i^2$ (differing by the factor $n^{-1}$ from the unscaled sum in (28.5)). Section 28.8 Cross-Validation Criterion. Source passage: Ch_28/Ch_28.md, lines 374-382; manuscript p. 878-879.

**Note (references).** (1) Allen, David M. (1974): “The relationship between variable selection and data augmentation and a method for prediction,” *Technometrics*, 16, 125-127. · [DOI 10.1080/00401706.1974.10489157](https://doi.org/10.1080/00401706.1974.10489157) (2) Stone, M. (1974): “Cross-validatory choice and assessment of statistical predictions,” *Journal of the Royal Statistical Society, Series B*, 36, 111-133. · [DOI 10.1111/j.2517-6161.1974.tb00994.x](https://doi.org/10.1111/j.2517-6161.1974.tb00994.x)

---

### Result (28.8 least squares cross-validation formula)

**Depends on:** Definition (28.8 leave-one-out cross-validation criterion), Theorem 3.7

**Regime.** Deterministic algebraic identity for linear least squares estimation with well-defined leverage values $h _ {ii}\lt1$; inherited: Theorem 3.7.

**Delivers.** Closed-form representation $\mathrm{CV}=n^{-1}\sum _ {i=1}^n(1-h _ {ii})^{-2}\widehat{e} _ i^2$ computed from a single full-sample least squares fit.

**Statement.**

$$
    \mathrm{CV}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {(-i)} & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {j}\right) \cr
    & =\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) \cr
    & =\left(𝑿 _ {(-i)}^{\prime} 𝑿 _ {(-i)}\right)^{-1} 𝑿 _ {(-i)}^{\prime} 𝒀 _ {(-i)} . \qquad (3.42)
    \end{aligned}
$$

**Proof.**
In least squares estimation the CV criterion has a simple computational implementation. Theorem 3.7 shows that the leave-one-out least squares estimator (3.42) equals

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\frac{1}{\left(1-h _ {i i}\right)}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widehat{e} _ {i}
$$

where $\widehat{e} _ {i}$ are the least squares residuals and $h _ {i i}$ are the leverage values. The prediction error thus equals

$$
    \widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}
$$

where the second equality is from Theorem 3.7. Consequently the CV criterion is

**Note (addendum).** Mathematical completion: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k \le n$ so $𝑿^{\prime}𝑿 \gt 0$ is invertible. First, by the rank-one determinant identity $\det(𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime}) = \det(𝑿^{\prime}𝑿)(1 - h _ {ii})$ where $0 \le h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} \le 1$ (`Theorem 3.6`), the deleted design matrix $𝑿 _ {(-i)}$ has full column rank $k$ if and only if $h _ {ii} \lt 1$ (counterexample at $h _ {i i} = 1$: a dummy regressor equal to ${1}$ solely at observation $i$ makes $𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)}$ singular and $\widehat{e} _ {i} = 0$, leaving $(1 - h _ {ii})^{-1}\widehat{e} _ {i} = 0/0$ undefined). When $h _ {ii} \lt 1$ for all $i = 1, \dots, n$, the Sherman–Morrison rank-one inverse formula (Horn and Johnson (2012, Section 0.7.4); `Theorem 3.7`) gives $(𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime})^{-1} = (𝑿^{\prime}𝑿)^{-1} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}$. Post-multiplying by $𝑿^{\prime}𝒀 - X _ {i}Y _ {i}$ and substituting $(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta}$ and $Y _ {i} - X _ {i}^{\prime}\widehat{\beta} = \widehat{e} _ {i}$ yields $\widehat{\beta} _ {(-i)} = \widehat{\beta} - (𝑿^{\prime}𝑿)^{-1}X _ {i}Y _ {i} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}(X _ {i}^{\prime}\widehat{\beta} - h _ {ii}Y _ {i}) = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}\widehat{e} _ {i}$, whence $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {(-i)} = \widehat{e} _ {i} + h _ {ii}(1 - h _ {ii})^{-1}\widehat{e} _ {i} = (1 - h _ {ii})^{-1}\widehat{e} _ {i}$ and $\mathrm{CV} = n^{-1}\sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\widehat{e} _ {i}^{2}$ (Allen (1974)).

**Note.** The two displays preceding the formula invoke Theorem 3.7 to express $\widehat{\beta} _ {(-i)}$ and $\widetilde{e} _ i=(1-h _ {ii})^{-1}\widehat{e} _ i$ in terms of full-sample residuals and leverage. Section 28.8 Cross-Validation Criterion. Source passage: Ch_28/Ch_28.md, lines 398-400; proof lines 384-396; manuscript p. 879.

**Note (references).** (1) Allen, David M. (1974): “The relationship between variable selection and data augmentation and a method for prediction,” *Technometrics*, 16, 125-127. · [DOI 10.1080/00401706.1974.10489157](https://doi.org/10.1080/00401706.1974.10489157) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Criteria.lean#L15-L31)

---

### Procedure (28.9 K-fold cross-validation)

**Depends on:** Definition (28.8 leave-one-out cross-validation criterion)

**Statement.**
There are two deficiencies with the CV criterion which can be alleviated by the closely related **K-fold cross-validation** criterion. The first deficiency is that CV calculation can be computationally costly when sample sizes are very large or the estimation method is other than least squares. For estimators other than least squares it may be necessary to calculate $n$ separate estimations. This can be computationally prohibitive in some contexts. A second deficiency is that the CV criterion, viewed as an estimator of $\mathop{\mathrm{MSFE}}\nolimits _ {n}$, has a high variance. The source is that the leave-one-out estimators $\widehat{\beta} _ {(-i)}$ have minimal variation across $i$ and are therefore highly correlated.

An alternative is is to split the sample into $K$ groups (or "folds") and treat each group as a hold-out sample. This effectively reduces the number of estimations from $n$ to $K$. (This $K$ is not the number of estimated coefficients. I apologize for the possible confusion in notation but this is the standard label.) A common choice is $K=10$, leading to what is known as **10-fold cross-validation**.

The method works by the following steps. This description is for estimation of a regression model $Y=g(X, \theta)+e$ with estimator $\widehat{\theta}$.

1. Randomly sort the observations.
2. Split the observations into **folds** $k=1, \ldots, K$ of (roughly) equal size $n _ {k} \simeq n / K$. Let $I _ {k}$ denote the observations in fold $k$.
3. For $k=1, . ., K$
    (a) Exclude fold $I _ {k}$ from the dataset. This produces a sample with $n-n _ {k}$ observations.
    (b) Calculate the estimator $\widehat{\theta} _ {(-k)}$ on this sample.
    (c) Calculate the prediction errors $\widetilde{e} _ {i}=Y _ {i}-g\left(X _ {i}, \widehat{\theta} _ {(-k)}\right)$ for $i \in I _ {k}$.
    (d) Calculate $\mathrm{CV} _ {k}=n _ {k}^{-1} \sum _ {i \in I _ {k}} \tilde{e} _ {i}^{2}$
4. Calculate $\mathrm{CV}=K^{-1} \sum _ {k=1}^{K} \mathrm{CV} _ {k}$.

If $K=n$ the method is identical to leave-one-out cross validation.

**Note (addendum).** Mathematical completion: Well-posedness requires $2 \le K \le n$ and partitioning $\lbrace1, \dots, n\rbrace$ into pairwise disjoint nonempty folds $I _ {1}, \dots, I _ {K}$ with $\bigsqcup _ {k=1}^{K}I _ {k} = \lbrace1, \dots, n\rbrace$: writing $n = q K + r$ ($q = \lfloor n/K \rfloor \ge 1$, $0 \le r \lt K$), $r$ folds have size $n _ {k} = q + 1$ and $K - r$ folds have size $n _ {k} = q$, assuming every training complement $\lbrace1, \dots, n\rbrace \setminus I _ {k}$ of size $n - n _ {k}$ identifies $\widehat{\theta} _ {(-k)}$. Note that Step 4 defines $\mathrm{CV} = K^{-1}\sum _ {k=1}^{K}\mathrm{CV} _ {k}$ as the unweighted fold average, which equals the observation-weighted average $n^{-1}\sum _ {i=1}^{n}\widetilde{e} _ {i}^{2} = n^{-1}\sum _ {k=1}^{K}n _ {k}\mathrm{CV} _ {k}$ whenever $K$ divides $n$ ($n _ {k} = n/K$ for all $k$, including $K = n$), and differs slightly by $O(n^{-1})$ weights when $r \ne 0$.

**Note.** Four-step K-fold cross-validation algorithm for a general regression estimator $\widehat{\theta}$, specializing to 10-fold CV when $K=10$ and to leave-one-out CV when $K=n$. Here $K$ denotes the number of folds rather than the parameter dimension. Section 28.9 K-Fold Cross-Validation. Source passage: Ch_28/Ch_28.md, lines 426-441; manuscript p. 880.

---

### Definition (28.9 K-fold CV standard error repeated CV and 1se rule)

**Depends on:** Procedure (28.9 K-fold cross-validation)

**Statement.**
A useful feature of K-fold CV is that we can calculate an approximate standard error. It is based on the approximation $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}] \simeq K^{-1} \mathop{\mathrm{var}}\nolimits\left[\mathrm{CV} _ {k}\right]$ which is based on the idea that $\mathrm{CV} _ {k}$ are approximately uncorrelated acros folds. This leads to the standard error

$$
    s(\mathrm{CV})=\sqrt{\frac{1}{K(K-1)} \sum _ {k=1}^{K}\left(\mathrm{CV} _ {k}-\mathrm{CV}\right)^{2}} .
$$

This is similar to a clustered variance formula, where the folds are treated as clusters. The standard error $s$ (CV) can be reported to assess the precision of CV as an estimate of the MSFE.

One disadvantage of K-fold cross-validation is that CV can be sensitive to the initial random sorting of the observations, leading to partially arbitrary results. This problem can be reduced by a technique called **repeated CV**, which repeats the K-fold CV algorithm $M$ times (each time with a different random sorting), leading to $M$ values of CV. These are averaged to produce the repeated CV value. As $M$ increases, the randomness due to sorting is eliminated. An associated standard error can be obtained by taking the square root of the average squared standard errors.

CV model selection is typically implemented by selecting the model with the smallest value of CV. An alternative implementation is known as the **one standard error (1se) rule** and selects the most parsimonious model whose value of CV is within one standard error of the minimum CV. The (informal)
idea is that models whose value of CV is within one standard error of one another are not statistically distinguishable, and all else held equal we should lean towards parsimony. The 1se rule is the default in the popular `cv.glmnet` R function. The 1se rule is an oversmoothing choice, meaning that it leans towards higher bias and reduced variance. In contrast, for inference many econometricians recommend undersmoothing bandwidths, which means selecting a less parsimonious model than the CV minimizing choice.

**Note (addendum).** Mathematical completion: As shown by Bengio and Grandvalet (2004, Theorem 1) and Bengio and Grandvalet (2004, Theorem 2), the fold losses $\mathrm{CV} _ {1}, \dots, \mathrm{CV} _ {K}$ ($2 \le K \le n$) are *not* uncorrelated because any two training complements ($k \ne \ell$) overlap on $n - 2(n/K)$ observations: under i.i.d. data with equal fold sizes $n _ {k} = n/K$ and $𝔼[\widetilde{e} _ {i}^{4}] \lt \infty$, exchangeability gives $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}] = K^{-1}\sigma _ {\mathrm{fold}}^{2} + \frac{K - 1}{K}\gamma _ {\mathrm{fold}}$ where $\sigma _ {\mathrm{fold}}^{2} = \mathop{\mathrm{var}}\nolimits[\mathrm{CV} _ {1}]$ and $\gamma _ {\mathrm{fold}} = \mathop{\mathrm{cov}}\nolimits(\mathrm{CV} _ {1}, \mathrm{CV} _ {2})$, whereas $𝔼[s(\mathrm{CV})^{2}] = K^{-1}(\sigma _ {\mathrm{fold}}^{2} - \gamma _ {\mathrm{fold}}) = \mathop{\mathrm{var}}\nolimits[\mathrm{CV}] - \gamma _ {\mathrm{fold}}$, so $s(\mathrm{CV})^{2}$ underestimates $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}]$ whenever $\gamma _ {\mathrm{fold}} \gt 0$ (and no universally unbiased estimator of $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}]$ exists). In repeated $K$-fold CV over $M$ conditionally i.i.d. random permutations $\pi _ {1}, \dots, \pi _ {M}$ given the sample $𝒟$, the conditional WLLN (`Theorem 6.1`) yields $M^{-1}\sum _ {m=1}^{M}\mathrm{CV}(\pi _ {m}) \xrightarrow{p} 𝔼 _ {\pi}[\mathrm{CV}(\pi) \mid 𝒟]$ as $M \to \infty$, eliminating partition-Monte-Carlo noise while retaining the irreducible sample variance $\mathop{\mathrm{var}}\nolimits(𝔼 _ {\pi}[\mathrm{CV}(\pi) \mid 𝒟]) \gt 0$.

**Note.** Defines the fold-based standard error $s(\mathrm{CV})$, repeated CV across $M$ random sortings, and the one standard error (1se) model selection rule. Section 28.9 K-Fold Cross-Validation. Source passage: Ch_28/Ch_28.md, lines 443-454; manuscript p. 880-881.

**Note (references).** (1) Bengio, Yoshua and Yves Grandvalet (2004): “No unbiased estimator of the variance of K-fold cross-validation,” *Journal of Machine Learning Research*, 5, 1089-1105. · No DOI, ISBN or JSTOR identifier found.

---

[Previous part](part_01.md) · [Next part](part_03.md)
