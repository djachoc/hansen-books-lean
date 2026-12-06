[Econometrics: records](../README.md) / [`ch28`](README.md)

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
