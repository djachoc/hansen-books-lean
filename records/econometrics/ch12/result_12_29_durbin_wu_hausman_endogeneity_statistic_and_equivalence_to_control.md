[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.29 control function Wald and F endogeneity tests)

**Regime.** deterministic sample algebra for T = W^0 and full-contrast invariance under common sigma_hat^2 from (12.63); conditional homoskedasticity under H_0 for the Hausman variance difference

**Delivers.** Durbin-Wu-Hausman contrast statistic T in (12.64) and exact algebraic equalities between subvector T, full-contrast (beta_hat - beta_tilde), and control-function homoskedastic Wald statistic W^0

**Statement.**
There is an alternative (and traditional) way to derive a test for endogeneity. Under $ℍ _ {0}$, both OLS and 2SLS are consistent estimators. But under $ℍ _ {1}$ they converge to different values. Thus the difference between the OLS and 2SLS estimators is a valid test statistic for endogeneity. It also measures what we often care most about - the impact of endogeneity on the parameter estimates. This literature was developed under the assumption of conditional homoskedasticity (and it is important for these results) so we assume this condition for the development of the statistic.

Let $\widehat{\beta}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ be the OLS estimator and let $\widetilde{\beta}=\left(\widetilde{\beta} _ {1}, \widetilde{\beta} _ {2}\right)$ be the 2SLS estimator. Under $ℍ _ {0}$ and homoskedasticity the OLS estimator is Gauss-Markov efficient so by the Hausman equality

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right] & =\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {2}\right]-\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {2}\right] \cr
    & =\left(\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)^{-1}-\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\right) \sigma^{2}
    \end{aligned}
$$

where $𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}, 𝑷 _ {1}=𝑿 _ {1}\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}$, and $𝑴 _ {1}=𝑰 _ {n}-𝑷 _ {1}$. Thus a valid test statistic for $ℍ _ {0}$ is

$$
    T=\frac{\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right)^{\prime}\left(\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)^{-1}-\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\right)^{-1}\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right)}{\widehat{\sigma}^{2}} \qquad (12.64)
$$

for some estimator $\widehat{\sigma}^{2}$ of $\sigma^{2}$. Durbin (1954) first proposed $T$ as a test for endogeneity in the context of IV estimation setting $\widehat{\sigma}^{2}$ to be the least squares estimator of $\sigma^{2}$. Wu (1973) proposed $T$ as a test for endogeneity in the context of 2SLS estimation, considering a set of possible estimators $\widehat{\sigma}^{2}$ including the regression estimator from (12.63). Hausman (1978) proposed a version of $T$ based on the full contrast $\widehat{\beta}-\widetilde{\beta}$, and observed that it equals the regression Wald statistic $W^{0}$ described earlier. In fact, when $\widehat{\sigma}^{2}$ is the regression estimator from (12.63) the statistic (12.64) algebraically equals both $W^{0}$ and the version of (12.64) based on the full contrast $\widehat{\beta}-\widetilde{\beta}$. We show these equalities below. Thus these three approaches yield exactly the same statistic except for possible differences regarding the choice of $\widehat{\sigma}^{2}$. Since the regression $F$ test described earlier has an exact $F$ distribution in the normal sampling model and thus can exactly control test size, this is the preferred version of the test. The general class of tests are called **Durbin-Wu-Hausman** tests, **Wu-Hausman** tests, or **Hausman** tests, depending on the author.

When $k _ {2}=1$ (there is one right-hand-side endogenous variable), which is quite common in applications, the endogeneity test can be equivalently expressed at the t-statistic for $\widehat{\alpha}$ in the estimated control function. Thus it is sufficient to estimate the control function regression and check the t-statistic for $\widehat{\alpha}$. If $\vert\widehat{\alpha}\vert\gt2$ then we can reject the hypothesis that $X _ {2}$ is exogenous for $\beta$.

**Referenced equations:**

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

**Proof.**
We now show the equality of the various statistics.

We first show that the statistic (12.64) is not altered if based on the full contrast $\widehat{\beta}-\widetilde{\beta}$. Indeed, $\widehat{\beta} _ {1}-\widetilde{\beta} _ {1}$ is a linear function of $\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}$, so there is no extra information in the full contrast. To see this, observe that given $\widehat{\beta} _ {2}$ we can solve by least squares to find

$$
    \widehat{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime}\left(𝒀-𝑿 _ {2} \widehat{\beta} _ {2}\right)\right)
$$

and similarly

$$
    \widetilde{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime}\left(𝒀-𝑷 _ {𝒁} 𝑿 _ {2} \widetilde{\beta}\right)\right)=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime}\left(𝒀-𝑿 _ {2} \widetilde{\beta}\right)\right)
$$

the second equality because $𝑷 _ {𝒁} 𝑿 _ {1}=𝑿 _ {1}$. Thus

$$
    \begin{aligned}
    \widehat{\beta} _ {1}-\widetilde{\beta} _ {1} & =\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}\left(𝒀-𝑿 _ {2} \widehat{\beta} _ {2}\right)-\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}\left(𝒀-𝑷 _ {𝒁} 𝑿 _ {2} \widetilde{\beta}\right) \cr
    & =\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime} 𝑿 _ {2}\left(\widetilde{\beta} _ {2}-\widehat{\beta} _ {2}\right)
    \end{aligned}
$$

as claimed.

We next show that $T$ in (12.64) equals the homoskedastic Wald statistic $W^{0}$ for $\widehat{\alpha}$ from the regression (12.63). Consider the latter regression. Since $𝑿 _ {2}$ is contained in $𝑿$ the coefficient estimate $\widehat{\alpha}$ is invariant to replacing $\widehat{𝑼} _ {2}=𝑿 _ {2}-\widehat{𝑿} _ {2}$ with $-\widehat{𝑿} _ {2}=-𝑷 _ {𝒁} 𝑿 _ {2}$. By the FWL representation, setting $𝑴 _ {𝑿}=$ $𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$,

$$
    \widehat{\alpha}=-\left(\widehat{𝑿} _ {2}^{\prime} 𝑴 _ {𝑿} \widehat{𝑿} _ {2}\right)^{-1} \widehat{𝑿} _ {2}^{\prime} 𝑴 _ {𝑿} 𝒀=-\left(𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀 .
$$

It follows that

$$
    W^{0}=\frac{𝒀^{\prime} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\left(𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀}{\widehat{\sigma}^{2}} .
$$

Our goal is to show that $T=W^{0}$. Define $\widetilde{𝑿} _ {2}=\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝑿 _ {2}$ so $\widehat{\beta} _ {2}=\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1} \widetilde{𝑿} _ {2}^{\prime} 𝒀$. Then using $\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)\left(𝑰 _ {n}-𝑷 _ {1}\right)=\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)$ and defining $𝑸=\widetilde{𝑿} _ {2}\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1} \widetilde{𝑿} _ {2}^{\prime}$ we find

$$
    \begin{aligned}
    & \boldsymbol{\Delta} \stackrel{\text { def }}{=}\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)\left(\widetilde{\beta} _ {2}-\widehat{\beta} _ {2}\right) \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝒀-\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1} \widetilde{𝑿} _ {2}^{\prime} 𝒀 \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)\left(𝑰 _ {n}-𝑸\right) 𝒀 \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}-𝑷 _ {𝒁} 𝑸\right) 𝒀 \cr
    & =𝑿 _ {2}^{\prime} 𝑷 _ {𝒁}\left(𝑰 _ {n}-𝑷 _ {1}-𝑸\right) 𝒀 \cr
    & =𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀 .
    \end{aligned}
$$

The third-to-last equality is $𝑷 _ {1} 𝑸=0$ and the final uses $𝑴 _ {𝑿}=𝑰 _ {n}-𝑷 _ {1}-𝑸$. We also calculate that

$$
    \begin{aligned}
    & 𝑸^{\ast} \stackrel{\text { def }}{=}\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)\left(\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)^{-1}-\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\right)\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right) \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}-\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑸\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)\right) 𝑿 _ {2} \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}-𝑷 _ {𝒁} 𝑸 𝑷 _ {𝒁}\right) 𝑿 _ {2} \cr
    & =𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2} .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    T & =\frac{\boldsymbol{\Delta}^{\prime} 𝑸^{\ast-1} \boldsymbol{\Delta}}{\widehat{\sigma}^{2}} \cr
    & =\frac{𝒀^{\prime} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\left(𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀}{\widehat{\sigma}^{2}} \cr
    & =W^{0}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** For the $k _ 2 = 1$ case, the statement prints 'If $\vert\widehat{\alpha}\vert \gt 2$ then we can reject the hypothesis that $X _ 2$ is exogenous for $\beta$'; read $\text{'}\vert t\vert \gt 2$' (for the $t$-statistic on $\widehat{\alpha}$) in place of $\text{'}\vert\widehat{\alpha}\vert \gt 2$'.

**Note (printed slip).** In the first part of the proof, the displays for $\widetilde{\beta} _ 1$ and $\widehat{\beta} _ 1 - \widetilde{\beta} _ 1$ omit the subscript ${2}$ on $\widetilde{\beta} _ 2$ in three places ($𝑷 _ {𝒁}𝑿 _ 2\widetilde{\beta}$ and $𝑿 _ 2\widetilde{\beta}$).

**Note (addendum).** Mathematical completion: Complete matrix-algebraic verification of all claims in `Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)` and their exact finite-sample rank hypotheses (Durbin (1954, Section 2); Wu (1973, Section 2); Hausman (1978, Theorem 2.1)): (1) *Exact invertibility hypothesis for (12.64) and* $W^{0}$: Assume $𝒁^{\prime}𝒁 \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$ (so $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \gt 0$), $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} = 𝑿 _ {2}^{\prime}(𝑰 _ {n} - 𝑷 _ {𝒁})𝑿 _ {2} \gt 0$ (which automatically implies $𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} = 𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} + \widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$!), and $\widehat{\sigma}^{2} \gt 0$. Notice that $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \lt 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2}$ in the strict Loewner order (`Theorem A.4`) if and only if $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$! Hence (Horn and Johnson (2012, Corollary 7.7.4), applied to $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \preceq 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} - \varepsilon 𝑰$ with $\varepsilon := \lambda _ {\min}(\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2}) \gt 0$, which gives strict order reversal), the variance-difference matrix $𝑽 _ {\Delta,2} := (𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2})^{-1} - (𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})^{-1}$ is *strictly positive definite and invertible* if and only if both $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \gt 0$ and $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$ (which also ensures $𝑸^{\ast} = 𝑿 _ {2}^{\prime}𝑷 _ {𝒁}𝑴 _ {𝑿}𝑷 _ {𝒁}𝑿 _ {2} \gt 0$ in the proof!). (2) *Hausman covariance equality under* $\mathop{\mathrm{Var}}\nolimits(𝒆 \mid 𝑿, 𝒁) = \sigma^{2}𝑰 _ {n}$: Writing $𝑷 _ {2} := 𝑷 _ {𝒁} - 𝑷 _ {1}$, since $𝑷 _ {2}𝑴 _ {1} = 𝑷 _ {2}$ we have $\mathop{\mathrm{Cov}}\nolimits(\widetilde{\beta} _ {2}, \widehat{\beta} _ {2} \mid 𝑿, 𝒁) = \sigma^{2}(𝑿 _ {2}^{\prime}𝑷 _ {2}𝑿 _ {2})^{-1}𝑿 _ {2}^{\prime}𝑷 _ {2}𝑴 _ {1}𝑿 _ {2}(𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})^{-1} = \sigma^{2}(𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})^{-1} = \mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} \mid 𝑿, 𝒁)$, hence $\mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} - \widetilde{\beta} _ {2} \mid 𝑿, 𝒁) = \mathop{\mathrm{Var}}\nolimits(\widetilde{\beta} _ {2} \mid 𝑿, 𝒁) + \mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} \mid 𝑿, 𝒁) - 2\mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} \mid 𝑿, 𝒁) = \sigma^{2}𝑽 _ {\Delta,2}$ (Hausman (1978, Lemma 2.1); Newey and McFadden (1994, Theorem 5.3)). (3) *Pseudoinverse requirement for the full contrast* $\widehat{\beta} - \widetilde{\beta}$ *when* $k _ {1} \ge 1$: Part 1 of the proof shows $\widehat{\beta} - \widetilde{\beta} = 𝑳(\widehat{\beta} _ {2} - \widetilde{\beta} _ {2})$ where $𝑳 := \binom{-(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑿 _ {2}}{𝑰 _ {k _ {2}}} \in ℝ^{k \times k _ {2}}$ has full column rank $k _ {2}$. Consequently, the $k \times k$ full-contrast variance matrix $\sigma^{2}𝑳𝑽 _ {\Delta,2}𝑳^{\prime}$ has *deficient rank* $k _ {2} \lt k$ whenever $k _ {1} \ge 1$ and *cannot* be inverted by an ordinary inverse! Using the Moore–Penrose pseudoinverse (`Definition (A.6 Moore-Penrose generalized inverse)`), set $𝑩 := 𝑳𝑽 _ {\Delta,2}^{1/2} \in ℝ^{k \times k _ {2}}$ ($\mathop{\mathrm{rank}}\nolimits(𝑩) = k _ {2}$), so $(𝑩𝑩^{\prime})^{+} = 𝑩(𝑩^{\prime}𝑩)^{-2}𝑩^{\prime}$; then for $d := \widehat{\beta} _ {2} - \widetilde{\beta} _ {2} = 𝑽 _ {\Delta,2}^{1/2}w$, $(𝑳d)^{\prime}(𝑳𝑽 _ {\Delta,2}𝑳^{\prime})^{+}(𝑳d) = w^{\prime}𝑩^{\prime}𝑩(𝑩^{\prime}𝑩)^{-2}𝑩^{\prime}𝑩w = w^{\prime}w = d^{\prime}𝑽 _ {\Delta,2}^{-1}d$, proving exact equality of the full-contrast Moore–Penrose Hausman statistic with $T$ in (12.64)! (4) *Orthogonal projector step* $𝑴 _ {𝑿} = 𝑰 _ {n} - 𝑷 _ {1} - 𝑸$: Since $\widetilde{𝑿} _ {2} = 𝑴 _ {1}𝑿 _ {2} \perp \mathop{\mathrm{col}}\nolimits(𝑿 _ {1})$ and $\mathop{\mathrm{col}}\nolimits(𝑿) = \mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \oplus^{\perp} \mathop{\mathrm{col}}\nolimits(\widetilde{𝑿} _ {2})$, the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ decomposes additively as $𝑷 _ {𝑿} = 𝑷 _ {1} + 𝑸$ with $𝑷 _ {1}𝑸 = 0$, hence $𝑴 _ {𝑿} = 𝑰 _ {n} - 𝑷 _ {1} - 𝑸$. Note finally that under conditional *heteroskedasticity*, OLS is no longer asymptotically efficient under $ℍ _ {0}$, so $\widehat{\mathop{\mathrm{var}}\nolimits}(\widetilde{\beta} _ {2}) - \widehat{\mathop{\mathrm{var}}\nolimits}(\widehat{\beta} _ {2})$ can fail to be positive semidefinite and one should always use the robust control-function Wald statistic $W$ (`Theorem 12.14`) instead of (12.64).

**Note.** The two-part matrix-algebra proof appears at the end of Section 12.29 following the empirical illustration. Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2065-2084; proof lines 2088-2159; manuscript p. 373-374.

**Note (references).** (1) Durbin, James (1954): “Errors in variables,” *Review of the International Statistical Institute*, 22, 23-32. · [DOI 10.2307/1401917](https://doi.org/10.2307/1401917) (2) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) Wu, De-Min (1973): “Alternative tests of independence between stochastic regressors and disturbances,” *Econometrica*, 41, 733-750. · [DOI 10.2307/1914093](https://doi.org/10.2307/1914093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L710-L1206). Also: [`result_12_29_durbin_wu_hausman_endogeneity_hausman_cov`](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L1208-L1318)
