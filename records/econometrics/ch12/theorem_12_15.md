[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.15

**Depends on:** Theorem 12.10, Definition (12.28 control function regression), Definition (12.29 control function Wald and F endogeneity tests)

**Regime.** exact conditional normality e &#124; X, Z ~ N(0, sigma^2) under H_0: E[X_2 e] = 0

**Delivers.** exact null distribution F ~ F(k_2, n - k_1 - 2k_2) and exact size alpha of the control-function F test

**Statement.**
**Theorem 12.15** Suppose $e \mid X, Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. Under $ℍ _ {0}, \mathrm{\nobreakspace F} \sim F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right)$. Let $c _ {1-\alpha}$ solve $ℙ\left[F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right) \leq c _ {1-\alpha}\right]=1-\alpha$. The test "Reject $ℍ _ {0}$ if $\mathrm{F}\gt$ $c _ {1-\alpha}$ " has exact size $\alpha$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

**Proof.**
Notice that $𝔼\left[X _ {2} e\right]=0$ if and only if $𝔼\left[u _ {2} e\right]=0$, so the hypothesis can be restated as $ℍ _ {0}: \alpha=0$ against $ℍ _ {1}: \alpha \neq 0$. Thus a natural test is based on the Wald statistic $W$ for $\alpha=0$ in the control function regression (12.28). Under Theorem 12.9, Theorem 12.10, and $ℍ _ {0}, W$ is asymptotically chi-square with $k _ {2}$ degrees of freedom. In addition, under the normal regression assumption the $F$ statistic has an exact $F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right)$ distribution. We accept the null hypothesis that $X _ {2}$ is exogenous if $W$ (or F) is smaller than the critical value, and reject in favor of the hypothesis that $X _ {2}$ is endogenous if the statistic is larger than the critical value.

**Note (printed slip).** The justification paragraph cites 'the control function regression (12.28)'; read '(12.59)' (or '(12.63)').

**Note (addendum).** Mathematical completion: Precise finite-sample hypotheses for `Theorem 12.15` (Wu (1973, Theorem 2)) are $n \gt k _ {1} + 2k _ {2}$, $\sigma^{2} \gt 0$, joint conditional normality $𝒆 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ across the $n$ sample observations (note that $𝔼[𝒆 \mid 𝑿, 𝒁] = 0$ already encodes the null hypothesis $ℍ _ {0}$ in conditional-mean form, since $𝔼[X _ {2i}e _ {i}] = 𝔼[X _ {2i}𝔼[e _ {i} \mid 𝑿, 𝒁]] = 0$ and $𝔼[Z _ {i}e _ {i}] = 0$ by `Theorem 2.1` and `Theorem 2.3`; under joint normality of $(Y, X, Z)$, uncorrelatedness $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ together with $𝔼[Z e] = 0$ is equivalent to $e \perp (X, Z)$ and hence $𝒆 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$!), almost-sure full column rank $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}, 𝑿 _ {2}, \widehat{𝑼} _ {2}]) = k _ {1} + 2k _ {2}$ (requiring $\ell _ {2} \ge k _ {2}$, $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$, $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$, and $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$), and definition of $\mathrm{F} = W^{0}/k _ {2} = \frac{\widehat{\alpha}^{\prime}(\widehat{𝑼} _ {2}^{\prime}𝑴 _ {𝑿}\widehat{𝑼} _ {2})\widehat{\alpha}/k _ {2}}{\widehat{\boldsymbol{\nu}}^{\prime}\widehat{\boldsymbol{\nu}}/(n - k _ {1} - 2k _ {2})}$ using the degrees-of-freedom-adjusted residual variance denominator $n - k _ {1} - 2k _ {2}$. Because $\widehat{𝑼} _ {2} = (𝑰 _ {n} - 𝑷 _ {𝒁})𝑿 _ {2}$ is a deterministic measurable function of $(𝑿, 𝒁)$ and under $ℍ _ {0}$ we have $𝒀 = 𝑿 _ {1}\beta _ {1} + 𝑿 _ {2}\beta _ {2} + \widehat{𝑼} _ {2}\cdot 0 + 𝒆$, `Theorem 12.10` (with total regressor dimension $k _ {1} + 2k _ {2}$ and restriction dimension $q = k _ {2}$) delivers $\mathrm{F} \sim F(k _ {2}, n - k _ {1} - 2k _ {2})$ conditionally on $(𝑿, 𝒁)$ and hence unconditionally; continuity of the $F(k _ {2}, n - k _ {1} - 2k _ {2})$ CDF yields exact finite-sample size $ℙ(\mathrm{F} \gt c _ {1-\alpha} \mid ℍ _ {0}) = \alpha$.

**Note.** The paragraph preceding (12.63) reduces $ℍ _ 0$ to $\alpha = 0$ in the $(k _ 1 + 2k _ 2)$-regressor control function regression and invokes Theorem 12.10 (note that $\widehat{u} _ 2$ is a deterministic function of $(𝑿, 𝒁)$, so classical normal regression theory conditional on $(𝑿, 𝒁)$ applies when $F = W^0 / k _ 2$ uses the degrees-of-freedom-adjusted variance estimator). Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2061-2061; proof lines 2043-2043; manuscript p. 373.

**Note (references).** (1) Wu, De-Min (1973): “Alternative tests of independence between stochastic regressors and disturbances,” *Econometrica*, 41, 733-750. · [DOI 10.2307/1914093](https://doi.org/10.2307/1914093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L1686-L1830)
