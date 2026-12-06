[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.10 conditional variance of standardized residuals)

**Depends on:** Definition (4.10 standardized residuals), Result (4.10 conditional moments of residuals), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity and the standardized residuals defined; inherited: Assumptions 4.1–4.3

**Delivers.** conditional second moment and variance of each standardized residual equal the error variance

**Statement.**

$$
    \mathop{\mathrm{var}}\nolimits\left[\bar{e} _ {i} \mid 𝑿\right]=𝔼\left[\bar{e} _ {i}^{2} \mid 𝑿\right]=\sigma^{2}
$$

and thus these standardized residuals have the same bias and variance as the original errors when the latter are homoskedastic.

**Proof.**
From the above calculations, under homoskedasticity,

$$
    \mathop{\mathrm{var}}\nolimits[\overline{𝒆} \mid 𝑿]=𝑴^{\ast 1 / 2} 𝑴 𝑴^{\ast 1 / 2} \sigma^{2}
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (Horn, Horn, and Duncan (1975)). Conditional on $𝑿$, $𝔼[\bar{𝒆} \mid 𝑿] = 𝑴^{\ast1/2}𝑴𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., and the $(i, i)$ diagonal entry of $\mathop{\mathrm{var}}\nolimits[\bar{𝒆} \mid 𝑿] = 𝑴^{\ast1/2}𝑴𝑴^{\ast1/2}\sigma^{2}$ equals $(1 - h _ {ii})^{-1/2}M _ {ii}(1 - h _ {ii})^{-1/2}\sigma^{2} = (1 - h _ {ii})^{-1}(1 - h _ {ii})\sigma^{2} = \sigma^{2}$ (note that off-diagonal covariances $\mathop{\mathrm{cov}}\nolimits(\bar{e} _ {i}, \bar{e} _ {j} \mid 𝑿) = -P _ {ij}(1 - h _ {ii})^{-1/2}(1 - h _ {jj})^{-1/2}\sigma^{2}$ remain nonzero in general, and under heteroskedasticity $𝔼[\bar{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})\sigma _ {i}^{2} + (1 - h _ {ii})^{-1}\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} = \sigma _ {i}^{2} + (1 - h _ {ii})^{-1}\sum _ {j \ne i}P _ {ij}^{2}(\sigma _ {j}^{2} - \sigma _ {i}^{2})$ differs from $\sigma _ {i}^{2}$ unless $\sigma _ {j}^{2}$ is constant).

**Note.** The paragraph following (4.29) gives the covariance matrix and reads off the scalar variance. Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 650-654; proof lines 642-646; manuscript p. 109.

**Note (references).** (1) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L353-L405)
