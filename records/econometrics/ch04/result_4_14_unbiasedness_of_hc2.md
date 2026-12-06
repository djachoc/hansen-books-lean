[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.14 unbiasedness of HC2)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Result (4.10 conditional variance of standardized residuals), Assumption 4.3, Exercise 4.11

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity and the HC2 adjustment defined; inherited: Assumptions 4.1–4.3

**Delivers.** unbiasedness of the HC2 covariance estimator conditional on the design

**Statement.**
By a similar calculation (again under homoskedasticity) we can calculate that the HC2 estimator is unbiased

$$
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} . \qquad (4.41)
$$

(See Exercise 4.11.)

**Proof.** Not proved in source. The book says: "(See Exercise 4.11.)"

**Note (addendum).** Mathematical completion (omitted proof of (4.41)): Assume $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3` (or $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s.), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (making the result self-contained without unverified `Exercise 4.11`; if $h _ {i i} = 1$ for any $i$, $\mathrm{HC2}$ is undefined). Pulling the $\sigma(𝑿)$-measurable matrices $(𝑿'𝑿)^{-1}$ and $(1 - h _ {i i})^{-1}X _ {i}X _ {i}'$ out of the conditional expectation via `Theorem 2.3` and substituting $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})\sigma^{2}$ from (4.27) gives $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \mid 𝑿]$ ${} = (𝑿'𝑿)^{-1}\bigl(\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}X _ {i}X _ {i}'𝔼[\widehat{e} _ {i}^{2} \mid 𝑿]\bigr)(𝑿'𝑿)^{-1}$ ${} = (𝑿'𝑿)^{-1}\bigl(\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}(1 - h _ {ii})\sigma^{2}X _ {i}X _ {i}'\bigr)(𝑿'𝑿)^{-1}$ ${} = \sigma^{2}(𝑿'𝑿)^{-1}(𝑿'𝑿)(𝑿'𝑿)^{-1}$ ${} = \sigma^{2}(𝑿'𝑿)^{-1}$ ${} = 𝑽 _ {\widehat{\beta}}$ (Horn, Horn, and Duncan (1975)). Under general heteroskedasticity (`Assumption 4.2` without `Assumption 4.3`), using $\sum _ {j \ne i}P _ {ij}^{2} = h _ {ii}(1 - h _ {ii})$ gives $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \mid 𝑿] - 𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}\bigl[\sum _ {i=1}^{n}(1 - h _ {ii})^{-1}X _ {i}X _ {i}'\sum _ {j \ne i}P _ {ij}^{2}(\sigma _ {j}^{2} - \sigma _ {i}^{2})\bigr] (𝑿'𝑿)^{-1}$.

**Note.** The text refers to a calculation similar to the preceding HC0 calculation. The book defers the proof to Exercise 4.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 917-923; manuscript p. 115.

**Note (references).** (1) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1979-L2020)
