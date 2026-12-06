[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.14 conservativeness of HC3)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Assumption 4.1, Assumption 4.2, Theorem 4.2

**Regime.** i.i.d. linear regression with finite second moments allowing conditional heteroskedasticity, with the leave-one-out estimators defined; inherited: Assumptions 4.1 and 4.2

**Delivers.** the conditional expected HC3 covariance estimate weakly exceeds the OLS covariance matrix

**Statement.**
Another interesting calculation shows that in general (that is, without assuming homoskedasticity) the HC3 estimator is biased away from zero.

This means that the HC3 estimator is conservative in the sense that it is weakly larger (in expectation) than the correct variance for any realization of $𝑿$.

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

**Proof.**
Indeed, using the definition of the prediction errors (3.44)

$$
    \widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=e _ {i}-X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)
$$

so

$$
    \tilde{e} _ {i}^{2}=e _ {i}^{2}-2 X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right) e _ {i}+\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2} .
$$

Note that $e _ {i}$ and $\widehat{\beta} _ {(-i)}$ are functions of non-overlapping observations and are thus independent. Hence $𝔼\left[\left(\widehat{\beta} _ {(-i)}-\beta\right) e _ {i} \mid 𝑿\right]=0$ and

$$
    \begin{aligned}
    𝔼\left[\tilde{e} _ {i}^{2} \mid 𝑿\right] & =𝔼\left[e _ {i}^{2} \mid 𝑿\right]-2 X _ {i}^{\prime} 𝔼\left[\left(\widehat{\beta} _ {(-i)}-\beta\right) e _ {i} \mid 𝑿\right]+𝔼\left[\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2} \mid 𝑿\right] \cr
    & =\sigma _ {i}^{2}+𝔼\left[\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {(-i)}-\beta\right)\right)^{2} \mid 𝑿\right] \cr
    & \geq \sigma _ {i}^{2} .
    \end{aligned}
$$

It follows that

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[\widetilde{e} _ {i}^{2} \mid 𝑿\right]\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & \geq\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \sigma _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}=𝑽 _ {\widehat{\beta}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Exact hypotheses require $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2` (specifically $𝔼[𝒆 \mid 𝑿] = 𝟎$ and conditional uncorrelatedness $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ for $i \ne j$, with $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2} \lt \infty$ a.s.), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event so that $𝑿 _ {(-i)}'𝑿 _ {(-i)} = 𝑿'𝑿 - X _ {i}X _ {i}'$ is invertible for every $i = 1, \dots, n$ (`Theorem A.1` item 8 gives $\det(𝑿'𝑿 - X _ {i}X _ {i}') = (1 - h _ {ii})\det(𝑿'𝑿) \gt 0 \iff h _ {ii} \lt 1$, and `Result (A.6 Sherman-Morrison formula)` then gives the inverse). Explicitly, on $\lbrace\bar{h} \lt 1\rbrace$, $\widehat{\beta} _ {(-i)} - \beta = (𝑿 _ {(-i)}'𝑿 _ {(-i)})^{-1}\sum _ {j \ne i}X _ {j}e _ {j}$, so `Theorem 2.3` and $𝔼[e _ {j}e _ {i} \mid 𝑿] = 0$ ($j \ne i$) give $𝔼[(\widehat{\beta} _ {(-i)} - \beta)e _ {i} \mid 𝑿] = (𝑿 _ {(-i)}'𝑿 _ {(-i)})^{-1}\sum _ {j \ne i}X _ {j}𝔼[e _ {j}e _ {i} \mid 𝑿] = 𝟎$ a.s., while $𝔼[(X _ {i}'(\widehat{\beta} _ {(-i)} - \beta))^{2} \mid 𝑿] = X _ {i}'\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {(-i)} \mid 𝑿]X _ {i} = (1 - h _ {ii})^{-2}\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} \ge 0$. Substituting into (4.39) yields the exact closed-form upward Loewner bias $𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} \mid 𝑿] - 𝑽 _ {\widehat{\beta}} = (𝑿'𝑿)^{-1}\bigl[\sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\bigl(\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2}\bigr)X _ {i}X _ {i}'\bigr] (𝑿'𝑿)^{-1} \ge 𝟎$, which parallels (cf.) the jackknife upward-bias inequality of Efron and Stein (1981, Theorem 2), although that inequality concerns the deleted-sample statistics rather than $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ (Chesher and Jewitt (1987)).

**Note.** Section 4.14 expands the deleted squared prediction error and substitutes its conditional expectation in the HC3 formula. Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 927-927, 959-959; proof lines 928-957; manuscript p. 115.

**Note (references).** (1) Chesher, Andrew and Ian Jewitt (1987): “The bias of a heteroskedasticity consistent covariance matrix estimator,” *Econometrica*, 55, 1217-1222. · [DOI 10.2307/1911269](https://doi.org/10.2307/1911269) (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2022-L2164)
