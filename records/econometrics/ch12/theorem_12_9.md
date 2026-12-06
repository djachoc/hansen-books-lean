[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.9

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Regime.** i.i.d.; model (12.48) with E[Y^4] < inf, E&#124;&#124;Z&#124;&#124;^4 < inf, A' E[ZZ'] A > 0, A_hat ->\_p A, W_hat_i = (W_1i, W_hat_2i), under H_0: beta_2 = 0

**Delivers.** null asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, V_beta) with unadjusted sandwich estimator V_hat_beta ->\_p V_beta and chi^2_q limit of W

**Statement.**
**Theorem 12.9** Take model (12.48) with $𝔼\left[Y^{4}\right]\lt\infty, 𝔼\Vert Z\Vert^{4}\lt\infty, 𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\gt$ $0, \widehat{𝑨} \rightarrow _ {p} 𝑨$, and $\widehat{W} _ {i}=\left(W _ {1 i}, \widehat{W} _ {2 i}\right)$. Under $ℍ _ {0}: \beta _ {2}=0$, as $n \rightarrow \infty, \sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ }$ $\mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}$ is given in (12.51). For $\widehat{𝑽} _ {\beta}$ given in (12.52), $\widehat{𝑽} _ {\beta} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$. Furthermore, $W \underset{d}{\longrightarrow} \chi _ {q}^{2}$ where $q=\mathop{\mathrm{dim}}\nolimits\left(\beta _ {2}\right)$. For $c$ satisfying $\alpha=1-G _ {q}(c)$, $ℙ\left[W\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$, so the test "Reject $ℍ _ {0}$ if $W\gt c$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right) . \qquad (12.49)
$$

**Proof.**
The goal is to obtain a distributional approximation for $\widehat{\beta}$ in order to construct standard errors, confidence intervals, and tests. Start by substituting equation (12.48) into (12.49). We obtain

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i}\left(W _ {i}^{\prime} \beta+v _ {i}\right)\right) .
$$

Next, substitute $W _ {i}^{\prime} \beta=\widehat{W} _ {i}^{\prime} \beta+\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta$. We obtain

$$
    \widehat{\beta}-\beta=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i}\left(\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta+v _ {i}\right)\right) . \qquad (12.50)
$$

Effectively, this shows that the distribution of $\widehat{\beta}-\beta$ has two random components, one due to the conventional regression component and the second due to the generated regressor. Conventional variance estimators do not address this second component and thus will be biased.

Interestingly, the distribution in (12.50) dramatically simplifies in the special case that the "generated regressor term" $\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta$ disappears. This occurs when the slope coefficients on the generated regressors are zero. To be specific, partition $W _ {i}=\left(W _ {1 i}, W _ {2 i}\right), \widehat{W} _ {i}=\left(W _ {1 i}, \widehat{W} _ {2 i}\right)$, and $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ so that $W _ {1 i}$ are the conventional observed regressors and $\widehat{W} _ {2 i}$ are the generated regressors. Then $\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta=$ $\left(W _ {2 i}-\widehat{W} _ {2 i}\right)^{\prime} \beta _ {2}$. Thus if $\beta _ {2}=0$ this term disappears. In this case (12.50) equals

$$
    \widehat{\beta}-\widehat{\beta}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} v _ {i}\right) .
$$

This is a dramatic simplification.

Furthermore, since $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ we can write the estimator as a function of sample moments:

$$
    \sqrt{n}(\widehat{\beta}-\beta)=\left(\widehat{𝑨}^{\prime}\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right) \widehat{𝑨}\right)^{-1} \widehat{𝑨}^{\prime}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} v _ {i}\right) .
$$

If $\widehat{𝑨} \xrightarrow[p]{ } 𝑨$ we find from standard manipulations that $\sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1}\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime} v^{2}\right] 𝑨\right)\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} . \qquad (12.51)
$$

The conventional asymptotic covariance matrix estimator for $\widehat{\beta}$ takes the form

$$
    \widehat{𝑽} _ {\beta}=\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime} \mkern0mu \widehat{v} _ {i}^{2}\right)\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1} \qquad (12.52)
$$

where $\widehat{v} _ {i}=Y _ {i}-\widehat{W} _ {i}^{\prime} \widehat{\beta}$. Under the given assumptions, $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$. Thus inference using $\widehat{𝑽} _ {\beta}$ is asymptotically valid. This is useful when we are interested in tests of $\beta _ {2}=0$. Often this is of major interest in applications.

To test $ℍ _ {0}: \beta _ {2}=0$ we partition $\widehat{\beta}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ and construct a conventional Wald statistic

$$
    W=n \widehat{\beta} _ {2}^{\prime}\left(\left[\widehat{𝑽} _ {\beta}\right] _ {22}\right)^{-1} \widehat{\beta} _ {2} .
$$

**Note (printed slip).** In the proof, the simplified centered display under $\beta _ 2 = 0$ prints $\widehat{\beta} - \widehat{\beta}$ on the left-hand side; read $\widehat{\beta} - \beta$.

**Note (addendum).** Mathematical completion: Two omitted regularity conditions and a complete proof of $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ are needed for Lean 4 formalization (Pagan (1984, Theorem 3(i))): (1) *Exact hypotheses*: In addition to i.i.d. observations $(Y _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying (12.48) with $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, and $\widehat{𝑨} \xrightarrow{p} 𝑨$, non-degeneracy and well-posedness of the Wald statistic $W = n\widehat{\beta} _ {2}^{\prime}([\widehat{𝑽} _ {\beta}] _ {22})^{-1}\widehat{\beta} _ {2}$ require $[𝑽 _ {\beta}] _ {22} \gt 0$ (for example, $𝑨^{\prime}𝔼[ZZ^{\prime}v^{2}]𝑨 \gt 0$; counterexample if omitted: if $v \equiv 0$ $ℙ$-a.s., all printed assumptions hold when $Y = W _ {1}^{\prime}\beta _ {1}$ has $𝔼[Y^{4}] \lt \infty$, yet $\widehat{𝑽} _ {\beta} = 0$ identically so $W$ is undefined!). Also, writing $\widehat{W} _ {i} = (W _ {1i}^{\prime}, \widehat{W} _ {2i}^{\prime})^{\prime} = \widehat{𝑨}^{\prime}Z _ {i}$ means $W _ {1i} = 𝑨 _ {1}^{\prime}Z _ {i}$ is a known linear sub-block of $Z _ {i}$ so the first $k _ {1}$ columns of $\widehat{𝑨}$ equal the deterministic matrix $𝑨 _ {1}$ while the remaining $q = \mathop{\mathrm{dim}}\nolimits(\beta _ {2})$ columns $\widehat{𝑨} _ {2} \xrightarrow{p} 𝑨 _ {2}$. (2) *Moment verification and consistency of* $\widehat{𝑽} _ {\beta}$ *under* $ℍ _ {0} : \beta _ {2} = 0$: Under $\beta _ {2} = 0$, $W _ {i}^{\prime}\beta = W _ {1i}^{\prime}\beta _ {1} = Z _ {i}^{\prime}𝑨 _ {1}\beta _ {1} = Z _ {i}^{\prime}𝑨\beta$, so $v _ {i} = Y _ {i} - Z _ {i}^{\prime}𝑨\beta$ satisfies $(𝔼[v^{4}])^{1/4} \le (𝔼[Y^{4}])^{1/4} + \Vert 𝑨\beta\Vert(𝔼\Vert Z\Vert^{4})^{1/4} \lt \infty$ (`Result (Minkowski's Inequality B.34)`) and $𝔼\Vert Zv\Vert^{2} \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[v^{4}])^{1/2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`). By Khinchin's WLLN (`Theorem 6.1`) and the Lindeberg–Lévy CLT (`Theorem 6.3`), $\widehat{𝑸} _ {ZZ} := n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime} \xrightarrow{p} 𝔼[ZZ^{\prime}]$ and $n^{-1/2}\sum _ {i=1}^{n}Z _ {i}v _ {i} \xrightarrow{d} \mathrm{N}(0, 𝔼[ZZ^{\prime}v^{2}])$; since $\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨} \xrightarrow{p} 𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) yields $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$. Next, write $\widehat{v} _ {i} = Y _ {i} - \widehat{W} _ {i}^{\prime}\widehat{\beta} = v _ {i} - Z _ {i}^{\prime}\delta _ {n}$ where $\delta _ {n} := \widehat{𝑨}\widehat{\beta} - 𝑨\beta \xrightarrow{p} 0$. By the exact Frobenius bound of `Theorem 12.3`, $\Vert n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}(\widehat{v} _ {i}^{2} - v _ {i}^{2})\Vert _ {F} \le 2\Vert\delta _ {n}\Vert(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{3}\vert v _ {i}\vert) + \Vert\delta _ {n}\Vert^{2}(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{4}) \xrightarrow{p} 0$ because $𝔼[\Vert Z\Vert^{3}\vert v\vert] \le (𝔼\Vert Z\Vert^{4})^{3/4}(𝔼[v^{4}])^{1/4} \lt \infty$ (`Result (Hölder's Inequality B.31)`). Multiplying on left and right by $\widehat{𝑨}^{\prime}$ and $\widehat{𝑨}$ gives $n^{-1}\sum _ {i=1}^{n}\widehat{W} _ {i}\widehat{W} _ {i}^{\prime}\widehat{v} _ {i}^{2} \xrightarrow{p} 𝑨^{\prime}𝔼[ZZ^{\prime}v^{2}]𝑨$, hence $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, $[\widehat{𝑽} _ {\beta}] _ {22} \xrightarrow{p} [𝑽 _ {\beta}] _ {22} \gt 0$, and $W \xrightarrow{d} \chi _ {q}^{2}$ exactly as in `Theorem 12.6`.

**Note.** The derivation precedes the theorem box, showing that under $ℍ _ 0: \beta _ 2 = 0$ the generated-regressor estimation-error term in (12.50) vanishes, and defining $𝑽 _ \beta$ in (12.51), $\widehat{𝑽} _ \beta$ in (12.52), and the Wald statistic $W$. Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1633-1633; proof lines 1585-1631; manuscript p. 365.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L441-L1074)
