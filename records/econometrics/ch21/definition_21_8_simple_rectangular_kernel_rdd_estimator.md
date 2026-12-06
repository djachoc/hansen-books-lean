[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.8 simple rectangular-kernel RDD estimator)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.4 local linear sharp RDD estimator), Definition (21.6 modified Fan-Gijbels ROT bandwidth)

**Statement.**
A simple RDD estimator can be implement by a standard regression using conventional software. It is equivalent to a LL estimator with an unnormalized Rectangular bandwidth. Estimate the regression

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

for the subsample of observations such that $\vert X-c\vert \leq h$. The coefficient estimate $\widehat{\theta}$ is the estimated conditional ATE and inference can proceed conventionally using regression standard errors. The most important choice is the bandwidth. The ROT choice is (21.3) with 1.00 replacing the constant 0.58.

**Referenced equations:**

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{\widehat{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (21.3)
$$

**Note (addendum).** Mathematical completion: On the subsample $𝒮 _ {h} := \lbrace i : \vert X _ {i} - c\vert \le h\rbrace$, writing $W _ {i} = (1, X _ {i}, (X _ {i} - c)D _ {i}, D _ {i})^{\prime}$ relates (21.4) to the separate one-sided parameterizations $(1 - D _ {i})[\alpha _ {0} + \gamma _ {0}(X _ {i} - c)] + D _ {i}[\alpha _ {1} + \gamma _ {1}(X _ {i} - c)]$ via the nonsingular linear bijection $\alpha _ {0} = \beta _ {0} + \beta _ {1}c$, $\gamma _ {0} = \beta _ {1}$, $\gamma _ {1} = \beta _ {1} + \beta _ {3}$, and $\theta = \alpha _ {1} - \alpha _ {0}$, so the OLS design matrix on $𝒮 _ {h}$ has full column rank ${4}$ if and only if $[c - h, c)$ contains at least two distinct $X _ {i}$ values and $[c, c + h]$ contains at least two distinct $X _ {i}$ values (matching `Definition (21.4 local linear sharp RDD estimator)` with $K _ {0}(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$). For inference, "regression standard errors" must be Eicker–Huber–White heteroskedasticity-robust (HC0–HC3) rather than classical homoskedastic OLS standard errors: when $\sigma^{2}(c+) \ne \sigma^{2}(c-)$ (for example under heterogeneous treatment effects) and $f(c+) \ne f(c-)$ or local sample counts are unequal, homoskedastic OLS standard errors pool residual variance across $c$ and are asymptotically inconsistent, whereas robust OLS covariance estimators block-diagonalize across $D _ {i} \in \lbrace0, 1\rbrace$ (with HC3 using `Theorem 3.7` leave-one-out cut-off-fit residuals $\widehat{e} _ {i}/(1 - h _ {ii})$, asymptotically equivalent at rate $(n h)^{-1}$ to `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)`). Valid confidence-interval coverage still requires undersmoothing ($nh^{5} \to 0$) or bias correction when $m^{\prime\prime}(c+) \ne m^{\prime\prime}(c-)$.

**Note.** Section 21.8 A Simple RDD Estimator. Source passage: Ch_21/Ch_21.md, lines 241-247; manuscript p. 754-755.
