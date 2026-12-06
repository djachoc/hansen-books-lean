[Econometrics: records](../README.md) / [`ch19`](README.md)

### Procedure (19.24 Robinson three-step estimator)

**Depends on:** Definition (19.17 pointwise confidence intervals), Definition (19.22 multivariate product kernel and regression estimators), Definition (19.24 partially linear regression model)

**Statement.**
Robinson's estimator replaces the infeasible regression errors by nonparametric counterparts. The result is a three-step estimator.

1. Using nonparametric regression (NW or LL), regress $Y _ {i}$ on $X _ {i}, Z _ {1 i}$ on $X _ {i}, Z _ {2 i}$ on $X _ {i}, \ldots$, and $Z _ {k i}$ on $X _ {i}$, obtaining the fitted values $\widehat{g} _ {0 i}, \widehat{g} _ {1 i}, \ldots$, and $\widehat{g} _ {k i}$.
2. Regress $Y _ {i}-\widehat{g} _ {0 i}$ on $Z _ {1 i}-\widehat{g} _ {1 i}, \ldots, Z _ {k i}-\widehat{g} _ {k i}$ to obtain the coefficient estimate $\widehat{\beta}$ and standard errors.
3. Use nonparametric regression to regress $Y _ {i}-Z _ {i}^{\prime} \widehat{\beta}$ on $X _ {i}$ to obtain the nonparametric estimator $\widehat{m}(x)$ and confidence intervals.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =m(X)+Z^{\prime} \beta+e \cr
    𝔼[e \mid X, Z] & =0 .
    \end{aligned} \qquad (19.26)
$$

**Proof.**
The seminal contribution for estimation of (19.26) is Robinson (1988) who proposed a nonparmametric version of residual regression. His key insight was to see that the nonparametric component can be eliminated by transformation. Take the expectation of equation (19.26) conditional on $X$. This is

$$
    𝔼[Y \mid X]=m(X)+𝔼[Z \mid X]^{\prime} \beta .
$$

Subtract this from (19.26), obtaining

$$
    Y-𝔼[Y \mid X]=(Z-𝔼[Z \mid X])^{\prime} \beta+e .
$$

The model is now a linear regression of the nonparametric regression error $Y-𝔼[Y \mid X]$ on the vector of nonparametric regression errors $Z-𝔼[Z \mid X]$.

**Note (addendum).** Mathematical completion (asymptotic distribution, bandwidth/trimming conditions, and Step-3 oracle equivalence): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. satisfying (19.26) with $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝔼[e^{4}] \lt \infty$, $\boldsymbol{\Phi} := 𝔼[\widetilde{Z}\widetilde{Z}^{\prime}] \gt 0$ ($\widetilde{Z} _ {i} := Z _ {i} - g _ {Z}(X _ {i})$, $g _ {Z}(x) := 𝔼[Z \mid X = x]$), and $\boldsymbol{\Psi} := 𝔼[e^{2}\widetilde{Z}\widetilde{Z}^{\prime}] \lt \infty$. (1) *Step 2* $\sqrt{n}$*-asymptotic normality and* $d \lt 4$ *rate window*: To prevent small random denominators $\widehat{f}(X _ {i})$ in Step 1 when $f _ {X}$ is not bounded away from zero on $\mathop{\mathrm{supp}}\nolimits(X)$, Robinson (1988, Section 3) and Li and Racine (2007, Condition 7.1 and Theorem 7.1) incorporate a trimming indicator $I _ {i} := \mathbb{1}\lbrace\widehat{f}(X _ {i}) \ge b _ {n}\rbrace$ ($b _ {n} \downarrow 0$ slowly; or density weighting in Li and Racine (2007, Theorem 7.2)) into Step 2: $\widehat{\beta} = \bigl(\sum _ {i=1}^{n} I _ {i}(Z _ {i} - \widehat{g} _ {i})(Z _ {i} - \widehat{g} _ {i})^{\prime}\bigr)^{-1}\sum _ {i=1}^{n} I _ {i}(Z _ {i} - \widehat{g} _ {i})(Y _ {i} - \widehat{g} _ {0i})$. Writing $Y _ {i} - \widehat{g} _ {0i} = (Z _ {i} - \widehat{g} _ {i})^{\prime}\beta + (m(X _ {i}) - \widehat{m} _ {i}) + (e _ {i} - \widehat{e} _ {i})$ and $Z _ {i} - \widehat{g} _ {i} = \widetilde{Z} _ {i} + (g _ {Z}(X _ {i}) - \widehat{g} _ {i})$ reveals Neyman orthogonality (Chernozhukov et al. (2018, Theorem 4.1)): because $𝔼[\widetilde{Z} _ {i} \mid X _ {i}] = 𝟎$ and $𝔼[e _ {i} \mid X _ {i}, Z _ {i}] = 0$, the leading linear nuisance cross-terms $n^{-1/2}\sum _ {i=1}^{n} I _ {i}\widetilde{Z} _ {i}(m(X _ {i}) - \widehat{m} _ {i})$ and $n^{-1/2}\sum _ {i=1}^{n} I _ {i}(g _ {Z}(X _ {i}) - \widehat{g} _ {i})e _ {i}$ have conditional mean zero and vanish in probability, while the product bias-variance remainder $n^{-1/2}\sum _ {i=1}^{n} I _ {i}(g _ {Z}(X _ {i}) - \widehat{g} _ {i})(m(X _ {i}) - \widehat{m} _ {i}) - n^{-1/2}\sum _ {i=1}^{n} I _ {i}(Z _ {i} - \widehat{g} _ {i})\widehat{e} _ {i}$ is $O _ {p}(\sqrt{n}(h^{2\nu} + (n h^{d})^{-1})b _ {n}^{-2})$ for a $\nu$-th order kernel and $C^{\nu}$ functions $m, g _ {Z}$ ($C^{\nu-1}$ bounded $f _ {X}$). For a nonnegative second-order kernel ($\nu = 2$) and isotropic Step-1 bandwidth $h$, negligibility $o _ {p}(1)$ requires both $n b _ {n}^{-4}h^{8} \to 0$ ($\sqrt{n}h^{4} \to 0$, controlling squared bias) and $n h^{2d}b _ {n}^{4} \to \infty$ ($\sqrt{n}(nh^{d})^{-1} \to 0 \iff nh^{2d} \to \infty$, controlling diagonal/variance terms); the window $n^{-1/(2d)} \ll h \ll n^{-1/8}$ is nonempty if and only if $2d \lt 8 \iff d \in \lbrace1, 2, 3\rbrace$ (and indeed contains the AIMSE rate $h \asymp n^{-1/(4+d)}$ since $\frac{4}{4+d} \gt \frac{1}{2}$ for $d \le 3$, whereas $d \ge 4$ requires higher-order kernels of order $\nu \gt d/2$ or cross-fitting), yielding $\sqrt{n}(\widehat{\beta} - \beta) = \boldsymbol{\Phi}^{-1}n^{-1/2}\sum _ {i=1}^{n}\widetilde{Z} _ {i}e _ {i} + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Phi}^{-1}\boldsymbol{\Psi}\boldsymbol{\Phi}^{-1})$ (note Step 2 must use heteroskedasticity-robust White standard errors unless $𝔼[e^{2} \mid X, Z] = \sigma^{2}$ is constant). (2) *Step 3 oracle equivalence*: For any linear smoother $\widehat{m}(x) = \sum _ {i=1}^{n} w _ {ni}(x)(Y _ {i} - Z _ {i}^{\prime}\widehat{\beta})$ with Step-3 bandwidth $\widetilde{h}$ ($\widetilde{h} _ {j} \to 0$, $n\vert\widetilde{h}\vert \to \infty$) and $\widehat{m} _ {\mathrm{oracle}}(x) := \sum _ {i=1}^{n} w _ {ni}(x)(m(X _ {i}) + e _ {i})$, we have $\widehat{m}(x) - \widehat{m} _ {\mathrm{oracle}}(x) = -\bigl(\sum _ {i=1}^{n} w _ {ni}(x)Z _ {i}\bigr)^{\prime}(\widehat{\beta} - \beta)$; since $\sum _ {i=1}^{n} w _ {ni}(x)Z _ {i} \xrightarrow{p} g _ {Z}(x) = O _ {p}(1)$ (by `Theorem 19.8` / `Proposition 19.1`) and $\widehat{\beta} - \beta = O _ {p}(n^{-1/2})$, multiplying by $\sqrt{n\vert\widetilde{h}\vert}$ gives $\sqrt{n\vert\widetilde{h}\vert}(\widehat{m}(x) - \widehat{m} _ {\mathrm{oracle}}(x)) = O _ {p}(\vert\widetilde{h}\vert^{1/2}) = o _ {p}(1)$, so $\widehat{m}(x)$ and its confidence intervals (19.20) share the exact first-order asymptotic distribution of `Proposition 19.1`.

**Note.** Motivated immediately before the three-step algorithm by taking the conditional expectation of (19.26) given $X$ and differencing out $m(X)$. For asymptotic distribution proofs of $\widehat{\beta}$ and $\widehat{m}(x)$, the section refers to Robinson (1988) and Andrews (2004). No 2004 work by Andrews on semiparametric estimation is known, and none is in the book's bibliography, so the printed year is most likely a misprint for 1994. Two 1994 works by Andrews fit the description. His Handbook of Econometrics chapter on empirical process methods in econometrics (vol. 4, 2247-2294) is in the bibliography and treats semiparametric estimators that use a preliminary nonparametric estimate. His Econometrica paper on semiparametric estimators via stochastic equicontinuity (vol. 62, 43-72) applies such a framework to partially parametric regression. The commentary following the procedure notes that first-step nonparametric estimation does not affect the $\sqrt{n}$ asymptotic distribution of $\widehat{\beta}$ when the first-step rate is $o _ p(n^{-1/4})$ (requiring $d \lt 4$ under $h \sim n^{-1/(4+d)}$ in Theorem 19.11), and that the faster $O _ p(n^{-1/2})$ error in $\widehat{\beta}$ does not affect the first-order nonparametric limit of $\widehat{m}(x)$ in step 3. Section 19.24 Partially Linear Regression. Source passage: Ch_19/Ch_19.md, lines 934-938; proof lines 920-932; manuscript p. 698-699.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)
