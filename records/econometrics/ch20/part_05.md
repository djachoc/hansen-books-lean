[Econometrics: records](../README.md) / [`ch20`](../ch20.md) / part 5 of 6

### Definition (20.16 fitted residuals and leave-one-out prediction errors)

**Depends on:** Definition (20.1 series least squares estimator)

**Statement.**
The fitted regression at $x=X _ {i}$ is $\widehat{m} _ {K}\left(X _ {i}\right)=X _ {K i}^{\prime} \widehat{\beta} _ {K}$ and the fitted residual is $\widehat{e} _ {K i}=Y _ {i}-\widehat{m} _ {K}\left(X _ {i}\right)$. The leave-one-out prediction errors are

$$
    \widetilde{e} _ {K i}=Y _ {i}-\widehat{m} _ {K,-i}\left(X _ {i}\right)=Y _ {i}-X _ {K i}^{\prime} \widehat{\beta} _ {K,-i}
$$

where $\widehat{\beta} _ {K,-i}$ is the least squares coefficient with the $i^{\text {th }}$ observation omitted. Using (3.44) we have the simple computational formula

$$
    \tilde{e} _ {K i}=\widehat{e} _ {K i}\left(1-X _ {K i}^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K i}\right)^{-1} . \qquad (20.29)
$$

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

**Note (addendum).** Mathematical completion: The leave-one-out shortcut $\tilde{e} _ {Ki} = (1 - h _ {Kii})^{-1}\widehat{e} _ {Ki}$ in (20.30) (`Theorem 3.7`, proved via the Sherman-Morrison rank-one update $(𝑿 _ {K}^{\prime}𝑿 _ {K} - X _ {Ki}X _ {Ki}^{\prime})^{-1} = (𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1} + (1 - h _ {Kii})^{-1}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}X _ {Ki}X _ {Ki}^{\prime}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}$) requires both $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ and $h _ {Kii} \lt 1$ for every $i = 1, \dots, n$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ for every leave-one-out subsample; note $0 \le h _ {Kii} \le 1$ always holds by idempotence of $𝑷 _ {K} = 𝑿 _ {K}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑿 _ {K}^{\prime}$ in `Result (A.11 quadratic form bounds for idempotent matrices)`, while $h _ {K i i} = 1$ occurs if observation $i$ alone identifies a basis function, such as a solitary observation beyond the rightmost spline knot). Under `Assumption 20.1`, on $E _ {n} = \lbrace\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge 1/2\rbrace$ (`Theorem 20.5`), uniform leverage vanishing holds automatically: $\max _ {1 \le i \le n} h _ {Kii} = n^{-1}\max _ {1 \le i \le n}\widetilde{X} _ {Ki}^{\prime}\widetilde{𝑸} _ {K}^{-1}\widetilde{X} _ {Ki} \le \frac{2\zeta _ {K}^{2}}{n} \to 0$, so $1 - h _ {Kii} \ge 1/2$ uniformly across all $i = 1, \dots, n$ w.p.a. 1.

**Note.** Defines the fitted values $\widehat{m} _ K(X _ i)$, fitted residuals $\widehat{e} _ {K i}$, leave-one-out estimator $\widehat{\beta} _ {K,-i}$, and leave-one-out prediction errors $\widetilde{e} _ {K i}$ with leverage shortcut formula (20.29). Section 20.16 Residuals and Regression Fit. Source passage: Ch_20/Ch_20.md, lines 599-609; manuscript p. 725.

---

### Definition (20.17 cross-validation criterion)

**Depends on:** Definition (20.16 fitted residuals and leave-one-out prediction errors)

**Statement.**
A common method for selection of the number of series terms $K$ is cross-validation. The cross-validation criterion is the sum ${ }^{7}$ of squared prediction errors

$$
    \mathrm{CV}(K)=\sum _ {i=1}^{n} \tilde{e} _ {K i}^{2}=\sum _ {i=1}^{n} \widehat{e} _ {K i}^{2}\left(1-X _ {K i}^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K i}\right)^{-2} . \qquad (20.30)
$$

The CV-selected value of $K$ is the integer which minimizes $\mathop{\mathrm{CV}}\nolimits(K)$.

For practical implementation we first designate a set of models (sets of basis transformations and number of variables $K$ ) over which to search. (For example, polynomials of order 1 through $K _ {\text {max }}$ for some pre-selected $K _ {\text {max }}$.) For each, there is a set of regressors $X _ {K}$ which are obtained by transformations of the original variables $X$. For each set we estimate the regression by least squares, calculate the leave-one-out prediction errors, and the CV criterion. Since the errors are a linear operation this is a simple calculation. The CV-selected $K$ is the integer which produces the smallest value of $\mathrm{CV}(K)$. Plots of $\mathrm{CV}(K)$ against $K$ can aid assessment and interpretation. Since the model order $K$ is an integer the CV criterion for series regression is a discrete function, unlike the case of kernel regression.

**Note (addendum).** Mathematical completion: With Hansen's sum normalization $\mathop{\mathrm{CV}}\nolimits(K) = \sum _ {i=1}^{n}\tilde{e} _ {Ki}^{2}$ in (20.32), dividing by $n$ gives $\bar{\mathop{\mathrm{CV}}\nolimits}(K) := n^{-1}\mathop{\mathrm{CV}}\nolimits(K)$, which under i.i.d. sampling with $𝔼[Y^{2}] \lt \infty$ and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ a.s. satisfies the exact identity $𝔼[\bar{\mathop{\mathrm{CV}}\nolimits}(K)] = 𝔼[(Y _ {n} - \widehat{m} _ {K,(-n)}(X _ {n}))^{2}] = 𝔼[\sigma^{2}(X)] + \mathop{\mathrm{IMSE}}\nolimits _ {n-1}(K)$ (`Theorem 19.7`, since $Y _ {n} - \widehat{m} _ {K,(-n)}(X _ {n}) = e _ {n} + (m(X _ {n}) - \widehat{m} _ {K,(-n)}(X _ {n}))$ with $𝔼[e _ {n} \mid X _ {n}, (Y _ {j}, X _ {j}) _ {j\lt n}] = 0$; minimizing $\mathop{\mathrm{CV}}\nolimits(K)$ and $\bar{\mathop{\mathrm{CV}}\nolimits}(K)$ over $K \in 𝒦 _ {n}$ is identical). Replacing individual leverages $h _ {K i i}$ in (20.32) by their average $\bar{h} _ {K} = n^{-1}\sum _ {i=1}^{n}h _ {Kii} = K/n$ yields Craven-Wahba generalized cross-validation $\mathop{\mathrm{GCV}}\nolimits(K) = (1 - K/n)^{-2}\sum _ {i=1}^{n}\widehat{e} _ {Ki}^{2}$, and first-order expansion $(1 - K/n)^{-2} = 1 + 2K/n + O((K/n)^{2})$ links $\bar{\mathop{\mathrm{CV}}\nolimits}(K)$ and $n^{-1}\mathop{\mathrm{GCV}}\nolimits(K)$ to Mallows's $C _ {p}(K) = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {Ki}^{2} + 2\widehat{\sigma}^{2}K/n$. By Li (1987, Theorem 2.1) and Andrews (1991b, Theorem 2.1), under $\sup _ {x}𝔼[e^{4} \mid X = x] \le C \lt \infty$, uniform leverage vanishing $\max _ {K \in 𝒦 _ {n}}\max _ {i} h _ {Kii} \xrightarrow{p} 0$, and non-exactness $\sum _ {K \in 𝒦 _ {n}}(n\thinspace 𝔼[\mathop{\mathrm{ISE}}\nolimits(K)])^{-2} \to 0$ (which holds whenever $m$ is genuinely infinite-dimensional so $\delta _ {K} \gt 0$ for all $K$), the $\text{CV/GCV/}C _ {p}$ selector $\widehat{K} = \mathop{\mathrm{argmin}}\nolimits _ {K \in 𝒦 _ {n}}\mathop{\mathrm{CV}}\nolimits(K)$ is asymptotically loss-efficient: $\frac{\mathop{\mathrm{ISE}}\nolimits(\widehat{K})}{\inf _ {K \in 𝒦 _ {n}}\mathop{\mathrm{ISE}}\nolimits(K)} \xrightarrow{p} 1$ (Li and Racine (2007, Section 15.2)).

**Note.** Defines the leave-one-out cross-validation criterion $\mathrm{CV}(K)$ in (20.30) and the discrete model-selection procedure minimizing $\mathrm{CV}(K)$ over candidate basis families and orders $K$. Commentary invokes Theorem 19.7 to motivate $\mathrm{CV}(K)$ as an approximately unbiased estimator of IMSE (up to a sample-size scaling factor). Section 20.17 Cross-Validation Model Selection. Source passage: Ch_20/Ch_20.md, lines 615-621, 625-625; manuscript p. 725.

**Note (references).** (1) Andrews, Donald W. K. (1991c): “Asymptotic optimality of generalized $C _ L$, cross-validation, and generalized cross-validation in regression with heteroskedastic errors,” *Journal of Econometrics*, 47, 359-377. · [DOI 10.1016/0304-4076(91)90107-o](https://doi.org/10.1016/0304-4076%2891%2990107-o) (2) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

---

### Definition (20.18 conditional variance and HC3 standard error)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.16 fitted residuals and leave-one-out prediction errors)

**Statement.**
The exact conditional variance of the least squares estimator $\widehat{\beta} _ {K}$ under independent sampling is

$$
    𝑽 _ {\widehat{\beta}}=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \sigma^{2}\left(X _ {i}\right)\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} . \qquad (20.31)
$$

The exact conditional variance for the conditional mean estimator $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$ is

$$
    V _ {K}(x)=X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \sigma^{2}\left(X _ {i}\right)\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K}(x) .
$$

The estimator of (20.31) recommended by Andrews (1991a) is the HC3 estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \mkern0mu \tilde{e} _ {K i}^{2}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} \qquad (20.32)
$$

where $\widetilde{e} _ {K i}$ is the leave-one-out prediction error (20.29). Alternatives include the HC1 or HC2 estimators.

Given (20.32) a variance estimator for $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$ is

$$
    \widehat{V} _ {K}(x)=X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \mkern0mu \tilde{e} _ {K i}^{2}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K}(x) . \qquad (20.33)
$$

A standard error for $\widehat{m}(x)$ is the square root of $\widehat{V} _ {K}(x)$.

**Referenced equations:**

$$
    \tilde{e} _ {K i}=\widehat{e} _ {K i}\left(1-X _ {K i}^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K i}\right)^{-1} . \qquad (20.29)
$$

**Note (addendum).** Mathematical completion: Note the chapter-internal scaling shift in $V _ {K}(x)$: in Sections 20.14–20.15 and 20.21 (`Theorem 20.9`–`Theorem 20.10`, `Result (20.21 Gaussian strong approximation for series process)`), $V _ {K}(x) = X _ {K}(x)^{\prime}𝑸 _ {K}^{-1}𝔼[X _ {K}X _ {K}^{\prime}\sigma^{2}(X)]𝑸 _ {K}^{-1}X _ {K}(x) \asymp \zeta _ {K}(x)^{2}$ denotes the $\sqrt{n}$-scaled asymptotic variance, whereas here in Section 20.18 and in `Definition (20.20 pointwise confidence interval)`, $V _ {K}(x) = X _ {K}(x)^{\prime}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}(\sum _ {i=1}^{n}X _ {Ki}X _ {Ki}^{\prime}\sigma _ {i}^{2})(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}X _ {K}(x) \asymp n^{-1}\zeta _ {K}(x)^{2}$ and its HC3 estimator $\widehat{V} _ {K}(x)$ in (20.33) already incorporate the ${1}/n$ factor (so $\widehat{s} _ {K}(x) = \sqrt{\widehat{V} _ {K}(x)}$ requires no extra $n^{-1/2}$). Well-posedness of (20.33) requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ and $h _ {Kii} \lt 1$ for all $i$, both holding w.p.a. 1 since $\max _ {i} h _ {Kii} \le 2\zeta _ {K}^{2}/n \to 0$ on $E _ {n}$ (`Definition (20.16 fitted residuals and leave-one-out prediction errors)`), and $\widehat{V} _ {K}(x) \ge 0$ always holds as a symmetric outer-product sandwich. Ratio consistency $n\widehat{V} _ {K}(x)/V _ {K}^{\text{asymp}}(x) \xrightarrow{p} 1$ (permitting valid studentization in `Theorem 20.10` via Slutsky's `Theorem 6.7`) follows under `Assumption 20.1` and `Assumption 20.2` whenever $\sup _ {x \in S}\vert\widehat{m} _ {K}(x) - m(x)\vert = o _ {p}(1)$ (e.g., $\zeta _ {K}(\sqrt{K/n} + \delta _ {K}^{\ast}) \to 0$): writing $\tilde{e} _ {Ki} = (1 - h _ {Kii})^{-1}(e _ {i} + m(X _ {i}) - \widehat{m} _ {K}(X _ {i}))$, uniform leverage decay $(1 - h _ {Kii})^{-2} = 1 + O _ {p}(\zeta _ {K}^{2}/n)$ makes HC0, HC2, and HC3 first-order equivalent, $\sup _ {i}\vert\tilde{e} _ {Ki} - e _ {i}\vert = o _ {p}(1) + O _ {p}(\zeta _ {K}^{2}/n)\vert e _ {i}\vert$ makes $\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}(\tilde{e} _ {Ki}^{2} - e _ {i}^{2})\Vert = o _ {p}(1)$, and truncation + Matrix Bernstein under `Assumption 20.2` gives $\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}(e _ {i}^{2} - \sigma^{2}(X _ {i}))\Vert \xrightarrow{p} 0$ (Andrews (1991a); Newey (1997, Theorem 2); Belloni, Chernozhukov, Chetverikov, and Kato (2015, Theorem 4.3)).

**Note.** Defines the exact finite-sample conditional variances $𝑽 _ {\widehat{\beta}}$ in (20.31) and $V _ K(x)$ under independent sampling, together with the Andrews (1991a) HC3 covariance estimator $\widehat{𝑽} _ {\widehat{\beta}}$ in (20.32), pointwise variance estimator $\widehat{V} _ K(x)$ in (20.33), and pointwise standard error $\widehat{V} _ K(x)^{1/2}$. Intervening narrative derives the local approximation $V _ K(x) \simeq n^{-1} \zeta _ K(x)^2 \sigma^2(x)$. Section 20.18 Variance and Standard Error Estimation. Source passage: Ch_20/Ch_20.md, lines 638-648, 676-690; manuscript p. 726-727.

**Note (references).** (1) Andrews, Donald W. K. (1991a): “Asymptotic normality of series estimators for nonparametric and semiparametric regression models,” *Econometrica*, 59, 307-345. · [DOI 10.2307/2938259](https://doi.org/10.2307/2938259) (2) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

---

### Definition (20.19 clustered series regression and CR1 CR3 variance estimators)

**Depends on:** Definition (20.1 series least squares estimator)

**Statement.**
Clustered observations are $\left(Y _ {i g}, X _ {i g}\right)$ for individuals $i=1, \ldots, n _ {g}$ in cluster $g=1, \ldots, G$. The model is

$$
    \begin{aligned}
    Y _ {i g} & =m\left(X _ {i g}\right)+e _ {i g} \cr
    𝔼\left[e _ {i g} \mid 𝑿 _ {g}\right] & =0
    \end{aligned}
$$

where $𝑿 _ {g}$ is the stacked $X _ {i g}$. Stack $Y _ {i g}$ and $e _ {i g}$ into cluster-level variables $𝒀 _ {g}$ and $𝒆 _ {g}$.

The series regression model using cluster-level notation is $𝒀 _ {g}=𝑿 _ {g} \beta _ {K}+𝒆 _ {K g}$. We can write the series estimator as

$$
    \widehat{\beta} _ {K}=\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right) .
$$

The cluster-level residual vector is $\widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta} _ {K}$.

As for parametric regression with clustered observations the standard assumption is that the clusters are mutually independent but dependence within each cluster is unstructured. We therefore use the same variance formulae as used for parametric regression. The standard estimator is

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 1}=\left(\frac{G}{G-1}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \widehat{𝒆} _ {g} \widehat{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} .
$$

An alternative is to use the delete-cluster prediction error $\widetilde{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widetilde{\beta} _ {K,-g}$ where

$$
    \widetilde{\beta} _ {K,-g}=\left(\sum _ {j \neq g} 𝑿 _ {j}^{\prime} 𝑿 _ {j}\right)^{-1}\left(\sum _ {j \neq g} 𝑿 _ {j}^{\prime} 𝒀 _ {j}\right)
$$

leading to the estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 3}=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \tilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} .
$$

There is no current theory on how to select the number of series terms $K$ for clustered observations. A reasonable choice is to minimize the delete-cluster cross-validation criterion $\mathrm{CV}(K)=\sum _ {g=1}^{G} \widetilde{𝒆} _ {g}^{\prime} \widetilde{𝒆} _ {g}$.

**Note (addendum).** Mathematical completion: Both the leave-one-cluster-out residual $\tilde{𝒆} _ {Kg} = (𝑰 _ {n _ {g}} - 𝑯 _ {Kgg})^{-1}\widehat{𝒆} _ {Kg}$ ($𝑯 _ {Kgg} := 𝑿 _ {Kg}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑿 _ {Kg}^{\prime}$) used in cluster CV and the CR3 variance estimator require $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ and $\det(𝑰 _ {n _ {g}} - 𝑯 _ {Kgg}) \ne 0$ for every cluster $g = 1, \dots, G$; by the Woodbury matrix identity, $𝑰 _ {n _ {g}} - 𝑯 _ {K g g}$ is invertible if and only if the cluster-deleted design matrix $𝑿 _ {K,(-g)}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}^{\prime}𝑿 _ {K} - 𝑿 _ {Kg}^{\prime}𝑿 _ {Kg}) = K$ (necessitating $n - n _ {g} \ge K$ and failing if a spline knot subinterval contains observations from only a single cluster $g$), and both CR1 (for $G \gt 1, n \gt K$) and CR3 are positive semidefinite sums of $G$ cluster outer products. Asymptotic validity of cluster-robust series inference as $G \to \infty$ requires independent clusters, controlled cluster heterogeneity $\max _ {1 \le g \le G} n _ {g}$ so the cluster-level standardized Gram matrix satisfies Matrix Bernstein ($\frac{\zeta _ {K}^{2}(\max _ {g} n _ {g})\log K}{n} \to 0$ when $n = \sum _ {g=1}^{G} n _ {g}$, ensuring $\max _ {g}\Vert 𝑯 _ {Kgg}\Vert \le 2(\max _ {g} n _ {g})\zeta _ {K}^{2}/n \to 0$ w.p.a. 1), non-dominating cluster variance shares $\frac{\max _ {g} n _ {g}^{2}}{n} \to 0$ for the cluster Lindeberg CLT (Hansen and Lee (2019, Assumption 2, Theorem 2, and Theorem 8)), and undersmoothing relative to the cluster standard error.

**Note.** Defines clustered series regression over $G$ mutually independent clusters, the cluster-robust covariance estimators $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR1}}$ and delete-cluster $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}}$, and the delete-cluster cross-validation criterion $\mathrm{CV}(K) = \sum _ {g=1}^G \widetilde{𝒆} _ g^{\prime} \widetilde{𝒆} _ g$. Note that the text uses $𝑿 _ g$ first for the stacked raw regressors $X _ {i g}$ in $𝔼[e _ {i g} \mid 𝑿 _ g] = 0$ and immediately thereafter for the $n _ g \times K$ cluster matrix of series basis regressors in $𝒀 _ g = 𝑿 _ g \beta _ K + 𝒆 _ {K g}$. Section 20.19 Clustered Observations. Source passage: Ch_20/Ch_20.md, lines 694-731; manuscript p. 727.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Definition (20.20 pointwise confidence interval)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.18 conditional variance and HC3 standard error)

**Statement.**
When displaying nonparametric estimators such as $\widehat{m} _ {K}(x)$ it is customary to display confidence intervals. An asymptotic pointwise 95\% confidence interval for $m(x)$ is $\widehat{m} _ {K}(x) \pm 1.96 \widehat{V} _ {K}^{1 / 2}(x)$. These confidence intervals can be plotted along with $\widehat{m} _ {K}(x)$.

**Note (addendum).** Mathematical completion: For nominal coverage $1 - \alpha \in (0, 1)$, let $z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2)$ ($z _ {0.975} \approx 1.95996$ for $95{\char"25}$ intervals) and $\widehat{s} _ {K}(x) = \sqrt{\widehat{V} _ {K}(x)}$ from (20.33), where $\widehat{V} _ {K}(x)$ carries the ${1}/n$ sample scaling of `Definition (20.18 conditional variance and HC3 standard error)`. Under `Theorem 20.10` (importantly including undersmoothing $n\delta _ {K}^{\ast2} \to 0$, or explicit bias correction) and ratio consistency $n\widehat{V} _ {K}(x)/V _ {K}^{\text{asymp}}(x) \xrightarrow{p} 1$ (Belloni, Chernozhukov, Chetverikov, and Kato (2015, Theorem 4.3)), Slutsky's theorem (`Theorem 6.7`) gives $(\widehat{m} _ {K}(x) - m(x))/\widehat{s} _ {K}(x) \xrightarrow{d} \mathrm{N}(0, 1)$, so $ℙ[m(x) \in [\widehat{m} _ {K}(x) \pm z _ {1-\alpha/2}\widehat{s} _ {K}(x)]] \to 1 - \alpha$ *pointwise* at each fixed $x \in S$. By contrast, the simultaneous coverage $ℙ[\forall x \in S,\mkern5mu m(x) \in [\widehat{m} _ {K}(x) \pm z _ {1-\alpha/2}\widehat{s} _ {K}(x)]]$ falls strictly below $1 - \alpha$ and converges to ${0}$ as $K \to \infty$ (since $\sup _ {x \in S}\vert\eta _ {K}^{\ast}(x)\vert \asymp \sqrt{2\log K} \to \infty$); valid $(1 - \alpha)$ uniform confidence bands replace $z _ {1-\alpha/2}$ by the $(1 - \alpha)$-quantile $c _ {1-\alpha,K}$ of $\sup _ {x \in S}\vert\widehat{\eta} _ {K}^{\ast}(x)\vert$ justified by `Result (20.21 Gaussian strong approximation for series process)`.

**Note.** Defines the asymptotic 95% pointwise confidence interval $\widehat{m} _ K(x) \pm 1.96 \widehat{V} _ K^{1/2}(x)$; subsequent discussion notes that without undersmoothing or bias correction it covers the pseudo-true projection $m _ K(x)$ pointwise rather than $m(x)$ uniformly. Section 20.20 Confidence Bands. Source passage: Ch_20/Ch_20.md, lines 735-735; manuscript p. 728.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014)

---

### Result (20.21 Gaussian strong approximation for series process)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.13 linear functional estimator and variance), Assumption 20.2, Theorem 20.9

**Regime.** stronger conditions than Assumption 20.2 (per Belloni, Chernozhukov, Chetverikov, and Kato, 2015, Theorem 4.4); n, K -> infinity

**Delivers.** strong Gaussian coupling of the standardized t-process eta_K(x) uniformly in x to X_K(x)' (Q_K^{-1} Omega_K Q_K^{-1})^{1/2} G_K / V_K^{1/2}(x) + o_p(1) with G_K ~ N(0, I_K)

**Statement.**
For those familiar with empirical process theory, it might be hoped that the stochastic process

$$
    \eta _ {K}(x)=\frac{\sqrt{n}\left(\widehat{m} _ {K}(x)-m(x)\right)}{V _ {K}^{1 / 2}(x)}
$$

might converge to a stochastic (Gaussian) process, but this is not the case. Effectively, the process $\eta _ {K}(x)$ is not stochastically equicontinuous so conventional empirical process theory does not apply.

To develop a uniform theory, Belloni, Chernozhukov, Chetverikov, and Kato (2015) have introduced what are known as strong approximations. Their method shows that $\eta _ {K}(x)$ is equal in distribution to a sequence of Gaussian processes plus a negligible error. Their theory (Theorem 4.4) takes the following form. Under stronger conditions than Assumption 20.2

$$
    \eta _ {K}(x)={\rule{0pt}{1ex}} _ {d} \frac{X _ {K}(x)^{\prime}\left(𝑸 _ {K}^{-1} \Omega _ {K} 𝑸 _ {K}^{-1}\right)^{1 / 2}}{V _ {K}^{1 / 2}(x)} G _ {K}+o _ {p}(1)
$$

uniformly in $x$, where " $={\rule{0pt}{1ex}} _ {d}$ " means "equality in distribution" and $G _ {K} \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {K}\right)$.

**Proof.** Not proved in source. Stated from Belloni, Chernozhukov, Chetverikov, and Kato (2015, Theorem 4.4).

**Note (addendum).** Mathematical completion (omitted proof of Gaussian strong approximation via Yurinskii coupling): Classical empirical-process weak convergence $\eta _ {K} \rightsquigarrow 𝔾$ in $(\ell^{\infty}(S), \Vert\cdot\Vert _ {\infty})$ fails as $K \to \infty$ because the correlation kernel $C _ {K}(x, y) = \mathop{\mathrm{corr}}\nolimits(\eta _ {K}^{\ast}(x), \eta _ {K}^{\ast}(y)) = u _ {K}(x)^{\prime}u _ {K}(y)$ (where $u _ {K}(x) := 𝑽 _ {K}^{1/2}𝑸 _ {K}^{-1/2}X _ {K}(x)/V _ {K}^{1/2}(x)$ has $\Vert u _ {K}(x)\Vert _ {2} = 1$ and $𝑽 _ {K} := 𝔼[\widetilde{X} _ {K}\widetilde{X} _ {K}^{\prime}\sigma^{2}(X)]$) concentrates on the diagonal—for localized B-splines $C _ {K}(x, y)$ decays geometrically in $K\vert x - y\vert$ (it vanishes exactly for piecewise-constant splines, but not in general for splines of degree at least one, whose inverse Gram matrix is dense)—so $\eta _ {K}^{\ast}$ is asymptotically non-equicontinuous and admits no tight limit law in $\ell^{\infty}(S)$. Instead, Belloni, Chernozhukov, Chetverikov, and Kato (2015, Theorem 4.4) formulate $\text{"}\eta _ {K}(x) \to _ {d} \eta _ {K}^{\ast}(x)$ uniformly over $x \in S$" as a strong coupling on an enriched probability space: under i.i.d. sampling on compact $S \subset ℝ^{d}$, `Assumption 20.1`–`Assumption 20.2` with finite conditional $m$-th error moment $\sup _ {x \in S}𝔼[\vert e\vert^{m} \mid X = x] \lt \infty$ ($m \ge 3$), polynomial Lipschitz regularity $\Vert\nabla\widetilde{X} _ {K}(x)\Vert \lesssim K^{\omega}$, uniform undersmoothing $\sup _ {x \in S}\frac{\sqrt{n}\vert r _ {K}(x)\vert}{V _ {K}^{1/2}(x)} = o((\log K)^{-1/2})$, and the Yurinskii coupling rate $\frac{\zeta _ {K}^{2}K^{2}}{n^{1 - 2/m}}(\log n)^{3} \to 0$ (simplifying under bounded third moments $m = 3$ via Pollard's classical Yurinskii bound to $\frac{\zeta _ {K}^{2}K^{4}(\log K)^{3}}{n} \to 0$, or sharpened via anti-concentration of maxima of high-dimensional sums in Chernozhukov, Chetverikov, and Kato (2014, Theorem 2.1)), there exists a zero-mean Gaussian process $\eta _ {K}^{\ast}(x) := u _ {K}(x)^{\prime}𝑮 _ {K}$ ($𝑮 _ {K} \sim \mathrm{N}(𝟎, 𝑰 _ {K}){}$) with the exact covariance (20.34) such that $\sup _ {x \in S}\vert\eta _ {K}(x) - \eta _ {K}^{\ast}(x)\vert = o _ {p}((\log K)^{-1/2})$ (implying $\sup _ {t \in ℝ}\vert ℙ[\sup _ {x \in S}\vert\eta _ {K}(x)\vert \le t] - ℙ[\sup _ {x \in S}\vert\eta _ {K}^{\ast}(x)\vert \le t]\vert \to 0$ by Nazarov's Gaussian anti-concentration inequality because $\sup _ {x \in S}\mathop{\mathrm{var}}\nolimits(\eta _ {K}^{\ast}(x)) = 1$). The derivation has three steps: (1) *Uniform Bahadur linearization*: Writing $𝑺 _ {n} := n^{-1/2}\sum _ {i=1}^{n}𝑽 _ {K}^{-1/2}\widetilde{X} _ {Ki}e _ {i}$ ($𝔼[𝑺 _ {n}] = 𝟎$, $\mathop{\mathrm{var}}\nolimits(𝑺 _ {n}) = 𝑰 _ {K}$) and $\widetilde{u} _ {K}(x) := 𝑽 _ {K}^{-1/2}u _ {K}(x) = 𝑸 _ {K}^{-1/2}X _ {K}(x)/V _ {K}^{1/2}(x)$ ($\Vert\widetilde{u} _ {K}(x)\Vert _ {2} \le \underline{\sigma}^{-1}$), on $E _ {n} = \lbrace\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge 1/2\rbrace$ we decompose $\eta _ {K}(x) - u _ {K}(x)^{\prime}𝑺 _ {n} = \widetilde{u} _ {K}(x)^{\prime}(\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K})(n^{-1/2}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}e _ {i}) + \widetilde{u} _ {K}(x)^{\prime}\widetilde{𝑸} _ {K}^{-1}(n^{-1/2}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}r _ {Ki}) - \frac{\sqrt{n}r _ {K}(x)}{V _ {K}^{1/2}(x)}$; Cauchy-Schwarz uniformly in $x \in S$ bounds the first remainder by $\underline{\sigma}^{-1}\Vert\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K}\Vert\Vert n^{-1/2}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}e _ {i}\Vert _ {2} = O _ {p}(\zeta _ {K}\sqrt{\log(K)/n})\cdot O _ {p}(\sqrt{K}) = O _ {p}(\zeta _ {K}\sqrt{K\log(K)/n})$ and the second by $2\underline{\sigma}^{-1}\Vert n^{-1/2}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}r _ {Ki}\Vert _ {2} = O _ {p}(\zeta _ {K}\delta _ {K})$, both $o _ {p}((\log K)^{-1/2})$ (the second needs $\zeta _ {K}\delta _ {K}\sqrt{\log K} \to 0$, stronger than the $\zeta _ {K}\delta _ {K} \to 0$ of `Assumption 20.2`; alternatively, when $X _ {K}(x) \ne 0$ on $S$, bound $𝔼[\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{2}r _ {Ki}^{2}] \le K\sup _ {x \in S}r _ {K}(x)^{2}$ and use the undersmoothing and coupling rates); (2) *Yurinskii's coupling (Pollard (2002, Theorem 10.10))*: Since $\boldsymbol{\xi} _ {i} := n^{-1/2}𝑽 _ {K}^{-1/2}\widetilde{X} _ {Ki}e _ {i} \in ℝ^{K}$ satisfy $\sum _ {i=1}^{n}𝔼\Vert\boldsymbol{\xi} _ {i}\Vert _ {2}^{3} \lesssim n^{-1/2}\underline{\sigma}^{-3}𝔼[\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{3}\vert e _ {i}\vert^{3}] \lesssim n^{-1/2}\zeta _ {K}K =: \beta _ {n}$ (using $𝔼\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{2} = K$ and $\Vert\widetilde{X} _ {Ki}\Vert _ {2} \le \zeta _ {K}$), Yurinskii's coupling constructs $𝑮 _ {K} \sim \mathrm{N}(𝟎, 𝑰 _ {K})$ with $ℙ[\Vert 𝑺 _ {n} - 𝑮 _ {K}\Vert _ {2} \gt 3\delta] \lesssim B _ {n}(1 + \vert\log(1/B _ {n})\vert/K)$ where $B _ {n} := \beta _ {n}K\delta^{-3}$, giving $\Vert 𝑺 _ {n} - 𝑮 _ {K}\Vert _ {2} = o _ {p}((\log K)^{-1/2})$ when $\zeta _ {K}^{2}K^{4}(\log K)^{3}/n \to 0$; (3) *Uniform transfer*: Since $\Vert u _ {K}(x)\Vert _ {2} = 1$ for every $x \in S$, Cauchy-Schwarz yields $\sup _ {x \in S}\vert u _ {K}(x)^{\prime}𝑺 _ {n} - \eta _ {K}^{\ast}(x)\vert = \sup _ {x \in S}\vert u _ {K}(x)^{\prime}(𝑺 _ {n} - 𝑮 _ {K})\vert \le \Vert 𝑺 _ {n} - 𝑮 _ {K}\Vert _ {2} = o _ {p}((\log K)^{-1/2})$, and the triangle inequality completes the coupling (and Studentizing with $\widehat{s} _ {K}(x)$ transfers via $\sup _ {x \in S}\vert n\widehat{V} _ {K}(x)/V _ {K}(x) - 1\vert = o _ {p}((\log K)^{-1})$ in Belloni, Chernozhukov, Chetverikov, and Kato (2015, Theorem 4.3 and Corollary 4.3)).

**Note.** Section 20.21 Uniform Approximations. Source passage: Ch_20/Ch_20.md, lines 748-762; manuscript p. 729.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014) (2) Chernozhukov, V., Chetverikov, D. and Kato, K. (2014). "Gaussian approximation of suprema of empirical processes." The Annals of Statistics 42(4), 1564-1597. https://doi.org/10.1214/14-AOS1230. (3) Pollard, David (2002): *A User's Guide to Measure Theoretic Probability*, Cambridge University Press. · [DOI 10.1017/cbo9780511811555](https://doi.org/10.1017/cbo9780511811555)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch20/SeriesGaussianApproximation.lean#L13-L126). Added: a rate for the remainder of the linearization that is faster, by a factor of the square root of log K, than the rate in the chapter's assumption. Also: [`result_20_21_gaussian_strong_approximation_series`](../../../lean/Hansen_METRICS/Ch20/SeriesGaussianApproximation.lean#L128-L162)

---

### Definition (20.22 partially linear series model)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
A common use of a series regression is to allow $m(x)$ to be nonparametric with respect to one variable yet linear in the other variables. This allows flexibility in a particular variable of interest. A partially linear model with vector-valued regressor $X _ {1}$ and real-valued continuous $X _ {2}$ takes the form

$$
    m\left(x _ {1}, x _ {2}\right)=x _ {1}^{\prime} \beta _ {1}+m _ {2}\left(x _ {2}\right) .
$$

This model is common when $X _ {1}$ are discrete (e.g. binary) and $X _ {2}$ is continuously distributed.

Series methods are convenient for partially linear models as we can replace the unknown function $m _ {2}\left(x _ {2}\right)$ with a series expansion to obtain

$$
    m(X) \simeq m _ {K}(X)=X _ {1}^{\prime} \beta _ {1}+X _ {2 K}\left(X _ {2}\right)^{\prime} \beta _ {2 K}=X _ {K}^{\prime} \beta _ {K}
$$

where $X _ {2 K}=X _ {2 K}\left(x _ {2}\right)$ are basis transformations of $x _ {2}$ (typically polynomials or splines). After transformation the regressors are $X _ {K}=\left(X _ {1}^{\prime}, X _ {2 K}^{\prime}\right)$ with coefficients $\beta _ {K}=\left(\beta _ {1}^{\prime}, \beta _ {2 K}^{\prime}\right)^{\prime}$.

**Note (printed slip).** The regressor vector definition prints $X _ K = (X _ 1^{\prime}, X _ {2 K}^{\prime})$ without an outer transpose; read $X _ K = (X _ 1^{\prime}, X _ {2 K}^{\prime})^{\prime}$ so that $X _ K$ is a column vector conformable with $\beta _ K = (\beta _ 1^{\prime}, \beta _ {2 K}^{\prime})^{\prime}$.

**Note (addendum).** Mathematical completion: Semiparametric identification of $(\beta _ {1}, m)$ in $Y = X _ {1}^{\prime}\beta _ {1} + m(X _ {2}) + e$, $𝔼[e \mid X _ {1}, X _ {2}] = 0$ (assuming $𝔼[Y^{2}] + 𝔼\Vert X _ {1}\Vert _ {2}^{2} \lt \infty$) requires the conditional-variance rank condition $\boldsymbol{\Sigma} _ {\widetilde{X} _ {1}} := 𝔼[(X _ {1} - g _ {0}(X _ {2}))(X _ {1} - g _ {0}(X _ {2}))^{\prime}] \gt 0$ where $g _ {0}(X _ {2}) := 𝔼[X _ {1} \mid X _ {2}]$: indeed, taking conditional expectations given $X _ {2}$ yields $𝔼[Y \mid X _ {2}] = g _ {0}(X _ {2})^{\prime}\beta _ {1} + m(X _ {2})$, so subtracting gives $Y - 𝔼[Y \mid X _ {2}] = (X _ {1} - g _ {0}(X _ {2}))^{\prime}\beta _ {1} + e$, identifying $\beta _ {1} = \boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}^{-1}𝔼[(X _ {1} - g _ {0}(X _ {2}))(Y - 𝔼[Y \mid X _ {2}])]$ uniquely and then $m(X _ {2}) = 𝔼[Y \mid X _ {2}] - g _ {0}(X _ {2})^{\prime}\beta _ {1}$ $P _ {X _ {2}}$-a.s. (if $X _ {1}$ contains an intercept or a deterministic component of $X _ {2}$, $\boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}$ is singular and $X _ {1}$ must exclude any constant). By the Frisch-Waugh-Lovell theorem (`Theorem 3.4`), the series OLS subvector $\widehat{\beta} _ {1}$ equals $(𝑿 _ {1}^{\prime}𝑴 _ {2K}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑴 _ {2K}𝒀$ ($𝑴 _ {2K} := 𝑰 _ {n} - 𝑿 _ {2K}(𝑿 _ {2K}^{\prime}𝑿 _ {2K})^{-1}𝑿 _ {2K}^{\prime}$). Under `Assumption 20.1`–`Assumption 20.2` for $X _ {2K}$, if $m$ and the coordinates of $g _ {0}$ have series uniform approximation errors $\delta _ {K}^{\ast}(m)$ and $\delta _ {K}^{\ast}(g _ {0})$ satisfying the product-bias rate $\sqrt{n}\thinspace\delta _ {K}^{\ast}(m)\thinspace\delta _ {K}^{\ast}(g _ {0}) \to 0$ along with $K/\sqrt{n} \to 0$ (so for equal smoothness $K^{-\alpha}$, $nK^{-4\alpha} \to 0$, requiring only $\alpha \gt 1/2$ rather than pointwise undersmoothing $nK^{-2\alpha} \to 0$ thanks to automatic sample Neyman orthogonality of $𝑴 _ {2K}$!), Donald and Newey (1994, Proposition 1) and Li and Racine (2007, Theorem 15.3) (cf. Robinson (1988)) establish $\sqrt{n}(\widehat{\beta} _ {1} - \beta _ {1}) \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}^{-1}𝔼[\widetilde{X} _ {1}\widetilde{X} _ {1}^{\prime}\sigma^{2}(X _ {1}, X _ {2})]\boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}^{-1})$ ($\widetilde{X} _ {1} := X _ {1} - g _ {0}(X _ {2}){}$), attaining the semiparametric efficiency bound under homoskedasticity, with standard partitioned OLS HC/CR covariance matrices consistent for $\mathop{\mathrm{avar}}\nolimits(\widehat{\beta} _ {1})$.

**Note.** Defines the partially linear CEF $m(x _ 1, x _ 2) = x _ 1^{\prime} \beta _ 1 + m _ 2(x _ 2)$ and its series approximation $m _ K(X) = X _ 1^{\prime} \beta _ 1 + X _ {2 K}(X _ 2)^{\prime} \beta _ {2 K}$. Section 20.22 Partially Linear Model. Source passage: Ch_20/Ch_20.md, lines 768-782; manuscript p. 729.

**Note (references).** (1) Donald, Stephen G. and Whitney K. Newey (1994): “Series estimation of semilinear models,” *Journal of Multivariate Analysis*, 50, 30-40. · [DOI 10.1006/jmva.1994.1032](https://doi.org/10.1006/jmva.1994.1032) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

[Previous part](part_04.md) · [Next part](part_06.md)
