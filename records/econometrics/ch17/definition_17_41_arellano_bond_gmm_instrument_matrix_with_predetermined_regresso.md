[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.41 Arellano-Bond GMM instrument matrix with predetermined regressors)

**Depends on:** Definition (17.39 Arellano-Bond one-step and two-step GMM estimators), Definition 17.2

**Statement.**
To solve the correlation problem we can use instruments for $\Delta X _ {i t}$. A valid instrument is $X _ {i, t-1}$ because it is generally correlated with $\Delta X _ {i t}$ yet uncorrelated with $\Delta \varepsilon _ {i t}$. Indeed, for any $s \geq 1$

$$
    𝔼\left[X _ {i, t-s} \Delta \varepsilon _ {i t}\right]=𝔼\left[X _ {i, t-s} \varepsilon _ {i t}\right]-𝔼\left[X _ {i, t-s} \varepsilon _ {i, t-1}\right]=0 .
$$

Consequently, Arellano and Bond (1991) recommend the instrument set $\left(X _ {i 1}, X _ {i 2}, \ldots, X _ {i t-1}\right)$. When the number of time periods is large it is advised to limit the number of instrument lags to avoid the many weak instruments problem.

Algebraically, GMM estimation is the same as the estimators described in Section 17.39, except that the instrument matrix (17.89) is modified to

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, X _ {i 1}^{\prime}, . ., X _ {i, p+1}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, X _ {i 1}^{\prime}, . ., X _ {i, p+2}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, \ldots, Y _ {i, T-2}, X _ {i 1}^{\prime}, . ., X _ {i, T-1}^{\prime}\right]}
    \end{array}\right] . \qquad (17.99)
$$

The method generalizes to handle multiple lags of the predetermined regressors. To see this, write the model explicitly as

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta _ {1}+\cdots+X _ {i, t-q}^{\prime} \beta _ {q}+u _ {i}+\varepsilon _ {i t} .
$$

In first differences the model is

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta _ {1}+\cdots+\Delta X _ {i, t-q}^{\prime} \beta _ {q}+\Delta \varepsilon _ {i t} .
$$

A sufficient set of instruments for the regressors are $\left(X _ {i t-1}, \Delta X _ {i, t-1}, \ldots, \Delta X _ {i, t-q}\right)$ or equivalently $\left(X _ {i, t-1}, X _ {i, t-2}, \ldots, X _ {i, t-q-1}\right)$.

**Referenced equations:**

$$
    𝒁 _ {i}=\left[\begin{array}{cccc}
    {\left[Y _ {i 1}, \ldots, Y _ {i p}, \Delta X _ {i, p+2}^{\prime}\right]} & 0 & & 0 \cr
    0 & {\left[Y _ {i 1}, \ldots, Y _ {i, p+1}, \Delta X _ {i, p+3}^{\prime}\right]} & & 0 \cr
    & & \ddots & \cr
    0 & 0 & & {\left[Y _ {i 1}, Y _ {i 2}, \ldots, Y _ {i, T-2}, \Delta X _ {i, T}^{\prime}\right]}
    \end{array}\right] . \qquad (17.89)
$$

**Note (addendum).** Mathematical completion: (1) *Exact dimension and column count of (17.99)*: In (17.99) ($t = p + 2, \dots, T$), row $r = t - p - 1 \in \lbrace1, \dots, T - p - 1\rbrace$ contains $(t - 2)$ lagged $Y$ instruments $(Y _ {i1}, \dots, Y _ {i,t-2})$ plus $(t - 1)k$ predetermined $X$ instruments $(X _ {i1}^{\prime}, \dots, X _ {i,t-1}^{\prime})$ (provided (17.98) holds for $s \ge 0$ and level errors $\varepsilon _ {it}$ are serially uncorrelated across $t$), so $𝒁 _ {i}$ in (17.99) has dimension $(T - p - 1) \times \ell _ {\mathrm{pred}}$ with $\ell _ {\mathrm{pred}} = \sum _ {t=p+2}^{T}[(t - 2) + k(t - 1)] = \frac{(T - 2)(T - 1) - p(p - 1)}{2} + k\frac{(T - 1)T - p(p + 1)}{2}$. (2) *Column-space equivalence in the distributed-lag model*: For the $q$-lag model $Y _ {it} = \sum _ {j=1}^{p}\alpha _ {j}Y _ {i,t-j} + \sum _ {m=0}^{q} X _ {i,t-m}^{\prime}\beta _ {m+1} + u _ {i} + \varepsilon _ {it}$ (note: the text indexes $\beta _ {1}$ on $X _ {i t}$ through $\beta _ {q}$ on $X _ {i,t-q}$, which has $q + 1$ lag terms $m = 0, \dots, q$, or $q$ terms if starting at $X _ {i,t-1}$ as in Section 17.44!), the two instrument tuples $(X _ {i,t-1}^{\prime}, \Delta X _ {i,t-1}^{\prime}, \dots, \Delta X _ {i,t-q}^{\prime})$ and $(X _ {i,t-1}^{\prime}, X _ {i,t-2}^{\prime}, \dots, X _ {i,t-q-1}^{\prime})$ are related by an invertible lower-bidiagonal block matrix of determinant ${\pm 1}$ ($\Delta X _ {i,t-m} = X _ {i,t-m} - X _ {i,t-m-1}$) and therefore generate the **exact same instrument subspace** (requiring $T \ge \max(p, q) + 2$, where $(\Delta X _ {i,t-1}^{\prime}, \dots, \Delta X _ {i,t-q}^{\prime})$ act as included exogenous regressors for themselves because $𝔼[\Delta X _ {i,t-m}\Delta\varepsilon _ {it}] = 𝟎$ for every $m \ge 1$ under `Definition 17.2`, while $X _ {i,t-1}$ instruments the sole endogenous difference $\Delta X _ {it}$—or if using the full Arellano–Bond GMM stack (17.99) on $t = \max(p, q + 1) + 1, \dots, T$, all available lags $(X _ {i1}^{\prime}, \dots, X _ {i,t-1}^{\prime})$ remain valid!).

**Note.** Section 17.41 Dynamic Panels with Predetermined Regressors. Source passage: Ch_17/Ch_17.md, lines 2109-2126, 2136-2148; manuscript p. 645-646.

**Note (references).** (1) Arellano, Manuel and Stephen Bond (1991): “Some tests of specification for panel data: Monte Carlo evidence and an application to employment equations,” *Review of Economic Studies*, 58, 277-297. · [DOI 10.2307/2297968](https://doi.org/10.2307/2297968)
