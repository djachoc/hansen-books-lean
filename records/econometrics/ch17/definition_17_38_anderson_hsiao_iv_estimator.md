[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.38 Anderson-Hsiao IV estimator)

**Depends on:** Definition 17.1, Definition (17.10 first-differencing transformation and differenced estimator), Definition (17.36 dynamic panel autoregression model)

**Statement.**
The method first eliminates the individual effect $u _ {i}$ by first-differencing (17.81) for $t \geq p+1$

$$
    \Delta Y _ {i t}=\alpha _ {1} \Delta Y _ {i, t-1}+\alpha _ {2} \Delta Y _ {i, t-2}+\cdots+\alpha _ {p} \Delta Y _ {i, t-p}+\Delta X _ {i t}^{\prime} \beta+\Delta \varepsilon _ {i t} . \qquad (17.87)
$$

This eliminates the individual effect $u _ {i}$. The challenge is that first-differencing induces correlation between $\Delta Y _ {i t-1}$ and $\Delta \varepsilon _ {i t}$ :

$$
    𝔼\left[\Delta Y _ {i, t-1} \Delta \varepsilon _ {i t}\right]=𝔼\left[\left(Y _ {i, t-1}-Y _ {i, t-2}\right)\left(\varepsilon _ {i t}-\varepsilon _ {i t-1}\right)\right]=-\sigma _ {\varepsilon}^{2} .
$$

The other regressors are not correlated with $\Delta \varepsilon _ {i t}$. For $s\gt1, 𝔼\left[\Delta Y _ {i t-s} \Delta \varepsilon _ {i t}\right]=0$, and when $X _ {i t}$ is strictly exogenous $𝔼\left[\Delta X _ {i t} \Delta \varepsilon _ {i t}\right]=0$.

The correlation between $\Delta Y _ {i t-1}$ and $\Delta \varepsilon _ {i t}$ is endogeneity. One solution to endogeneity is to use an instrument. Anderson-Hsiao pointed out that $Y _ {i t-2}$ is a valid instrument because it is correlated with $\Delta Y _ {i, t-1}$ yet uncorrelated with $\Delta \varepsilon _ {i t}$.

$$
    𝔼\left[Y _ {i, t-2} \Delta \varepsilon _ {i t}\right]=𝔼\left[Y _ {i, t-2} \varepsilon _ {i t}\right]-𝔼\left[Y _ {i, t-2} \varepsilon _ {i t-1}\right]=0 . \qquad (17.88)
$$

The Anderson-Hsiao estimator is IV using $Y _ {i, t-2}$ as an instrument for $\Delta Y _ {i, t-1}$. Equivalently, this is IV using the instruments $\left(Y _ {i, t-2}, \ldots, Y _ {i, t-p-1}\right)$ for $\left(\Delta Y _ {i, t-1}, \ldots, \Delta Y _ {i, t-p}\right)$. The estimator requires $T \geq p+2$.

**Referenced equations:**

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

**Note (addendum).** Mathematical completion: (1) *Exact exogeneity assumptions*: Validity of (17.88) $𝔼[Y _ {i,t-2}\Delta\varepsilon _ {it}] = 0$ (and $𝔼[\Delta Y _ {i,t-s}\Delta\varepsilon _ {it}] = 0$ for $s \ge 2$) in (17.87) requires **absence of serial correlation in the level errors $\varepsilon _ {it}$**, specifically sequential/predetermined orthogonality $𝔼[\varepsilon _ {it} \mid u _ {i}, Y _ {i1}, \dots, Y _ {i,t-1}, 𝑿 _ {i}] = 0$ (if $\varepsilon _ {it}$ follows an $\mathop{\mathrm{MA}}\nolimits(1)$, $\mathop{\mathrm{cov}}\nolimits(Y _ {i,t-2}, \varepsilon _ {i,t-1}) \ne 0$ invalidates $Y _ {i,t-2}$ and requires $Y _ {i,t-3}$ or deeper lags!), while $𝔼[\Delta X _ {it}^{\prime}\Delta\varepsilon _ {it}] = 0$ holds under strict exogeneity (17.17) (or local 3-period exogeneity $𝔼[X _ {is}\varepsilon _ {it}] = 𝟎$ for $\vert s - t\vert \le 1$). (2) *Lag-level* $Y _ {i,t-2}$ *vs lag-difference* $\Delta Y _ {i,t-2}$ *instruments (Anderson and Hsiao (1981, 1982))*: Notice a subtlety in the final two sentences: for $p \ge 2$, $(\Delta Y _ {i,t-2}, \dots, \Delta Y _ {i,t-p})$ in (17.87) are *already exogenous* ($𝔼[\Delta Y _ {i,t-s}\Delta\varepsilon _ {it}] = 0$ for $s \ge 2$), so instrumenting $(\Delta Y _ {i,t-1}, \Delta Y _ {i,t-2}, \dots, \Delta Y _ {i,t-p})$ with $(Y _ {i,t-2}, \Delta Y _ {i,t-2}, \dots, \Delta Y _ {i,t-p})$ is **algebraically identical** to instrumenting with $(Y _ {i,t-2}, Y _ {i,t-3}, \dots, Y _ {i,t-p-1})$ via the invertible bidiagonal transformation $(Y _ {i,t-2}, Y _ {i,t-2} - Y _ {i,t-3}, \dots)$, requiring $T \ge p + 2$ ($t = p + 2, \dots, T$). By contrast, Anderson and Hsiao (1981) also proposed using the *differenced* instrument $\Delta Y _ {i,t-2} = Y _ {i,t-2} - Y _ {i,t-3}$ for $\Delta Y _ {i,t-1}$ (requiring one extra period $T \ge p + 3$), which has higher asymptotic variance than the level instrument $Y _ {i,t-2}$ under stationarity (Arellano (1989) showed that $\Delta Y _ {i,t-2}$ even has a singularity when $X _ {i t}$ has AR dynamics, whereas $Y _ {i,t-2}$ does not, though $Y _ {i,t-2}$ still becomes weak as ${\alpha \to 1}$ in Section 17.40). (3) *Pooled IV when* $T \gt p + 2$: Stacking (17.87) over $t = p + 2, \dots, T$ produces serially correlated MA(1) errors $\Delta\varepsilon _ {it}$ ($\mathop{\mathrm{cov}}\nolimits(\Delta\varepsilon _ {it}, \Delta\varepsilon _ {i,t-1}) = -\sigma _ {\varepsilon}^{2}$), so standard errors for pooled Anderson–Hsiao IV **must** be clustered at the individual level $i$!

**Note.** Section 17.38 Anderson-Hsiao Estimator. Source passage: Ch_17/Ch_17.md, lines 1887-1907; manuscript p. 641-642.

**Note (references).** (1) Anderson, Theodore W. and Cheng Hsiao (1981): “Estimation of dynamic models with error components,” *Journal of the American Statistical Association*, 76, 598-606. · [DOI 10.1080/01621459.1981.10477691](https://doi.org/10.1080/01621459.1981.10477691) (2) Anderson, Theodore W. and Cheng Hsiao (1982): “Formulation and estimation of dynamic models using panel data,” *Journal of Econometrics*, 18, 47-82. · [DOI 10.1016/0304-4076(82)90095-1](https://doi.org/10.1016/0304-4076%2882%2990095-1) (3) Arellano, Manuel (1989): “A note on the Anderson-Hsiao estimator for panel data,” *Economics Letters*, 31, 337-341. · [DOI 10.1016/0165-1765(89)90025-6](https://doi.org/10.1016/0165-1765%2889%2990025-6)
