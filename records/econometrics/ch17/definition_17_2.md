[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition 17.2

**Depends on:** Definition (17.36 dynamic panel autoregression model)

**Statement.**
**Definition 17.2** The regressor $X _ {i t}$ is **predetermined** for the error $\varepsilon _ {i t}$ if

$$
    𝔼\left[X _ {i, t-s} \varepsilon _ {i t}\right]=0 \qquad (17.98)
$$

for all $s \geq 0$.

**Note (addendum).** Mathematical completion: Well-posedness of (17.98) requires $𝔼\Vert X _ {i,t-s}\varepsilon _ {it}\Vert \lt \infty$ (implied by $𝔼\Vert X _ {i,t-s}\Vert^{2} \lt \infty$ and $𝔼[\varepsilon _ {it}^{2}] \lt \infty$) for all $1 \le t - s \le t \le T$ ($s \ge 0$). `Definition 17.2` sits strictly between strict exogeneity (`Definition 17.1`, which requires $𝔼[X _ {i,t-s}\varepsilon _ {it}] = 𝟎$ for **all integers $s \in ℤ$**, including future leads $s \lt 0$ where $t - s \gt t$) and endogeneity ($𝔼[X _ {it}\varepsilon _ {it}] \ne 𝟎$ at $s = 0$): under `Definition 17.2`, $\text{period-}t$ shocks $\varepsilon _ {it}$ are orthogonal to past and current regressors $(X _ {i1}, \dots, X _ {it})$ ($s \ge 0$) *but may feed back arbitrarily into future regressors* $(X _ {i,t+1}, \dots, X _ {iT})$ ($𝔼[X _ {i,t+1}\varepsilon _ {it}] \ne 𝟎$, $s = -1$). Notice the one-lag shift relative to endogenous regressors: in first differences $\Delta\varepsilon _ {it} = \varepsilon _ {it} - \varepsilon _ {i,t-1}$, a predetermined regressor has $𝔼[X _ {it}\Delta\varepsilon _ {it}] = -𝔼[X _ {it}\varepsilon _ {i,t-1}] \ne 𝟎$ (invalidating $X _ {i t}$) while **once-lagged $X _ {i,t-1}$ is valid** ($𝔼[X _ {i,t-1}\Delta\varepsilon _ {it}] = 𝔼[X _ {i,t-1}\varepsilon _ {it}] - 𝔼[X _ {i,t-1}\varepsilon _ {i,t-1}] = 𝟎 - 𝟎 = 𝟎$ by $s = 1$ and $s = 0$ of (17.98)!), whereas if $X _ {i t}$ is *contemporaneously endogenous* ($𝔼[X _ {it}\varepsilon _ {it}] \ne 𝟎$, $𝔼[X _ {i,t-s}\varepsilon _ {it}] = 𝟎$ only for $s \ge 1$, as with $Y _ {i,t-1}$ where $W _ {i t} := Y _ {i,t-1}$ is predetermined!), valid instruments for $\Delta X _ {it}$ must start one lag deeper at $X _ {i,t-2}$!

**Note.** Section 17.41 Dynamic Panels with Predetermined Regressors. Source passage: Ch_17/Ch_17.md, lines 2080-2086; manuscript p. 645.
