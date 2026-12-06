[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.14 h-step predictive VAR)

**Depends on:** Definition (15.2 vector autoregressive model)

**Statement.**
In some contexts (including prediction) it is useful to consider models where the dependent variable is dated multiple periods ahead of the right-hand-side variables. These equations can be single equation or multivariate; we can consider both as special cases of a VAR (as a single equation model can be written as one equation taken from a VAR system). An $h$-step predictive VAR(p) takes the form

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

The integer $h \geq 1$ is the **horizon**. A one-step predictive VAR equals a standard VAR. The coefficients should be viewed as the best linear predictors of $Y _ {t+h}$ given $\left(Y _ {t}, \ldots, Y _ {t-p+1}\right)$.

**Note (addendum).** Mathematical completion: Well-posedness of the best linear predictor coefficients $(b _ 0, 𝑩 _ 1, \dots, 𝑩 _ p)$ in (15.12) requires covariance stationarity (or strict stationarity with $𝔼\Vert Y _ t\Vert^2 \lt \infty$) and strict positive definiteness of the $(mp + 1) \times (mp + 1)$ regressor second-moment matrix $𝑸 = 𝔼[X _ {t,\mathrm{pred}}X _ {t,\mathrm{pred}}^{\prime}] \gt 0$ for $X _ {t,\mathrm{pred}} := (1, Y _ t^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime}$ (which equals $𝔼[X _ {t+1}X _ {t+1}^{\prime}] \gt 0$ under `Theorem 15.8` whenever ${0 \lt \Sigma \lt \infty}$), defining $𝑩 := [b _ 0, 𝑩 _ 1, \dots, 𝑩 _ p]^{\prime} = 𝑸^{-1}𝔼[X _ {t,\mathrm{pred}}Y _ {t+h}^{\prime}]$ with $𝔼[X _ {t,\mathrm{pred}}u _ t^{\prime}] = 𝟎$. When the true process is not a $\mathop{\mathrm{VAR}}\nolimits(p)$, $b _ 0 + \sum _ {j=1}^p 𝑩 _ j Y _ {t+1-j}$ is the finite-lag linear projection $𝒫[Y _ {t+h} \mid 1, Y _ t, \dots, Y _ {t-p+1}]$, which generally differs from the full-history projection $𝒫 _ t[Y _ {t+h}]$, and $u _ t$ need not truncate at lag $h - 1$.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 471-477; manuscript p. 522.
