[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.41 static distributed lag and AR-DL models)

**Depends on:** Definition (14.40 linear time series regression model and OLS estimator)

**Statement.**
Let $\left(Y _ {t}, Z _ {t}\right)$ be paired observations with $Y _ {t}$ the dependent variable and $Z _ {t}$ an observed regressor vector which does not include lagged $Y _ {t}$.

The simplest regression model is the static equation

$$
    Y _ {t}=\alpha+Z _ {t}^{\prime} \beta+e _ {t} .
$$

This is (14.54) by setting $X _ {t}=\left(1, Z _ {t}^{\prime}\right)^{\prime}$. Static models are motivated to describe how $Y _ {t}$ and $Z _ {t}$ co-move. Their advantage is their simplicity. The disadvantage is that they are difficult to interpret. The coefficient is the best linear predictor (14.55) but almost certainly is dynamically misspecified. The regression of $Y _ {t}$ on contemporeneous $Z _ {t}$ is difficult to interpret without a causal framework since the two may be simultaneous. If this regression is estimated it is important that the standard errors be calculated using the Newey-West method to account for serial correlation in the error.

A model which allows the regressor to have impact over several periods is called a **distributed lag (DL)** model. It takes the form

$$
    Y _ {t}=\alpha+Z _ {t-1}^{\prime} \beta _ {1}+Z _ {t-2}^{\prime} \beta _ {2}+\cdots+Z _ {t-q}^{\prime} \beta _ {q}+e _ {t} .
$$

It is also possible to include the contemporenous regressor $Z _ {t}$. In this model the leading coefficient $\beta _ {1}$ represents the initial impact of $Z _ {t}$ on $Y _ {t}, \beta _ {2}$ represents the impact in the second period, and so on. The cumulative impact is the sum of the coefficients $\beta _ {1}+\cdots+\beta _ {q}$ which is called the **long-run multiplier**.

The distributed lag model falls in the class (14.54) by setting $X _ {t}=\left(1, Z _ {t-1}^{\prime}, Z _ {t-2}^{\prime}, \ldots, Z _ {t-q}^{\prime}\right)^{\prime}$. While it allows for a lagged impact of $Z _ {t}$ on $Y _ {t}$, the model does not incorporate serial correlation so the error $e _ {t}$ should be expected to be serially correlated. Thus the model is (typically) dynamically misspecified which can make interpretation difficult. It is also necessary to use Newey-West standard errors to account for the serial correlation.

A more complete model combines autoregressive and distributed lags. It takes the form

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\cdots+\alpha _ {p} Y _ {t-p}+Z _ {t-1}^{\prime} \beta _ {1}+\cdots+Z _ {t-q}^{\prime} \beta _ {q}+e _ {t} .
$$

This is called an **autoregressive distributed lag (AR-DL)** model. It nests both the autoregressive and distributed lag models thereby combining serial correlation and dynamic impact. The AR-DL model falls in the class (14.54) by setting $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}, Z _ {t-1}^{\prime}, \ldots, Z _ {t-q}^{\prime}\right)^{\prime}$.

If the lag orders $p$ and $q$ are selected sufficiently large the AR-DL model will have an error which is approximately white noise in which case the model can be interpreted as dynamically well-specified and conventional standard error methods can be used.

In an AR-DL specification the long-run multiplier is

$$
    \frac{\beta _ {1}+\cdots+\beta _ {q}}{1-\alpha _ {1}-\cdots-\alpha _ {p}}
$$

which is a nonlinear function of the coefficients.

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \beta+e _ {t} . \qquad (14.54)
$$

$$
    \beta=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right] . \qquad (14.55)
$$

**Note (addendum).** Mathematical completion: In the $\mathop{\text{AR-DL}}\nolimits(p, q)$ model $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \beta _ 1' Z _ {t-1} + \cdots + \beta _ q' Z _ {t-q} + e _ t$ with $\alpha(z) = 1 - \alpha _ 1 z - \cdots - \alpha _ p z^p$, interpreting the ratio $\theta _ {\mathrm{LR}} := \frac{\beta _ 1 + \cdots + \beta _ q}{1 - \alpha _ 1 - \cdots - \alpha _ p} \in ℝ^{\dim(Z)}$ as a genuine *long-run cumulative dynamic multiplier* requires $\alpha(1) = 1 - \sum _ {j=1}^p \alpha _ j \ne 0$ for algebraic existence AND causal stability ($\alpha(z) \ne 0$ for all $\vert z\vert \le 1$, `Theorem 14.23`, which implies $\alpha(1) \gt 0$ since $\alpha(0) = 1 \gt 0$ and $\alpha(x)$ cannot cross ${0}$ on $[0, 1]$!): under causal stability, inverting $\alpha(\mathrm{L})$ via `Theorem 14.24` yields $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \sum _ {k=0}^\infty C _ k' Z _ {t-1-k} + \alpha(\mathrm{L})^{-1}e _ t$, where the $\text{period-}k$ dynamic multiplier matrices $C(z) := \alpha(z)^{-1}(\beta _ 1 + \beta _ 2 z + \cdots + \beta _ q z^{q-1}) = \sum _ {k=0}^\infty C _ k z^k$ are absolutely summable and sum to $\sum _ {k=0}^\infty C _ k = C(1) = \frac{\beta _ 1 + \cdots + \beta _ q}{1 - \alpha _ 1 - \cdots - \alpha _ p}$ (equivalently, the shift in steady-state $\bar{Y}$ per permanent unit shift in $\bar{Z}$). Asymptotic standard errors for $\widehat{\theta} _ {\mathrm{LR}}$ follow from the Delta Method (`Theorem 6.8`) using the Jacobian $\nabla _ {(\alpha _ {1:p}', \beta _ {1:q}')}\theta _ {\mathrm{LR}} = \alpha(1)^{-1}(\theta _ {\mathrm{LR}}𝟏 _ p', 𝟏 _ q' \otimes 𝑰 _ {\dim Z})$ evaluated at OLS estimates (beware weak-identification/Fieller distortion if $\widehat{\alpha}(1)$ is near ${0}$).

**Note.** Section 14.41 Static, Distributed Lag, and Autoregressive Distributed Lag Models. Source passage: Ch_14/Ch_14.md, lines 1798-1834; manuscript p. 491.
