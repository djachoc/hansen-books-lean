[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.40 linear time series regression model and OLS estimator)

**Depends on:** none

**Statement.**
Let ( $Y _ {t}, X _ {t}$ ) be paired observations with $Y _ {t}$ the dependent variable and $X _ {t}$ a vector of regressors including an intercept. The regressors can contain lagged $Y _ {t}$ so this framework includes the autoregressive model as a special case. A linear regression model takes the form

$$
    Y _ {t}=X _ {t}^{\prime} \beta+e _ {t} . \qquad (14.54)
$$

The coefficient vector is defined by projection and therefore equals

$$
    \beta=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right] . \qquad (14.55)
$$

The error $e _ {t}$ is defined by (14.54) and thus its properties are determined by that relationship. Implicitly the model assumes that the variables have finite second moments and $𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$, otherwise the model is not uniquely defined and a regressor could be eliminated. By the property of projection the error is uncorrelated with the regressors $𝔼\left[X _ {t} e _ {t}\right]=0$.

The least squares estimator of $\beta$ is

$$
    \widehat{\beta}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}\right) .
$$

**Note (addendum).** Mathematical completion: For paired observations $(Y _ t, X _ t) \in ℝ \times ℝ^k$ on $(\Omega, ℱ, ℙ)$, well-posedness of the population linear projection vector $\beta = (𝔼[X _ t X _ t'])^{-1}𝔼[X _ t Y _ t]$ in (14.55) requires covariance stationarity of $(Y _ t, X _ t')'$ (specifically $𝔼[Y _ t^2] \lt \infty$, $𝔼\Vert X _ t\Vert^2 \lt \infty$, and time-invariance of $𝑸 := 𝔼[X _ t X _ t']$ and $𝔼[X _ t Y _ t]$) together with positive definiteness $𝑸 \gt 0$. By finite-dimensional Hilbert-space projection, $e _ t = Y _ t - X _ t'\beta$ satisfies contemporaneous orthogonality $𝔼[X _ t e _ t] = 0$ and $𝔼[e _ t^2] = 𝔼[Y _ t^2] - \beta'𝑸\beta \lt \infty$, while in finite samples $\widehat{\beta}$ exists uniquely on $\lbrace\det(\sum _ {t=1}^n X _ t X _ t') \gt 0\rbrace$; note that unless $𝔼[e _ t \mid X _ 1, \dots, X _ n] = 0$ (strict exogeneity), $\widehat{\beta}$ is generally biased in finite samples even when consistent (`Theorem 14.35`).

**Note.** Section 14.40 Time Series Regression Models. Source passage: Ch_14/Ch_14.md, lines 1748-1766; manuscript p. 489-490.
