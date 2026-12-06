[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.42 linear and quadratic time trend models and detrending)

**Depends on:** Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
Many economic time series have means which change over time. A useful way to think about this is the components model

$$
    Y _ {t}=T _ {t}+u _ {t}
$$

where $T _ {t}$ is the trend component and $u _ {t}$ is the stochastic component. The latter can be modeled by a linear process or autoregression

$$
    \alpha(\mathrm{L}) u _ {t}=e _ {t} .
$$

The trend component is often modeled as a linear function in the time index

$$
    T _ {t}=\beta _ {0}+\beta _ {1} t
$$

or a quadratic function in time

$$
    T _ {t}=\beta _ {0}+\beta _ {1} t+\beta _ {2} t^{2} .
$$

These models are typically not thought of as being literally true but rather as useful approximations.

When we write down time series models we write the index as $t=1, \ldots, n$. But in practical applications the time index corresponds to a date, e.g. $t=1960,1961, \ldots, 2017$. Furthermore, if the data is at a higher frequency than annual then it is incremented in fractional units. This is not of fundamental importance; it merely changes the meaning of the intercept $\beta _ {0}$ and slope $\beta _ {1}$. Consequently these should not be interpreted outside of how the time index is defined.

One traditional way of dealing with time trends is to "detrend" the data. This means using an estimation method to estimate the trend and subtract it off. The simplest method is least squares linear detrending. Given the linear model

$$
    Y _ {t}=\beta _ {0}+\beta _ {1} t+u _ {t} \qquad (14.57)
$$

the coefficients are estimated by least squares. The detrended series is the residual $\widehat{u} _ {t}$. More intricate methods can be used but they have a similar flavor.

An alternative is to include a time trend in the estimated regression. If we have an autoregression, a distributed lag, or an AL-DL model, we add a time index to obtain a model of the form

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\cdots+\alpha _ {p} Y _ {t-p}+Z _ {t-1}^{\prime} \beta _ {1}+\cdots+Z _ {t-q}^{\prime} \beta _ {q}+\gamma t+e _ {t} .
$$

Estimation by least squares is equivalent to estimation after linear detrending by the FWL theorem. Inclusion of a linear (and possibly quadratic) time trend in a regression model is typically the easiest method to incorporate time trends.

**Note (addendum).** Mathematical completion: By the Frisch-Waugh-Lovell (`FWL`) projection theorem (`Theorem 3.4`), for any sample size $n \gt p _ {\mathrm{trend}} + k$ where the deterministic trend matrix $𝑻 _ n := [\tau _ 1, \dots, \tau _ n]' \in ℝ^{n \times (p _ {\mathrm{trend}}+1)}$ with $\tau _ t = (1, t, \dots, t^{p _ {\mathrm{trend}}})'$ has full column rank $p _ {\mathrm{trend}} + 1$ (always true for $n \ge p _ {\mathrm{trend}} + 1$ since $[\tau _ 1, \dots, \tau _ {p _ {\mathrm{trend}}+1}]'$ is a nonsingular Vandermonde matrix with $\det = \prod _ {1 \le i \lt j \le p _ {\mathrm{trend}}+1}(j - i) \gt 0$, Horn and Johnson (2012, Section 0.9.11)), regressing $Y _ t$ on $(\tau _ t', W _ t')'$ produces the *exact same* finite-sample slope vector $\widehat{\delta}$ and residuals $\widehat{e} _ t$ as first regressing BOTH $Y _ t$ and every regressor in $W _ t$ on $\tau _ t$ and then regressing $\widetilde{Y} _ t$ on $\widetilde{W} _ t$ (note: detrending ONLY $Y _ t$ without detrending $W _ t$ produces $\widehat{\delta}$ only when $𝑻 _ n'𝑾 _ n = 𝟎$, though if $W _ t$ is zero-mean stationary after removing its intercept, omitting trend from $W _ t$ differs at $O _ p(n^{-1/2})$ only if $W _ t$ is untrended—whereas if $W _ t$ also has a deterministic linear trend, detrending BOTH is mandatory for consistency!).

**Note.** Section 14.42 Time Trends. Source passage: Ch_14/Ch_14.md, lines 1838-1872, 1962-1968; manuscript p. 491-494.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
