[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.6 simulated random walk means and fitted trend)

**Depends on:** Result (16.6 sample mean and linear trend regression under a unit root)

**Statement.**
*[Figure 16.1: image not reproduced; see manuscript p. 556.]*

Figure 16.1: Random Walk with Fitted Mean, Sub-Sample Means, and Trend

To illustrate, Figure 16.1(a) displays a simulated random walk with $n=240$ observations. Also plotted is the sample mean $\bar{Y} _ {n}=-2.98$, along with the sub-sample means $\bar{Y} _ {1 n}=-0.75$ and $\bar{Y} _ {2 n}=-5.21$. As predicted, the mean and sub-sample means are large, variable, and uninformative regarding the population mean.

To illustrate, Figure 16.1(b) displays the random walk from panel (a) along with a fitted trend line. The fitted trend appears large and substantial. However it is purely random, a feature only of this specific realization, is uninformative about the underlying parameters, and is dangerously misleading for prediction.

**Note (addendum).** Mathematical completion: Notice the exact finite-sample identity $\bar{Y} _ {n} = \frac{1}{2}(\bar{Y} _ {1n} + \bar{Y} _ {2n})$ for even $n = 240$, which holds numerically here as $-2.98 = \frac{1}{2}(-0.75 + (-5.21))$. Under a zero-drift unit-variance random walk $Y _ {t} = \sum _ {i=1}^{t}e _ {i}$ ($e _ {i} \stackrel{\text{i.i.d.}}{\sim} (0, 1)$, $Y _ {0} = 0$), `Result (16.6 sample mean and linear trend regression under a unit root)` implies $\bar{Y} _ {n} \approx \sqrt{n}\int _ {0}^{1}W(r)\thinspace dr \sim \mathrm{N}(0, n/3)$ (for $n = 240$, $\mathop{\mathrm{sd}}\nolimits(\bar{Y} _ {n}) \approx \sqrt{80} \approx 8.94$, so $\bar{Y} _ {n} = -2.98$ is well within one standard deviation!), $\bar{Y} _ {2n} - \bar{Y} _ {1n} \approx \sqrt{n}\bigl(2\int _ {1/2}^{1}W - 2\int _ {0}^{1/2}W\bigr) \sim \mathrm{N}(0, 2n/3)$ ($\mathop{\mathrm{sd}}\nolimits(\bar{Y} _ {2n} - \bar{Y} _ {1n}) \approx \sqrt{160} \approx 12.65$, vs observed $-5.21 - (-0.75) = -4.46$), and the OLS slope $\widehat{\beta} _ {1}$ satisfies $n^{1/2}\widehat{\beta} _ {1} \xrightarrow{d} -6\int _ {0}^{1}W(r)\thinspace dr + 12\int _ {0}^{1}rW(r)\thinspace dr = \int _ {0}^{1}[-6(1 - u) + 6(1 - u^{2})]\thinspace dW(u) = 6\int _ {0}^{1}u(1 - u)\thinspace dW(u) \sim \mathrm{N}(0, 6/5)$, so $\widehat{\beta} _ {1} = O _ {p}(n^{-1/2})$ while the total fitted trend change $n\widehat{\beta} _ {1} \approx \mathrm{N}(0, \frac{6}{5}n)$ has standard deviation $\sqrt{288} \approx 16.97$ over $n = 240$ periods despite $\beta _ {1} = 0$!

**Note.** Illustrates on a simulated $n = 240$ random walk (Figure 16.1) how full-sample and half-sample means ($\bar{Y} _ n = -2.98$, $\bar{Y} _ {1n} = -0.75$, $\bar{Y} _ {2n} = -5.21$) and OLS linear trend lines appear large and variable despite zero drift. Section 16.6 Means, Local Means, and Trends. Source passage: Ch_16/Ch_16.md, lines 274-278, 327-327; manuscript p. 556-557.
