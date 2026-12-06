[Econometrics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.7

**Depends on:** Definition 16.5, Theorem 16.17

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.7** Take the VECM(1) model $\Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+e _ {t}$. Show that $Z _ {t}=\beta^{\prime} Y _ {t}$ follows an AR(1) process.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {t}, e _ {t} \in ℝ^{m}$, $(e _ {t})$ is mean-zero white noise with covariance $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \gt 0$, and $\alpha, \beta \in ℝ^{m \times r}$ have full column rank $r$ with $r = 1$ so $Z _ {t} = \beta^{\prime}Y _ {t} \in ℝ$ is scalar (for $1 \lt r \lt m$, $Z _ {t} \in ℝ^{r}$ follows a first-order vector autoregression $\mathop{\mathrm{VAR}}\nolimits(1){}$); note that causal stationarity of the resulting autoregression additionally requires ${\vert\lambda\vert \lt 1}$ for every eigenvalue $\lambda$ of $𝑰 _ {r} + \beta^{\prime}\alpha$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1812-1812; manuscript p. 599.
