[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.15

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.21, Result (14.22 AR(1) moments and autocorrelations)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.15** A Gaussian AR model is an autoregression with i.i.d. $\mathrm{N}\left(0, \sigma^{2}\right)$ errors. Consider the Gaussian AR(1) model

$$
    \begin{aligned}
    & Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \cr
    & e _ {t} \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)
    \end{aligned}
$$

with $\left\vert\alpha _ {1}\right\vert\lt1$. Show that the marginal distribution of $Y _ {t}$ is also normal:

$$
    Y _ {t} \sim \mathrm{\nobreakspace N}\left(\frac{\alpha _ {0}}{1-\alpha _ {1}}, \frac{\sigma^{2}}{1-\alpha _ {1}^{2}}\right) .
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the MA representation of $Y _ {t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(e _ t) _ {t \in ℤ}$ are mutually independent and identically distributed $\mathrm{N}(0, \sigma^2)$ across $t \in ℤ$ with $\sigma^2 \gt 0$, and take $Y _ t$ under $\vert\alpha _ 1\vert \lt 1$ to be the unique causal strictly stationary solution (`Theorem 14.21`) of $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2755-2768; manuscript p. 509.
