[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.2

**Depends on:** Definition (15.7 p-th order vector autoregression and characteristic roots), Theorem 15.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.2** Take the VAR(2) model $Y _ {t}=𝑨 _ {1} Y _ {t-1}+𝑨 _ {2} Y _ {t-2}+e _ {t}$ with

$$
    𝑨 _ {1}=\left[\begin{array}{ll}0.3 & 0.2 \cr 0.2 & 0.3\end{array}\right]
$$

and

$$
    𝑨 _ {2}=\left[\begin{array}{cc}0.4 & -0.1 \cr -0.1 & 0.4\end{array}\right] .
$$

Assume $e _ {t}$ is i.i.d. Is $Y _ {t}$ strictly stationary? Use mathematical software if needed.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\Vert e _ t\Vert \lt \infty$ and $\Sigma = \mathop{\mathrm{var}}\nolimits[e _ t] \gt 0$, and interpret stationarity as existence of a causal strictly stationary solution adapted to $\sigma(e _ t, e _ {t-1}, \dots)$ so the root condition of `Theorem 15.7` applies without degenerate ($e _ t \equiv 0$) or anticipative two-sided solutions.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1293-1293; manuscript p. 545.
