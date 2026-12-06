[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.14

**Depends on:** Definition 14.7, Definition (14.22 AR(1) process and autoregressive polynomial), Definition (14.27 ARMA and ARIMA processes)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.14** Suppose that

$$
    \begin{aligned}
    & Y _ {t}=X _ {t}+e _ {t} \cr
    & X _ {t}=\alpha X _ {t-1}+u _ {t}
    \end{aligned}
$$

where the errors $e _ {t}$ and $u _ {t}$ are mutually independent i.i.d. processes. Show that $Y _ {t}$ is an ARMA(1,1) process.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\vert\alpha\vert \lt 1}$ (so $X _ t$ is the unique causal stationary solution of $X _ t = \alpha X _ {t-1} + u _ t$ on $t \in ℤ$, `Theorem 14.21`) and that $(e _ t) _ {t \in ℤ}$ and $(u _ t) _ {t \in ℤ}$ have zero means $𝔼[e _ t] = 𝔼[u _ t] = 0$ and finite strictly positive variances $0 \lt \sigma _ e^2 = \mathop{\mathrm{var}}\nolimits[e _ t] \lt \infty$, $0 \lt \sigma _ u^2 = \mathop{\mathrm{var}}\nolimits[u _ t] \lt \infty$ (with ${\alpha \ne 0}$ so the autoregressive order is genuinely ${1}$).

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2744-2753; manuscript p. 509.
