[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.5

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.9 information set and conditional expectation), Definition 14.4, Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.5, Theorem 14.21

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.5** A stochastic volatility model is

$$
    \begin{aligned}
    Y _ {t} & =\sigma _ {t} e _ {t} \cr
    \log \sigma _ {t}^{2} & =\omega+\beta \log \sigma _ {t-1}^{2}+u _ {t}
    \end{aligned}
$$

where $e _ {t}$ and $u _ {t}$ are independent i.i.d. $\mathrm{N}(0,1)$ shocks.

(a) Write down an information set for which $Y _ {t}$ is a MDS.
(b) Show that if ${\vert\beta\vert\lt1}$ then $Y _ {t}$ is strictly stationary and ergodic.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $(e _ t) _ {t \in ℤ}$ and $(u _ t) _ {t \in ℤ}$ as mutually independent doubly-infinite i.i.d. $\mathrm{N}(0, 1)$ sequences indexed by $t \in ℤ$, $\sigma _ t := \exp(\frac{1}{2}\log \sigma _ t^2) \gt 0$ as the positive square root, and in part (b) take $\log \sigma _ t^2$ under ${\vert\beta\vert \lt 1}$ to denote the unique strictly stationary solution (`Theorem 14.21`) of the log-volatility autoregression on $t \in ℤ$.

**Note.** Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2671-2683; manuscript p. 508.
