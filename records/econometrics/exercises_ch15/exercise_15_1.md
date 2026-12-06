[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.1

**Depends on:** Definition (15.6 first-order vector autoregression), Theorem 15.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.1** Take the VAR(1) model $Y _ {t}=𝑨 Y _ {t-1}+e _ {t}$. Assume $e _ {t}$ is i.i.d. For each specified matrix $𝑨$ below, check if $Y _ {t}$ is strictly stationary. Use mathematical software to compute eigenvalues if needed.

(a)

$$
    𝑨=\left[\begin{array}{ll}0.7 & 0.2 \cr 0.2 & 0.7\end{array}\right]
$$

(b)

$$
    𝑨=\left[\begin{array}{ll}0.8 & 0.4 \cr 0.4 & 0.8\end{array}\right]
$$

(c)

$$
    𝑨=\left[\begin{array}{cc}0.8 & 0.4 \cr -0.4 & 0.8\end{array}\right]
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\Vert e _ t\Vert \lt \infty$ so `Theorem 15.6` applies, and assume non-degeneracy $\Sigma = \mathop{\mathrm{var}}\nolimits[e _ t] \gt 0$ with causal stationarity (adaptability of $Y _ t$ to $\sigma(e _ t, e _ {t-1}, \dots){}$): without ${\Sigma \gt 0}$, $e _ t \equiv 0$ a.s. admits the trivial stationary solution $Y _ t \equiv 0$ for every $𝑨$, and if $𝑨$ has eigenvalues strictly outside the unit circle but none on the unit circle ($\vert\lambda _ i(𝑨)\vert \ne 1$), a non-causal future-dependent stationary solution exists even though no causal stationary solution exists.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1287-1291; manuscript p. 545.
