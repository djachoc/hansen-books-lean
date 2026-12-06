[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.7

**Depends on:** Definition (15.5 impulse response function), Result (15.5 impulse response equals Wold coefficient), Definition (15.6 first-order vector autoregression), Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.7** Derive a VAR(1) representation of a VAR(p) process analogously to equation (14.33) for autoregressions. Use this to derive an explicit formula for the $h$-step impulse response IRF(h) analogously to (14.42).

**Referenced equations:**

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

$$
    b _ {j}=\frac{\partial}{\partial e _ {t}} Y _ {t+j}=S^{\prime} 𝑨^{j} S . \qquad (14.42)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume zero intercept $a _ 0 = 0$ (matching (14.33)), multivariate white-noise innovations $e _ t$ (`Definition 15.1`) with $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$, and causal stability $\vert r\vert \gt 1$ for all roots of $\det 𝑨(z) = 0$ (`Theorem 15.7`) so `Result (15.5 impulse response equals Wold coefficient)` identifies $\mathop{\mathrm{IRF}}\nolimits(h) = \Theta _ h$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1303-1303; manuscript p. 546.
