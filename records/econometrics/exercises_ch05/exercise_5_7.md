[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.7

**Depends on:** Theorem 5.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.7** In the normal regression model show that the robust covariance matrices $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}, \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}$, $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}$, and $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}$ are independent of the OLS estimator $\widehat{\beta}$, conditional on $𝑿$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k \ge 1$ (so the $(n - k)^{-1}$ degrees-of-freedom factor in $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC1}}$ is defined), conditioned on a design $𝑿$ satisfying $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (for $(𝑿'𝑿)^{-1}$) and $h _ {ii} \lt 1$ for all $i \in \lbrace1, \dots, n\rbrace$ (so the $(1 - h _ {i i})^{-1}$ and $(1 - h _ {i i})^{-2}$ weights in $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ and $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$ are finite).

**Note.** The HC0–HC3 covariance estimators are defined in Chapter 4, Section 4.14. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 725-725; manuscript p. 154.
