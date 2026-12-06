[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.5

**Depends on:** Theorem 5.2, Theorem 5.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.5** For the regression in-sample predicted values $\widehat{Y} _ {i}$ show that $\widehat{Y} _ {i} \mid 𝑿 \sim \mathrm{N}\left(X _ {i}^{\prime} \beta, \sigma^{2} h _ {i i}\right)$ where $h _ {i i}$ are the leverage values (3.40).

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ mutually independent observations in `Definition (5.5 normal regression model)` with $\sigma^{2} \ge 0$, conditioned on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ ($𝑿'𝑿 \gt 0$) so both $\widehat{Y} _ {i} = X _ {i}'\widehat{\beta}$ and $h _ {i i} = X _ {i}'(𝑿'𝑿)^{-1}X _ {i}$ are well-defined (note that $h _ {i i} = 0$ can occur if $X _ {i} = 𝟎$, in which case $\mathrm{N}(0, 0)$ denotes the degenerate point mass at ${0}$).

**Note.** The in-sample fitted value uses the OLS coefficient vector. Equation (3.40) supplies the leverage. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 719-719; manuscript p. 153.
