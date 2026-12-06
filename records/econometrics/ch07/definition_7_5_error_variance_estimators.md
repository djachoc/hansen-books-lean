[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.5 error variance estimators)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
Using the methods of Section 7.2 we can show that the estimators $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ and $s^{2}=(n-k)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ are consistent for $\sigma^{2}$.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$ for $\widehat{\sigma}^{2}$ and $n \gt k$ (fixed $k$, so $n - k \ge 1$) for $s^{2}$. Even on a finite-sample event where $𝑿'𝑿$ is singular, any normal-equation solution $b$ to $𝑿'𝑿b = 𝑿'𝒀$ produces the same orthogonal projection $𝑿b = 𝑷 _ {\mathop{\mathrm{col}}\nolimits(𝑿)}𝒀$ and residual vector $\widehat{𝒆} = 𝒀 - 𝑿b$, satisfying $0 \le \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} \le \sum _ {i=1}^{n} Y _ {i}^{2}$ so both $\widehat{\sigma}^{2} \ge 0$ and $s^{2} \ge 0$ are always nonnegative Borel-measurable random variables.

**Note.** The residual is defined immediately below as the outcome minus its OLS fitted value. Section 7.5 Consistency of Error Variance Estimators. Source passage: Ch_07/Ch_07.md, lines 382-382; manuscript p. 170.
