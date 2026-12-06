[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.12

**Depends on:** Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Exercise 20.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.12** Continuing the previous exercise, compute the cross-validation function (or alternatively the AIC) for polynomial orders 1 through 8.

(a) Which order minimizes the function?
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): Ensure `education` takes at least $p + 1 = 9$ distinct values in `cps09mar` so $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ holds up to order $p = 8$ ($K = 9$), and if using AIC rather than $\mathop{\mathrm{CV}}\nolimits(K)$ in (20.32), apply `Definition (28.2 linear regression BIC AIC and CV)`: $\mathop{\mathrm{AIC}}\nolimits(K) = n + n\log(2\pi\widehat{\sigma} _ {K}^{2}) + 2(K + 1)$ with $\widehat{\sigma} _ {K}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {Ki}^{2}$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1462-1465; manuscript p. 744.
