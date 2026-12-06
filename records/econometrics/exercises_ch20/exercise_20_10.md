[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.10

**Depends on:** Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Exercise 20.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.10** Continuing the previous exercise, compute the cross-validation function (or alternatively the AIC) for polynomial orders 1 through 8.

(a) Which order minimizes the function?
(b) Plot the estimated regression function along with $95 {\char"25}$ pointwise confidence intervals.

**Note (addendum).** Mathematical completion (problem hypotheses): Because AIC is not defined inside Chapter 20, if using AIC rather than $\mathop{\mathrm{CV}}\nolimits(K)$ in (20.32), follow `Definition (28.2 linear regression BIC AIC and CV)`: $\mathop{\mathrm{AIC}}\nolimits(K) = n + n\log(2\pi\widehat{\sigma} _ {K}^{2}) + 2(K + 1)$ where $\widehat{\sigma} _ {K}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {Ki}^{2}$ and $K = p + 1$ for polynomial order $p \in \lbrace1, \dots, 8\rbrace$ (dropping additive constants independent of $K$ gives the equivalent ranking criterion $n\log\widehat{\sigma} _ {K}^{2} + 2K$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1452-1455; manuscript p. 744.
