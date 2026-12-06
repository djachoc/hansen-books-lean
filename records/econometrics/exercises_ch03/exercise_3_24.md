[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.24

**Depends on:** Definition (3.22 CPS estimation sample), Example (3.21 influential wage observation), Definition (3.14 coefficient of determination), Theorem 3.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.24** Use the `cps09mar` data set described in Section 3.22 and available on the textbook website. Take the sub-sample used for equation (3.49) (see Section 3.25) for data construction)

(a) Estimate equation (3.49) and compute the equation $R^{2}$ and sum of squared errors.

(b) Re-estimate the slope on education using the residual regression approach. Regress log(wage) on experience and its square, regress education on experience and its square, and the residuals on the residuals. Report the estimates from this final regression, along with the equation $R^{2}$ and sum of squared errors. Does the slope coefficient equal the value in (3.49)? Explain.

(c) Are the $R^{2}$ and sum-of-squared errors from parts (a) and (b) equal? Explain.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.144 \textit{education}+0.043 \textit{experience}-0.095 \textit{experience}^{2} / 100+0.531 . \qquad (3.49)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), include an intercept alongside *experience* and *experience*$^{2}/100$ in both first-step auxiliary regressions so the projected-out regressor block $𝑿 _ {1}$ matches the controls (including constant) of (3.49).

**Note.** The restricted sample for (3.49) is described in Section 3.21. The Section 3.25 programs illustrate the earlier, unrestricted subsample. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1577-1583; manuscript p. 96.
