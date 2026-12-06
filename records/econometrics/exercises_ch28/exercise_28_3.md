[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.3

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Result (28.11 AIC and BIC selection via likelihood ratio statistic), Procedure (28.15 backward stepwise regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.3** Backward Stepwise Regression. Verify the claim that for the case of AIC selection, step (b) of the algorithm can be implemented by calculating the classical (homoskedastic) t-ratio for each active regressor and find the regressor with the smallest absolute t-ratio.

**Referenced equations:**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the relationship between likelihood ratio and F statistics and the equality between F and Wald statistics to show that for tests on one coefficient the smallest change in the AIC is identical to identifying the smallest squared t statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): At step (a) of `Procedure (28.15 backward stepwise regression)`, assume the active regressor matrix $𝑿 _ {𝒜} \in ℝ^{n \times p}$ ($1 \le p \lt n$) has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {𝒜}) = p$ and strictly positive residual sum of squares $\mathop{\mathrm{SSE}}\nolimits(𝒜) = \widehat{𝒆}^{\prime}\widehat{𝒆} \gt 0$, so the classical homoskedastic variance estimator $s^{2} = \mathop{\mathrm{SSE}}\nolimits(𝒜)/(n - p) \gt 0$, every single-regressor homoskedastic $t$-ratio, and the unknown-variance regression $\mathrm{AIC}$ (28.4) are finite and well-defined.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1936-1936; manuscript p. 920.
