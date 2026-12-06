[Probability and Statistics: records](../README.md) / [`exercises_ch06`](README.md)

### Exercise 6.13

**Depends on:** Definition (6.23 exercise sampling notation), Exercise 6.8, Definition (6.21 studentized ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.13** Find the covariance of $\widehat{\sigma}^{2}$ and $\bar{X} _ {n}$. Under what condition is this zero?

This exercise shows that the zero correlation between the numerator and the denominator of the $t-\text{ratio}$ does not always hold when the random sample is not from a normal distribution.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the form obtained in Exercise 6.8.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ (at $n = 1$, $\widehat{\sigma}^{2} = 0$ identically, so $\mathop{\mathrm{cov}}\nolimits(\widehat{\sigma}^{2}, \bar{X} _ {1}) = 0$ trivially for every distribution with $𝔼\vert X\vert \lt \infty$ regardless of skewness) and $𝔼\vert X\vert^{3} \lt \infty$ so that $𝔼[(\widehat{\sigma}^{2} - 𝔼[\widehat{\sigma}^{2}])(\bar{X} _ {n} - \mu)]$ exists and is finite (further assuming $𝔼[X^{4}] \lt \infty$ and non-degenerate $\widehat{\sigma}^{2}, X$ if $L^{2}$ covariance or correlation is considered; note also that the $t$-ratio denominator in the closing remark is $s = \sqrt{\frac{n}{n - 1}\widehat{\sigma}^{2}}$, a nonlinear square-root transform of $\widehat{\sigma}^{2}$).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 907-907, 910-910; manuscript p. 148.
