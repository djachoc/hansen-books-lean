[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.12

**Depends on:** Theorem 5.7, Result (5.14 Cramér-Rao lower bound), Exercise 5.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.12** In the normal regression model let $s^{2}$ be the unbiased estimator of the error variance $\sigma^{2}$ from (4.31).

(a) Show that $\mathop{\mathrm{var}}\nolimits\left[s^{2}\right]=2 \sigma^{4} /(n-k)$.

(b) Show that $\mathop{\mathrm{var}}\nolimits\left[s^{2}\right]$ is strictly larger than the Cramér-Rao Lower Bound for $\sigma^{2}$.

**Referenced equations:**

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\sigma^{2} \gt 0$, and **$k \ge 1$** for the strict inequality in part (b) (at $\sigma^{2} = 0$ both expressions equal ${0}$, and if $k = 0$ with no estimated regressors then $2\sigma^{4}/(n - k) = 2\sigma^{4}/n$ equals the Cramér–Rao bound).

**Note.** Asks for the variance and lower-bound comparison used at the end of Section 5.14. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 735-739; manuscript p. 154.
