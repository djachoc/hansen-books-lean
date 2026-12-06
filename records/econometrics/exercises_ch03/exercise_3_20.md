[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.20

**Depends on:** Definition (3.20 leave-one-out regression estimator), Definition (3.13 moment estimator of error variance), Theorem 3.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.20** Define the leave-one-out estimator of $\sigma^{2}$,

$$
    \widehat{\sigma} _ {(-i)}^{2}=\frac{1}{n-1} \sum _ {j \neq i}\left(Y _ {j}-X _ {j}^{\prime} \widehat{\beta} _ {(-i)}\right)^{2} .
$$

This is the estimator obtained from the sample with observation $i$ omitted. Show that

$$
    \widehat{\sigma} _ {(-i)}^{2}=\frac{n}{n-1} \widehat{\sigma}^{2}-\frac{\widehat{e} _ {i}^{2}}{(n-1)\left(1-h _ {i i}\right)} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k \ge 1$ (hence $n - 1 \ge 1$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$ so that $\widehat{\beta} _ {(-i)}$, $\widehat{\sigma} _ {(-i)}^{2}$, and $(1 - h _ {i i})^{-1}$ are all well-defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1529-1539; manuscript p. 95.
