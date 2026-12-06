[Probability and Statistics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.1

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.1** If $X^{\ast}$ is a random variable with density $\widehat{f}(x)$ from (17.2), show that

(a) $𝔼\left[X^{\ast}\right]=\bar{X} _ {n}$.

(b) $\mathop{\mathrm{var}}\nolimits\left[X^{\ast}\right]=\widehat{\sigma}^{2}+h^{2}$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $h \gt 0$, $(X _ 1, \dots, X _ n) \in ℝ^n$ is treated as a fixed sample realization (so $𝔼[X^\ast]$ and $\mathop{\mathrm{var}}\nolimits[X^\ast]$ denote expectations with respect to the density $x \mapsto \widehat{f}(x)$ conditional on $X _ 1, \dots, X _ n$), $\bar{X} _ n = \frac{1}{n}\sum _ {i=1}^n X _ i$, and $\widehat{\sigma}^2 = \frac{1}{n}\sum _ {i=1}^n (X _ i - \bar{X} _ n)^2$ (`Definition 6.8`, with divisor $n$, not $n - 1$). In addition, assume $K$ is a normalized second-order kernel satisfying both `Definition 17.1` and `Definition 17.2` ($\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$), which is omitted in (17.2) alone but required for part (b) as stated.

**Note.** The moments refer to a draw from the fitted density. The sample mean and the empirical variance with divisor n are the corresponding moments of the sample. Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 727-731; manuscript p. 355.
