[Probability and Statistics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.2

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.2** Let $X$ be distributed as $\mathrm{N}\left(\mu, \sigma^{2}\right)$. The unknown parameters are $\mu$ and $\sigma^{2}$.

(a) Find the log-likelihood function $\ell _ {n}\left(\mu, \sigma^{2}\right)$.
(b) Take the first-order condition with respect to $\mu$ and show that the solution for $\widehat{\mu}$ does not depend on $\sigma^{2}$.
(c) Define the concentrated log-likelihood function $\ell _ {n}\left(\widehat{\mu}, \sigma^{2}\right)$. Take the first-order condition for $\sigma^{2}$ and find the MLE $\hat{\sigma}^{2}$ for $\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. $\mathrm{N}(\mu, \sigma^{2})$ with parameter space $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$ and sample size $n \ge 2$ so that $\sum _ {i=1}^{n}(X _ {i} - \widehat{\mu})^{2} \gt 0$ holds with probability ${1}$ (when $n = 1$, $X _ {1} = \widehat{\mu}$ makes $\ell _ {n}(\widehat{\mu}, \sigma^{2}) = -\frac{1}{2}\log(2\pi\sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$, so no joint MLE exists in $ℝ \times (0, \infty){}$).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1360-1364; manuscript p. 222.
