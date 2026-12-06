[Probability and Statistics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.10

**Depends on:** Theorem 11.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.10** Use Theorem 11.9 to find the asymptotic distribution of the sample median.

(a) Find the asymptotic distribution for general density $f(x)$.

(b) Find the asymptotic distribution when $f(x) \sim \mathrm{N}\left(\mu, \sigma^{2}\right)$.

(c) Find the asymptotic distribution when $f(x)$ is double exponential. Write your answer in terms of the variance $\sigma^{2}$ of $X$.

(d) Compare the answers from (b) and (c). In which case is the variance of the asymptotic distribution smaller? Do you have an intuitive explanation?

**Note (printed slip).** Part (b) prints “when f(x) ∼ N(μ, σ²)”; read “when X ∼ N(μ, σ²)” (or “when f(x) is the N(μ, σ²) density”).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. Throughout part (a), assume the CDF $F$ is differentiable at the population median $q(0.5)$ with $f(q(0.5)) = F^{\prime}(q(0.5)) \gt 0$ (for instance, $f$ is continuous at $q(0.5)$ with $f(q(0.5)) \gt 0$). In parts (b) and (c), assume $\sigma^{2} \gt 0$; note that for the double exponential (Laplace) distribution (`Definition (3.10 double exponential distribution)`, possibly shifted by $\mu$), although $f$ has a non-differentiable kink at the median, $f$ is continuous and strictly positive there, so $F$ is differentiable at $q(0.5)$ and Theorem 11.9 applies.

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1210-1218; manuscript p. 248.
