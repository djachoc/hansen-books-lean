[Probability and Statistics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.1

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.1** Let $X$ be distributed Poisson: $\pi(k)=\frac{\exp (-\theta) \theta^{k}}{k!}$ for nonnegative integer $k$ and ${\theta\gt0}$.

(a) Find the log-likelihood function $\ell _ {n}(\theta)$.
(b) Find the MLE $\widehat{\theta}$ for $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. with mass function $\pi(k \mid \theta) = \exp(-\theta)\theta^{k}/k!$ ($k \in \lbrace0, 1, 2, \dots\rbrace$, ${\theta \gt 0}$). For part (b) to admit a maximizer in the stated open parameter space $\Theta = (0, \infty)$, restrict to sample realizations with $\sum _ {i=1}^{n} X _ {i} \gt 0$ (the all-zero realization $X _ {1} = \dots = X _ {n} = 0$ occurs with strictly positive probability $e^{-n\theta} \gt 0$, on which $L _ {n}(\theta) = e^{-n\theta}$ has no maximizer on $(0, \infty)$ unless $\Theta$ is extended to $[0, \infty)$ with $0^{0} := 1$).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1352-1355; manuscript p. 221.
