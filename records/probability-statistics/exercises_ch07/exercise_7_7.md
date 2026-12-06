[Probability and Statistics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.7

**Depends on:** Definition 7.2, Theorem 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.7** A weighted sample mean takes the form $\bar{X} _ {n}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n} w _ {i} X _ {i}$ for some non-negative constants $w _ {i}$ satisfying $\frac{1}{n} \sum _ {i=1}^{n} w _ {i}=1$. Assume $X _ {i}$ is i.i.d.

(a) Show that $\bar{X} _ {n}^{\ast}$ is unbiased for $\mu=𝔼[X]$.

(b) Calculate var $\left[\bar{X} _ {n}^{\ast}\right]$.

(c) Show that a sufficient condition for $\bar{X} _ {n}^{\ast} \xrightarrow[p]{ } \mu$ is that $n^{-2} \sum _ {i=1}^{n} w _ {i}^{2} \rightarrow 0$.

(d) Show that a sufficient condition for the condition in part 3 is $\max _ {i \leq n} w _ {i} \rightarrow 0$ as $n \rightarrow \infty$.

**Note (addendum).** Part (d) asks for max\_{i ≤ n} w_i → 0 as a sufficient condition for the condition in “part 3” (that is, part (c)). The weights are non-negative and average one, so their maximum is at least one and cannot tend to zero; the condition that works is max\_{i ≤ n} w_i / n → 0.

**Note (addendum).** Mathematical completion (problem hypotheses): Allow the non-negative weights to form a triangular array $(w _ {n,i}) _ {1 \le i \le n}$ satisfying $n^{-1}\sum _ {i=1}^{n} w _ {n,i} = 1$ for each $n \ge 1$ (if a single sequence $(w _ {i}) _ {i \ge 1}$ independent of $n$ satisfied $n^{-1}\sum _ {i=1}^{n} w _ {i} = 1$ for every $n \ge 1$, subtracting consecutive sums $\sum _ {i=1}^{n} w _ {i} = n$ would force $w _ {i} = 1$ for all $i \ge 1$). Assume $𝔼\vert X _ {1}\vert \lt \infty$ in part (a) so $\mu = 𝔼[X _ {1}]$ is finite, and assume $𝔼[X _ {1}^{2}] \lt \infty$ (finite population variance $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {1}] \lt \infty$) in parts (b) and (c).

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 691-699; manuscript p. 164.
