[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.23

**Depends on:** Theorem 3.2, Definition (3.13 moment estimator of error variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.23** The data matrix is $(𝒀, 𝑿)$ with $𝑿=\left[𝑿 _ {1}, 𝑿 _ {2}\right]$, and consider the transformed regressor matrix $𝒁=\left[𝑿 _ {1}, 𝑿 _ {2}-𝑿 _ {1}\right]$. Suppose you do a least squares regression of $𝒀$ on $𝑿$, and a least squares regression of $𝒀$ on $𝒁$. Let $\widehat{\sigma}^{2}$ and $\widetilde{\sigma}^{2}$ denote the residual variance estimates from the two regressions. Give a formula relating $\widehat{\sigma}^{2}$ and $\widetilde{\sigma}^{2}$ ? (Explain your reasoning.)

**Note (addendum).** Mathematical completion (problem hypotheses): For the matrix difference $𝑿 _ {2} - 𝑿 _ {1}$ in $𝒁 = [𝑿 _ {1}, 𝑿 _ {2} - 𝑿 _ {1}]$ to be conformable (`Definition (A.3 matrix addition)`), assume $𝑿 _ {1}$ and $𝑿 _ {2}$ have the **same** column dimension $m \ge 1$ ($𝑿 _ {1}, 𝑿 _ {2} \in ℝ^{n \times m}$ with $n \ge 2m$ and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}, 𝑿 _ {2}]) = 2m$).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1575-1575; manuscript p. 96.
