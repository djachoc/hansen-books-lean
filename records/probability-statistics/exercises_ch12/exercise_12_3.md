[Probability and Statistics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.3

**Depends on:** Result (12.4 golden-section bracket length)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.3** A parameter $p$ lies in the interval [0, 1]. If you use Golden Section search to find the minimum of the log-likelihood function with 0.01 accuracy, how many search iterations are required?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness requires assuming that the minimized objective (conventionally the *negative* log-likelihood, or minus a unimodal log-likelihood) is strictly unimodal on $[0, 1]$ and finite at all interior golden-section evaluation points in $(0, 1)$ (skipping step 2's endpoint evaluations if the log-likelihood diverges at $p \in \lbrace0, 1\rbrace$). Following `Result (12.4 golden-section bracket length)`, \"0.01 accuracy\" refers to finding the smallest integer number $N \ge 1$ of bracket-reduction iterations (steps 3–4) such that the final bracket width satisfies $(b - a)\varphi^{-N} \le 0.01$ (note that midpoint error is bounded by $\frac{1}{2}(b - a)\varphi^{-N}$, and $N$ bracket reductions use $N + 2$ interior function evaluations).

**Note.** Section 12.10 Exercises. Source passage: Ch_12/Ch_12.md, lines 808-808; manuscript p. 269.
