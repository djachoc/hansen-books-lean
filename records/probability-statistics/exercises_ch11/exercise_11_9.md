[Probability and Statistics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.9

**Depends on:** Definition (11.12 empirical distribution function), Theorem 11.5, Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.9** You believe $X$ is distributed Pareto $(\alpha, 1)$. You want to estimate $\alpha$.

(a) Use the Pareto model to calculate $ℙ[X \leq x]$.

(b) You are given the EDF estimate $F _ {n}(5)=0.9$ from a sample of size $n=100$. (That is, $F _ {n}(x)=0.9$ for $x=5$.) Calculate a standard error for this estimate.

(c) Use the above information to form an estimator for $\alpha$. Find $\widehat{\alpha}$ and a standard error for $\widehat{\alpha}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n = 100$) are i.i.d. draws from $\mathop{\mathrm{Pareto}}\nolimits(\alpha, 1)$ (`Definition (3.21 Pareto distribution)`) with ${\alpha \gt 0}$; in general finite samples, inverting $F _ {n}(5)$ in part (c) requires the event $0 \lt F _ {n}(5) \lt 1$ (which holds at the reported $F _ {n}(5) = 0.9$ and occurs with probability tending to ${1}$ as $n \to \infty$).

**Note.** Section 3.21 gives the Pareto distribution and its parameterization. Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1202-1208; manuscript p. 248.
