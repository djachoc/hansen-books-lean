[Econometrics: records](../README.md) / [`exercises_ch21`](README.md)

### Exercise 21.1

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.4 local linear sharp RDD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.1 We have described the RDD when treatment occurs for $D=\mathbb{1}\lbrace X \geq c\rbrace$. Suppose instead that treatment occurs for $D=\mathbb{1}\lbrace X \leq c\rbrace$. Describe the differences (if any) involved in estimating the conditional ATE $\bar{\theta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, versions $m _ {0}(x) = 𝔼[Y _ {0} \mid X = x]$ and $m _ {1}(x) = 𝔼[Y _ {1} \mid X = x]$ are continuous at $x = c$, $X$ has positive density/support on both $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$ (with $ℙ[X = c] = 0$, or tracking the weak-inequality convention $\lbrace X _ {i} \le c\rbrace$ vs $\lbrace X _ {i} \gt c\rbrace$ at $X _ {i} = c$), and at least two distinct $X _ {i}$ values receive positive kernel weight on each side of $c$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 357-357; manuscript p. 758.
