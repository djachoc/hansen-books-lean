[Probability and Statistics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.22

**Depends on:** Definition 2.7, Definition 2.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.22 First-Order Stochastic Dominance**. A distribution $F(x)$ is said to first-order dominate distribution $G(x)$ if $F(x) \leq G(x)$ for all $x$ and $F(x)\lt G(x)$ for at least one $x$. Show the following proposition: $F$ stochastically dominates $G$ if and only if every utility maximizer with increasing utility in $X$ prefers outcome $X \sim F$ over outcome $X \sim G$.

**Note (addendum).** Mathematical completion (problem hypotheses): Here a 'utility maximizer' evaluates outcomes by expected utility $𝔼[u(X)]$, which requires restricting to Borel-measurable utility functions $u : ℝ \to ℝ$ that are integrable under both $F$ and $G$ ($\int _ {-\infty}^{\infty}\vert u(x)\vert\thinspace dF(x) \lt \infty$ and $\int _ {-\infty}^{\infty}\vert u(x)\vert\thinspace dG(x) \lt \infty$, e.g., all bounded increasing functions; otherwise unbounded utilities on heavy-tailed laws give $𝔼[u(X)] = +\infty$ under both $F$ and $G$). In addition, match strictness conventions consistently: under the stated strict dominance ($F(x) \le G(x)$ for all $x \in ℝ$ with $F(x _ {0}) \lt G(x _ {0})$ at some $x _ {0}$), either interpret 'increasing' as *strictly* increasing ($x _ {1} \lt x _ {2} \implies u(x _ {1}) \lt u(x _ {2}){}$) and 'prefers' as strict inequality $𝔼 _ {F}[u(X)] \gt 𝔼 _ {G}[u(X)]$ for all such $u$, or interpret 'increasing' as *non-decreasing* ($x _ {1} \le x _ {2} \implies u(x _ {1}) \le u(x _ {2}){}$) and 'prefers' in the Pareto sense $𝔼 _ {F}[u(X)] \ge 𝔼 _ {G}[u(X)]$ for all such $u$ with strict inequality $𝔼 _ {F}[u(X)] \gt 𝔼 _ {G}[u(X)]$ for at least one such $u$ (since a utility that is constant on $\lbrace x : F(x) \lt G(x)\rbrace$ yields equality).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1537-1537; manuscript p. 55.
