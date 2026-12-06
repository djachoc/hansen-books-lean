[Econometrics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.21

**Depends on:** Result (2.24 omitted variable bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.21** Consider the short and long projections

$$
    \begin{gathered}
    Y=X \gamma _ {1}+e \cr
    Y=X \beta _ {1}+X^{2} \beta _ {2}+u
    \end{gathered}
$$

(a) Under what condition does $\gamma _ {1}=\beta _ {1}$ ?

(b) Take the long projection is $Y=X \theta _ {1}+X^{3} \theta _ {2}+v$. Is there a condition under which $\gamma _ {1}=\theta _ {1}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Note that the displayed equations are no-intercept linear projections onto $X$, $(X, X^{2})^{\prime}$, and $(X, X^{3})^{\prime}$ respectively; for all three projections to be uniquely defined under `Assumption 2.1`, assume $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{4}] \lt \infty$ and $𝔼[(X, X^{2})^{\prime}(X, X^{2})] \gt 0$ in part (a) ($X$ takes at least two distinct non-zero values with positive probability), and $𝔼[X^{6}] \lt \infty$ and $𝔼[(X, X^{3})^{\prime}(X, X^{3})] \gt 0$ in part (b) ($\vert X\vert$ is not $ℙ$-almost surely supported on $\lbrace0, c\rbrace$ for a single $c \ge 0$, where $X^{3} = c^{2}X$ would make $(X, X^{3})^{\prime}$ collinear).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2127-2138; manuscript p. 60.
