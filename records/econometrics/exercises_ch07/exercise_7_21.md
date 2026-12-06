[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.21

**Depends on:** Definition (7.15 point forecast and forecast error), Definition (7.15 conventional forecast interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.21** Take the model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =Z^{\prime} \gamma
    \end{aligned}
$$

where $Z$ is a (vector) function of $X$. The sample is $i=1, \ldots, n$ with i.i.d. observations. Assume that $Z^{\prime} \gamma\gt0$ for all $Z$. Suppose you want to forecast $Y _ {n+1}$ given $X _ {n+1}=x$ and $Z _ {n+1}=z$ for an out-of-sample observation $n+1$. Describe how you would construct a point forecast and a forecast interval for $Y _ {n+1}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {n+1}, X _ {n+1})$ is independent of $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ from the same conditional model, with $𝔼[XX'] \gt 0$, $𝔼[ZZ'] \gt 0$, and finite fourth moments of $(Y, X)$ and second moments of $Z$ when estimating $(\beta, \gamma)$ by least squares (noting from Section 7.15 that nominal coverage of a normal-quantile forecast interval additionally requires conditional normality of $e _ {n+1} \mid X _ {n+1} = x$, whereas distribution-free intervals require conditional error quantiles).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1550-1560; manuscript p. 193.
