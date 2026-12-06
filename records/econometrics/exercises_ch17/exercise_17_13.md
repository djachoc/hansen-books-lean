[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.13

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.13** Take the fixed effects model $Y _ {i t}=X _ {i t} \beta _ {1}+X _ {i t}^{2} \beta _ {2}+u _ {i}+\varepsilon _ {i t}$. A researcher estimates the model by first obtaining the within transformed $\dot{Y} _ {i t}$ and $\dot{X} _ {i t}$ and then regressing $\dot{Y} _ {i t}$ on $\dot{X} _ {i t}$ and $\dot{X} _ {i t}^{2}$. Is the correct estimation method? If not, describe the correct fixed effects estimator.

**Note (addendum).** Mathematical completion (problem hypotheses): Read "Is this the correct estimation method?" in the problem prompt, and assume $T _ {i} \ge 2$ (with $n - N \ge 2$), strict conditional mean independence $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ (or $𝔼[X _ {is}\varepsilon _ {it}] = 𝔼[X _ {is}^{2}\varepsilon _ {it}] = 0$ for all $s, t \in S _ {i}$ with $𝔼[X _ {it}^{4} + \varepsilon _ {it}^{2}] \lt \infty$), and full within rank of the two-column regressor matrix $W _ {it} := (X _ {it}, X _ {it}^{2})^{\prime}$.

**Note.** Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2440-2440; manuscript p. 652.
