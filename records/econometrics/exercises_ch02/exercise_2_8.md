[Econometrics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.8

**Depends on:** Definition 2.1, Definition (2.15 linear CEF model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.8** Suppose that $Y$ is discrete-valued, taking values only on the non-negative integers, and the conditional distribution of $Y$ given $X=x$ is Poisson:

$$
    ℙ[Y=j \mid X=x]=\frac{\exp \left(-x^{\prime} \beta\right)\left(x^{\prime} \beta\right)^{j}}{j!}, \quad j=0,1,2, \ldots
$$

Compute $𝔼[Y \mid X]$ and $\mathop{\mathrm{var}}\nolimits[Y \mid X]$. Does this justify a linear regression model of the form $Y=X^{\prime} \beta+e$ ?

**Hint (unverified, from source exercise, not a proof):**
Hint: If $ℙ[Y=j]=\frac{\exp (-\lambda) \lambda^{j}}{j!}$ then $𝔼[Y]=\lambda$ and $\mathop{\mathrm{var}}\nolimits[Y]=\lambda$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the displayed conditional Poisson mass function $ℙ[Y = j \mid X = x] = \exp(-x^{\prime}\beta)(x^{\prime}\beta)^{j}/j!$ ($j = 0, 1, 2, \ldots$) to be nonnegative and sum to ${1}$, the support of $X$ and parameter $\beta \in ℝ^{k}$ must satisfy $X^{\prime}\beta \gt 0$ $ℙ$-almost surely (or $X^{\prime}\beta \ge 0$ $ℙ$-a.s. under the convention $0^{0} := 1$ at $x^{\prime}\beta = 0$; if $x^{\prime}\beta \lt 0$, $\text{odd-}j$ probabilities are strictly negative!), together with $𝔼[X^{\prime}\beta] \lt \infty$ so $𝔼\vert Y\vert \lt \infty$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2071-2077; manuscript p. 59.
