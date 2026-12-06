[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.16

**Depends on:** Assumption 4.3, Definition 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.16** Take the linear homoskedastic CEF

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e  \qquad (4.63)\cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

and suppose that $Y^{\ast}$ is measured with error. Instead of $Y^{\ast}$, we observe $Y=Y^{\ast}+u$ where $u$ is measurement error. Suppose that $e$ and $u$ are independent and

$$
    \begin{aligned}
    𝔼[u \mid X] & =0 \cr
    𝔼\left[u^{2} \mid X\right] & =\sigma _ {u}^{2}(X)
    \end{aligned}
$$

(a) Derive an equation for $Y$ as a function of $X$. Be explicit to write the error term as a function of the structural errors $e$ and $u$. What is the effect of this measurement error on the model (4.63)?

(b) Describe the effect of this measurement error on OLS estimation of $\beta$ in the feasible regression of the observed $Y$ on $X$.

(c) Describe the effect (if any) of this measurement error on standard error calculation for $\widehat{\beta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ (`Assumption 4.1`) with $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼[\sigma _ {u}^{2}(X)] \lt \infty$, and **conditional** independence $e \perp u \mid X$ (or $𝔼[eu \mid X] = 0$ a.s., since unconditional independence $e \perp u$ alone does not guarantee $𝔼[eu \mid X] = 0$).

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1820-1843; manuscript p. 135-136.
