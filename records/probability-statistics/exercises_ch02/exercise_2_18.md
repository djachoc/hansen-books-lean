[Probability and Statistics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.18

**Depends on:** Definition 2.7, Definition 2.9, Definition (3.23 Weibull distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.18** Suppose the random variable $X$ is a duration (a period of time). Examples include: a spell of unemployment, length of time on a job, length of a labor strike, length of a recession, length of an economic expansion. The **hazard function** $h(x)$ associated with $X$ is

$$
    h(x)=\lim _ {\delta \rightarrow 0} \frac{ℙ[x \leq X \leq x+\delta \mid X \geq x]}{\delta} .
$$

This can be interpreted as the rate of change of the probability of continued survival. If $h(x)$ increases (decreases) with $x$ this is described as **increasing (decreasing) hazard**.

(a) Show that if $X$ has distribution $F$ and density $f$ then $h(x)=f(x) /(1-F(x))$.

(b) Suppose $f(x)=\lambda^{-1} \exp (-x / \lambda)$. Find the hazard function $h(x)$. Is this increasing or decreasing hazard or neither?

(c) Find the hazard function for the Weibull distribution from Section 3.23. Is this increasing or decreasing hazard or neither?

**Note (addendum).** Mathematical completion (problem hypotheses): (1) In the definition of $h(x)$, $\lim _ {\delta\to 0}$ must be read as the *right-hand* limit $\lim _ {\delta\downarrow 0}$ (${\delta \gt 0}$), because for ${\delta \lt 0}$ the interval $[x, x + \delta]$ is empty. (2) Part (a) requires $F(x) \lt 1$ (so $ℙ[X \ge x] = 1 - F(x) \gt 0$) and continuity of $f$ at $x$ (or right-differentiability $F' _ {+}(x) = f(x){}$). (3) In part (b), assume ${\lambda \gt 0}$ and evaluate on the support $x \ge 0$ ($f(x) = 0$ for $x \lt 0$). (4) In part (c), evaluate `Definition (3.23 Weibull distribution)` (${\alpha \gt 0}$, ${\lambda \gt 0}$) on $x \gt 0$ (since $x^{\alpha - 1}$ blows up at $x = 0$ when ${0 \lt \alpha \lt 1}$), where whether the hazard increases, decreases, or is constant depends on the regime of the shape parameter $\alpha$.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1498-1510; manuscript p. 54.
