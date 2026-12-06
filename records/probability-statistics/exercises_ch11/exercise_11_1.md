[Probability and Statistics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.1

**Depends on:** Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.1** The coefficient of variation of $X$ is $\mathrm{cv}=100 \times \sigma / \mu$ where $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[X]$ and $\mu=𝔼[X]$.

(a) Propose a plug-in moment estimator $\widehat{\mathrm{cv}}$ for cv .

(b) Find the variance of the asymptotic distribution of $\sqrt{n}(\widehat{\mathrm{cv}}-\mathrm{cv})$.

(c) Propose an estimator of the asymptotic variance of $\widehat{\mathrm{cv}}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables with $n \ge 2$. Well-posedness of $\mathrm{cv}$ requires $𝔼[X^{2}] \lt \infty$ and $\mu = 𝔼[X] \ne 0$ (with $\widehat{\mathrm{cv}}$ defined in finite samples on $\lbrace\bar{X} _ {n} \ne 0\rbrace$, which has probability tending to ${1}$), while parts (b) and (c) via `Result (11.4 smooth function inference)` additionally require $𝔼[X^{4}] \lt \infty$ and $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X] \gt 0$ (since $v \mapsto \sqrt{v}$ is not differentiable at $v = 0$).

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1137-1143; manuscript p. 246.
