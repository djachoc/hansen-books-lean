[Probability and Statistics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.15

**Depends on:** Definition 2.19, Definition 2.17, Definition (2.20 symmetric distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.15** The **skewness** of a distribution is

$$
    \text { skew }=\frac{\mu _ {3}}{\sigma^{3}}
$$

where $\mu _ {3}$ is the $3^{r d}$ central moment.

(a) Show that if the density function is symmetric about some point $a$, then skew $=0$.

(b) Calculate skew for $f(x)=\exp (-x), x \geq 0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Defining $\mathrm{skew} = \mu _ {3}/\sigma^{3}$ (and proving part (a)) requires $𝔼\vert X\vert^{3} \lt \infty$ so that $\mu _ {1}$, $\sigma^{2}$, and $\mu _ {3}$ exist and are finite (symmetric heavy-tailed densities such as Cauchy have undefined $\mu _ {3}$ and $\sigma = \infty$), together with non-degeneracy ${\sigma \gt 0}$ so $\sigma^{3} \ne 0$ (automatic when $X$ has a density). In part (a), 'symmetric about some point $a \in ℝ$' means $f(a + u) = f(a - u)$ for all $u \in ℝ$ (equivalently $X - a$ is symmetric about ${0}$ in `Definition (2.20 symmetric distribution)`), and in part (b) take $f(x) = 0$ for $x \lt 0$.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1480-1490; manuscript p. 54.
