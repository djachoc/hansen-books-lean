[Probability and Statistics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.13

**Depends on:** Definition 5.5, Exercise 5.11, Exercise 5.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.13** Show that the characteristic function of $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma) \in ℝ^{m}$ is

$$
    C(t)=𝔼\left[\exp \left(i t^{\prime} X\right)\right]=\exp \left(i \mu^{\prime} t-\frac{1}{2} t^{\prime} \Sigma t\right)
$$

for $t \in ℝ^{m}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Start with $m=1$. Establish $𝔼[\exp (i t Z)]=\exp \left(-\frac{1}{2} t^{2}\right)$ by integration. Then generalize to $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ for $t \in ℝ^{m}$ using the same steps as in Exercises 5.11 and 5.12.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $m \ge 1$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite $\Sigma \in ℝ^{m \times m}$ (${\Sigma \ge 0}$); because Chapters 1–5 define expectation only for real-valued random variables (characteristic functions are introduced later in Chapter 9), interpret the complex-valued expectation via Euler's formula $\exp(iu) = \cos u + i\sin u$ as $𝔼[\exp(it'X)] := 𝔼[\cos(t'X)] + i𝔼[\sin(t'X)] \in ℂ$ (well-defined since $\vert\cos(t'X)\vert \le 1$ and $\vert\sin(t'X)\vert \le 1$).

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 746-752; manuscript p. 127.
