[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.16

**Depends on:** Theorem 13.1, Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.16** The observed data is $\left\lbrace Y _ {i}, X _ {i}, Z _ {i}\right\rbrace \in ℝ \times ℝ^{k} \times ℝ^{\ell}, k\gt1$ and $\ell\gt k\gt1, i=1, \ldots, n$. The model is $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$.

(a) Given a weight matrix $𝑾\gt0$ write down the GMM estimator $\widehat{\beta}$ for $\beta$.
(b) Suppose the model is misspecified. Specifically, assume that for some ${\delta \neq 0}$,

$$
    \begin{aligned}
    e & =\delta n^{-1 / 2}+u  \qquad (13.32)\cr
    𝔼[u \mid Z] & =0
    \end{aligned}
$$

with $\mu _ {Z}=𝔼[Z] \neq 0$. Show that (13.32) implies that $𝔼[Z e] \neq 0$.
(c) Express $\sqrt{n}(\widehat{\beta}-\beta)$ as a function of $𝑾, n, \delta$, and the variables ( $X _ {i}, Z _ {i}, u _ {i}$ ).
(d) Find the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ under Assumption (13.32).

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), note that $\delta \in ℝ \setminus \lbrace0\rbrace$ is a nonzero scalar (since $e \in ℝ$ is scalar while $\mu _ {Z} \in ℝ^{\ell}$ is nonzero); for parts (b)–(d), interpret (13.32) as a triangular array $Y _ {ni} = X _ {i}^{\prime}\beta + \delta n^{-1/2} + u _ {i}$ where $(X _ {i}, Z _ {i}, u _ {i}) _ {i=1}^{n}$ are i.i.d. from a fixed law satisfying $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$, $𝔼\Vert Z _ {i}\Vert^{2} \lt \infty$, $𝔼[\Vert Z _ {i}\Vert^{2}u _ {i}^{2}] \lt \infty$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$, and symmetric $𝑾 \gt 0$ (note also that under (13.32) the model equation $𝔼[Z e] = 0$ stated in the preamble is replaced by $e = \delta n^{-1/2} + u$ with $𝔼[u \mid Z] = 0$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1131-1143; manuscript p. 439.
