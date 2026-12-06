[Probability and Statistics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.14

**Depends on:** Definition 2.12, Definition (2.9 quantiles and percentiles)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.14** Show that if $X$ is a continuous random variable, then

$$
    \min _ {a} 𝔼\vert X-a\vert=𝔼\vert X-m\vert,
$$

where $m$ is the median of $X$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Work out the integral expression of $𝔼\vert X-a\vert$ and notice that it is differentiable.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert X\vert \lt \infty$ so that $𝔼\vert X - a\vert \lt \infty$ is finite for all $a \in ℝ$ (without $𝔼\vert X\vert \lt \infty$, $𝔼\vert X - a\vert = +\infty$ for every $a \in ℝ$). Also note that under Definition 2.8 ($F$ continuous), any $m \in ℝ$ satisfying $F(m) = 1/2$ is a median (unique if $F$ is strictly increasing across level ${1}/2$), and the hint's integral-differentiation route implicitly assumes $X$ has a continuous density $f$ on $ℝ$ (compare companion `hansen_2022_econometrics :: Theorem 24.1`).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1470-1476; manuscript p. 53.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
