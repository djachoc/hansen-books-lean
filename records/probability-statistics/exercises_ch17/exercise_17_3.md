[Probability and Statistics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.3

**Depends on:** Theorem 17.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.3** Suppose $f(x)$ is the uniform density on [0,1]. What does (17.11) suggest should be the optimal bandwidth $h$ ? How do you interpret this?

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Here $f(x) = \mathbb{1} _ {[0, 1]}(x)$ (or $\mathbb{1} _ {(0, 1)}(x)$, `Definition 2.8`), $n \ge 1$, and $K$ is a normalized second-order kernel with $0 \lt R _ K \lt \infty$; note when examining $R(f'') = \int _ {-\infty}^\infty (f''(x))^2\thinspace dx$ in (17.11) whether $f''$ is evaluated classical-pointwise on $(0, 1) \cup (ℝ \setminus [0, 1])$ versus whether $f$ satisfies the global smoothness hypothesis of `Theorem 17.3` across the boundary jump points ${\lbrace0, 1\rbrace}$.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 737-737; manuscript p. 355.
