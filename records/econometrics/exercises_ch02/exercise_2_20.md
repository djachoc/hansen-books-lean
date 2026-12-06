[Econometrics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.20

**Depends on:** Definition (2.6 conditional expectation from a density)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.20** Verify that (2.57) holds with $m(X)$ defined in (2.6) when $(Y, X)$ have a joint density $f(y, x)$.

**Referenced equations:**

$$
    𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y]=𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)] . \qquad (2.57)
$$

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y, X) \in ℝ \times ℝ^{k}$ has joint Lebesgue density $f(y, x) \ge 0$ satisfying $𝔼\vert Y\vert = \int _ {ℝ^{k}}\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy\thinspace dx \lt \infty$, restrict $𝒳 \in ℬ(ℝ^{k})$ to Borel sets, and set $m(x) := 0$ on the $ℙ _ {X}$-null set $\lbrace x \in ℝ^{k} : f _ {X}(x) \in \lbrace0, \infty\rbrace \text{ or } \int _ {ℝ} \vert y\vert f(y, x)\thinspace dy = \infty\rbrace$.

**Note.** Asks for verification of the integral characterization in Theorem 2.13 in the joint-density case. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2125-2125; manuscript p. 60.
