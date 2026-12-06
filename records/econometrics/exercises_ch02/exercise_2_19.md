[Econometrics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.19

**Depends on:** Definition (2.25 best linear approximation), Theorem 2.1, Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.19** Show (2.47)-(2.48), namely that for

$$
    d(\beta)=𝔼\left[\left(m(X)-X^{\prime} \beta\right)^{2}\right]
$$

then

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} d(b)=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X m(X)]=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \beta & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X m(X)]  \qquad (2.47)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \qquad (2.48)
    \end{aligned}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: To show $𝔼[X m(X)]=𝔼[X Y]$ use the law of iterated expectations.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 2.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$) so that $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$, $d(b) \lt \infty$ for all $b \in ℝ^{k}$, $𝔼\Vert XY\Vert \lt \infty$ for `Theorem 2.3`, and $(𝔼[XX^{\prime}])^{-1}$ exists uniquely.

**Note.** Asks for a derivation of the equivalence between linear approximation and linear prediction. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2111-2121; manuscript p. 60.
