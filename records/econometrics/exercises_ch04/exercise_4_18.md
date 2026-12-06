[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.18

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.18** Take the model

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

where $X=\left(X _ {1}, X _ {2}\right)$, with $X _ {1} k _ {1} \times 1$ and $X _ {2} k _ {2} \times 1$. Consider the short regression $Y _ {i}=X _ {1 i}^{\prime} \widehat{\beta} _ {1}+\widehat{e} _ {i}$ and define the error variance estimator $s^{2}=\left(n-k _ {1}\right)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$. Find $𝔼\left[s^{2} \mid 𝑿\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {1i}, X _ {2i}) _ {i=1}^{n}$ (`Assumption 4.1`, omitted from the printed statement) with $n \gt k _ {1} \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ on the conditioning event so that $\widehat{\beta} _ {1} = (𝑿 _ {1}'𝑿 _ {1})^{-1}𝑿 _ {1}'𝒀$ and $s^{2} = (n - k _ {1})^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ are well-defined.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1865-1875; manuscript p. 136.
