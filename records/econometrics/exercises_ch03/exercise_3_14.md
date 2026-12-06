[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.14

**Depends on:** Theorem 3.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.14** Let $\widehat{\beta} _ {n}=\left(𝑿 _ {n}^{\prime} 𝑿 _ {n}\right)^{-1} 𝑿 _ {n}^{\prime} 𝒀 _ {n}$ denote the OLS estimate when $𝒀 _ {n}$ is $n \times 1$ and $𝑿 _ {n}$ is $n \times k$. A new observation $\left(Y _ {n+1}, X _ {n+1}\right)$ becomes available. Prove that the OLS estimate computed using this additional observation is

$$
    \widehat{\beta} _ {n+1}=\widehat{\beta} _ {n}+\frac{1}{1+X _ {n+1}^{\prime}\left(𝑿 _ {n}^{\prime} 𝑿 _ {n}\right)^{-1} X _ {n+1}}\left(𝑿 _ {n}^{\prime} 𝑿 _ {n}\right)^{-1} X _ {n+1}\left(Y _ {n+1}-X _ {n+1}^{\prime} \widehat{\beta} _ {n}\right) .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {n}) = k$ so $𝑿 _ {n}^{\prime}𝑿 _ {n} \gt 0$ (which automatically implies $𝑿 _ {n+1}^{\prime}𝑿 _ {n+1} = 𝑿 _ {n}^{\prime}𝑿 _ {n} + X _ {n+1}X _ {n+1}^{\prime} \gt 0$ and $1 + X _ {n+1}^{\prime}(𝑿 _ {n}^{\prime}𝑿 _ {n})^{-1}X _ {n+1} \ge 1 \gt 0$).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1497-1501; manuscript p. 95.
