[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.8

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.8** Let $\left(Y _ {i}, X _ {i}\right)$ be a random sample with $𝔼[Y \mid X]=X^{\prime} \beta$. Consider the **Weighted Least Squares** (WLS) estimator $\widetilde{\beta} _ {\text {wls }}=\left(𝑿^{\prime} 𝑾 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑾 𝒀\right)$ where $𝑾=\mathop{\mathrm{diag}}\nolimits\left(w _ {1}, \ldots, w _ {n}\right)$ and $w _ {i}=X _ {j i}^{-2}$, where $X _ {j i}$ is one of the $X _ {i}$.

(a) In which contexts would $\widetilde{\beta} _ {\text {wls }}$ be a good estimator?

(b) Using your intuition, in which situations do you expect $\widetilde{\beta} _ {\text {wls }}$ to perform better than OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of $w _ {i} = X _ {j i}^{-2}$ and $\widetilde{\beta} _ {\mathrm{wls}} = (𝑿'𝑾𝑿)^{-1}(𝑿'𝑾𝒀)$ requires $n \ge k \ge 1$, $ℙ(X _ {ji} \ne 0) = 1$ (preventing division by zero in $w _ {i}$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event (which ensures $𝑿'𝑾𝑿 \gt 𝟎$ since $w _ {i} \gt 0$), and $𝔼[Y^{2} \mid X] \lt \infty$ a.s.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1786-1790; manuscript p. 135.
