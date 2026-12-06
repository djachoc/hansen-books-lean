[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.16

**Depends on:** Definition (8.1 exclusion restriction), Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.16** Verify (8.29), (8.30) and (8.31).

**Referenced equations:**

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} . \qquad (8.29)
$$

$$
    \bar{\beta} _ {1}=\widehat{\beta} _ {1}-\widehat{𝑽} _ {12} \widehat{𝑽} _ {22}^{-1} \widehat{\beta} _ {2} \qquad (8.30)
$$

$$
    \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=𝑽 _ {11}-𝑽 _ {12} 𝑽 _ {22}^{-1} 𝑽 _ {21} . \qquad (8.31)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2`, validity of the exclusion restriction $\beta _ {2} = 0$, ${\Omega \gt 0}$ (so $𝑽 _ {\beta} \gt 0$ and its lower-right $k _ {2} \times k _ {2}$ block satisfies $𝑽 _ {22} \gt 0$), and a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (so $\widehat{𝑽} _ {22}$ is invertible w.p.a. 1).

**Note.** Section 8.9 supplies the partition and the normalizations for the three estimators. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1163-1163; manuscript p. 219.
