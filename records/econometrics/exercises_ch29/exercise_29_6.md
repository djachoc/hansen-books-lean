[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.6

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.6** Does ridge regression require that the columns of $𝑿$ linearly independent? Take a sample $(𝒀, 𝑿)$. Create the augmented regressor set $\widetilde{𝑿}=(𝑿, 𝑿)$ (add a duplicate of each regressor) and let $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ be the ridge regression coefficients for the regression of $𝒀$ on $\widetilde{𝑿}$. Show that $\widehat{\beta} _ {1}=\widehat{\beta} _ {2}=\frac{1}{2}\left(𝑿^{\prime} 𝑿+𝑰 _ {p} \widetilde{\lambda}\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ with $\widetilde{\lambda}=\lambda / 2$.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1263-1263; manuscript p. 956.
