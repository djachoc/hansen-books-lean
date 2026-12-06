[Probability and Statistics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.5

**Depends on:** Definition (15.4 James-Stein estimator), Theorem 15.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.5** Bock (1975, Theorem A) established that for $X \sim \mathrm{\nobreakspace N}\left(\theta, 𝑰 _ {K}\right)$ then for any scalar function $g(x)$

$$
    𝔼\left[X h\left(X^{\prime} X\right)\right]=\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]
$$

where $Q _ {K+2} \sim \chi _ {K+2}^{2}(\lambda)$. Assume $\widehat{\theta} \sim \mathrm{N}\left(\theta, 𝑰 _ {K}\right)$ and $\widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \widehat{\theta}}\right) \widehat{\theta}$.

(a) Use Bock’s result to calculate $𝔼\left[\frac{1}{\widehat{\theta}^{\prime} \widehat{\theta}} \widehat{\theta}\right]$. You can represent your answer using the function $J _ {K}$.

(b) Calculate the bias of $\widetilde{\theta} _ {\mathrm{JS}}$.

(c) Describe the bias. Is the estimator biased downwards, upwards, or towards zero?

**Note (printed slip).** The exercise says Bock’s identity holds “for any scalar function $g(x)$”, but the identity is written with $h$ on both sides. Read “for any scalar function $h$”.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly assumes $K \gt 2$ so that $\widetilde{\theta} _ {\mathrm{JS}}$ and the inverse non-central chi-square moments are finite, with $\lambda = \theta^{\prime}\theta \ge 0$. In Bock (1975, Theorem A) (proved in companion `hansen_2022_econometrics :: Theorem 28.17`; correcting the printed slip $g(x)$ to $h(u){}$), assume $h : (0, \infty) \to ℝ$ is Borel measurable with $𝔼[\Vert X\Vert\thinspace\vert h(X^{\prime}X)\vert] \lt \infty$ and $𝔼\vert h(Q _ {K+2})\vert \lt \infty$; in part (a), 'the function $J _ {K}$' refers to the family $r \mapsto J _ {r} := 𝔼[Q _ {r}^{-1}]$ ($Q _ {r} \sim \chi^{2} _ {r}(\lambda)$, $r \gt 2$) of `Theorem 15.3` and `Theorem 15.5` indexed by degrees of freedom.

**Note.** Section 15.5 identifies λ as the noncentrality parameter. Part 1 of Theorem 15.3 defines J_K. Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 476-488; manuscript p. 315.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
